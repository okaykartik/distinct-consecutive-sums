/* warp_engine.c -- modluck of run sums under --insert-to-open-chain, fast and RAM-capped.
 *
 * Builds the warp states of a design inside the engine (no state files) and counts, for every state, the run sums
 * of the #34 reading (distinct sums S) and the MISSING sums 1..T by residue class r mod q, q = 2..qmax.
 *
 *   warp_engine --perm DESIGN --p P --Ks FILE      [--qmax 60] [--threads T] [--ram-mb M] [--par auto|states|windows]
 *   warp_engine --count FILE                       count every permutation in FILE (one per line)
 *   warp_engine --random COUNT --seed S --n N      count COUNT random permutations of 1..N (the null)
 *   options: --window-bits B (force the window size; testing)   --dump-states FILE (write the states; small n)
 *            --reading A,B   count in the reading A*v + B (run value = A*sum + B*length, T = A n(n+1)/2 + B n); default 1,0
 *            --root G --delay D   warp to the delay-D antipodal chain on the order G^t mod p (G a primitive root)
 *            --cyclic [--cut C]   warp instead to the CYCLIC delay-D chain (the necklace X_0, Y_{-D}, X_1, Y_{1-D}, ... of
 *                                 FAM-190, synthesis/cyclic_delay_chain.md section 2) read from position C (0 <= C < n): every
 *                                 low value goes just after the high value D places after its partner, counted cyclically
 *                                 instead of the -2 open chain (G = p-2, D = 1); FAM-181, FAM-183
 *
 * Output, one block per state:  "# K S n T M"  then qmax-1 lines (q = 2..qmax) of the q counts of missing sums in
 * classes r = 0..q-1.  K is the warp step (or -1, -2, ... for --count/--random lines).
 *
 * The warp (n = 2(p-1), -2 a primitive root mod p, m = n/2; "high" = value > m, partner of v = n+1-v):
 *   K <= m : the K largest low values move to just after the high value that follows their partner in the design's own
 *            high order (to the very end if the partner is the last high value);
 *   K >  m : all lows placed that way, and the K-m largest high values take the -2 order (high values inserted largest
 *            first, each just before the next value of its own order already present).  K = n is the open chain.
 *
 * Speed: the sum range is cut into windows; for each window the pairs (i, j) with P[j]-P[i] in it are found with two
 * pointers, so memory is one window of bits per thread whatever n is.  Residues: every q <= qmax divides one of a few
 * moduli L <= 2^16; one histogram per L (fed with whichever of hits or misses is sparser in the window) is folded to
 * every q at the end.  Parallel over states (default when there are enough) or over the windows of one state.
 *   gcc -O3 -march=native -fopenmp -o warp_engine warp_engine.c
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
#if defined(_WIN32) && !defined(__CYGWIN__)   /* MinGW has no getline */
#include <sys/types.h>
static ssize_t portable_getline(char **buf, size_t *sz, FILE *f) {
    if (!*buf || !*sz) { *sz = 4096; *buf = realloc(*buf, *sz); }
    size_t k = 0; int c;
    while ((c = fgetc(f)) != EOF) { if (k + 2 > *sz) { *sz *= 2; *buf = realloc(*buf, *sz); } (*buf)[k++] = (char)c; if (c == '\n') break; }
    if (!k) return -1; (*buf)[k] = 0; return (ssize_t)k;
}
#define getline portable_getline
#endif
typedef int64_t i64; typedef uint64_t u64;

static int QMAX = 60, NG = 0; static i64 GL[64]; static int QG[1024];
static int64_t RA = 1, RB = 0;      /* the reading A*v + B */
static int DELAY = 1;           /* delay of the target chain */
static int CYCLIC = 0, CUT = 0;  /* target: the cyclic delay chain read from position CUT (FAM-190) */

static i64 gcdl(i64 a, i64 b) { while (b) { i64 t = a % b; a = b; b = t; } return a; }
static void make_groups(int qmax, i64 cap) {
    NG = 0;
    for (int q = qmax; q >= 2; q--) {
        int done = 0; for (int g = 0; g < NG; g++) if (GL[g] % q == 0) { done = 1; break; }
        if (done) continue;
        int best = -1; i64 bl = 0;
        for (int g = 0; g < NG; g++) { i64 l = GL[g] / gcdl(GL[g], q) * q; if (l <= cap && (best < 0 || l < bl)) { best = g; bl = l; } }
        if (best >= 0) GL[best] = bl; else GL[NG++] = q;
    }
    for (int q = 2; q <= qmax; q++) { QG[q] = -1; for (int g = 0; g < NG; g++) if (GL[g] % q == 0) { QG[q] = g; break; } }
}

/* ---------------- accumulation of one state's counts ---------------- */
typedef struct { i64 *h, *cd, *cfull; i64 hits; u64 *bits; i64 wbits; } Acc;   /* h: +1 per missing sum counted directly, -1 per hit
                                                                              counted in windows fed by hits; cd/cfull: every x of those windows */
static i64 GOFF[65];
static void acc_init(Acc *a, i64 wbits) {
    a->h = calloc(GOFF[NG], 8); a->cd = calloc(GOFF[NG] + NG, 8); a->cfull = calloc(NG, 8);
    a->hits = 0; a->wbits = wbits; a->bits = malloc((wbits / 64 + 1) * 8);
}
static void acc_reset(Acc *a) {
    memset(a->h, 0, GOFF[NG] * 8); memset(a->cd, 0, (GOFF[NG] + NG) * 8); memset(a->cfull, 0, NG * 8); a->hits = 0;
}
static void acc_free(Acc *a) { free(a->h); free(a->cd); free(a->cfull); free(a->bits); }
static void acc_add(Acc *dst, const Acc *src) {
    for (i64 k = 0; k < GOFF[NG]; k++) dst->h[k] += src->h[k];
    for (i64 k = 0; k < GOFF[NG] + NG; k++) dst->cd[k] += src->cd[k];
    for (int g = 0; g < NG; g++) dst->cfull[g] += src->cfull[g];
    dst->hits += src->hits;
}
/* process the window of sums x in [lo, hi) (lo >= 1) for prefix sums P[0..n] */
static void do_window(Acc *a, const i64 *P, int n, i64 lo, i64 hi) {
    i64 len = hi - lo, nw = (len + 63) / 64; u64 *b = a->bits; memset(b, 0, nw * 8);
    int ja = 1, jb = 1;
    for (int i = 0; i < n; i++) {
        i64 L0 = P[i] + lo, H0 = P[i] + hi;
        if (ja < i + 1) ja = i + 1;
        while (ja <= n && P[ja] < L0) ja++;
        if (jb < ja) jb = ja;
        while (jb <= n && P[jb] < H0) jb++;
        i64 base = P[i] + lo;
        for (int j = ja; j < jb; j++) { i64 s = P[j] - base; b[s >> 6] |= 1ULL << (s & 63); }
    }
    i64 h = 0; for (i64 w = 0; w < nw; w++) h += __builtin_popcountll(b[w]);
    a->hits += h;
    int count_hits = h < len - h;          /* feed the sparser side */
    u64 lastmask = (len & 63) ? ((1ULL << (len & 63)) - 1) : ~0ULL;
    i64 r0[64]; for (int g = 0; g < NG; g++) r0[g] = lo % GL[g];
    i64 *hist = a->h; const i64 inc = count_hits ? -1 : 1;
    for (i64 w = 0; w < nw; w++) {
        u64 x = count_hits ? b[w] : ~b[w];
        if (w == nw - 1) x &= lastmask;
        while (x) {
            int bt = __builtin_ctzll(x); x &= x - 1;
            for (int g = 0; g < NG; g++) { i64 r = r0[g] + bt; if (r >= GL[g]) r -= GL[g]; if (r >= GL[g]) r %= GL[g]; hist[GOFF[g] + r] += inc; }
        }
        for (int g = 0; g < NG; g++) { r0[g] += 64; if (r0[g] >= GL[g]) r0[g] %= GL[g]; }
    }
    if (count_hits) {                       /* record every x of this window, to turn its hits into misses at the end */
        for (int g = 0; g < NG; g++) {
            i64 L = GL[g], c = len / L, rem = len % L, st = lo % L; i64 *cd = a->cd + GOFF[g] + g;
            a->cfull[g] += c;
            if (rem) { if (st + rem <= L) { cd[st]++; cd[st + rem]--; } else { cd[st]++; cd[L]--; cd[0]++; cd[st + rem - L]--; } }
        }
    }
}
/* fold the group histograms of a finished state into counts[q][r] (missing sums) */
static void fold(const Acc *a, i64 **cnt) {
    for (int q = 2; q <= QMAX; q++) {
        int g = QG[q]; i64 L = GL[g]; const i64 *hg = a->h + GOFF[g]; const i64 *cd = a->cd + GOFF[g] + g;
        memset(cnt[q], 0, q * 8); i64 run = 0;
        for (i64 y = 0; y < L; y++) { run += cd[y]; cnt[q][y % q] += hg[y] + a->cfull[g] + run; }
    }
}

/* ---------------- the warp ---------------- */
typedef struct { int n, m; int *d, *dorder, *drank, *thigh, *trank; } Warp;
static void fen_add(int *f, int m, int i) { for (i++; i <= m; i += i & -i) f[i]++; }
static int fen_pre(const int *f, int i) { int s = 0; for (i++; i > 0; i -= i & -i) s += f[i]; return s; }   /* present with rank <= i */
static int fen_kth(const int *f, int m, int k) {                                                       /* rank of k-th present */
    int pos = 0, lg = 1; while ((lg << 1) <= m) lg <<= 1;
    for (int st = lg; st; st >>= 1) if (pos + st <= m && f[pos + st] < k) { pos += st; k -= f[pos]; }
    return pos;                                                                                        /* 0-based rank */
}
static void build_state(const Warp *W, int K, int *out, int *attach, int *nxt, int *prv, int *fd, int *ft, int *H) {
    int n = W->n, m = W->m;
    if (K <= m && CYCLIC) {
        /* cyclic delay D: the low value whose partner has rank r goes just after the high value of rank (r + D) mod m;
           an odd cut starts with a low, so the low that follows the last high value goes to the very front */
        int D = DELAY, odd = CUT & 1, front = 0; memset(attach, 0, (n + 2) * sizeof(int));
        for (int v = m; v > m - K; v--) { int r = (W->drank[n + 1 - v] + D) % m; if (odd && r == m - 1) front = v; else attach[W->dorder[r]] = v; }
        int k = 0; if (front) out[k++] = front;
        for (int i = 0; i < n; i++) { int x = W->d[i]; if (x <= m && x > m - K) continue; out[k++] = x; if (x > m && attach[x]) out[k++] = attach[x]; }
        return;
    }
    if (K <= m) {
        /* delay D: the low value whose partner has rank r goes just after the high value of rank r + D; the D lows
           whose partners are the last D high values go to the very end, in the order of their partners (H is scratch) */
        int D = DELAY; memset(attach, 0, (n + 2) * sizeof(int)); for (int e = 0; e < D; e++) H[e] = 0;
        for (int v = m; v > m - K; v--) { int r = W->drank[n + 1 - v]; if (r < m - D) attach[W->dorder[r + D]] = v; else H[r - (m - D)] = v; }
        int k = 0;
        for (int i = 0; i < n; i++) { int x = W->d[i]; if (x <= m && x > m - K) continue; out[k++] = x; if (x > m && attach[x]) out[k++] = attach[x]; }
        for (int e = 0; e < D; e++) if (H[e]) out[k++] = H[e];
        return;
    }
    int j = K - m; memset(fd, 0, (m + 1) * sizeof(int)); memset(ft, 0, (m + 1) * sizeof(int));
    int head = 0, tail = 0, cnt = 0;                                                  /* linked list over high values (0 = none) */
    for (int v = n; v > m; v--) {
        int u = 0;
        if (v > n - j) { int r = W->trank[v], c = fen_pre(ft, r); if (c < cnt) u = W->thigh[fen_kth(ft, m, c + 1)]; }
        else           { int r = W->drank[v], c = fen_pre(fd, r); if (c < cnt) u = W->dorder[fen_kth(fd, m, c + 1)]; }
        if (!u) { prv[v] = tail; nxt[v] = 0; if (tail) nxt[tail] = v; else head = v; tail = v; }
        else { int a = prv[u]; prv[v] = a; nxt[v] = u; prv[u] = v; if (a) nxt[a] = v; else head = v; }
        fen_add(ft, m, W->trank[v]); fen_add(fd, m, W->drank[v]); cnt++;
    }
    int t = 0; for (int x = head; x; x = nxt[x]) H[t++] = x;
    if (CYCLIC) {                                 /* necklace H_0, Y(H_{-D}), H_1, Y(H_{1-D}), ...; odd cut: last entry to the front */
        int D = DELAY, k = 0;
        for (int s = 0; s < m; s++) { out[k++] = H[s]; out[k++] = n + 1 - H[(s - D + m) % m]; }
        if (CUT & 1) { int last = out[n - 1]; memmove(out + 1, out, (size_t)(n - 1) * sizeof(int)); out[0] = last; }
        return;
    }
    { int D = DELAY, k = 0;                       /* delayChainPerm: D+1 highs, then (low, high) pairs, then D+1 lows */
      for (int s = 0; s <= D; s++) out[k++] = H[s];
      for (int s = 0; s + D + 1 < m; s++) { out[k++] = n + 1 - H[s]; out[k++] = H[s + D + 1]; }
      for (int s = m - D - 1; s < m; s++) out[k++] = n + 1 - H[s]; }
}

/* ---------------- driver ---------------- */
typedef struct { int K; i64 S, T; int n; i64 **cnt; } Res;
static i64 RAM_MB = 2048, FORCE_WBITS = 0; static int THREADS = 0; static const char *PAR = "auto";

static u64 sm(u64 *s) { u64 z = (*s += 0x9E3779B97F4A7C15ULL); z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL; z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL; return z ^ (z >> 31); }
static int SHARED_BUF = 0;   /* windows mode: one set of state buffers for all threads */
static i64 per_thread_bytes(int threads, int n) {
    /* measured: ~30 bytes per element of state buffers and prefix sums, plus the residue histograms (16 bytes per
       entry of the packed moduli), ~0.25 MB per thread and ~2 MB of other overhead */
    i64 bufs = (i64)n * 32 * (SHARED_BUF ? 1 : threads) + 262144LL * threads + 2 * 1048576LL;
    return (RAM_MB * 1048576LL - bufs) / threads - (i64)GOFF[NG] * 16 - (i64)NG * 16;
}
/* window: big enough that the O(n) two-pointer pass per window is cheap (>= 16 n bits), small enough to stay in cache
   (>= 2^20 bits is plenty), and never above the RAM budget per thread (the RAM cap wins: smaller windows, slower). */
static i64 window_bits(i64 T, int threads, int n) {
    if (FORCE_WBITS) return (FORCE_WBITS + 63) / 64 * 64;
    i64 per = per_thread_bytes(threads, n); if (per < 8192) per = 8192;
    i64 want = 16LL * n; if (want < (1LL << 20)) want = 1LL << 20;
    i64 wb = per * 8; if (wb > want) wb = want; if (wb > T + 64) wb = T + 64; return (wb + 63) / 64 * 64;
}
static void count_perm(const int *perm, int n, Acc *a, i64 *Tout, int nthreads_windows, Acc *pool) {
    i64 *P = malloc((n + 1) * 8); P[0] = 0; for (int i = 0; i < n; i++) P[i + 1] = P[i] + RA * perm[i] + RB; i64 T = P[n]; *Tout = T;
    i64 wb = a->wbits; i64 nwin = (T + wb - 1) / wb;
    if (nthreads_windows <= 1) { for (i64 k = 0; k < nwin; k++) { i64 lo = 1 + k * wb, hi = lo + wb; if (hi > T + 1) hi = T + 1; do_window(a, P, n, lo, hi); } }
    else {
        #pragma omp parallel num_threads(nthreads_windows)
        {
            Acc *me = &pool[omp_get_thread_num()]; acc_reset(me);
            #pragma omp for schedule(dynamic, 1)
            for (i64 k = 0; k < nwin; k++) { i64 lo = 1 + k * wb, hi = lo + wb; if (hi > T + 1) hi = T + 1; do_window(me, P, n, lo, hi); }
        }
        for (int t = 0; t < nthreads_windows; t++) acc_add(a, &pool[t]);
    }
    free(P);
}
static int *read_ints(const char *line, int *n) {
    int cap = 1024, k = 0; int *a = malloc(cap * sizeof(int)); const char *p = line; char *e;
    for (;;) { long v = strtol(p, &e, 10); if (e == p) break; if (k == cap) { cap *= 2; a = realloc(a, cap * sizeof(int)); } a[k++] = (int)v; p = e; }
    *n = k; return a;
}
static int is_perm(const int *a, int n) { char *s = calloc(n + 1, 1); for (int i = 0; i < n; i++) { if (a[i] < 1 || a[i] > n || s[a[i]]) { free(s); return 0; } s[a[i]] = 1; } free(s); return 1; }
static void print_res(Res *r) {
    printf("# %d %lld %d %lld %lld\n", r->K, (long long)r->S, r->n, (long long)r->T, (long long)(r->T - r->S));
    for (int q = 2; q <= QMAX; q++) { for (int c = 0; c < q; c++) printf(c ? " %lld" : "%lld", (long long)r->cnt[q][c]); printf("\n"); }
}
static i64 **new_cnt(void) { i64 **c = malloc((QMAX + 1) * sizeof(i64 *)); for (int q = 2; q <= QMAX; q++) c[q] = calloc(q, 8); return c; }

int main(int argc, char **argv) {
    const char *perm_file = 0, *ks_file = 0, *count_file = 0, *dump = 0; int p = 0, rnd = 0, rn = 0; u64 seed = 1; i64 root = 0;
    for (int i = 1; i < argc; i++) {
        if (!strcmp(argv[i], "--perm")) perm_file = argv[++i]; else if (!strcmp(argv[i], "--p")) p = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--Ks")) ks_file = argv[++i]; else if (!strcmp(argv[i], "--count")) count_file = argv[++i];
        else if (!strcmp(argv[i], "--random")) rnd = atoi(argv[++i]); else if (!strcmp(argv[i], "--seed")) seed = strtoull(argv[++i], 0, 10);
        else if (!strcmp(argv[i], "--n")) rn = atoi(argv[++i]); else if (!strcmp(argv[i], "--qmax")) QMAX = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--threads")) THREADS = atoi(argv[++i]); else if (!strcmp(argv[i], "--ram-mb")) RAM_MB = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--par")) PAR = argv[++i]; else if (!strcmp(argv[i], "--window-bits")) FORCE_WBITS = atoll(argv[++i]);
        else if (!strcmp(argv[i], "--dump-states")) dump = argv[++i];
        else if (!strcmp(argv[i], "--reading")) { if (sscanf(argv[++i], "%lld,%lld", (long long *)&RA, (long long *)&RB) != 2 || RA < 1 || RB < 0) { fprintf(stderr, "--reading A,B needs A >= 1, B >= 0\n"); return 2; } }
        else if (!strcmp(argv[i], "--root")) root = atoll(argv[++i]); else if (!strcmp(argv[i], "--delay")) DELAY = atoi(argv[++i]);
        else if (!strcmp(argv[i], "--cyclic")) CYCLIC = 1; else if (!strcmp(argv[i], "--cut")) CUT = atoi(argv[++i]);
        else { fprintf(stderr, "unknown option %s (see the header of warp_engine.c)\n", argv[i]); return 2; }
    }
    if (QMAX < 2 || QMAX > 1000) { fprintf(stderr, "--qmax must be 2..1000\n"); return 2; }
    if (!THREADS) THREADS = omp_get_max_threads();
    /* ---- collect the states to count ---- */
    int nst = 0; int **st = 0; int *stn = 0; Warp W = {0}; int *Ks = 0, nK = 0; int warp_mode = 0;
    if (perm_file) {
        if (!p || !ks_file) { fprintf(stderr, "--perm needs --p and --Ks\n"); return 2; }
        FILE *f = fopen(perm_file, "r"); if (!f) { perror(perm_file); return 1; }
        size_t sz = 0; char *buf = 0; if (getline(&buf, &sz, f) < 0) return 1; fclose(f);
        int n; int *d = read_ints(buf, &n); free(buf);
        if (n != 2 * (p - 1) || !is_perm(d, n)) { fprintf(stderr, "design must be a permutation of 1..2(p-1) = %d (got %d values)\n", 2 * (p - 1), n); return 1; }
        /* the root (default -2) must be a primitive root mod p */
        if (!root) root = p - 2;
        root = ((root % p) + p) % p;
        { i64 x = 1; int ord = 0; do { x = x * root % p; ord++; } while (x != 1 && ord <= p); if (ord != p - 1) { fprintf(stderr, "%lld is not a primitive root mod %d\n", (long long)root, p); return 1; } }
        if (DELAY < 1 || DELAY + 1 >= n / 2) { fprintf(stderr, "--delay must be 1..m-2\n"); return 2; }
        W.n = n; W.m = n / 2; W.d = d; int m = W.m;
        W.dorder = malloc(m * sizeof(int)); W.drank = calloc(n + 2, sizeof(int)); W.thigh = malloc(m * sizeof(int)); W.trank = calloc(n + 2, sizeof(int));
        int k = 0; for (int i = 0; i < n; i++) if (d[i] > m) { W.dorder[k] = d[i]; W.drank[d[i]] = k; k++; }
        if (CYCLIC && (CUT < 0 || CUT >= n)) { fprintf(stderr, "--cut must be 0..n-1\n"); return 2; }
        /* target high order: root^t, starting at root^start (the cyclic chain's cut: even cut 2s starts at X_s, odd 2s+1 at X_{s+1}) */
        int start = CYCLIC ? (CUT / 2 + (CUT & 1)) % m : 0;
        i64 x = 1; for (int t = 0; t < start; t++) x = x * root % p;
        for (int t = 0; t < m; t++) { W.thigh[t] = m + (int)x; W.trank[m + (int)x] = t; x = x * root % p; }
        FILE *g = fopen(ks_file, "r"); if (!g) { perror(ks_file); return 1; }
        int capK = 1024; Ks = malloc(capK * sizeof(int)); int v; while (fscanf(g, "%d", &v) == 1) { if (v < 0 || v > n) continue; if (nK == capK) { capK *= 2; Ks = realloc(Ks, capK * sizeof(int)); } Ks[nK++] = v; } fclose(g);
        warp_mode = 1; nst = nK;
    } else if (count_file) {
        FILE *f = fopen(count_file, "r"); if (!f) { perror(count_file); return 1; }
        int cap = 64; st = malloc(cap * sizeof(int *)); stn = malloc(cap * sizeof(int)); size_t sz = 0; char *buf = 0; ssize_t len;
        while ((len = getline(&buf, &sz, f)) > 0) { int n; int *a = read_ints(buf, &n); if (!n) { free(a); continue; } if (nst == cap) { cap *= 2; st = realloc(st, cap * sizeof(int *)); stn = realloc(stn, cap * sizeof(int)); } st[nst] = a; stn[nst] = n; nst++; }
        fclose(f); free(buf);
    } else if (rnd) {
        if (!rn) { fprintf(stderr, "--random needs --n\n"); return 2; } nst = rnd;
    } else { fprintf(stderr, "give --perm/--p/--Ks, --count FILE, or --random COUNT --n N\n"); return 2; }
    int maxn = warp_mode ? W.n : rn; if (count_file) for (int s = 0; s < nst; s++) if (stn[s] > maxn) maxn = stn[s];
    i64 Tmax = RA * ((i64)maxn * (maxn + 1) / 2) + RB * maxn;
    /* states in parallel when there are enough of them and every thread's buffers fit the RAM budget; otherwise the
       threads share the windows of one state at a time (the RAM-capped mode for huge n) */
    make_groups(QMAX, 1 << 16); GOFF[0] = 0; for (int g = 0; g < NG; g++) GOFF[g + 1] = GOFF[g] + GL[g];
    int fits = per_thread_bytes(THREADS, maxn) >= (i64)(1 << 20);
    int par_states = !strcmp(PAR, "states") || (!strcmp(PAR, "auto") && nst >= THREADS && fits);
    int tw = par_states ? 1 : THREADS, ts = par_states ? THREADS : 1; SHARED_BUF = !par_states;
    /* moduli groups: first priority a full cache-friendly window per thread, then the fewest moduli (largest cap) */
    i64 want = 16LL * maxn; if (want < (1LL << 20)) want = 1LL << 20; if (want > Tmax + 64) want = Tmax + 64;
    i64 gcap = 1 << 16;
    for (;;) {
        make_groups(QMAX, gcap); GOFF[0] = 0; for (int g = 0; g < NG; g++) GOFF[g + 1] = GOFF[g] + GL[g];
        if (FORCE_WBITS || per_thread_bytes(THREADS, maxn) * 8 >= want || gcap <= QMAX) break;
        gcap >>= 1; if (gcap < QMAX) gcap = QMAX;
    }
    i64 wb = window_bits(Tmax, THREADS, maxn);
    fprintf(stderr, "warp_engine: %d states, n up to %d, qmax %d (%d moduli <= %lld), %d threads over %s, window %lld bits (%.1f MB/thread), %lld windows per state\n",
            nst, maxn, QMAX, NG, (long long)gcap, THREADS, par_states ? "states" : "windows", (long long)wb, wb / 8.0 / 1048576, (long long)((Tmax + wb - 1) / wb));
    FILE *df = dump ? fopen(dump, "w") : 0;
    Res *res = calloc(nst, sizeof(Res)); double t0 = omp_get_wtime();
    Acc *pool = 0; if (!par_states) { pool = malloc(THREADS * sizeof(Acc)); for (int t = 0; t < THREADS; t++) acc_init(&pool[t], wb); }
    typedef struct { Acc a; int *perm, *attach, *nxt, *prv, *fd, *ft, *H; } Buf;
    #define BUF_INIT(B) do { acc_init(&(B).a, wb); int n_ = maxn; (B).perm = malloc((n_ + 2) * sizeof(int)); (B).attach = malloc((n_ + 2) * sizeof(int)); \
        (B).nxt = calloc(n_ + 2, sizeof(int)); (B).prv = calloc(n_ + 2, sizeof(int)); (B).fd = malloc((n_ / 2 + 2) * sizeof(int)); \
        (B).ft = malloc((n_ / 2 + 2) * sizeof(int)); (B).H = malloc((n_ / 2 + 2) * sizeof(int)); } while (0)
    #define BUF_FREE(B) do { acc_free(&(B).a); free((B).perm); free((B).attach); free((B).nxt); free((B).prv); free((B).fd); free((B).ft); free((B).H); } while (0)
    #define DO_STATE(B, s) do { int nn; const int *pp; \
        if (warp_mode) { build_state(&W, Ks[s], (B).perm, (B).attach, (B).nxt, (B).prv, (B).fd, (B).ft, (B).H); nn = W.n; pp = (B).perm; res[s].K = Ks[s]; } \
        else if (count_file) { nn = stn[s]; pp = st[s]; res[s].K = -1 - (s); } \
        else { u64 sd = seed * 1000003ULL + (u64)(s); nn = rn; for (int i = 0; i < nn; i++) (B).perm[i] = i + 1; \
               for (int i = nn - 1; i > 0; i--) { int j = (int)(sm(&sd) % (u64)(i + 1)); int t = (B).perm[i]; (B).perm[i] = (B).perm[j]; (B).perm[j] = t; } pp = (B).perm; res[s].K = -1 - (s); } \
        if (df) { _Pragma("omp critical(dump)") { fprintf(df, "%d :", res[s].K); for (int i = 0; i < nn; i++) fprintf(df, " %d", pp[i]); fprintf(df, "\n"); } } \
        acc_reset(&(B).a); i64 T_; count_perm(pp, nn, &(B).a, &T_, tw, pool); \
        res[s].n = nn; res[s].T = T_; res[s].S = (B).a.hits; res[s].cnt = new_cnt(); fold(&(B).a, res[s].cnt); } while (0)
    if (par_states) {
        #pragma omp parallel num_threads(ts)
        {
            Buf B; BUF_INIT(B);
            #pragma omp for schedule(dynamic, 1)
            for (int s = 0; s < nst; s++) DO_STATE(B, s);
            BUF_FREE(B);
        }
    } else {
        Buf B; BUF_INIT(B);
        for (int s = 0; s < nst; s++) DO_STATE(B, s);
        BUF_FREE(B);
    }
    if (df) fclose(df);
    for (int s = 0; s < nst; s++) print_res(&res[s]);
    fprintf(stderr, "warp_engine: done in %.1f s\n", omp_get_wtime() - t0);
    return 0;
}
