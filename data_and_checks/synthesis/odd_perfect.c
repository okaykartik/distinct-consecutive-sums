/* odd_perfect: exhaustive search for arrangements of the odd values 3, 5, ..., 2n+1 with at most B repeated run sums.
   B = 0: perfect arrangements (all n(n+1)/2 run sums distinct; the prefix sums are a Sidon set).
   Depth-first, left to right.  Every odd number 3..2n+1 is a single value sooner or later, so it is marked as taken
   from the start: a run of length >= 2 landing on one of them is a repeat whether that single is placed yet or not.
   Reversal symmetry: only arrangements whose first value is smaller than their last are searched (the last value is
   known to be one of the unused ones, so the search requires an unused value larger than the first to remain); the
   counts printed are for both orientations (twice the number found).
   Usage: odd_perfect n B threads [mode]     mode 0: count all (default); mode 1: stop at the first one found;
                                             mode 2: count all with the plain search also for B = 0 (a second
                                             implementation of the same count, about three times slower);
                                             mode 3 (B = 0): also print every arrangement found, one line
                                             "P n : values" per reversal pair (the one with first < last)
   Build: gcc -O3 -march=native -fopenmp -o odd_perfect synthesis/odd_perfect.c */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <omp.h>
#define MAXN 40
#define WORDS 28            /* sums up to n^2 + 2n < 64 * WORDS */
static int n, B, mode; static volatile int found_flag = 0;
typedef struct { uint64_t hit[WORDS]; int seq[MAXN]; unsigned char used[MAXN + 1]; long long count, nodes; int first[MAXN]; int have; } State;
static inline int tst(const uint64_t *h, int s){ return (h[s >> 6] >> (s & 63)) & 1; }
static inline void flip(uint64_t *h, int s){ h[s >> 6] ^= 1ULL << (s & 63); }
static void dfs(State *S, int k, int budget){
    if (mode == 1 && found_flag) return;
    S->nodes++;
    if (k == n){ if (S->seq[0] < S->seq[n - 1]){ S->count++; if (!S->have){ S->have = 1; memcpy(S->first, S->seq, sizeof(int) * n); } if (mode == 1) found_flag = 1; } return; }
    /* the last value must exceed the first: some unused value above seq[0] must remain for the end */
    if (k >= 1){ int ok = 0; for (int v = (S->seq[0] - 1) / 2 + 1; v <= n; v++) if (!S->used[v]){ ok = 1; break; } if (!ok) return; }
    for (int v = 1; v <= n; v++){ if (S->used[v]) continue;
        int g = 2 * v + 1; if (k == n - 1 && g < S->seq[0]) continue;
        int s = g, rep = 0, t, newh[MAXN], nn = 0;
        for (t = k - 1; t >= 0; t--){ s += S->seq[t]; if (tst(S->hit, s)){ if (++rep > budget) break; } else newh[nn++] = s; }
        if (rep > budget) continue;
        /* the new sums must also be distinct among themselves: they are strictly increasing, so they are */
        for (int i = 0; i < nn; i++) flip(S->hit, newh[i]);
        S->seq[k] = g; S->used[v] = 1;
        dfs(S, k + 1, budget - rep);
        S->used[v] = 0;
        for (int i = 0; i < nn; i++) flip(S->hit, newh[i]);
    }
}
/* B = 0 fast path: the values g that would repeat a sum are found for all candidates at once.
   g is forbidden when hit[g + suf[t]] is set for some suffix sum suf[t] (t = 0..k-1), so the forbidden set is the
   OR over t of the 64-bit window of hit starting at suf[t]. */
typedef struct { uint64_t hit[WORDS + 1]; int suf[MAXN]; int seq[MAXN]; uint64_t unused; long long count, nodes; int first[MAXN]; int have; } Fast;
static inline uint64_t window(const uint64_t *h, int p){ int w = p >> 6, b = p & 63; return b ? (h[w] >> b) | (h[w + 1] << (64 - b)) : h[w]; }
static void dfs0(Fast *S, int k){
    if (mode == 1 && found_flag) return;
    S->nodes++;
    if (k == n){ if (S->seq[0] > S->seq[n - 1]) return;      /* only n = 3 gets here unrestricted: the tasks fix three values */
        S->count++; if (!S->have){ S->have = 1; memcpy(S->first, S->seq, sizeof(int) * n); } if (mode == 1) found_flag = 1;
        if (mode == 3){
            #pragma omp critical(dump)
            { printf("P %d :", n); for (int i = 0; i < n; i++) printf(" %d", S->seq[i]); printf("\n"); }
        }
        return; }
    uint64_t forb = 0; for (int t = 0; t < k; t++) forb |= window(S->hit, S->suf[t]);
    uint64_t cand = S->unused & ~forb;                      /* bit g set: the odd value g is unused and repeats nothing */
    uint64_t above = S->unused >> (S->seq[0] + 1);          /* unused values larger than the first */
    if (!above) return;
    if (k == n - 1) cand &= ~((2ULL << S->seq[0]) - 1);     /* the last value must exceed the first */
    while (cand){ int g = __builtin_ctzll(cand); cand &= cand - 1;
        for (int t = 0; t < k; t++){ S->suf[t] += g; flip(S->hit, S->suf[t]); }
        S->suf[k] = g; S->seq[k] = g; S->unused ^= 1ULL << g;
        dfs0(S, k + 1);
        S->unused ^= 1ULL << g;
        for (int t = 0; t < k; t++){ flip(S->hit, S->suf[t]); S->suf[t] -= g; }
    }
}
int main(int argc, char **argv){
    if (argc < 4){ fprintf(stderr, "usage: odd_perfect n B threads [mode]\n"); return 1; }
    n = atoi(argv[1]); B = atoi(argv[2]); int th = atoi(argv[3]); mode = argc > 4 ? atoi(argv[4]) : 0;
    if (n < 3 || n > MAXN || n * n + 2 * n >= 64 * WORDS) return 1;
    /* tasks: the first three values */
    int nt = 0; int (*task)[3] = malloc(sizeof(int[3]) * n * n * n);
    for (int a = 1; a <= n; a++) for (int b = 1; b <= n; b++) for (int c = 1; c <= n; c++) if (a != b && a != c && b != c){ task[nt][0] = a; task[nt][1] = b; task[nt][2] = c; nt++; }
    long long total = 0, nodes = 0; int have = 0; int first[MAXN]; double t0 = omp_get_wtime();
    #pragma omp parallel for schedule(dynamic, 1) num_threads(th) reduction(+:total, nodes)
    for (int i = 0; i < nt; i++){
        if (mode == 1 && found_flag) continue;
        if (B == 0 && mode != 2 && 2 * n + 1 < 63){
            Fast F; memset(&F, 0, sizeof F); int ok = 1;
            for (int v = 1; v <= n; v++){ flip(F.hit, 2 * v + 1); F.unused |= 1ULL << (2 * v + 1); }
            for (int k = 0; k < 3 && ok; k++){ int g = 2 * task[i][k] + 1;
                for (int t = 0; t < k; t++){ F.suf[t] += g; if (tst(F.hit, F.suf[t])) ok = 0; else flip(F.hit, F.suf[t]); }
                F.suf[k] = g; F.seq[k] = g; F.unused ^= 1ULL << g; }
            if (!ok) continue;
            dfs0(&F, 3); total += F.count; nodes += F.nodes;
            if (F.have){
                #pragma omp critical
                if (!have){ have = 1; memcpy(first, F.first, sizeof(int) * n); }
            }
            continue;
        }
        State S; memset(&S, 0, sizeof S);
        for (int v = 1; v <= n; v++) flip(S.hit, 2 * v + 1);          /* the singles */
        int budget = B, ok = 1;
        for (int k = 0; k < 3 && ok; k++){ int v = task[i][k], g = 2 * v + 1, s = g, rep = 0;
            for (int t = k - 1; t >= 0; t--){ s += S.seq[t]; if (tst(S.hit, s)) rep++; else flip(S.hit, s); }
            if (rep > budget){ ok = 0; break; } budget -= rep; S.seq[k] = g; S.used[v] = 1; }
        if (!ok) continue;
        dfs(&S, 3, budget);
        total += S.count; nodes += S.nodes;
        if (S.have){
            #pragma omp critical
            if (!have){ have = 1; memcpy(first, S.first, sizeof(int) * n); }
        }
    }
    printf("n=%d  at most %d repeated sums: %lld arrangements (both orientations)%s  nodes %lld  %.1f s", n, B, 2 * total, mode == 1 ? " [stopped at the first]" : "", nodes, omp_get_wtime() - t0);
    if (have){ printf("  e.g."); for (int i = 0; i < n; i++) printf(" %d", first[i]); }
    printf("\n"); return 0;
}
