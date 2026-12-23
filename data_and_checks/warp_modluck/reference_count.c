/* modluck_count.c -- modluck of run sums by residue class, q = 2..QMAX, for many permutations.
 * Input file: one permutation per line (values separated by spaces).  For each line prints
 *   "S n T Mtot" then, for q = 2..QMAX, the q counts of MISSING sums in classes r = 0..q-1 (one line per q).
 * Missing sums: integers 1..T (T = total) hit by no run.  OpenMP over lines.
 *   gcc -O3 -march=native -fopenmp -o modluck_count modluck_count.c
 *   modluck_count perms.txt [QMAX] > counts.txt */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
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
typedef long long i64; typedef unsigned long long u64;
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r"); int QMAX = argc > 2 ? atoi(argv[2]) : 60;
    int cap = 1 << 16, nl = 0; char **lines = malloc(sizeof(char *) * cap); size_t sz = 0; char *buf = NULL; ssize_t len;
    while ((len = getline(&buf, &sz, f)) > 0) { if (len < 2) continue; if (nl == cap) { cap *= 2; lines = realloc(lines, sizeof(char *) * cap); } lines[nl++] = strdup(buf); }
    fclose(f);
    char **out = calloc(nl, sizeof(char *));
    #pragma omp parallel for schedule(dynamic, 1)
    for (int L = 0; L < nl; L++) {
        int n = 0, capn = 1024; i64 *a = malloc(sizeof(i64) * capn); char *p = lines[L], *e;
        for (;;) { i64 v = strtoll(p, &e, 10); if (e == p) break; if (n == capn) { capn *= 2; a = realloc(a, sizeof(i64) * capn); } a[n++] = v; p = e; }
        i64 *P = malloc(sizeof(i64) * (n + 1)); P[0] = 0; for (int i = 0; i < n; i++) P[i + 1] = P[i] + a[i]; i64 T = P[n];
        i64 W = T / 64 + 2; u64 *hit = calloc(W, 8);
        for (int i = 0; i < n; i++) { i64 pi = P[i]; for (int j = i + 1; j <= n; j++) { i64 s = P[j] - pi; hit[s >> 6] |= 1ULL << (s & 63); } }
        i64 S = 0; for (i64 w = 0; w < W; w++) S += __builtin_popcountll(hit[w]);
        /* residue counters for every q at once, advanced incrementally over x = 1..T */
        int nq = QMAX - 1; i64 **cnt = malloc(sizeof(i64 *) * (QMAX + 1)); int *res = calloc(QMAX + 1, sizeof(int));
        for (int q = 2; q <= QMAX; q++) { cnt[q] = calloc(q, sizeof(i64)); res[q] = 1 % q; }
        for (i64 x = 1; x <= T; x++) {
            int missing = !((hit[x >> 6] >> (x & 63)) & 1);
            if (missing) for (int q = 2; q <= QMAX; q++) cnt[q][res[q]]++;
            for (int q = 2; q <= QMAX; q++) { int r = res[q] + 1; res[q] = (r == q) ? 0 : r; }
        }
        size_t osz = 64 + (size_t)nq * 64 + (size_t)QMAX * QMAX * 12; char *o = malloc(osz); size_t k = 0;
        k += sprintf(o + k, "%lld %d %lld %lld\n", S, n, T, T - S);
        for (int q = 2; q <= QMAX; q++) { for (int r = 0; r < q; r++) k += sprintf(o + k, r ? " %lld" : "%lld", cnt[q][r]); k += sprintf(o + k, "\n"); free(cnt[q]); }
        out[L] = o; free(cnt); free(res); free(hit); free(P); free(a);
    }
    for (int L = 0; L < nl; L++) { fputs(out[L], stdout); free(out[L]); }
    return 0;
}
