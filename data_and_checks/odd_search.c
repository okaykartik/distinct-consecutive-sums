/* odd_search.c -- simulated annealing for the reading (A,B) of Erdos Problem #34.
 *
 * For a permutation pi of 1..n, a run pi(a+1..k) of length L = k-a and plain sum Sigma = P_k - P_a
 * has value A*Sigma + B*L in the reading (A,B).  The program maximises the number of DISTINCT values
 * over all n(n+1)/2 runs.  (A,B) = (2,1) is the odd problem (values 3,5,...,2n+1); (1,0) is #34.
 *
 * Moves: swap the entries at two positions i < j.  Only runs with exactly one end among the prefix
 * indices i..j-1 change, so a move costs 2*(j-i)*(n+1-(j-i)) table updates.  The count is kept
 * incrementally in a multiplicity table and recounted from scratch at the end (the two must agree,
 * else the program aborts).  Deterministic for given arguments: xorshift RNG, a fixed number of moves.
 *
 * Usage:  odd_search n A B moves T0 T1 pfar rngseed label < start_permutation
 *         start_permutation: n integers (a permutation of 1..n) on stdin
 *         T0, T1: start and end temperature (geometric schedule; gain is counted in distinct values)
 *         pfar: probability that a move swaps two uniformly random positions (otherwise distance 1..4)
 * Output: one line
 *   RES label n A B start=<count> best=<count> loss=<n(n+1)/2-best> W=<drift spread> moves=<m> : pi(1) ... pi(n)
 * where W = max_k d(k) - min_k d(k), d(k) = 2 P_k - k(n+1), k = 0..n.
 *
 * Build:  gcc -O2 -o odd_search odd_search.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define MAXN 2048
static int n, A, B;
static int pi_[MAXN + 2], best_pi[MAXN + 2];
static long P[MAXN + 2];
static uint16_t *cnt;
static long distinct, tabsize;

static uint64_t rs;
static inline uint64_t rnd(void){ rs ^= rs >> 12; rs ^= rs << 25; rs ^= rs >> 27; return rs * 2685821657736338717ULL; }
static inline double urand(void){ return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static inline void add(long v){ if (cnt[v]++ == 0) distinct++; }
static inline void del(long v){ if (--cnt[v] == 0) distinct--; }

static long recount(const int *p){
    long *Q = malloc(sizeof(long) * (n + 1)); uint16_t *c = calloc(tabsize, sizeof(uint16_t)); long d = 0;
    Q[0] = 0; for (int k = 1; k <= n; k++) Q[k] = Q[k - 1] + p[k];
    for (int a = 0; a < n; a++) for (int k = a + 1; k <= n; k++){ long v = (long)A * (Q[k] - Q[a]) + (long)B * (k - a); if (c[v]++ == 0) d++; }
    free(Q); free(c); return d;
}

/* swap positions i < j (1-based); P[k] changes by delta for k = i..j-1 */
static void do_swap(int i, int j){
    long delta = pi_[j] - pi_[i], Ad = (long)A * delta;
    for (int k = i; k < j; k++){
        long base = (long)A * P[k] + (long)B * k;                 /* run (a,k]: base - (A*P[a] + B*a) */
        for (int a = 0; a < i; a++){ long v = base - ((long)A * P[a] + (long)B * a); del(v); add(v + Ad); }
        for (int b = j; b <= n; b++){ long v = ((long)A * P[b] + (long)B * b) - base; del(v); add(v - Ad); }
    }
    for (int k = i; k < j; k++) P[k] += delta;
    int t = pi_[i]; pi_[i] = pi_[j]; pi_[j] = t;
}

int main(int argc, char **argv){
    if (argc < 10){ fprintf(stderr, "usage: odd_search n A B moves T0 T1 pfar rngseed label < perm\n"); return 2; }
    n = atoi(argv[1]); A = atoi(argv[2]); B = atoi(argv[3]);
    long moves = atol(argv[4]); double T0 = atof(argv[5]), T1 = atof(argv[6]), pfar = atof(argv[7]);
    rs = 88172645463325252ULL ^ ((uint64_t)atol(argv[8]) * 0x9E3779B97F4A7C15ULL); if (!rs) rs = 1;
    const char *label = argv[9];
    if (n < 2 || n > MAXN){ fprintf(stderr, "bad n\n"); return 2; }
    char *seen = calloc(n + 1, 1);
    for (int k = 1; k <= n; k++){ if (scanf("%d", &pi_[k]) != 1 || pi_[k] < 1 || pi_[k] > n || seen[pi_[k]]){ fprintf(stderr, "input is not a permutation of 1..n\n"); return 2; } seen[pi_[k]] = 1; }
    tabsize = (long)A * n * (n + 1) / 2 + (long)(B > 0 ? B : 0) * n + 8;
    cnt = calloc(tabsize, sizeof(uint16_t));
    P[0] = 0; for (int k = 1; k <= n; k++) P[k] = P[k - 1] + pi_[k];
    distinct = 0;
    for (int a = 0; a < n; a++) for (int k = a + 1; k <= n; k++) add((long)A * (P[k] - P[a]) + (long)B * (k - a));
    long start = distinct, best = distinct; memcpy(best_pi, pi_, sizeof(pi_));
    double T = T0, cool = moves > 1 ? pow(T1 / T0, 1.0 / (double)moves) : 1.0;
    for (long m = 0; m < moves; m++, T *= cool){
        int i, j;
        if (urand() < pfar){ i = 1 + (int)(rnd() % n); j = 1 + (int)(rnd() % n); if (i == j) continue; if (i > j){ int t = i; i = j; j = t; } }
        else { int d = 1 + (int)(rnd() % 4); if (d >= n) d = 1; i = 1 + (int)(rnd() % (n - d)); j = i + d; }
        long old = distinct; do_swap(i, j); long g = distinct - old;
        if (g < 0 && urand() >= exp((double)g / T)) do_swap(i, j);          /* reject: swap back */
        else if (distinct > best){ best = distinct; memcpy(best_pi, pi_, sizeof(pi_)); }
    }
    long rc = recount(best_pi);
    if (rc != best){ fprintf(stderr, "RECOUNT MISMATCH %ld vs %ld\n", rc, best); return 1; }
    long Q = 0, dmin = 0, dmax = 0;
    for (int k = 1; k <= n; k++){ Q += best_pi[k]; long d = 2 * Q - (long)k * (n + 1); if (d < dmin) dmin = d; if (d > dmax) dmax = d; }
    printf("RES %s n=%d A=%d B=%d start=%ld best=%ld loss=%ld W=%ld moves=%ld :", label, n, A, B, start, best, (long)n * (n + 1) / 2 - best, dmax - dmin, moves);
    for (int k = 1; k <= n; k++) printf(" %d", best_pi[k]);
    printf("\n");
    return 0;
}
