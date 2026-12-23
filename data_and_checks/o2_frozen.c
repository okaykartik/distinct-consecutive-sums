/* O2_theory: exhaustive search over LOW-DRIFT ("frozen") permutations.
 *
 * delta(k) = 2 P_k - k(n+1), W = max - min of delta over k = 0..n.  Every permutation has W >= n-1.
 * For the odd reading (2,1) no two runs of different lengths collide when W <= n+1, so there
 * S_{2,1}(pi) = E(pi) = sum_L #{distinct sums of runs of length L}.
 *
 * usage: o2_frozen n c      enumerates all permutations of 1..n with W <= n-1+c  (c = 2 is the (2,1) window)
 * prints: n, c, number of such permutations, max E, max S_{2,1}, and one maximiser of each.
 * (With c large, e.g. c = n*n, it enumerates all permutations: max S_{2,1} is then f_odd(n).)
 * Exact integer arithmetic throughout.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static int n, cap;
static int perm[64], used[64], x[65];
static long long cnt;
static int bestE = -1, bestS = -1, bestEp[64], bestSp[64];
static int *stamp; static int stampid = 0;
static int *stamp2; static int stamp2id = 0;

static void leaf(void) {
    cnt++;
    /* E: distinct differences x[i+L]-x[i] per lag */
    int E = 0;
    int P[65]; P[0] = 0;
    for (int i = 0; i < n; i++) P[i+1] = P[i] + perm[i];
    stamp2id++;
    int S = 0;
    int off = 2*n*n + 8;
    for (int L = 1; L <= n; L++) {
        stampid++;
        for (int i = 0; i + L <= n; i++) {
            int s = P[i+L] - P[i];
            if (stamp[s] != stampid) { stamp[s] = stampid; E++; }
            int v = 2*s + L;
            if (stamp2[v] != stamp2id) { stamp2[v] = stamp2id; S++; }
        }
    }
    (void)off;
    if (E > bestE) { bestE = E; memcpy(bestEp, perm, sizeof(int)*n); }
    if (S > bestS) { bestS = S; memcpy(bestSp, perm, sizeof(int)*n); }
}

static void dfs(int k, int d, int lo, int hi) {
    if (k == n) { leaf(); return; }
    for (int v = 1; v <= n; v++) if (!used[v]) {
        int d2 = d + 2*v - (n+1);
        int lo2 = d2 < lo ? d2 : lo, hi2 = d2 > hi ? d2 : hi;
        if (hi2 - lo2 > cap) continue;
        used[v] = 1; perm[k] = v;
        dfs(k+1, d2, lo2, hi2);
        used[v] = 0;
    }
}

int main(int argc, char **argv) {
    n = atoi(argv[1]); int c = atoi(argv[2]);
    cap = n - 1 + c;
    stamp = calloc(n*n + 16, sizeof(int));
    stamp2 = calloc(2*n*n + 2*n + 16, sizeof(int));
    dfs(0, 0, 0, 0);
    printf("n=%d c=%d W<=%d count=%lld  T=n(n+1)/2=%d  maxE=%d  maxS21=%d\n", n, c, cap, cnt, n*(n+1)/2, bestE, bestS);
    printf("  argmaxE:"); for (int i = 0; i < n; i++) printf(" %d", bestEp[i]); printf("\n");
    printf("  argmaxS:"); for (int i = 0; i < n; i++) printf(" %d", bestSp[i]); printf("\n");
    return 0;
}
