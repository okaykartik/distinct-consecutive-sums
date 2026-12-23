#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

/*
 * High-Precision 6D/8D Secant Box-Cover Certificate Generator for Erdős Problem #34.
 *
 * Extends `e34_gen_certs.c` (Theorems A & B) with:
 *   1. Support for up to 4 negative cosine modes (dim = 2 * n_neg <= 8) and degree K <= 15.
 *   2. Interior-gap splitting rule: prioritizes dimensions with large actual secant gap
 *      b_m * ((v_avg - lo)*(hi - v_avg) + 0.08 * (hi - lo)^2), avoiding wasted splits on
 *      inactive boundary-pinned coordinates.
 *   3. Strictly monotone warm-start check at NX_CERT so children never regress on parent duals.
 *   4. Root-box padding (+0.002) so `verify_erdos34_certs.py` passes at every N_bins >= 4000.
 *
 * Generates two JSON certificates audited directly by the unmodified `verify_erdos34_certs.py`:
 *   - THEOREM_C_6D_3NEG: L = 157/200, K = 12, neg_ms = [3, 6, 10]    -> <= 0.4377742 (NX=12000) / 0.4377643 (NX=24000), 367 leaves
 *   - THEOREM_D_8D_4NEG: L = 31/40,   K = 13, neg_ms = [3, 6, 9, 10] -> <= 0.4376814 (NX=12000) / 0.4376712 (NX=24000), 1201 leaves
 *
 * Build & run (from erdos34_research/secant_cert/):
 *   gcc -O3 -o /tmp/e34_gen_certs_cd e34_gen_certs_cd.c -lm && /tmp/e34_gen_certs_cd
 */

#define NX_OPT 800
#define MAX_NX_CERT 24000
#define MAXD 16
#define MAXNEG 4
#define MAXDIM (2 * MAXNEG)
#define MAXNODES 12000

static int g_nx_cert = 12000;
static double x_opt[NX_OPT], w_opt[NX_OPT];
static double cos_opt[MAXD][NX_OPT], sin_opt[MAXD][NX_OPT];

static double x_cert[MAX_NX_CERT + 1], w_cert[MAX_NX_CERT];
static double cos_cert[MAXD][MAX_NX_CERT + 1], sin_cert[MAXD][MAX_NX_CERT + 1];

typedef struct { double v; int i; } VI;
static int cmp_vi_desc(const void *a, const void *b) {
    double va = ((const VI*)a)->v, vb = ((const VI*)b)->v;
    return (vb > va) - (vb < va);
}
static int cmp_dbl_desc(const void *a, const void *b) {
    double va = *(const double*)a, vb = *(const double*)b;
    return (vb > va) - (vb < va);
}

static double riesz_opt(const double *psi, double *f_out) {
    VI arr[NX_OPT];
    for (int i = 0; i < NX_OPT; i++) { arr[i].v = psi[i]; arr[i].i = i; }
    qsort(arr, NX_OPT, sizeof(VI), cmp_vi_desc);
    double s = 0.0;
    for (int r = 0; r < NX_OPT; r++) {
        s += w_opt[r] * arr[r].v;
        if (f_out) f_out[arr[r].i] = w_opt[r];
    }
    return s;
}

static double riesz_cert_upper(int K, double L, const double *kc, const double *ks) {
    int nxc = g_nx_cert;
    double h = 0.5 / nxc;
    double M2 = 0.0;
    for (int m = 1; m <= K; m++) {
        if (kc[m] != 0.0 || ks[m] != 0.0) {
            double w = 2.0 * M_PI * m / L;
            M2 += w * w * hypot(kc[m], ks[m]);
        }
    }
    double quad_err = (h * h / 8.0) * M2;
    static double pval[MAX_NX_CERT + 1], pbar[MAX_NX_CERT];
    for (int j = 0; j <= nxc; j++) {
        double v = 0.0;
        for (int m = 1; m <= K; m++) {
            if (kc[m] != 0.0 || ks[m] != 0.0)
                v += kc[m] * cos_cert[m][j] + ks[m] * sin_cert[m][j];
        }
        pval[j] = v;
    }
    for (int j = 0; j < nxc; j++) pbar[j] = fmax(pval[j], pval[j + 1]) + quad_err;
    qsort(pbar, nxc, sizeof(double), cmp_dbl_desc);
    double s = 0.0;
    for (int r = 0; r < nxc; r++) s += w_cert[r] * pbar[r];
    return s;
}

static void init_grids(int K, double L, int nx_cert) {
    g_nx_cert = nx_cert;
    double dxo = 0.5 / NX_OPT;
    for (int i = 0; i < NX_OPT; i++) {
        x_opt[i] = (i + 0.5) * dxo;
        w_opt[i] = sqrt(2.0 * (i + 1) * dxo) - sqrt(2.0 * i * dxo);
    }
    double dxc = 0.5 / nx_cert;
    for (int j = 0; j <= nx_cert; j++) x_cert[j] = j * dxc;
    for (int j = 0; j < nx_cert; j++) w_cert[j] = sqrt(2.0 * (j + 1) * dxc) - sqrt(2.0 * j * dxc);
    for (int m = 1; m <= K; m++) {
        double w = 2.0 * M_PI * m / L;
        for (int i = 0; i < NX_OPT; i++) {
            cos_opt[m][i] = cos(w * (x_opt[i] - 0.25));
            sin_opt[m][i] = sin(w * (x_opt[i] - 0.25));
        }
        for (int j = 0; j <= nx_cert; j++) {
            cos_cert[m][j] = cos(w * (x_cert[j] - 0.25));
            sin_cert[m][j] = sin(w * (x_cert[j] - 0.25));
        }
    }
}

typedef struct {
    double lo[MAXDIM], hi[MAXDIM];
    int is_leaf, split_dim, left, right;
    double al[MAXD], be[MAXD], lam[MAXDIM];
    double vavg[MAXDIM];
    double ub_cert;
} Node;

static double eval_dual_cert(int K, double L, const double *a, double integ,
                             int n_neg, const int *neg_ms,
                             const double *lo, const double *hi,
                             const double *al, const double *be, const double *lam) {
    double cst = integ + 0.5 - 0.5 * a[0];
    double kc[MAXD] = {0}, ks[MAXD] = {0};
    for (int m = 1; m <= K; m++) {
        if (a[m] > 1e-12) {
            cst += 0.5 * a[m] * (al[m] * al[m] + be[m] * be[m]);
            kc[m] = -a[m] * al[m];
            ks[m] = -a[m] * be[m];
        }
    }
    for (int ni = 0; ni < n_neg; ni++) {
        int m = neg_ms[ni], dc = 2 * ni, ds = 2 * ni + 1;
        double b = -a[m];
        cst += 0.5 * b * (-lo[dc] * hi[dc] - lo[ds] * hi[ds]);
        double pC = lam[dc] > 0 ? lam[dc] : 0.0, qC = lam[dc] < 0 ? -lam[dc] : 0.0;
        double pS = lam[ds] > 0 ? lam[ds] : 0.0, qS = lam[ds] < 0 ? -lam[ds] : 0.0;
        cst += pC * hi[dc] - qC * lo[dc] + pS * hi[ds] - qS * lo[ds];
        kc[m] = 0.5 * b * (lo[dc] + hi[dc]) - lam[dc];
        ks[m] = 0.5 * b * (lo[ds] + hi[ds]) - lam[ds];
    }
    return cst + riesz_cert_upper(K, L, kc, ks);
}

static double solve_node(int K, double L, const double *a, double integ,
                         int n_neg, const int *neg_ms,
                         const double *al_warm, const double *be_warm, const double *lam_warm,
                         Node *nd, int n_iters, double step0) {
    int dim = 2 * n_neg;
    double al[MAXD] = {0}, be[MAXD] = {0}, lam[MAXDIM] = {0};
    if (al_warm) memcpy(al, al_warm, (K + 1) * sizeof(double));
    if (be_warm) memcpy(be, be_warm, (K + 1) * sizeof(double));
    if (lam_warm) memcpy(lam, lam_warm, dim * sizeof(double));
    double best_al[MAXD], best_be[MAXD], best_lam[MAXDIM];
    memcpy(best_al, al, sizeof(al)); memcpy(best_be, be, sizeof(be)); memcpy(best_lam, lam, sizeof(lam));
    double best_opt = 1e9;
    double psi[NX_OPT], f_ext[NX_OPT];
    double vsum[MAXDIM] = {0};
    int vcnt = 0;

    double base_cst = integ + 0.5 - 0.5 * a[0];
    for (int ni = 0; ni < n_neg; ni++) {
        double b = -a[neg_ms[ni]];
        base_cst += 0.5 * b * (-nd->lo[2*ni]*nd->hi[2*ni] - nd->lo[2*ni+1]*nd->hi[2*ni+1]);
    }

    for (int it = 0; it < n_iters; it++) {
        double cst = base_cst;
        memset(psi, 0, sizeof(psi));
        for (int m = 1; m <= K; m++) {
            if (a[m] > 1e-12) {
                cst += 0.5 * a[m] * (al[m] * al[m] + be[m] * be[m]);
                double kc = -a[m] * al[m], ks = -a[m] * be[m];
                for (int i = 0; i < NX_OPT; i++) psi[i] += kc * cos_opt[m][i] + ks * sin_opt[m][i];
            }
        }
        for (int ni = 0; ni < n_neg; ni++) {
            int m = neg_ms[ni], dc = 2*ni, ds = 2*ni+1;
            double b = -a[m];
            double pC = lam[dc] > 0 ? lam[dc] : 0.0, qC = lam[dc] < 0 ? -lam[dc] : 0.0;
            double pS = lam[ds] > 0 ? lam[ds] : 0.0, qS = lam[ds] < 0 ? -lam[ds] : 0.0;
            cst += pC * nd->hi[dc] - qC * nd->lo[dc] + pS * nd->hi[ds] - qS * nd->lo[ds];
            double kc = 0.5 * b * (nd->lo[dc] + nd->hi[dc]) - lam[dc];
            double ks = 0.5 * b * (nd->lo[ds] + nd->hi[ds]) - lam[ds];
            for (int i = 0; i < NX_OPT; i++) psi[i] += kc * cos_opt[m][i] + ks * sin_opt[m][i];
        }
        double ub = cst + riesz_opt(psi, f_ext);
        if (ub < best_opt) {
            best_opt = ub;
            memcpy(best_al, al, sizeof(al));
            memcpy(best_be, be, sizeof(be));
            memcpy(best_lam, lam, sizeof(lam));
        }
        double frac = (double)it / n_iters;
        double step = step0 * pow(0.015, frac);
        for (int m = 1; m <= K; m++) {
            if (fabs(a[m]) < 1e-12) continue;
            double Cm = 0, Sm = 0;
            for (int i = 0; i < NX_OPT; i++) { Cm += f_ext[i] * cos_opt[m][i]; Sm += f_ext[i] * sin_opt[m][i]; }
            if (a[m] > 1e-12) {
                al[m] -= step * (al[m] - Cm);
                be[m] -= step * (be[m] - Sm);
            } else {
                for (int ni = 0; ni < n_neg; ni++) if (neg_ms[ni] == m) {
                    double vals[2] = {Cm, Sm};
                    for (int j = 0; j < 2; j++) {
                        int d = 2 * ni + j; double v = vals[j];
                        if (it >= n_iters - 40) vsum[d] += v;
                        double g = (lam[d] > 1e-12) ? (nd->hi[d] - v)
                                 : (lam[d] < -1e-12) ? (nd->lo[d] - v)
                                 : (v > nd->hi[d] ? (nd->hi[d] - v) : (v < nd->lo[d] ? (nd->lo[d] - v) : 0.0));
                        lam[d] -= (1.8 * step) * g;
                    }
                }
            }
        }
        if (it >= n_iters - 40) vcnt++;
    }
    for (int d = 0; d < dim; d++) nd->vavg[d] = (vcnt > 0) ? (vsum[d] / vcnt) : 0.5*(nd->lo[d] + nd->hi[d]);
    for (int m = 1; m <= K; m++) {
        nd->al[m] = round(best_al[m] * 1e6) / 1e6;
        nd->be[m] = round(best_be[m] * 1e6) / 1e6;
    }
    for (int d = 0; d < dim; d++) nd->lam[d] = round(best_lam[d] * 1e6) / 1e6;
    nd->ub_cert = eval_dual_cert(K, L, a, integ, n_neg, neg_ms, nd->lo, nd->hi, nd->al, nd->be, nd->lam);
    if (al_warm && be_warm && lam_warm) {
        double uw = eval_dual_cert(K, L, a, integ, n_neg, neg_ms, nd->lo, nd->hi, al_warm, be_warm, lam_warm);
        if (uw < nd->ub_cert) {
            nd->ub_cert = uw;
            memcpy(nd->al, al_warm, (K + 1) * sizeof(double));
            memcpy(nd->be, be_warm, (K + 1) * sizeof(double));
            memcpy(nd->lam, lam_warm, dim * sizeof(double));
        }
    }
    return nd->ub_cert;
}

static void build_and_export(const char *name, const char *json_path,
                             int K, int L_num, int L_den, int a_den, const int *a_nums,
                             int n_neg, const int *neg_ms, int nx_cert,
                             int max_splits, double stop_target, double polish_band) {
    double L = (double)L_num / L_den;
    double a[MAXD] = {0};
    for (int m = 0; m <= K; m++) a[m] = (double)a_nums[m] / a_den;
    init_grids(K, L, nx_cert);

    double L2 = 0.0, mn = 1e9, mx = -1e9;
    for (int m = 1; m <= K; m++) L2 += m * m * fabs(a[m]);
    int NG = 40000;
    for (int j = 0; j <= NG; j++) {
        double t = M_PI * j / NG, v = a[0];
        for (int m = 1; m <= K; m++) v += a[m] * cos(m * t);
        if (v < mn) mn = v; if (v > mx) mx = v;
    }
    double c2_err = (M_PI / NG) * (M_PI / NG) / 8.0 * L2;
    printf("\n====================================================================\n");
    printf("BUILDING CERT: %s (L=%d/%d=%.5f, K=%d, n_neg=%d, NX=%d)\n", name, L_num, L_den, L, K, n_neg, nx_cert);
    printf("  Kernel range on ALL R: [%.8f, %.8f] (C^2 err=%.2e)\n", mn, mx, c2_err);

    double integ = 0.5 * a[0];
    for (int m = 1; m <= K; m++) {
        double w = 2.0 * M_PI * m / L;
        integ += a[m] * sin(0.5 * w) / w;
    }

    double f0[NX_OPT], psi0[NX_OPT], C_seed[MAXD] = {0};
    for (int i = 0; i < NX_OPT; i++) psi0[i] = -cos(4.0 * M_PI * (x_opt[i] - 0.25));
    riesz_opt(psi0, f0);
    for (int m = 1; m <= K; m++) for (int i = 0; i < NX_OPT; i++) C_seed[m] += f0[i] * cos_opt[m][i];

    int dim = 2 * n_neg;
    double rlo[MAXDIM] = {0}, rhi[MAXDIM] = {0};
    for (int ni = 0; ni < n_neg; ni++) {
        int m = neg_ms[ni];
        double kc[MAXD] = {0}, ks[MAXD] = {0};
        kc[m] = 1.0; double cmax = riesz_cert_upper(K, L, kc, ks);
        kc[m] = -1.0; double cmin = -riesz_cert_upper(K, L, kc, ks);
        kc[m] = 0.0; ks[m] = 1.0; double smax = riesz_cert_upper(K, L, kc, ks);
        rlo[2*ni]   = floor(cmin * 1000.0 - 2.0) / 1000.0;
        rhi[2*ni]   = ceil(cmax * 1000.0 + 2.0) / 1000.0;
        rlo[2*ni+1] = (ni == 0) ? 0.0 : -ceil(smax * 1000.0 + 2.0) / 1000.0;
        rhi[2*ni+1] = ceil(smax * 1000.0 + 2.0) / 1000.0;
    }

    static Node tree[MAXNODES];
    int nn = 1;
    memset(&tree[0], 0, sizeof(Node));
    memcpy(tree[0].lo, rlo, sizeof(rlo));
    memcpy(tree[0].hi, rhi, sizeof(rhi));
    tree[0].is_leaf = 1;
    solve_node(K, L, a, integ, n_neg, neg_ms, C_seed, NULL, NULL, &tree[0], 500, 0.5);

    double b_wt[MAXDIM] = {0};
    for (int ni = 0; ni < n_neg; ni++) { b_wt[2*ni] = -a[neg_ms[ni]]; b_wt[2*ni+1] = -a[neg_ms[ni]]; }

    int n_leaves = 1;
    for (int sp = 0; sp < max_splits && nn + 2 < MAXNODES; sp++) {
        int wi = -1; double wub = -1.0;
        for (int i = 0; i < nn; i++) if (tree[i].is_leaf && tree[i].ub_cert > wub) { wub = tree[i].ub_cert; wi = i; }
        if (sp == 0 || sp == 50 || sp == 150 || sp % 250 == 0 || sp == max_splits - 1 || wub <= stop_target) {
            printf("  split=%4d leaves=%4d | CERTIFIED GLOBAL UB (NX=%d) = %.7f\n", sp, n_leaves, nx_cert, wub);
        }
        if (wub <= stop_target) break;

        int bd = 0; double be = -1.0;
        for (int d = 0; d < dim; d++) {
            double lo = tree[wi].lo[d], hi = tree[wi].hi[d], w = hi - lo;
            double v = tree[wi].vavg[d];
            if (v < lo) v = lo; if (v > hi) v = hi;
            double interior = (v - lo) * (hi - v);
            double err = b_wt[d] * (interior + 0.08 * w * w);
            if (err > be) { be = err; bd = d; }
        }
        int L_idx = nn++, R_idx = nn++;
        tree[wi].is_leaf = 0;
        tree[wi].split_dim = bd;
        tree[wi].left = L_idx;
        tree[wi].right = R_idx;

        tree[L_idx] = tree[wi]; tree[L_idx].is_leaf = 1;
        tree[R_idx] = tree[wi]; tree[R_idx].is_leaf = 1;
        double mid = 0.5 * (tree[wi].lo[bd] + tree[wi].hi[bd]);
        tree[L_idx].hi[bd] = mid;
        tree[R_idx].lo[bd] = mid;

        solve_node(K, L, a, integ, n_neg, neg_ms, tree[wi].al, tree[wi].be, tree[wi].lam, &tree[L_idx], 320, 0.22);
        solve_node(K, L, a, integ, n_neg, neg_ms, tree[wi].al, tree[wi].be, tree[wi].lam, &tree[R_idx], 320, 0.22);
        n_leaves++;
    }

    double final_ub = 0.0;
    for (int i = 0; i < nn; i++) if (tree[i].is_leaf && tree[i].ub_cert > final_ub) final_ub = tree[i].ub_cert;
    int polished = 0;
    for (int i = 0; i < nn; i++) {
        if (tree[i].is_leaf && tree[i].ub_cert > final_ub - polish_band) {
            Node tmp = tree[i];
            double u2 = solve_node(K, L, a, integ, n_neg, neg_ms, tree[i].al, tree[i].be, tree[i].lam, &tmp, 1200, 0.10);
            if (u2 < tree[i].ub_cert) tree[i] = tmp;
            polished++;
        }
    }
    final_ub = 0.0;
    for (int i = 0; i < nn; i++) if (tree[i].is_leaf && tree[i].ub_cert > final_ub) final_ub = tree[i].ub_cert;
    printf(">>> %s FINAL STRICT CERTIFIED UB (NX=%d) = %.7f in %d leaves (polished %d)! <<<\n", name, nx_cert, final_ub, n_leaves, polished);

    FILE *fp = fopen(json_path, "w");
    fprintf(fp, "{\n  \"name\": \"%s\",\n  \"K\": %d,\n  \"L_num\": %d,\n  \"L_den\": %d,\n", name, K, L_num, L_den);
    fprintf(fp, "  \"a_den\": %d,\n  \"a_nums\": [", a_den);
    for (int m = 0; m <= K; m++) fprintf(fp, "%d%s", a_nums[m], m < K ? ", " : "");
    fprintf(fp, "],\n  \"neg_ms\": [");
    for (int ni = 0; ni < n_neg; ni++) fprintf(fp, "%d%s", neg_ms[ni], ni < n_neg - 1 ? ", " : "");
    fprintf(fp, "],\n  \"root_lo_milli\": [");
    for (int d = 0; d < dim; d++) fprintf(fp, "%d%s", (int)llround(rlo[d] * 1000.0), d < dim - 1 ? ", " : "");
    fprintf(fp, "],\n  \"root_hi_milli\": [");
    for (int d = 0; d < dim; d++) fprintf(fp, "%d%s", (int)llround(rhi[d] * 1000.0), d < dim - 1 ? ", " : "");
    fprintf(fp, "],\n  \"nodes\": [\n");
    for (int i = 0; i < nn; i++) {
        fprintf(fp, "    {\"id\": %d, \"leaf\": %s", i, tree[i].is_leaf ? "true" : "false");
        if (!tree[i].is_leaf) {
            fprintf(fp, ", \"dim\": %d, \"left\": %d, \"right\": %d}", tree[i].split_dim, tree[i].left, tree[i].right);
        } else {
            fprintf(fp, ", \"al_u6\": [");
            for (int m = 0; m <= K; m++) fprintf(fp, "%lld%s", (long long)llround(tree[i].al[m]*1e6), m<K?",":"");
            fprintf(fp, "], \"be_u6\": [");
            for (int m = 0; m <= K; m++) fprintf(fp, "%lld%s", (long long)llround(tree[i].be[m]*1e6), m<K?",":"");
            fprintf(fp, "], \"lam_u6\": [");
            for (int d = 0; d < dim; d++) fprintf(fp, "%lld%s", (long long)llround(tree[i].lam[d]*1e6), d<dim-1?",":"");
            fprintf(fp, "]}");
        }
        fprintf(fp, "%s\n", i < nn - 1 ? "," : "");
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
}

int main(void) {
    setvbuf(stdout, NULL, _IONBF, 0);

    int aC[13] = {46340, 58923, 4797, -10140, 0, 980, -2713, 235, 2375, 0, -1035, 0, 236};
    int negC[3] = {3, 6, 10};
    build_and_export("THEOREM_C_6D_3NEG", "cert_C_6d_3neg.json",
                     12, 157, 200, 100000, aC, 3, negC, 12000, 3500, 0.437775, 0.00010);

    int aD[14] = {46980, 59091, 4079, -10009, 0, 0, -2816, 1429, 2930, -560, -1535, 0, 374, 36};
    int negD[4] = {3, 6, 9, 10};
    build_and_export("THEOREM_D_8D_4NEG", "cert_D_8d_4neg.json",
                     13, 31, 40, 100000, aD, 4, negD, 24000, 1200, 0.437668, 0.000012);
    return 0;
}
