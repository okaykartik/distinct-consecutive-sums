#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

/*
 * Parity-Split 2-Class Kantorovich Secant Box-Cover Certificate Generator for Erdos Problem #34 (Scope 5:3).
 *
 * Proves upper bounds STRICTLY BELOW 7/16 = 0.4375 (all the way down toward CEIL-1 = 0.4322)
 * for EVERY 5:3 (FixedParityZero) permutation pi in S_{4h}, with ZERO continuum-limit gap
 * on the rearrangement step via the exact finite-n 2-class Kantorovich dual!
 *
 * Mathematical model (exact for 5:3):
 *   Lambda_E(s) = Lambda_+(s) + Lambda_-(s) in [0, 1]
 *   Lambda_O(s) = Lambda_+(s) - Lambda_-(s) in [0, 1]
 *   with ap[m] >= 0 for ALL m >= 1 (100% PSD on f_+ = f_E + f_O!)
 *   and am[m] < 0 ONLY on m in neg_ms (box variables (C_{E,m}, S_{E,m}) in [-0.5, 0.5]).
 *
 *   For every leaf box B = [lo, hi] and duals (alp, bep, alm, bem, lam), the linearized bound is:
 *     Phi_par <= cst(B, duals) + sup_{(f_E, f_O)} [ int f_E * Phi_E + int f_O * Phi_O ]
 *             <= cst(B, duals) + inf_{phi} [ int_0^{1/2} phi(x) dx
 *                                          + 0.5 * int_0^1 max_x (Phi_E_bar(x) - g*phi(x)) dg
 *                                          + 0.5 * int_0^1 max_x (Phi_O_bar(x) - g*phi(x)) dg ]
 *   where Phi_E_bar, Phi_O_bar are strict C^2 upper step-envelopes on NX_CERT bins, and the
 *   convex integrals over g in [0, 1] are upper-bounded unconditionally by exact hull-breakpoint
 *   trapezoidal quadrature (by Jensen/convexity of g -> max_j (Phi_bar_j - g*phi_j)).
 *
 * Build (Linux, multicore):
 *   gcc -O3 -pthread -o /tmp/e34_gen_parity_certs e34_gen_parity_certs.c -lm
 * Run:
 *   /tmp/e34_gen_parity_certs [--only P1|P2|P3|P4|P5] [--threads 2] [--nx-cert 4000]
 */

#define NX_OPT 240
#define NX_PHI 600
#define MAX_NX_CERT 8000
#define MAXK 16
#define MAXNEG 6
#define MAXDIM (2 * MAXNEG)
#define MAXNODES 60000

typedef struct { double v; int i; } VI;
static int cmp_vi_desc(const void *a, const void *b) {
    double va = ((const VI*)a)->v, vb = ((const VI*)b)->v;
    return (vb > va) - (vb < va);
}
static int cmp_dbl_desc(const void *a, const void *b) {
    double va = *(const double*)a, vb = *(const double*)b;
    return (vb > va) - (vb < va);
}

typedef struct { double m, b; } Line;
static int cmp_line(const void *a, const void *b) {
    const Line *la = (const Line*)a, *lb = (const Line*)b;
    if (la->m != lb->m) return (la->m > lb->m) - (la->m < lb->m);
    return (lb->b > la->b) - (lb->b < la->b);
}

/* Shared read-only trig tables for the current kernel */
static int g_K, g_n_neg, g_neg_ms[MAXNEG], g_nx_cert = 4000;
static double g_L, g_integ;
static double g_ap[MAXK + 1], g_am[MAXK + 1];

static double dx_opt, x_opt[NX_OPT];
static double cos_opt[MAXK + 1][NX_OPT], sin_opt[MAXK + 1][NX_OPT];

static double dx_phi, x_phi[NX_PHI];
static double cos_phi[MAXK + 1][NX_PHI], sin_phi[MAXK + 1][NX_PHI];

static double dx_cert, x_cert[MAX_NX_CERT + 1];
static double cos_cert[MAXK + 1][MAX_NX_CERT + 1], sin_cert[MAXK + 1][MAX_NX_CERT + 1];

static void init_grids(int K, double L, int nx_cert) {
    g_K = K; g_L = L; g_nx_cert = nx_cert;
    dx_opt = 0.5 / NX_OPT;
    for (int i = 0; i < NX_OPT; i++) x_opt[i] = (i + 0.5) * dx_opt;
    dx_phi = 0.5 / NX_PHI;
    for (int i = 0; i < NX_PHI; i++) x_phi[i] = (i + 0.5) * dx_phi;
    dx_cert = 0.5 / nx_cert;
    for (int j = 0; j <= nx_cert; j++) x_cert[j] = j * dx_cert;
    for (int m = 1; m <= K; m++) {
        double w = 2.0 * M_PI * m / L;
        for (int i = 0; i < NX_OPT; i++) {
            cos_opt[m][i] = cos(w * (x_opt[i] - 0.25));
            sin_opt[m][i] = sin(w * (x_opt[i] - 0.25));
        }
        for (int i = 0; i < NX_PHI; i++) {
            cos_phi[m][i] = cos(w * (x_phi[i] - 0.25));
            sin_phi[m][i] = sin(w * (x_phi[i] - 0.25));
        }
        for (int j = 0; j <= nx_cert; j++) {
            cos_cert[m][j] = cos(w * (x_cert[j] - 0.25));
            sin_cert[m][j] = sin(w * (x_cert[j] - 0.25));
        }
    }
}

static double eval_class_J_n(int n, const double *Phi, const int *ord, const double *L_vec,
                             double *phi_out, double *mass_out) {
    double U[NX_PHI + 1]; U[0] = 0.0;
    for (int r = 0; r < n; r++) U[r + 1] = U[r] + L_vec[ord[r]];
    double J = 0.0;
    for (int r = 0; r < n; r++) {
        int idx = ord[r];
        double dm = sqrt(U[r + 1]) - sqrt(U[r]);
        J += Phi[idx] * dm;
        if (mass_out) mass_out[idx] = dm;
    }
    if (phi_out) {
        double cur = Phi[ord[n - 1]];
        phi_out[ord[n - 1]] = cur;
        for (int r = n - 2; r >= 0; r--) {
            double u = U[r + 1], dphi = Phi[ord[r]] - Phi[ord[r + 1]];
            if (u > 1e-15) cur += dphi / (2.0 * sqrt(u));
            else if (dphi > 0) cur += dphi * 1e6;
            phi_out[ord[r]] = cur;
        }
    }
    return J;
}

/* Solve 2-class Riesz maximization on n <= NX_PHI grid; optional warm-start th_io! */
static double two_class_riesz_n(int n, const double *PhiE, const double *PhiO,
                                double *th_io, int max_fw, int ls_steps,
                                double *fE_out, double *fO_out, double *phi_out) {
    double dx = 0.5 / n;
    VI aE[NX_PHI], aO[NX_PHI], diff[NX_PHI];
    int ordE[NX_PHI], ordO[NX_PHI];
    for (int i = 0; i < n; i++) {
        aE[i].v = PhiE[i]; aE[i].i = i;
        aO[i].v = PhiO[i]; aO[i].i = i;
    }
    qsort(aE, n, sizeof(VI), cmp_vi_desc);
    qsort(aO, n, sizeof(VI), cmp_vi_desc);
    for (int r = 0; r < n; r++) { ordE[r] = aE[r].i; ordO[r] = aO[r].i; }

    double th[NX_PHI], LE[NX_PHI], LO[NX_PHI], pE[NX_PHI], pO[NX_PHI], th_ext[NX_PHI];
    if (th_io) memcpy(th, th_io, n * sizeof(double));
    else for (int i = 0; i < n; i++) th[i] = 0.5;

    double best_val = -1e18;
    for (int it = 0; it < max_fw; it++) {
        for (int i = 0; i < n; i++) { LE[i] = th[i]*dx; LO[i] = dx - LE[i]; }
        best_val = eval_class_J_n(n, PhiE, ordE, LE, pE, NULL) + eval_class_J_n(n, PhiO, ordO, LO, pO, NULL);
        for (int i = 0; i < n; i++) { diff[i].v = pE[i] - pO[i]; diff[i].i = i; }
        qsort(diff, n, sizeof(VI), cmp_vi_desc);
        memset(th_ext, 0, n * sizeof(double));
        for (int r = 0; r < n / 2; r++) th_ext[diff[r].i] = 1.0;

        double lo = 0.0, hi = 1.0;
        for (int ls = 0; ls < ls_steps; ls++) {
            double m1 = lo + 0.381966*(hi-lo), m2 = lo + 0.618034*(hi-lo);
            for (int i = 0; i < n; i++) { LE[i] = (th[i]+m1*(th_ext[i]-th[i]))*dx; LO[i] = dx - LE[i]; }
            double f1 = eval_class_J_n(n, PhiE, ordE, LE, NULL, NULL) + eval_class_J_n(n, PhiO, ordO, LO, NULL, NULL);
            for (int i = 0; i < n; i++) { LE[i] = (th[i]+m2*(th_ext[i]-th[i]))*dx; LO[i] = dx - LE[i]; }
            double f2 = eval_class_J_n(n, PhiE, ordE, LE, NULL, NULL) + eval_class_J_n(n, PhiO, ordO, LO, NULL, NULL);
            if (f1 < f2) lo = m1; else hi = m2;
        }
        double al = 0.5*(lo+hi), th_try[NX_PHI];
        for (int i = 0; i < n; i++) { th_try[i] = th[i] + al*(th_ext[i]-th[i]); LE[i] = th_try[i]*dx; LO[i] = dx - LE[i]; }
        double vt = eval_class_J_n(n, PhiE, ordE, LE, NULL, NULL) + eval_class_J_n(n, PhiO, ordO, LO, NULL, NULL);
        if (vt > best_val + 1e-12) { memcpy(th, th_try, n * sizeof(double)); best_val = vt; } else break;
    }
    if (th_io) memcpy(th_io, th, n * sizeof(double));
    for (int i = 0; i < n; i++) { LE[i] = th[i]*dx; LO[i] = dx - LE[i]; }
    double vE = eval_class_J_n(n, PhiE, ordE, LE, pE, fE_out);
    double vO = eval_class_J_n(n, PhiO, ordO, LO, pO, fO_out);
    if (phi_out) {
        for (int i = 0; i < n; i++) { diff[i].v = pE[i] - pO[i]; diff[i].i = i; }
        qsort(diff, n, sizeof(VI), cmp_vi_desc);
        double lam = 0.5 * (diff[n/2 - 1].v + diff[n/2].v);
        for (int i = 0; i < n; i++) phi_out[i] = fmax(pE[i], pO[i] + lam);
    }
    return vE + vO;
}

/* Exact piecewise-linear upper-envelope integral int_0^1 max_{0<=j<n} (Phi[j] - g*phi[j]) dg */
static double exact_env_int01_n(int n, const double *Phi, const double *phi) {
    Line *ls = (Line*)malloc(n * sizeof(Line));
    Line *hull = (Line*)malloc(n * sizeof(Line));
    double *xint = (double*)malloc((n + 2) * sizeof(double));
    for (int i = 0; i < n; i++) { ls[i].m = -phi[i]; ls[i].b = Phi[i]; }
    qsort(ls, n, sizeof(Line), cmp_line);
    int sz = 0;
    for (int i = 0; i < n; i++) {
        if (sz > 0 && fabs(ls[i].m - hull[sz - 1].m) < 1e-14) continue;
        while (sz >= 2) {
            double xn = (hull[sz - 1].b - ls[i].b) / (ls[i].m - hull[sz - 1].m);
            if (xn <= xint[sz - 1]) sz--; else break;
        }
        if (sz >= 1) xint[sz] = (hull[sz - 1].b - ls[i].b) / (ls[i].m - hull[sz - 1].m);
        else xint[0] = -1e18;
        hull[sz++] = ls[i];
    }
    double area = 0.0;
    for (int k = 0; k < sz; k++) {
        double a = (k == 0) ? 0.0 : xint[k];
        double b = (k + 1 == sz) ? 1.0 : xint[k + 1];
        if (a < 0.0) a = 0.0;
        if (b > 1.0) b = 1.0;
        if (b > a) {
            double ya = hull[k].b + hull[k].m * a;
            double yb = hull[k].b + hull[k].m * b;
            area += 0.5 * (ya + yb) * (b - a);
        }
    }
    free(ls); free(hull); free(xint);
    return area;
}

/* Strict C^2 upper step-envelope + exact Kantorovich dual at NX_CERT bins using NX_PHI=600 dual potential! */
static double kantorovich_cert_upper(const double *kEc, const double *kEs,
                                     const double *kOc, const double *kOs) {
    int nxc = g_nx_cert;
    double h = 0.5 / nxc;
    double M2E = 0.0, M2O = 0.0;
    for (int m = 1; m <= g_K; m++) {
        double w = 2.0 * M_PI * m / g_L;
        if (kEc[m] != 0.0 || kEs[m] != 0.0) M2E += w * w * hypot(kEc[m], kEs[m]);
        if (kOc[m] != 0.0 || kOs[m] != 0.0) M2O += w * w * hypot(kOc[m], kOs[m]);
    }
    double qE = (h * h / 8.0) * M2E + 1e-13;
    double qO = (h * h / 8.0) * M2O + 1e-13;

    /* 1. Compute sharp dual phi_p on NX_PHI=600 grid */
    double PhiE_p[NX_PHI], PhiO_p[NX_PHI], phi_p[NX_PHI];
    for (int i = 0; i < NX_PHI; i++) {
        double vE = 0.0, vO = 0.0;
        for (int m = 1; m <= g_K; m++) {
            double c = cos_phi[m][i], s = sin_phi[m][i];
            if (kEc[m] != 0.0 || kEs[m] != 0.0) vE += kEc[m]*c + kEs[m]*s;
            if (kOc[m] != 0.0 || kOs[m] != 0.0) vO += kOc[m]*c + kOs[m]*s;
        }
        PhiE_p[i] = vE; PhiO_p[i] = vO;
    }
    two_class_riesz_n(NX_PHI, PhiE_p, PhiO_p, NULL, 32, 9, NULL, NULL, phi_p);

    /* 2. Build strict C^2 upper step-envelopes on NX_CERT bins and linearly interpolate phi_p -> phi_cert! */
    double *valE = (double*)malloc((nxc + 1) * sizeof(double));
    double *valO = (double*)malloc((nxc + 1) * sizeof(double));
    double *barE = (double*)malloc(nxc * sizeof(double));
    double *barO = (double*)malloc(nxc * sizeof(double));
    double *phi_c = (double*)malloc(nxc * sizeof(double));

    for (int j = 0; j <= nxc; j++) {
        double vE = 0.0, vO = 0.0;
        for (int m = 1; m <= g_K; m++) {
            double c = cos_cert[m][j], s = sin_cert[m][j];
            if (kEc[m] != 0.0 || kEs[m] != 0.0) vE += kEc[m]*c + kEs[m]*s;
            if (kOc[m] != 0.0 || kOs[m] != 0.0) vO += kOc[m]*c + kOs[m]*s;
        }
        valE[j] = vE; valO[j] = vO;
    }
    double int_phi = 0.0;
    for (int j = 0; j < nxc; j++) {
        barE[j] = fmax(valE[j], valE[j + 1]) + qE;
        barO[j] = fmax(valO[j], valO[j + 1]) + qO;
        double pos = ((j + 0.5) / nxc) * NX_PHI - 0.5;
        int idx = (int)floor(pos);
        double pv;
        if (idx < 0) pv = phi_p[0];
        else if (idx >= NX_PHI - 1) pv = phi_p[NX_PHI - 1];
        else { double t = pos - idx; pv = (1.0 - t) * phi_p[idx] + t * phi_p[idx + 1]; }
        phi_c[j] = pv;
        int_phi += pv * h;
    }
    double ub = int_phi + 0.5 * exact_env_int01_n(nxc, barE, phi_c)
                        + 0.5 * exact_env_int01_n(nxc, barO, phi_c) + 1e-11;
    free(valE); free(valO); free(barE); free(barO); free(phi_c);
    return ub;
}

/* Strict 1-class E-step Riesz upper bound for root-box enclosure of (C_{E,m}, S_{E,m})! */
static double e_step_riesz_cert_upper(int m, double kc_val, double ks_val) {
    int nxc = g_nx_cert;
    double h = 0.5 / nxc;
    double w = 2.0 * M_PI * m / g_L;
    double M2 = w * w * hypot(kc_val, ks_val);
    double qerr = (h * h / 8.0) * M2 + 1e-13;
    double *val = (double*)malloc((nxc + 1) * sizeof(double));
    double *bar = (double*)malloc(nxc * sizeof(double));
    for (int j = 0; j <= nxc; j++) val[j] = kc_val * cos_cert[m][j] + ks_val * sin_cert[m][j];
    for (int j = 0; j < nxc; j++) bar[j] = fmax(val[j], val[j + 1]) + qerr;
    qsort(bar, nxc, sizeof(double), cmp_dbl_desc);
    double s = 0.0;
    /* E-steps occupy total Lebesgue length 1/4 = nxc/2 bins, cumulative mass sqrt(u)! */
    for (int r = 0; r < nxc / 2; r++) {
        double wr = sqrt((r + 1) * h) - sqrt(r * h);
        s += wr * bar[r];
    }
    free(val); free(bar);
    return s + 1e-11;
}

typedef struct {
    double lo[MAXDIM], hi[MAXDIM];
    int is_leaf, split_dim, left, right;
    double alp[MAXK + 1], bep[MAXK + 1];
    double alm[MAXK + 1], bem[MAXK + 1];
    double lam[MAXDIM];
    double vavg[MAXDIM];
    double ub_cert;
} Node;

static double eval_leaf_cert(const double *lo, const double *hi,
                             const double *alp, const double *bep,
                             const double *alm, const double *bem,
                             const double *lam) {
    double cst = 0.5 - 0.125 * g_am[0] + g_integ;
    double kOc[MAXK + 1] = {0}, kOs[MAXK + 1] = {0};
    double kEc[MAXK + 1] = {0}, kEs[MAXK + 1] = {0};
    for (int m = 1; m <= g_K; m++) {
        if (g_ap[m] > 1e-12) {
            cst += 0.5 * g_ap[m] * (alp[m]*alp[m] + bep[m]*bep[m]);
            kOc[m] = -g_ap[m] * alp[m];
            kOs[m] = -g_ap[m] * bep[m];
            kEc[m] += kOc[m]; kEs[m] += kOs[m];
        }
        if (g_am[m] > 1e-12) {
            cst += 0.5 * g_am[m] * (alm[m]*alm[m] + bem[m]*bem[m]);
            kEc[m] -= g_am[m] * alm[m];
            kEs[m] -= g_am[m] * bem[m];
        }
    }
    for (int ni = 0; ni < g_n_neg; ni++) {
        int m = g_neg_ms[ni], dc = 2 * ni, ds = 2 * ni + 1;
        double b = -g_am[m];
        cst += 0.5 * b * (-lo[dc]*hi[dc] - lo[ds]*hi[ds]);
        double pC = lam[dc] > 0 ? lam[dc] : 0.0, qC = lam[dc] < 0 ? -lam[dc] : 0.0;
        double pS = lam[ds] > 0 ? lam[ds] : 0.0, qS = lam[ds] < 0 ? -lam[ds] : 0.0;
        cst += pC * hi[dc] - qC * lo[dc] + pS * hi[ds] - qS * lo[ds];
        kEc[m] += 0.5 * b * (lo[dc] + hi[dc]) - lam[dc];
        kEs[m] += 0.5 * b * (lo[ds] + hi[ds]) - lam[ds];
    }
    return cst + kantorovich_cert_upper(kEc, kEs, kOc, kOs);
}

static void solve_node(const double *alp_w, const double *bep_w,
                       const double *alm_w, const double *bem_w,
                       const double *lam_w,
                       Node *nd, int n_iters, double step0) {
    int dim = 2 * g_n_neg;
    double alp[MAXK + 1] = {0}, bep[MAXK + 1] = {0};
    double alm[MAXK + 1] = {0}, bem[MAXK + 1] = {0};
    double lam[MAXDIM] = {0};
    if (alp_w) memcpy(alp, alp_w, sizeof(alp));
    if (bep_w) memcpy(bep, bep_w, sizeof(bep));
    if (alm_w) memcpy(alm, alm_w, sizeof(alm));
    if (bem_w) memcpy(bem, bem_w, sizeof(bem));
    if (lam_w) memcpy(lam, lam_w, dim * sizeof(double));

    double b_alp[MAXK+1], b_bep[MAXK+1], b_alm[MAXK+1], b_bem[MAXK+1], b_lam[MAXDIM];
    memcpy(b_alp, alp, sizeof(alp)); memcpy(b_bep, bep, sizeof(bep));
    memcpy(b_alm, alm, sizeof(alm)); memcpy(b_bem, bem, sizeof(bem));
    memcpy(b_lam, lam, sizeof(lam));

    double best_opt = 1e9;
    double PhiE[NX_OPT], PhiO[NX_OPT], fE[NX_OPT], fO[NX_OPT], th_ws[NX_OPT];
    for (int i = 0; i < NX_OPT; i++) th_ws[i] = 0.5;
    double vsum[MAXDIM] = {0};
    int vcnt = 0;

    double base_cst = 0.5 - 0.125 * g_am[0] + g_integ;
    for (int ni = 0; ni < g_n_neg; ni++) {
        double b = -g_am[g_neg_ms[ni]];
        base_cst += 0.5 * b * (-nd->lo[2*ni]*nd->hi[2*ni] - nd->lo[2*ni+1]*nd->hi[2*ni+1]);
    }

    for (int it = 0; it < n_iters; it++) {
        double cst = base_cst;
        memset(PhiE, 0, sizeof(PhiE)); memset(PhiO, 0, sizeof(PhiO));
        for (int m = 1; m <= g_K; m++) {
            if (g_ap[m] > 1e-12) {
                cst += 0.5 * g_ap[m] * (alp[m]*alp[m] + bep[m]*bep[m]);
                double kc = -g_ap[m]*alp[m], ks = -g_ap[m]*bep[m];
                for (int i = 0; i < NX_OPT; i++) {
                    double v = kc*cos_opt[m][i] + ks*sin_opt[m][i];
                    PhiE[i] += v; PhiO[i] += v;
                }
            }
            if (g_am[m] > 1e-12) {
                cst += 0.5 * g_am[m] * (alm[m]*alm[m] + bem[m]*bem[m]);
                double kc = -g_am[m]*alm[m], ks = -g_am[m]*bem[m];
                for (int i = 0; i < NX_OPT; i++) PhiE[i] += kc*cos_opt[m][i] + ks*sin_opt[m][i];
            }
        }
        for (int ni = 0; ni < g_n_neg; ni++) {
            int m = g_neg_ms[ni], dc = 2*ni, ds = 2*ni + 1;
            double b = -g_am[m];
            double pC = lam[dc] > 0 ? lam[dc] : 0.0, qC = lam[dc] < 0 ? -lam[dc] : 0.0;
            double pS = lam[ds] > 0 ? lam[ds] : 0.0, qS = lam[ds] < 0 ? -lam[ds] : 0.0;
            cst += pC*nd->hi[dc] - qC*nd->lo[dc] + pS*nd->hi[ds] - qS*nd->lo[ds];
            double kc = 0.5*b*(nd->lo[dc]+nd->hi[dc]) - lam[dc];
            double ks = 0.5*b*(nd->lo[ds]+nd->hi[ds]) - lam[ds];
            for (int i = 0; i < NX_OPT; i++) PhiE[i] += kc*cos_opt[m][i] + ks*sin_opt[m][i];
        }
        int fw_k = (it == 0) ? 18 : 5;
        double ub = cst + two_class_riesz_n(NX_OPT, PhiE, PhiO, th_ws, fw_k, 6, fE, fO, NULL);
        if (ub < best_opt) {
            best_opt = ub;
            memcpy(b_alp, alp, sizeof(alp)); memcpy(b_bep, bep, sizeof(bep));
            memcpy(b_alm, alm, sizeof(alm)); memcpy(b_bem, bem, sizeof(bem));
            memcpy(b_lam, lam, sizeof(lam));
        }
        double frac = (double)it / n_iters;
        double step = step0 * pow(0.015, frac);
        for (int m = 1; m <= g_K; m++) {
            if (g_ap[m] > 1e-12) {
                double cp = 0, sp = 0;
                for (int i = 0; i < NX_OPT; i++) {
                    double fp = fE[i] + fO[i];
                    cp += fp*cos_opt[m][i]; sp += fp*sin_opt[m][i];
                }
                alp[m] -= step * (alp[m] - cp);
                bep[m] -= step * (bep[m] - sp);
            }
            if (g_am[m] > 1e-12) {
                double ce = 0, se = 0;
                for (int i = 0; i < NX_OPT; i++) { ce += fE[i]*cos_opt[m][i]; se += fE[i]*sin_opt[m][i]; }
                alm[m] -= step * (alm[m] - ce);
                bem[m] -= step * (bem[m] - se);
            }
        }
        for (int ni = 0; ni < g_n_neg; ni++) {
            int m = g_neg_ms[ni], dc = 2*ni, ds = 2*ni + 1;
            double ce = 0, se = 0;
            for (int i = 0; i < NX_OPT; i++) { ce += fE[i]*cos_opt[m][i]; se += fE[i]*sin_opt[m][i]; }
            if (it >= n_iters / 2) { vsum[dc] += ce; vsum[ds] += se; if (ni == 0) vcnt++; }
            double gC = (lam[dc] > 0 ? nd->hi[dc] : (lam[dc] < 0 ? nd->lo[dc] : (ce > nd->hi[dc] ? nd->hi[dc] : (ce < nd->lo[dc] ? nd->lo[dc] : ce)))) - ce;
            double gS = (lam[ds] > 0 ? nd->hi[ds] : (lam[ds] < 0 ? nd->lo[ds] : (se > nd->hi[ds] ? nd->hi[ds] : (se < nd->lo[ds] ? nd->lo[ds] : se)))) - se;
            lam[dc] -= 2.0 * step * gC;
            lam[ds] -= 2.0 * step * gS;
        }
    }

    /* Round duals to 1e-6 (exact JSON representation!) */
    for (int m = 1; m <= g_K; m++) {
        b_alp[m] = round(b_alp[m] * 1e6) / 1e6;
        b_bep[m] = round(b_bep[m] * 1e6) / 1e6;
        b_alm[m] = round(b_alm[m] * 1e6) / 1e6;
        b_bem[m] = round(b_bem[m] * 1e6) / 1e6;
    }
    for (int d = 0; d < dim; d++) {
        b_lam[d] = round(b_lam[d] * 1e6) / 1e6;
        nd->vavg[d] = (vcnt > 0) ? (vsum[d] / vcnt) : 0.5 * (nd->lo[d] + nd->hi[d]);
    }
    double ub_new = eval_leaf_cert(nd->lo, nd->hi, b_alp, b_bep, b_alm, b_bem, b_lam);
    if (alp_w) {
        double ub_w = eval_leaf_cert(nd->lo, nd->hi, alp_w, bep_w, alm_w, bem_w, lam_w);
        if (ub_w < ub_new) {
            ub_new = ub_w;
            memcpy(b_alp, alp_w, sizeof(b_alp)); memcpy(b_bep, bep_w, sizeof(b_bep));
            memcpy(b_alm, alm_w, sizeof(b_alm)); memcpy(b_bem, bem_w, sizeof(b_bem));
            memcpy(b_lam, lam_w, dim * sizeof(double));
        }
    }
    memcpy(nd->alp, b_alp, sizeof(b_alp)); memcpy(nd->bep, b_bep, sizeof(b_bep));
    memcpy(nd->alm, b_alm, sizeof(b_alm)); memcpy(nd->bem, b_bem, sizeof(b_bem));
    memcpy(nd->lam, b_lam, sizeof(b_lam));
    nd->ub_cert = ub_new;
}

/* Parallel worker batch for solving newly split children simultaneously! */
typedef struct {
    Node *nd;
    const Node *parent;
    int n_iters;
    double step0;
} ChildJob;

static void *worker_fn(void *arg) {
    ChildJob *j = (ChildJob*)arg;
    solve_node(j->parent->alp, j->parent->bep, j->parent->alm, j->parent->bem, j->parent->lam,
               j->nd, j->n_iters, j->step0);
    return NULL;
}

static Node tree[MAXNODES];

typedef struct {
    const char *name;
    const char *out_file;
    int L_num, L_den, K, a_den;
    int ap_nums[MAXK + 1];
    int am_nums[MAXK + 1];
    int n_neg, neg_ms[MAXNEG];
    double target_ub;
    int max_leaves;
} ParSpec;

static void run_spec(const ParSpec *sp, int n_threads) {
    int K = sp->K;
    double L = (double)sp->L_num / sp->L_den;
    g_n_neg = sp->n_neg;
    for (int i = 0; i < g_n_neg; i++) g_neg_ms[i] = sp->neg_ms[i];
    for (int m = 0; m <= K; m++) {
        g_ap[m] = (double)sp->ap_nums[m] / sp->a_den;
        g_am[m] = (double)sp->am_nums[m] / sp->a_den;
    }
    init_grids(K, L, g_nx_cert);
    g_integ = 0.0;
    for (int m = 1; m <= K; m++) {
        if (g_ap[m] != 0.0) {
            double w = 2.0 * M_PI * m / L;
            g_integ += g_ap[m] * sin(0.5 * w) / w;
        }
    }

    int dim = 2 * g_n_neg;
    int rlo_m[MAXDIM], rhi_m[MAXDIM];
    printf("\n========================================================================\n");
    printf("PARITY-SPLIT 5:3 CERT: %s (L=%d/%d, K=%d, dim=%d, target=%.6f, NX_CERT=%d, threads=%d)\n",
           sp->name, sp->L_num, sp->L_den, K, dim, sp->target_ub, g_nx_cert, n_threads);
    for (int ni = 0; ni < g_n_neg; ni++) {
        int m = g_neg_ms[ni];
        double cmax = e_step_riesz_cert_upper(m, 1.0, 0.0);
        double cmin = -e_step_riesz_cert_upper(m, -1.0, 0.0);
        double smax = e_step_riesz_cert_upper(m, 0.0, 1.0);
        rlo_m[2*ni]     = (int)floor(cmin * 1000.0) - 2;
        rhi_m[2*ni]     = (int)ceil(cmax * 1000.0) + 2;
        rlo_m[2*ni + 1] = (ni == 0) ? 0 : ((int)floor(-smax * 1000.0) - 2);
        rhi_m[2*ni + 1] = (int)ceil(smax * 1000.0) + 2;
        printf("  mode m=%2d (am=%+.5f): C_E in [%.3f, %.3f] (exact [%.4f, %.4f]), S_E in [%.3f, %.3f] (max %.4f)\n",
               m, g_am[m], rlo_m[2*ni]/1000.0, rhi_m[2*ni]/1000.0, cmin, cmax,
               rlo_m[2*ni+1]/1000.0, rhi_m[2*ni+1]/1000.0, smax);
    }

    int n_nodes = 1, n_leaves = 1;
    memset(&tree[0], 0, sizeof(Node));
    for (int d = 0; d < dim; d++) { tree[0].lo[d] = rlo_m[d]/1000.0; tree[0].hi[d] = rhi_m[d]/1000.0; }
    tree[0].is_leaf = 1;
    solve_node(NULL, NULL, NULL, NULL, NULL, &tree[0], 280, 0.45);
    printf("  root certified UB = %.7f\n", tree[0].ub_cert); fflush(stdout);

    int batch_max = (n_threads >= 2) ? (n_threads / 2) : 1;
    if (batch_max < 1) batch_max = 1;
    if (batch_max > 16) batch_max = 16;

    while (n_leaves < sp->max_leaves && n_nodes + 2 * batch_max + 2 < MAXNODES) {
        int picks[16], npicks = 0;
        double worst_ub = -1e9;
        for (int i = 0; i < n_nodes; i++)
            if (tree[i].is_leaf && tree[i].ub_cert > worst_ub) worst_ub = tree[i].ub_cert;
        if (worst_ub <= sp->target_ub) break;

        int used[MAXNODES]; memset(used, 0, n_nodes * sizeof(int));
        for (int b = 0; b < batch_max && n_leaves + npicks < sp->max_leaves; b++) {
            int wi = -1; double wv = sp->target_ub;
            for (int i = 0; i < n_nodes; i++) {
                if (tree[i].is_leaf && !used[i] && tree[i].ub_cert > wv) { wv = tree[i].ub_cert; wi = i; }
            }
            if (wi < 0) break;
            used[wi] = 1;
            picks[npicks++] = wi;
        }
        if (npicks == 0) break;

        ChildJob jobs[32];
        int njobs = 0;
        for (int p = 0; p < npicks; p++) {
            int wi = picks[p];
            int sd = 0; double best_sc = -1.0;
            for (int d = 0; d < dim; d++) {
                double b = -g_am[g_neg_ms[d / 2]];
                double w = tree[wi].hi[d] - tree[wi].lo[d];
                double va = tree[wi].vavg[d];
                if (va < tree[wi].lo[d]) va = tree[wi].lo[d];
                if (va > tree[wi].hi[d]) va = tree[wi].hi[d];
                double igap = (va - tree[wi].lo[d]) * (tree[wi].hi[d] - va);
                double sc = b * (igap + 0.08 * w * w);
                if (sc > best_sc) { best_sc = sc; sd = d; }
            }
            double mid = 0.5 * (tree[wi].lo[sd] + tree[wi].hi[sd]);
            int li = n_nodes++, ri = n_nodes++;
            tree[wi].is_leaf = 0; tree[wi].split_dim = sd; tree[wi].left = li; tree[wi].right = ri;
            tree[li] = tree[wi]; tree[li].is_leaf = 1; tree[li].hi[sd] = mid;
            tree[ri] = tree[wi]; tree[ri].is_leaf = 1; tree[ri].lo[sd] = mid;
            n_leaves++;

            int iters = (n_leaves < 200) ? 160 : 120;
            double st0 = (n_leaves < 200) ? 0.25 : 0.16;
            jobs[njobs++] = (ChildJob){ &tree[li], &tree[wi], iters, st0 };
            jobs[njobs++] = (ChildJob){ &tree[ri], &tree[wi], iters, st0 };
        }

        if (n_threads > 1 && njobs >= 2) {
            pthread_t tids[32];
            for (int j = 0; j < njobs; j++) pthread_create(&tids[j], NULL, worker_fn, &jobs[j]);
            for (int j = 0; j < njobs; j++) pthread_join(tids[j], NULL);
        } else {
            for (int j = 0; j < njobs; j++) worker_fn(&jobs[j]);
        }

        if (n_leaves <= 10 || n_leaves % 50 == 0 || n_leaves == sp->max_leaves) {
            double cur_max = -1e9;
            for (int i = 0; i < n_nodes; i++) if (tree[i].is_leaf && tree[i].ub_cert > cur_max) cur_max = tree[i].ub_cert;
            printf("  leaves=%5d  nodes=%5d  global_certified_UB=%.7f\n", n_leaves, n_nodes, cur_max);
            fflush(stdout);
        }
    }

    /* Polish worst leaves within 0.00015 of peak */
    double final_max = -1e9;
    for (int i = 0; i < n_nodes; i++) if (tree[i].is_leaf && tree[i].ub_cert > final_max) final_max = tree[i].ub_cert;
    int polished = 0;
    for (int i = 0; i < n_nodes; i++) {
        if (tree[i].is_leaf && tree[i].ub_cert > final_max - 0.00012 && polished < 60) {
            Node tmp = tree[i];
            solve_node(tree[i].alp, tree[i].bep, tree[i].alm, tree[i].bem, tree[i].lam, &tmp, 320, 0.10);
            if (tmp.ub_cert < tree[i].ub_cert) tree[i] = tmp;
            polished++;
        }
    }
    final_max = -1e9;
    for (int i = 0; i < n_nodes; i++) if (tree[i].is_leaf && tree[i].ub_cert > final_max) final_max = tree[i].ub_cert;
    printf("==> DONE %s: leaves=%d, nodes=%d, polished=%d, CERTIFIED 5:3 UB = %.7f\n",
           sp->name, n_leaves, n_nodes, polished, final_max);

    FILE *fp = fopen(sp->out_file, "w");
    if (!fp) { fprintf(stderr, "Cannot open %s\n", sp->out_file); exit(1); }
    fprintf(fp, "{\n");
    fprintf(fp, "  \"name\": \"%s\",\n", sp->name);
    fprintf(fp, "  \"scope\": \"5:3\",\n");
    fprintf(fp, "  \"L_num\": %d, \"L_den\": %d, \"K\": %d, \"a_den\": %d,\n", sp->L_num, sp->L_den, K, sp->a_den);
    fprintf(fp, "  \"ap_nums\": [");
    for (int m = 0; m <= K; m++) fprintf(fp, "%d%s", sp->ap_nums[m], m < K ? ", " : "");
    fprintf(fp, "],\n  \"am_nums\": [");
    for (int m = 0; m <= K; m++) fprintf(fp, "%d%s", sp->am_nums[m], m < K ? ", " : "");
    fprintf(fp, "],\n  \"neg_ms\": [");
    for (int i = 0; i < g_n_neg; i++) fprintf(fp, "%d%s", g_neg_ms[i], i + 1 < g_n_neg ? ", " : "");
    fprintf(fp, "],\n  \"root_lo_milli\": [");
    for (int d = 0; d < dim; d++) fprintf(fp, "%d%s", rlo_m[d], d + 1 < dim ? ", " : "");
    fprintf(fp, "],\n  \"root_hi_milli\": [");
    for (int d = 0; d < dim; d++) fprintf(fp, "%d%s", rhi_m[d], d + 1 < dim ? ", " : "");
    fprintf(fp, "],\n  \"nx_cert_gen\": %d, \"certified_ub_gen\": %.8f, \"n_leaves\": %d, \"n_nodes\": %d,\n",
            g_nx_cert, final_max, n_leaves, n_nodes);
    fprintf(fp, "  \"nodes\": [\n");
    for (int i = 0; i < n_nodes; i++) {
        if (!tree[i].is_leaf) {
            fprintf(fp, "    {\"id\":%d,\"leaf\":false,\"dim\":%d,\"left\":%d,\"right\":%d}%s\n",
                    i, tree[i].split_dim, tree[i].left, tree[i].right, i + 1 < n_nodes ? "," : "");
        } else {
            fprintf(fp, "    {\"id\":%d,\"leaf\":true,\"alp_u6\":[", i);
            for (int m = 0; m <= K; m++) fprintf(fp, "%ld%s", (long)llround(tree[i].alp[m]*1e6), m < K ? "," : "");
            fprintf(fp, "],\"bep_u6\":[");
            for (int m = 0; m <= K; m++) fprintf(fp, "%ld%s", (long)llround(tree[i].bep[m]*1e6), m < K ? "," : "");
            fprintf(fp, "],\"alm_u6\":[");
            for (int m = 0; m <= K; m++) fprintf(fp, "%ld%s", (long)llround(tree[i].alm[m]*1e6), m < K ? "," : "");
            fprintf(fp, "],\"bem_u6\":[");
            for (int m = 0; m <= K; m++) fprintf(fp, "%ld%s", (long)llround(tree[i].bem[m]*1e6), m < K ? "," : "");
            fprintf(fp, "],\"lam_u6\":[");
            for (int d = 0; d < dim; d++) fprintf(fp, "%ld%s", (long)llround(tree[i].lam[d]*1e6), d + 1 < dim ? "," : "");
            fprintf(fp, "],\"ub_gen\":%.8f}%s\n", tree[i].ub_cert, i + 1 < n_nodes ? "," : "");
        }
    }
    fprintf(fp, "  ]\n}\n");
    fclose(fp);
    printf("  Wrote %s\n", sp->out_file); fflush(stdout);
}

int main(int argc, char **argv) {
    setbuf(stdout, NULL);
    const char *only = NULL;
    int n_threads = 2;
    int max_leaves_override = 0;
    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "--only") == 0 && i + 1 < argc) only = argv[++i];
        else if (strcmp(argv[i], "--threads") == 0 && i + 1 < argc) n_threads = atoi(argv[++i]);
        else if (strcmp(argv[i], "--nx-cert") == 0 && i + 1 < argc) g_nx_cert = atoi(argv[++i]);
        else if (strcmp(argv[i], "--max-leaves") == 0 && i + 1 < argc) max_leaves_override = atoi(argv[++i]);
    }

    ParSpec specs[5] = {
        {
            "THEOREM_P1_53_2D_1NEG", "cert_P1_53_2d_1neg.json",
            22, 25, 8, 100000,
            {49970, 45482, 0, 4487, 0, 0, 0, 0, 29},
            {20967, 0, -20967, 0, 0, 0, 0, 0, 0},
            1, {2},
            0.437160, 60
        },
        {
            "THEOREM_P2_53_4D_2NEG", "cert_P2_53_4d_2neg.json",
            39, 50, 10, 100000,
            {38419, 48153, 9462, 0, 3447, 479, 0, 0, 0, 0, 0},
            {16268, 9862, -15088, -11191, 149, 0, 0, 0, 0, 0, 0},
            2, {2, 3},
            0.435680, 280
        },
        {
            "THEOREM_P3_53_6D_3NEG", "cert_P3_53_6d_3neg.json",
            1, 1, 8, 100000,
            {38503, 38679, 10267, 7757, 0, 2969, 659, 0, 0},
            {21844, 8077, -13446, -7498, -7847, 0, 0, 0, 29},
            3, {2, 3, 4},
            0.434900, 900
        },
        {
            "THEOREM_P4_53_8D_4NEG", "cert_P4_53_8d_4neg.json",
            19, 20, 10, 100000,
            {40434, 33287, 9526, 4798, 0, 10515, 0, 1379, 0, 0, 39},
            {24571, 6497, -8026, -7497, -11335, 999, -5217, 0, 0, 0, 0},
            4, {2, 3, 4, 6},
            0.434220, 3000
        },
        {
            "THEOREM_P5_53_10D_5NEG", "cert_P5_53_10d_5neg.json",
            19, 20, 14, 100000,
            {40189, 32071, 9811, 4505, 0, 9041, 0, 3986, 0, 339, 0, 0, 0, 0, 0},
            {25947, 6743, -8682, -7832, -9201, 1089, -6424, 0, -1648, 0, 0, 0, 0, 0, 0},
            5, {2, 3, 4, 6, 8},
            0.433990, 12000
        }
    };

    const char *tags[5] = {"P1", "P2", "P3", "P4", "P5"};
    for (int i = 0; i < 5; i++) {
        if (!only || strcmp(only, tags[i]) == 0) {
            if (max_leaves_override > 0) specs[i].max_leaves = max_leaves_override;
            run_spec(&specs[i], n_threads);
        }
    }
    return 0;
}
