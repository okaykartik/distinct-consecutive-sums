// lanefast: fast exact-model scorer for block designs with constant period sums (same model and
// input format as lanescore.cpp; results agree with it, see validate_fast.txt).
//
// A design: n = N*m.  Blocks k = 0..K-1, block k has p_k lanes; block k, period i (0..m-1), lane r
// has value a*m + b + c*i.  All blocks share Sa = sum of a; every block has sum of c = 0.
// Every consecutive sum lies in a lane-pair family  x = Sa*m*t + D*t + E*w + A*m + B.
// Window q = floor(x / (Sa m)), tau = q/m.  In window q a family at t = q+s covers the residue class
//   y = x - Sa m q  ==  (Sa s + A) m + D (q + s) + B   (mod |E|)
// on an interval of y/m.  The covered fraction depends on tau, on kappa = q mod Q and on m mod M,
// where Q = lcm |E|/gcd(D,|E|) and M = lcm |E|/gcd(|E|, gcd(Sa, A)) (both divide L = lcm |E|).
// S/m^2 = integral over tau of the kappa-average covered measure; S/n^2 = (S/m^2) / N^2.
//
// Speed-ups over lanescore: kappa runs over Q (not L), m0 over M (not L); the interval endpoints are
// computed and sorted once per tau and shared by every (m0, kappa); the union per residue is a
// sweep with a count array (no per-residue sort); the s-range is computed, not fixed at [-3,3];
// designs are scored in parallel (OpenMP), or the tau samples of a single design are.
// Two-phase pruning: all m0 classes at `coarse` samples, then the classes within `tol` of the best
// at `samples` samples.
//
// Usage: lanefast [samples=400] [coarse=0 (0: no pruning)] [tol=0.002] [flags]
//   flags: "all" prints every m0 class's value; "prof" prints the f(tau) profile of the best class.
// Input (stdin, repeated designs):  N K  then per block: p  then p lines "a b c".
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#include <algorithm>
#include <numeric>
#include <cmath>
#include <string>
#include <omp.h>
#include <tuple>

static long long lcmL(long long a, long long b) {   // saturating lcm: anything above 1e12 is reported as 1e12 (skipped)
    const long long CAP = 1000000000000LL;
    if (a >= CAP || b >= CAP) return CAP;
    long long g = std::gcd(a, b); long long q = a / g;
    if (q > CAP / b) return CAP;
    long long r = q * b; return r > CAP ? CAP : r;
}
static long long mod(long long a, long long e) { long long r = a % e; return r < 0 ? r + e : r; }

struct Fam { long long A, B, D, E; int kind; int nb; };
struct Design {
    int N, K; std::vector<int> p; std::vector<std::vector<long long>> a, b, c;
    bool ok = true; long long Sa = 0; std::vector<Fam> fams; long long L = 1, Q = 1, M = 1;
};

static void build(Design& d) {
    int K = d.K;
    d.Sa = std::accumulate(d.a[0].begin(), d.a[0].end(), 0LL);
    std::vector<long long> Sb(K);
    int Ntot = 0;
    for (int k = 0; k < K; ++k) {
        long long sa = std::accumulate(d.a[k].begin(), d.a[k].end(), 0LL);
        long long sc = std::accumulate(d.c[k].begin(), d.c[k].end(), 0LL);
        Sb[k] = std::accumulate(d.b[k].begin(), d.b[k].end(), 0LL);
        if (sa != d.Sa || sc != 0) d.ok = false;
        Ntot += d.p[k];
    }
    if (Ntot != d.N) d.ok = false;
    if (!d.ok) return;
    std::vector<std::vector<long long>> Ap(K), Bp(K), Cp(K);
    for (int k = 0; k < K; ++k) {
        int pk = d.p[k];
        Ap[k].assign(pk, 0); Bp[k].assign(pk, 0); Cp[k].assign(pk, 0);
        for (int r = 1; r < pk; ++r) {
            Ap[k][r] = Ap[k][r-1] + d.a[k][r-1]; Bp[k][r] = Bp[k][r-1] + d.b[k][r-1]; Cp[k][r] = Cp[k][r-1] + d.c[k][r-1];
        }
    }
    long long Sa = d.Sa;
    for (int k = 0; k < K; ++k)
        for (int r1 = 0; r1 < d.p[k]; ++r1) for (int r2 = 0; r2 < d.p[k]; ++r2) {
            long long E = Cp[k][r2] - Cp[k][r1];
            if (E == 0) continue;
            d.fams.push_back({Ap[k][r2] - Ap[k][r1], Bp[k][r2] - Bp[k][r1], Sb[k] + Cp[k][r2], E, 0, 0});
        }
    for (int k1 = 0; k1 < K; ++k1) for (int k2 = k1 + 1; k2 < K; ++k2) {
        long long sumSbBetween = 0; for (int kk = k1 + 1; kk < k2; ++kk) sumSbBetween += Sb[kk];
        long long nb = k2 - k1 - 1;
        for (int r1 = 0; r1 < d.p[k1]; ++r1) for (int r2 = 0; r2 < d.p[k2]; ++r2) {
            long long C1 = Cp[k1][r1], C2 = Cp[k2][r2];
            long long D = Sb[k1] + C1, E = Sb[k2] - Sb[k1] + C2 - C1;
            if (E == 0) continue;
            long long A = Sa + sumSbBetween + Ap[k2][r2] - Ap[k1][r1] - C1 - (Sb[k1] + C1) * nb;
            long long B = Sb[k1] + Bp[k2][r2] - Bp[k1][r1] + C1;
            d.fams.push_back({A, B, D, E, 1, (int)nb});
        }
    }
    for (auto& f : d.fams) {
        long long e = std::llabs(f.E);
        d.L = lcmL(d.L, e);
        d.Q = lcmL(d.Q, e / std::gcd(mod(f.D, e), e));
        long long g = std::gcd(std::llabs(Sa), std::llabs(f.A));
        d.M = lcmL(d.M, e / std::gcd(e, g == 0 ? e : g));
    }
}

struct Iv { double lo, hi; int e, alpha, dmod, beta; };
struct Ev { double y; int idx; int sgn; };

// covered measure (in units of y/m, averaged over residues rho mod L) at one tau, for each
// (m0, kappa) pair in prs; out[j] += weight * measure.
static void slice(const Design& d, double tau, const std::vector<std::pair<long long,long long>>& prs, std::vector<double>& out, double weight,
                  std::vector<Iv>& iv, std::vector<Ev>& ev, std::vector<int>& cnt, std::vector<int>& base) {
    const long long Sa = d.Sa; const long long L = d.L;
    iv.clear();
    for (auto& f : d.fams) {
        double lo_eta, hi_eta;
        double taur = tau - (f.kind == 1 ? (double)f.nb : 0.0);
        if (f.kind == 0) { if (taur >= 1) continue; lo_eta = 0; hi_eta = 1 - taur; }
        else { if (taur <= 0 || taur >= 2) continue; lo_eta = std::max(0.0, taur - 1); hi_eta = std::min(taur, 1.0); }
        if (lo_eta >= hi_eta) continue;
        double base0 = (double)f.A + (double)f.D * tau;
        double e1 = (double)f.E * lo_eta, e2 = (double)f.E * hi_eta;
        double mn = base0 + std::min(e1, e2), mx = base0 + std::max(e1, e2);
        long long s_lo = (long long)std::ceil((0.0 - mx) / Sa) - 1, s_hi = (long long)std::floor(((double)Sa - mn) / Sa) + 1;
        int e = (int)std::llabs(f.E);
        for (long long s = s_lo; s <= s_hi; ++s) {
            double lo = Sa * s + mn, hi = Sa * s + mx;
            lo = std::max(lo, 0.0); hi = std::min(hi, (double)Sa);
            if (lo >= hi) continue;
            iv.push_back({lo, hi, e, (int)mod(Sa * s + f.A, e), (int)mod(f.D, e), (int)mod(f.D * s + f.B, e)});
        }
    }
    ev.clear();
    for (int j = 0; j < (int)iv.size(); ++j) { ev.push_back({iv[j].lo, j, +1}); ev.push_back({iv[j].hi, j, -1}); }
    std::sort(ev.begin(), ev.end(), [](const Ev& x, const Ev& y) { return x.y < y.y; });
    base.resize(iv.size());
    cnt.assign(L, 0);
    for (size_t pi = 0; pi < prs.size(); ++pi) {
        long long m0 = prs[pi].first, kap = prs[pi].second;
        for (size_t j = 0; j < iv.size(); ++j) {
            const Iv& v = iv[j];
            base[j] = (int)(((long long)v.alpha * (m0 % v.e) + (long long)v.dmod * (kap % v.e) + v.beta) % v.e);
        }
        long long covered = 0; double tot = 0, prevy = 0;
        for (auto& x : ev) {
            if (covered) tot += covered * (x.y - prevy);
            prevy = x.y;
            const Iv& v = iv[x.idx]; int e = v.e;
            if (x.sgn > 0) { for (long long r = base[x.idx]; r < L; r += e) if (cnt[r]++ == 0) ++covered; }
            else { for (long long r = base[x.idx]; r < L; r += e) if (--cnt[r] == 0) --covered; }
        }
        out[pi] += weight * tot / L;
    }
}

// integral over tau for each (m0,kappa) pair, `samples` midpoint samples.
static std::vector<double> integrate(const Design& d, int samples, const std::vector<std::pair<long long,long long>>& prs, bool par,
                                     std::vector<std::vector<double>>* profile = nullptr) {
    double tauMax = (double)d.N * d.N / (2.0 * d.Sa);
    double h = tauMax / samples;
    std::vector<double> res(prs.size(), 0.0);
    if (profile) profile->assign(samples, std::vector<double>(prs.size(), 0.0));
    #pragma omp parallel if(par)
    {
        std::vector<double> loc(prs.size(), 0.0), one(prs.size());
        std::vector<Iv> iv; std::vector<Ev> ev; std::vector<int> cnt, base;
        #pragma omp for schedule(dynamic)
        for (int si = 0; si < samples; ++si) {
            double tau = (si + 0.5) * h;
            if (profile) { std::fill(one.begin(), one.end(), 0.0); slice(d, tau, prs, one, 1.0, iv, ev, cnt, base);
                           (*profile)[si] = one; for (size_t j = 0; j < prs.size(); ++j) loc[j] += h * one[j]; }
            else slice(d, tau, prs, loc, h, iv, ev, cnt, base);
        }
        #pragma omp critical
        for (size_t j = 0; j < prs.size(); ++j) res[j] += loc[j];
    }
    return res;
}

// ---- symmetry: (mu, nu) in Z_M x Z_Q acts as a global residue shift iff the congruences
//      (Sa s + A_f) mu + D_f nu == delta (mod |E_f|) are solvable in delta for every family f and every
//      shift s that can occur.  Such shifts leave the covered measure unchanged.
static bool crt_consistent(const std::vector<std::pair<long long,long long>>& cons) {   // (value, modulus)
    long long r = 0, md = 1;
    for (auto& c : cons) {
        long long v = c.first, e = c.second;
        long long g = std::gcd(md, e);
        if (mod(v - r, g) != 0) return false;
        // r' = r + md*k, md*k == v - r (mod e)
        long long e2 = e / g, md2 = md / g, rhs = mod((v - r) / g, e2);
        long long inv = 1; { long long a0 = mod(md2, e2), m0 = e2, x0 = 0, x1 = 1; if (e2 == 1) inv = 0; else {
            long long aa = a0, bb = m0; x0 = 1; x1 = 0; while (bb) { long long q = aa / bb; long long t = aa - q * bb; aa = bb; bb = t; t = x0 - q * x1; x0 = x1; x1 = t; } inv = mod(x0, e2); } }
        long long k = (rhs * inv) % (e2 == 0 ? 1 : e2);
        long long nm = md / g * e;
        r = mod(r + md * k, nm); md = nm;
    }
    return true;
}

struct Orbits { std::vector<std::pair<long long,long long>> reps; std::vector<int> repOf; long long gamma; };

static Orbits orbits(const Design& d) {
    const long long Sa = d.Sa;
    double tauMax = (double)d.N * d.N / (2.0 * d.Sa);
    // (family, s) pairs that can occur: s range from the extremes of Y over the family's tau domain (superset)
    struct FS { long long a, dd, e; };
    std::vector<FS> fs;
    for (auto& f : d.fams) {
        std::vector<double> ts;
        if (f.kind == 0) ts = {0.0, 1.0}; else ts = {(double)f.nb, f.nb + 1.0, f.nb + 2.0};
        double ymin = 1e18, ymax = -1e18;
        for (double t : ts) {
            if (t > tauMax + 1e-9) continue;
            double taur = t - (f.kind == 1 ? f.nb : 0);
            double lo_eta, hi_eta;
            if (f.kind == 0) { lo_eta = 0; hi_eta = std::max(0.0, 1 - taur); }
            else { lo_eta = std::max(0.0, taur - 1); hi_eta = std::min(taur, 1.0); if (hi_eta < lo_eta) hi_eta = lo_eta; }
            double b0 = f.A + f.D * t;
            for (double eta : {lo_eta, hi_eta}) { double y = b0 + f.E * eta; ymin = std::min(ymin, y); ymax = std::max(ymax, y); }
        }
        if (ymin > ymax) continue;
        long long slo = (long long)std::floor((0.0 - ymax) / Sa) - 2, shi = (long long)std::ceil(((double)Sa - ymin) / Sa) + 2;
        long long e = std::llabs(f.E);
        for (long long s = slo; s <= shi; ++s) fs.push_back({mod(Sa * s + f.A, e), mod(f.D, e), e});
    }
    std::sort(fs.begin(), fs.end(), [](const FS& x, const FS& y) { return std::tie(x.e, x.a, x.dd) < std::tie(y.e, y.a, y.dd); });
    fs.erase(std::unique(fs.begin(), fs.end(), [](const FS& x, const FS& y) { return x.e == y.e && x.a == y.a && x.dd == y.dd; }), fs.end());
    std::vector<std::pair<long long,long long>> gam;
    std::vector<std::pair<long long,long long>> cons(fs.size());
    for (long long mu = 0; mu < d.M; ++mu) for (long long nu = 0; nu < d.Q; ++nu) {
        for (size_t j = 0; j < fs.size(); ++j) cons[j] = {mod(fs[j].a * mu + fs[j].dd * nu, fs[j].e), fs[j].e};
        if (crt_consistent(cons)) gam.push_back({mu, nu});
    }
    Orbits o; o.gamma = (long long)gam.size();
    o.repOf.assign(d.M * d.Q, -1);
    for (long long m0 = 0; m0 < d.M; ++m0) for (long long k = 0; k < d.Q; ++k) {
        long long id = m0 * d.Q + k;
        if (o.repOf[id] >= 0) continue;
        int ri = (int)o.reps.size(); o.reps.push_back({m0, k});
        for (auto& g : gam) o.repOf[mod(m0 + g.first, d.M) * d.Q + mod(k + g.second, d.Q)] = ri;
    }
    return o;
}

// per-m0 score (kappa-average of the integral) for the m0 classes in `which`, using orbit reps.
static std::vector<double> scoreClasses(const Design& d, const Orbits& o, int samples, const std::vector<long long>& which, bool par) {
    std::vector<char> need(o.reps.size(), 0);
    for (long long m0 : which) for (long long k = 0; k < d.Q; ++k) need[o.repOf[m0 * d.Q + k]] = 1;
    std::vector<std::pair<long long,long long>> prs; std::vector<int> idx(o.reps.size(), -1);
    for (size_t r = 0; r < o.reps.size(); ++r) if (need[r]) { idx[r] = (int)prs.size(); prs.push_back(o.reps[r]); }
    std::vector<double> v = integrate(d, samples, prs, par);
    std::vector<double> out;
    for (long long m0 : which) { double s = 0; for (long long k = 0; k < d.Q; ++k) s += v[idx[o.repOf[m0 * d.Q + k]]]; out.push_back(s / d.Q); }
    return out;
}

struct Result { std::string line; };

int main(int argc, char** argv) {
    int samples = argc > 1 ? atoi(argv[1]) : 400;
    int coarse = argc > 2 ? atoi(argv[2]) : 0;
    double tol = argc > 3 ? atof(argv[3]) : 0.002;
    bool printAll = false, prof = false, info = false;
    double maxwork = 4e9;   // cap on orbits * L * samples-equivalent work; larger designs print SKIP
    if (const char* w = getenv("LANE_MAXWORK")) maxwork = atof(w);
    for (int i = 4; i < argc; ++i) { if (!strcmp(argv[i], "all")) printAll = true; if (!strcmp(argv[i], "prof")) prof = true; if (!strcmp(argv[i], "info")) info = true; }
    std::vector<Design> ds;
    int N, K;
    while (scanf("%d %d", &N, &K) == 2) {
        Design d; d.N = N; d.K = K; d.p.resize(K); d.a.resize(K); d.b.resize(K); d.c.resize(K);
        for (int k = 0; k < K; ++k) {
            scanf("%d", &d.p[k]); d.a[k].resize(d.p[k]); d.b[k].resize(d.p[k]); d.c[k].resize(d.p[k]);
            for (int r = 0; r < d.p[k]; ++r) scanf("%lld %lld %lld", &d.a[k][r], &d.b[k][r], &d.c[k][r]);
        }
        ds.push_back(std::move(d));
    }
    std::vector<Result> out(ds.size());
    bool outerPar = ds.size() > 1;
    #pragma omp parallel for schedule(dynamic) if(outerPar)
    for (int di = 0; di < (int)ds.size(); ++di) {
        Design& d = ds[di];
        build(d);
        char buf[4096];
        if (!d.ok) { out[di].line = "INVALID"; continue; }
        if (d.L > 100000) { snprintf(buf, sizeof buf, "SKIP L=%lld", d.L); out[di].line = buf; continue; }
        if ((double)d.M * d.Q > 3e5) { snprintf(buf, sizeof buf, "SKIP L=%lld Q=%lld M=%lld (M*Q too large)", d.L, d.Q, d.M); out[di].line = buf; continue; }
        Orbits o = orbits(d);
        double work = (double)o.reps.size() * d.L * (coarse > 0 ? coarse : samples);
        if (info || work > maxwork) {
            snprintf(buf, sizeof buf, "%s L=%lld Q=%lld M=%lld orbits=%zu families=%zu work=%.3g", info ? "INFO" : "SKIP", d.L, d.Q, d.M, o.reps.size(), d.fams.size(), work);
            out[di].line = buf; continue;
        }
        std::vector<long long> ms(d.M); std::iota(ms.begin(), ms.end(), 0LL);
        std::vector<double> val;
        if (coarse > 0 && coarse < samples && d.M > 1) {
            std::vector<double> cv = scoreClasses(d, o, coarse, ms, !outerPar);
            double cb = *std::max_element(cv.begin(), cv.end());
            std::vector<long long> keep;
            for (long long j = 0; j < d.M; ++j) if (cv[j] >= cb - tol * d.N * d.N) keep.push_back(j);
            std::vector<double> fv = scoreClasses(d, o, samples, keep, !outerPar);
            val.assign(d.M, -1.0);
            for (size_t j = 0; j < keep.size(); ++j) val[keep[j]] = fv[j];
        } else val = scoreClasses(d, o, samples, ms, !outerPar);
        long long bm = std::max_element(val.begin(), val.end()) - val.begin();
        double best = val[bm];
        int len = snprintf(buf, sizeof buf, "L=%lld Q=%lld M=%lld orbits=%zu families=%zu best_m0=%lld  S/m^2=%.9f  S/n^2=%.10f",
                           d.L, d.Q, d.M, o.reps.size(), d.fams.size(), bm, best, best / ((double)d.N * d.N));
        std::string line(buf, len);
        if (printAll) {
            line += "\n  classes:";
            for (long long j = 0; j < d.M; ++j) { snprintf(buf, sizeof buf, " %lld:%.7f", j, val[j] < 0 ? -1.0 : val[j] / ((double)d.N * d.N)); line += buf; }
        }
        if (prof) {
            std::vector<std::pair<long long,long long>> prs; for (long long k = 0; k < d.Q; ++k) prs.push_back({bm, k});
            std::vector<std::vector<double>> pr;
            integrate(d, samples, prs, !outerPar, &pr);
            double tauMax = (double)d.N * d.N / (2.0 * d.Sa);
            line += "\n  profile (tau, covered fraction):";
            for (int si = 0; si < samples; si += std::max(1, samples / 40)) {
                double s = 0; for (double x : pr[si]) s += x; s /= d.Q;
                snprintf(buf, sizeof buf, " %.3f:%.4f", (si + 0.5) * tauMax / samples, s / d.Sa); line += buf;
            }
        }
        out[di].line = line;
    }
    for (auto& r : out) printf("%s\n", r.line.c_str());
}
