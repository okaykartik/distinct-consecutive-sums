// lanexact: EXACT rational leading constant of a lane design (no sampling). See lanexact.py.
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

// ---------------- exact evaluation ----------------
// The covered measure f(tau) is piecewise linear.  Every interval endpoint is a line in tau with integer slope
// (D, D-E for same-block families; D, D+E for cross-block ones; 0 for the window edges 0 and Sa) and integer
// intercept, so every corner of f lies at p/q with q = |difference of two slopes|.  We evaluate f EXACTLY (integer
// arithmetic, scaled by q) at all such candidate points in [0, tauMax]; f is linear between consecutive candidates.
static long long floordiv(long long a, long long b) { long long r = a / b; if ((a % b != 0) && ((a < 0) != (b < 0))) --r; return r; }
struct IvI { long long lo, hi; int e, alpha, dmod, beta; };
struct EvI { long long y; int idx; int sgn; };

static void evalExact(const Design& d, long long p, long long q, const Orbits& o, std::vector<long long>& out) {
    const long long Sa = d.Sa, L = d.L, SQ = Sa * q;
    std::vector<IvI> iv;
    for (auto& f : d.fams) {
        long long elo, ehi;                               // eta * q
        if (f.kind == 0) { if (p > q) continue; elo = 0; ehi = q - p; }
        else { long long tq = p - (long long)f.nb * q; if (tq < 0 || tq > 2 * q) continue; elo = std::max(0LL, tq - q); ehi = std::min(tq, q); }
        if (elo >= ehi) continue;
        long long base = f.A * q + f.D * p, e1 = f.E * elo, e2 = f.E * ehi;
        long long mn = base + std::min(e1, e2), mx = base + std::max(e1, e2);
        long long s_lo = floordiv(-mx, SQ) - 1, s_hi = floordiv(SQ - mn, SQ) + 1;
        int e = (int)std::llabs(f.E);
        for (long long s = s_lo; s <= s_hi; ++s) {
            long long lo = std::max(mn + SQ * s, 0LL), hi = std::min(mx + SQ * s, SQ);
            if (lo >= hi) continue;
            iv.push_back({lo, hi, e, (int)mod(Sa * s + f.A, e), (int)mod(f.D, e), (int)mod(f.D * s + f.B, e)});
        }
    }
    std::vector<EvI> ev;
    for (int j = 0; j < (int)iv.size(); ++j) { ev.push_back({iv[j].lo, j, +1}); ev.push_back({iv[j].hi, j, -1}); }
    std::sort(ev.begin(), ev.end(), [](const EvI& a, const EvI& b) { return a.y < b.y; });
    std::vector<int> cnt(L), base(iv.size());
    out.assign(o.reps.size(), 0);
    for (size_t r = 0; r < o.reps.size(); ++r) {
        long long m0 = o.reps[r].first, kap = o.reps[r].second;
        for (size_t j = 0; j < iv.size(); ++j) { const IvI& v = iv[j]; base[j] = (int)((v.alpha * (m0 % v.e) + v.dmod * (kap % v.e) + v.beta) % v.e); }
        std::fill(cnt.begin(), cnt.end(), 0);
        long long covered = 0, tot = 0, prevy = 0;
        for (auto& x : ev) {
            if (covered) tot += covered * (x.y - prevy);
            prevy = x.y;
            const IvI& v = iv[x.idx];
            if (x.sgn > 0) { for (long long rr = base[x.idx]; rr < L; rr += v.e) if (cnt[rr]++ == 0) ++covered; }
            else { for (long long rr = base[x.idx]; rr < L; rr += v.e) if (--cnt[rr] == 0) --covered; }
        }
        out[r] = tot;                                     // sum over residues of union length, in units 1/q
    }
}

int main() {
    int N, K;
    if (scanf("%d %d", &N, &K) != 2) return 1;
    Design d; d.N = N; d.K = K; d.p.resize(K); d.a.resize(K); d.b.resize(K); d.c.resize(K);
    for (int k = 0; k < K; ++k) {
        scanf("%d", &d.p[k]); d.a[k].resize(d.p[k]); d.b[k].resize(d.p[k]); d.c[k].resize(d.p[k]);
        for (int r = 0; r < d.p[k]; ++r) scanf("%lld %lld %lld", &d.a[k][r], &d.b[k][r], &d.c[k][r]);
    }
    build(d);
    if (!d.ok || d.L > 100000 || (double)d.M * d.Q > 3e5) { printf("UNSUPPORTED\n"); return 0; }
    Orbits o = orbits(d);
    // candidate corner denominators
    std::vector<long long> slopes{0};
    for (auto& f : d.fams) { slopes.push_back(f.D); slopes.push_back(f.kind == 0 ? f.D - f.E : f.D + f.E); }
    std::sort(slopes.begin(), slopes.end()); slopes.erase(std::unique(slopes.begin(), slopes.end()), slopes.end());
    std::vector<long long> qs{1};
    for (size_t i = 0; i < slopes.size(); ++i) for (size_t j = i + 1; j < slopes.size(); ++j) qs.push_back(slopes[j] - slopes[i]);
    std::sort(qs.begin(), qs.end()); qs.erase(std::unique(qs.begin(), qs.end()), qs.end());
    long long tmN = (long long)N * N, tmD = 2 * d.Sa; { long long g = std::gcd(tmN, tmD); tmN /= g; tmD /= g; }
    std::vector<std::pair<long long,long long>> cand;
    for (long long q : qs) for (long long p = 0; p * tmD <= tmN * q; ++p) { long long g = std::gcd(p, q); cand.push_back({p / g, q / g}); }
    cand.push_back({tmN, tmD});
    std::sort(cand.begin(), cand.end(), [](auto& x, auto& y) { return (__int128)x.first * y.second < (__int128)y.first * x.second; });
    cand.erase(std::unique(cand.begin(), cand.end()), cand.end());
    printf("HEADER N=%d Sa=%lld L=%lld Q=%lld M=%lld tauMax=%lld/%lld candidates=%zu maxq=%lld orbits=%zu\n",
           N, d.Sa, d.L, d.Q, d.M, tmN, tmD, cand.size(), qs.back(), o.reps.size());
    std::vector<std::vector<long long>> rows(cand.size());
    #pragma omp parallel for schedule(dynamic)
    for (int ci = 0; ci < (int)cand.size(); ++ci) {
        std::vector<long long> tot; evalExact(d, cand[ci].first, cand[ci].second, o, tot);
        std::vector<long long>& row = rows[ci]; row.assign(d.M, 0);
        for (long long m0 = 0; m0 < d.M; ++m0) for (long long k = 0; k < d.Q; ++k) row[m0] += tot[o.repOf[m0 * d.Q + k]];
    }
    for (size_t ci = 0; ci < cand.size(); ++ci) {           // f(m0, p/q) = row[m0] / (q * L * Q)
        printf("%lld %lld", cand[ci].first, cand[ci].second);
        for (long long v : rows[ci]) printf(" %lld", v);
        printf("\n");
    }
}
