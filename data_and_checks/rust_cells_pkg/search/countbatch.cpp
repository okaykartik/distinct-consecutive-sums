// countbatch: exact distinct-consecutive-sum counts for many lane designs (stdin, lanefast format).
// Usage: countbatch m1 m2 ...   -> one line per design: S/n^2 for each m (or -1 if not a permutation)
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <string>
#include <omp.h>
struct D { int N, K; std::vector<std::vector<long long>> a, b, c; };
int main(int argc, char** argv) {
    std::vector<long long> ms; for (int i = 1; i < argc; ++i) ms.push_back(atoll(argv[i]));
    std::vector<D> ds; int N, K;
    while (scanf("%d %d", &N, &K) == 2) {
        D d; d.N = N; d.K = K; d.a.resize(K); d.b.resize(K); d.c.resize(K);
        for (int k = 0; k < K; ++k) { int p; scanf("%d", &p); d.a[k].resize(p); d.b[k].resize(p); d.c[k].resize(p);
            for (int r = 0; r < p; ++r) scanf("%lld %lld %lld", &d.a[k][r], &d.b[k][r], &d.c[k][r]); }
        ds.push_back(d);
    }
    std::vector<std::vector<double>> out(ds.size(), std::vector<double>(ms.size(), -1));
    #pragma omp parallel for schedule(dynamic) collapse(2)
    for (int di = 0; di < (int)ds.size(); ++di) for (int mi = 0; mi < (int)ms.size(); ++mi) {
        const D& d = ds[di]; long long m = ms[mi];
        std::vector<long long> p;
        for (int k = 0; k < d.K; ++k) for (long long i = 0; i < m; ++i) for (size_t r = 0; r < d.a[k].size(); ++r) p.push_back(d.a[k][r] * m + d.b[k][r] + d.c[k][r] * i);
        long long n = (long long)p.size(); std::vector<char> seen(n + 1, 0); bool ok = true;
        for (long long v : p) { if (v < 1 || v > n || seen[v]) { ok = false; break; } seen[v] = 1; }
        if (!ok) continue;
        std::vector<long long> P(n + 1, 0); for (long long k = 0; k < n; ++k) P[k + 1] = P[k] + p[k];
        std::vector<uint64_t> bits((size_t)(P[n] / 64 + 1), 0);
        for (long long u = 0; u < n; ++u) for (long long v = u + 1; v <= n; ++v) { long long s = P[v] - P[u]; bits[s >> 6] |= 1ULL << (s & 63); }
        long long S = 0; for (auto w : bits) S += __builtin_popcountll(w);
        out[di][mi] = (double)S / ((double)n * n);
    }
    for (auto& row : out) { for (size_t j = 0; j < row.size(); ++j) printf(j ? " %.6f" : "%.6f", row[j]); printf("\n"); }
}
