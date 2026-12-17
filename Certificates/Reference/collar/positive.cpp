// Verify a 3654 by 3654 real matrix via a fixed-point Cholesky residual.
// All integer arrays are supplied by verify.py. See README.md for scaling.
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <cstdlib>
#include <thread>
#include <vector>

using i64 = std::int64_t;
using wide = __int128;
constexpr int m = 84, n = m + m * (m + 1) / 2, k = 378 * 2 + 28 + EXTRAS;
constexpr i64 scale = i64(1) << 40;
constexpr int shift = 26;
constexpr i64 cap = i64(1) << 52;

static wide magnitude(wide x) { return x < 0 ? -x : x; }

static bool small(const i64 *v, int size) {
  for (int j = 0; j < size; ++j)
    if (magnitude(v[j]) > cap)
      return false;
  return true;
}

static wide product(const i64 *x, const i64 *y, int l) {
  wide u = 0;
  for (int j = 0; j < l; ++j)
    u += wide(x[j]) * y[j];
  return u;
}

// The input LL is block lower triangular only as a trial. We make an
// exact list of all nonzero column indices for every row, and evaluate
// LL^T using that list. A row is never assumed to have a symmetry.
extern "C" int verify_positive(const i64 *diag, const i64 *null, const i64 *Z,
                               const i64 *R, const i64 *LL) {
  if (!small(diag, n) || !small(null, n * n) || !small(Z, n * k) ||
      !small(R, n * k) || !small(LL, n * n))
    return -1;
  std::vector<std::vector<int>> nz(n);
  std::vector<i64> zsum(n), rsum(n);
  for (int i = 0; i < n; ++i) {
    for (int j = 0; j < n; ++j)
      if (LL[i * n + j])
        nz[i].push_back(j);
    for (int l = 0; l < k; ++l) {
      zsum[i] += std::abs(Z[i * k + l]);
      rsum[i] += std::abs(R[i * k + l]);
    }
  }
  // Up to 3654 products of integers <= 2^52 have sum <2^116.
  // The following arrays hold only entries bounded by 2^100.
  std::vector<wide> residual(n * n);
  std::atomic<int> next(0);
  std::atomic<bool> bad(false);
  auto rows = [&]() {
    for (int i; (i = next++) < n;) {
      for (int j = i; j < n; ++j) {
        wide value = wide(null[i * n + j]) * (wide(1) << (80 - shift));
        wide err = 0;
        if (i == j) {
          value += wide(diag[i]) * scale;
          err += scale;
        }
        if (j >= m) {
          // Quadratic block is symmetric exactly. Evaluate
          // its (j,i) entry. The mixed block gets a half.
          wide v = product(Z + j * k, R + i * k, k);
          wide e = wide(zsum[j]) + rsum[i] + k;
          if (i < m) {
            v /= 2;
            e = e / 2 + 2;
          }
          value += v;
          err += e;
        }
        wide s = 0;
        for (int h : nz[i])
          s += wide(LL[i * n + h]) * LL[j * n + h];
        value -= s;
        if (magnitude(value) + err >= (wide(1) << 100)) {
          bad = true;
          return;
        }
        wide a = i == j ? value - err : -magnitude(value) - err;
        residual[i * n + j] = residual[j * n + i] = a;
      }
    }
  };
  std::thread a(rows);
  rows();
  a.join();
  if (bad)
    return -2;
  for (int i = 0; i < n; ++i) {
    wide s = 0;
    for (int j = 0; j < n; ++j)
      s += residual[i * n + j];
    if (s <= 0)
      return 1 + i;
  }
  return 0;
}
