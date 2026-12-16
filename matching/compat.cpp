/* Pair propagation on a fixed 28 point hull and fixed number of long sides.
   The 78 positions are the hull edges in increasing endpoint order. */
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <numeric>
using namespace std;
using mask = __uint128_t;
constexpr int N = 78, K = 9;
constexpr mask bit(int i) { return mask(1) << i; }
struct Price {
  int64_t c, w[N];
  int order[N];
  void set(const int64_t *a) {
    for (int i = 0; i <= N; i++)
      assert(-1000000000000000LL <= a[i] && a[i] <= 1000000000000000LL);
    c = a[0];
    copy(a + 1, a + 1 + N, w);
    iota(order, order + N, 0);
    sort(order, order + N, [&](int i, int j) { return w[i] < w[j]; });
  }
  bool possible(int i, int j, int need, mask candidates) const {
    int64_t total = c + w[i] + w[j];
    if (need) {
      for (int e : order)
        if (candidates & bit(e)) {
          total += w[e];
          if (!--need)
            break;
        }
    }
    return !need && total <= 0;
  }
};
extern "C" int check_pairs(int L, const int64_t *degrees, const int64_t *edges,
                           const int64_t *a, int64_t *out) {
  assert(2 <= L && L <= 9);
  Price P[K];
  for (int i = 0; i < K; i++)
    P[i].set(a + (N + 1) * i);
  mask can[N]{};
  for (int i = 0; i < N; i++)
    for (int j = 0; j < i; j++) {
      auto x = edges + 6 * i, y = edges + 6 * j;
      if (x[2] == y[2] || x[2] == y[4] || x[4] == y[2] || x[4] == y[4])
        continue;
      if ((degrees[x[0]] == 4 && (x[0] == y[0] || x[0] == y[1])) ||
          (degrees[x[1]] == 4 && (x[1] == y[0] || x[1] == y[1])))
        continue;
      can[i] |= bit(j);
      can[j] |= bit(i);
    }
  int passes = 0;
  bool changed = true;
  while (changed) {
    changed = false;
    ++passes;
    for (int i = 0; i < N; i++)
      for (int j = 0; j < i; j++)
        if (can[i] & bit(j)) {
          mask avail = can[i] & can[j];
          for (auto &t : P)
            if (!t.possible(i, j, L - 2, avail)) {
              can[i] ^= bit(j);
              can[j] ^= bit(i);
              changed = true;
              break;
            }
        }
  }
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++)
      out[i * N + j] = int((can[i] >> j) & 1);
  return passes;
}
