/* Integer verification of mass-produced angular proposals for a single
   quadrilateral. Reuse the fixed-point angle, support and turn kernels. */
#include "../mixed/one/longface.cpp"
#include <array>
constexpr i64 Den =
    i64(2) << 42; // twice the square of the harmonic factor scale
constexpr i64 W = i64(1) << 35;
constexpr i64 K = 1LL << 25;
constexpr int NN = G + 1;
static_assert(W % S == 0);
inline i64 floor_div(wide a, wide b) {
  assert(b > 0);
  return i64((a - (a < 0 ? b - 1 : 0)) / b);
}
// Coefficients in units Den, values in W, upper curvatures in K.
extern "C" void grid(const i64 *coef, int rows, int d, const i64 *value,
                     const i64 *second, int cols, i64 *out, i64 *upper) {
  assert(0 < rows && rows <= 156 && d >= 3 && d <= 28 && cols > 0 &&
         cols <= 2048);
  for (int j = 0; j < rows; ++j) {
    const i64 *z = coef + j * d;
    i64 neg = 0, pos = 0;
    for (int l = 0; l < d; l++) {
      assert(-256 * Den <= z[l] && z[l] <= 256 * Den);
      neg += std::min(i64(0), z[l]);
      pos += std::max(i64(0), z[l]);
    }
    for (int i = 0; i < NN; i++) {
      wide a = neg;
      for (int l = 0; l < d; l++)
        a += wide(z[l]) * value[i * d + l];
      assert(-wide(8) * Den * W <= a && a <= wide(8) * Den * W);
      out[j * NN + i] = floor_div(a, Den * (W / S));
    }
    // second derivatives supplied as floored Bernstein ratios
    wide best = 0;
    for (int i = 0; i < cols; i++) {
      wide a = pos;
      for (int l = 0; l < d; l++)
        a += wide(z[l]) * second[i * d + l];
      best = std::max(best, a);
    }
    assert(best <= wide(1000) * Den * K);
    upper[j] = -floor_div(-best * 10, wide(K) * Den); // tenths, rounded up
  }
}
struct Adaptive {
  Marked &a;
  int axis;
  wide scale;
  i64 tol, best = INT64_MAX, bottom = INT64_MAX;
  uint64_t leaves = 0;
  i64 eval(int x, int y, int z) const {
    return axis < 0 ? a.b.point(x, y, z) : a.point(x, y, z);
  }
  void visit(int i, int j, int k, int n, bool safe, const i64 *old = nullptr) {
    const auto *box = a.b.box;
    if (i + n <= box[0] || i >= box[1] || j + n <= box[2] || j >= box[3] ||
        k + n <= box[4] || k >= box[5])
      return;
    bool can = safe;
    if (!safe) {
      int t = a.status(i, j, k, n);
      if (t < 0)
        return;
      can = t > 0;
      safe = t > 1;
    }
    i64 cube[27];
    if (can) {
      i64 least = INT64_MAX;
      for (int u = 0; u <= 1; ++u)
        for (int v = 0; v <= 1; ++v)
          for (int w = 0; w <= 1; ++w) {
            int x = i + u * n, y = j + v * n, z = k + w * n,
                ix = 9 * u + 3 * v + w;
            i64 t = old ? old[ix] : eval(x, y, z);
            cube[2 * ix] = t;
            least = std::min(least, t);
            if (x >= box[0] && x <= box[1] && y >= box[2] && y <= box[3] &&
                z >= box[4] && z <= box[5] && t < best &&
                (safe || a.status(x, y, z, 0) > 1))
              best = t;
          }
      constexpr i64 den = 80LL * 1000000 * G * G;
      i64 lower = least - i64((scale * n * n + den - 1) / den);
      if (n == 1 || lower >= best - tol) {
        bottom = std::min(bottom, lower);
        ++leaves;
        return;
      }
      for (int u = 0; u < 3; u++)
        for (int v = 0; v < 3; v++)
          for (int w = 0; w < 3; w++)
            if ((u | v | w) & 1)
              cube[9 * u + 3 * v + w] =
                  eval(i + u * (n / 2), j + v * (n / 2), k + w * (n / 2));
    }
    assert(n > 1);
    for (int u = 0; u < 2; ++u)
      for (int v = 0; v < 2; ++v)
        for (int w = 0; w < 2; ++w)
          visit(i + u * (n / 2), j + v * (n / 2), k + w * (n / 2), n / 2, safe,
                can ? &cube[9 * u + 3 * v + w] : nullptr);
  }
};
extern "C" uint64_t bounds(const i64 *T, const i64 *V, const i64 *Y,
                           const i64 *p, const i64 *h, const i64 *box,
                           const i64 *pos, const i64 *curvature, int num,
                           int low, int high, int turn, i64 tol, i64 *value) {
  assert(0 < num && num <= 208 && low >= 900 && low < high && high <= 1092 &&
         turn >= 0 && turn <= 8);
  assert(tol > 0 && tol <= S * S);
  uint64_t leaves = 0;
  for (int f = 0; f < num; f++, p += 3 * NN, box += 6, h += 3) {
    int m = int(pos[f]);
    assert(m >= -1 && m < 3);
    for (int t = 0; t < 3; t++) {
      assert(0 <= box[2 * t] && box[2 * t] < box[2 * t + 1] &&
             box[2 * t + 1] <= G);
      assert(-S <= h[t] && h[t] <= S);
    }
    for (int t = 0; t < 3 * NN; t++)
      assert(-8 * S <= p[t] && p[t] <= 8 * S);
    Marked a{{T, V, Y, p, h, box}, p + std::max(0, m) * NN, m, low, high, turn};
    assert(curvature[f] >= 0 && curvature[f] <= 60000);
    Adaptive R{a, m, wide(curvature[f]) * 340 * 340 * S * S, tol};
    for (int n = G / 4, ib = 0, jb = 0, kb = 0; n >= 4; n /= 2) {
      int bi = ib, bj = jb, bk = kb;
      for (int i = -2; i <= 2; ++i)
        for (int j = -2; j <= 2; ++j)
          for (int k = -2; k <= 2; ++k) {
            int x = std::clamp(ib + n * (i + (n == G / 4 ? 2 : 0)), int(box[0]),
                               int(box[1]));
            int y = std::clamp(jb + n * (j + (n == G / 4 ? 2 : 0)), int(box[2]),
                               int(box[3]));
            int z = std::clamp(kb + n * (k + (n == G / 4 ? 2 : 0)), int(box[4]),
                               int(box[5]));
            if (m >= 0 && a.status(x, y, z, 0) <= 1)
              continue;
            i64 cost = R.eval(x, y, z);
            if (cost < R.best) {
              R.best = cost;
              bi = x;
              bj = y;
              bk = z;
            }
          }
      ib = bi;
      jb = bj;
      kb = bk;
    }
    R.visit(0, 0, 0, G, m < 0);
    assert(R.leaves && R.bottom != INT64_MAX);
    value[f] = R.bottom;
    leaves += R.leaves;
  }
  return leaves;
}
// Minimum dot product over columns. The caller has bounded each row's
// l1 norm times the table magnitude strictly below 2^63.
extern "C" void columns(const i64 *z, const i64 *tab, int m, int d, int n,
                        i64 *ans) {
  assert(m > 0 && m <= 300 && d >= 2 && d <= 25 && n > 0 && n <= 16384);
  alignas(64) i64 buf[16384];
  for (int i = 0; i < m; i++) {
    for (int k = 0; k < n; k++)
      buf[k] = tab[k] * z[i * d];
    for (int j = 1; j < d; j++) {
      i64 a = z[i * d + j];
      for (int k = 0; k < n; k++)
        buf[k] += tab[j * n + k] * a;
    }
    ans[i] = *std::min_element(buf, buf + n);
  }
}
