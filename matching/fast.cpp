/* Integer interpolation with local determinant tiers. Uses the shared turn,
   angle, grid and support primitives. This kernel has only two full grids. */
#include "../single/check.cpp"
struct Block {
  Marked &a;
  const i64 *tiers;
  int axis;
  const i64 *cur;
  int remainder;
  i64 tol, best = INT64_MAX, bottom = INT64_MAX;
  bool tiled = false;
  const i64 *knots = nullptr;
  uint64_t leaves = 0;
  static constexpr i64 span = 1LL << 18;
  i64 scale[9][3];
  void initialize() {
    auto h = a.b.h;
    i64 mx = std::max({std::abs(h[0]), std::abs(h[1]), std::abs(h[2])});
    i64 diff = *std::max_element(h, h + 3) - *std::min_element(h, h + 3);
    int hp = axis >= 0;
    int curvature = 20 * (a.turn + (remainder != 0));
    if (knots) {
      // Piecewise affine weight on the marked side. The ordinates use scale S.
      assert(hp && !a.turn && !remainder);
      i64 mxDiff = 0;
      for (int l = 0; l <= 8; l++) {
        assert(0 <= knots[l] && knots[l] <= S / 4);
        if (l)
          mxDiff = std::max(mxDiff, std::abs(knots[l] - knots[l - 1]));
      }
      i64 slope = (8000 * mxDiff + 178 * S - 1) / (178 * S);
      assert(slope <= 12);
      curvature =
          std::max(30, int(((2156 * slope + 250) * 10000 + 560 * 560 - 1) /
                           (560 * 560)));
    }
    for (int u = 0; u < 9; u++) {
      auto t = tiers + 18 * hp + 2 * u;
      i64 angular = (t[0] * mx + t[1] * diff + 100 * S - 1) / (100 * S);
      for (int l = 0; l < 3; l++) {
        i64 c = cur[l] + angular + (hp ? curvature : 0);
        i64 side = l == axis ? 178 : 340;
        assert(c >= 0 && c <= 20000);
        scale[u][l] = side * side * c;
      }
    }
  }
  // 0 corresponds to the original determinant tier. Each other bound
  // is valid on the full box by an outward enclosure.
  int tier(int i, int j, int k, int n) const {
    const int z[3] = {i, j, k};
    i64 lo[3], hi[3];
    for (int t = 0; t < 3; t++) {
      int p = z[t] + (axis == t ? NN : 0);
      lo[t] = a.b.T[p + n] * span / a.b.den;
      hi[t] = a.b.T[p] * span / a.b.den + 1;
    }
    i64 det = span * span * span + 2 * lo[0] * lo[1] * lo[2] -
              span * (hi[0] * hi[0] + hi[1] * hi[1] + hi[2] * hi[2]);
    for (int t = 8; t >= 1; t--) {
      if (wide(10000) * det >=
          wide(22 + 4 * t) * (22 + 4 * t) * span * span * span)
        return t;
    }
    return 0;
  }
  i64 eval(int x, int y, int z) const {
    if (axis < 0)
      return a.b.point(x, y, z);
    i64 v = a.point(x, y, z);
    if (!remainder && !knots)
      return v;
    int pos[3] = {x, y, z};
    i64 h = 900LL * G + 178LL * pos[axis];
    i64 b = 560LL * G + 340LL * pos[(axis + 1) % 3];
    i64 c = 560LL * G + 340LL * pos[(axis + 2) % 3];
    if (knots) {
      static_assert(G == 2048);
      int l = std::min(pos[axis] / 256, 7);
      int step = pos[axis] - 256 * l;
      i64 coeff = knots[l] * (256 - step) + knots[l + 1] * step;
      return v + floor_div(-wide(coeff) * (b * b + c * c - h * h) * S,
                           wide(512) * b * c);
    }
    wide num = -wide(remainder) * (h - 890LL * G) * (b * b + c * c - h * h) *
               (S / 4096) * S;
    return v + floor_div(num, wide(8) * b * c * (1000LL * G));
  }
  bool inside(int i, int j, int k, int n) const {
    int pos[] = {i, j, k};
    for (int u = 0; u < 3; u++) {
      i64 split = a.b.box[u];
      if (split > G) {
        // A second cut can leave both ends strictly inside the grid.
        if (pos[u] + n <= split / 4096 || pos[u] >= split % 4096)
          return false;
        continue;
      }
      if (split > 0 && pos[u] + n <= split)
        return false;
      if (split < 0 && pos[u] >= -split)
        return false;
    }
    return true;
  }
  void visit(int i, int j, int k, int n, bool safe, const i64 *old = nullptr) {
    if (!inside(i, j, k, n))
      return;
    bool can = safe;
    if (!safe) {
      int t = a.status(i, j, k, n);
      if (t < 0)
        return;
      can = t > 0;
      safe = t > 1;
    }
    if (tiled && n > 256)
      can = false;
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
          }
      if (safe && inside(i, j, k, 1) &&
          inside(i + n - 1, j + n - 1, k + n - 1, 1))
        best = std::min(least, best);
      auto val = scale[tier(i, j, k, n)];
      constexpr i64 den = 80LL * 1000000 * G * G;
      i64 loss =
          i64((wide(val[0] + val[1] + val[2]) * S * S * n * n + den - 1) / den);
      i64 lower = least - loss;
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
static uint64_t sweep_impl(const i64 *T, const i64 *V, const i64 *Y,
                           const i64 *p, const i64 *h, const i64 *pos,
                           const i64 *cur, const i64 *tiers, const i64 *turns,
                           const i64 *cuts, int count, i64 tol, i64 *value,
                           const i64 *weights) {
  assert(tol > 0 && tol <= S * S);
  uint64_t leaves = 0;
  assert(count >= 52 && count <= 208);
  for (int f = 0; f < count; f++, p += 3 * NN, h += 3, cur += 3) {
    int m = int(pos[f]);
    assert(m >= -1 && m < 3);
    for (int t = 0; t < 3; t++)
      assert(-S <= h[t] && h[t] <= S);
    for (int t = 0; t < 3 * NN; t++)
      assert(-8 * S <= p[t] && p[t] <= 8 * S);
    assert(0 <= turns[f] && turns[f] <= 8 * 4096);
    int turn = int(turns[f] / 4096);
    for (int t = 0; t < 3; t++) {
      i64 c = cuts[3 * f + t];
      assert((-G < c && c < G) ||
             (0 < c / 4096 && c / 4096 < c % 4096 && c % 4096 < G));
    }
    Marked a{{T, V, Y, p, h, cuts + 3 * f},
             p + std::max(0, m) * NN,
             m,
             900,
             1078,
             turn};
    Block R{a, tiers, m, cur, int(turns[f] % 4096), tol};
    R.tiled = (weights != nullptr);
    if (weights && m >= 0)
      R.knots = weights + 9 * f;
    R.initialize();
    for (int n = G / 4, ib = 0, jb = 0, kb = 0; n >= 32; n /= 2) {
      int bi = ib, bj = jb, bk = kb;
      int limit = n == G / 4 ? 2 : 1, add = n == G / 4 ? 2 : 0;
      for (int i = -limit; i <= limit; i++)
        for (int j = -limit; j <= limit; j++)
          for (int k = -limit; k <= limit; k++) {
            int x = std::clamp(ib + n * (i + add), 0, G);
            int y = std::clamp(jb + n * (j + add), 0, G);
            int z = std::clamp(kb + n * (k + add), 0, G);
            if (!R.inside(x, y, z, 1))
              continue;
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

extern "C" uint64_t sweep(const i64 *T, const i64 *V, const i64 *Y,
                          const i64 *p, const i64 *h, const i64 *pos,
                          const i64 *cur, const i64 *tiers, const i64 *turns,
                          const i64 *cuts, int count, i64 tol, i64 *value) {
  return sweep_impl(T, V, Y, p, h, pos, cur, tiers, turns, cuts, count, tol,
                    value, nullptr);
}
extern "C" uint64_t sweep_linear(const i64 *T, const i64 *V, const i64 *Y,
                                 const i64 *p, const i64 *h, const i64 *pos,
                                 const i64 *cur, const i64 *tiers,
                                 const i64 *turns, const i64 *cuts, int count,
                                 i64 tol, i64 *value, const i64 *weights) {
  return sweep_impl(T, V, Y, p, h, pos, cur, tiers, turns, cuts, count, tol,
                    value, weights);
}
