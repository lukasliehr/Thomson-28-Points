/* A separate interpolation proof for the last ordinary and spline cells. */
#include <algorithm>
#include <array>
#include <cassert>
#include <climits>
#include <cstdint>
#include <cstdlib>
#include <vector>
#ifdef NDEBUG
#error Assertions required
#endif
using namespace std;
using Z = int64_t;
using I = __int128;
constexpr int D = 8192, M = 1 << 18;
constexpr Z Q = Z(1) << 36, S = Z(1) << 42, H = Z(1) << 28, L = Z(1) << 32;
constexpr Z R = 1000LL * D, den = 2 * R * R;
Z floorq(I a, I b) {
  assert(b > 0);
  I result = (a - (a < 0 ? b - 1 : 0)) / b;
  assert(-I(INT64_MAX) <= result && result <= I(INT64_MAX));
  return Z(result);
}
struct Axis {
  int type, first, last, e;
  const Z *grid, *weights;
  Z mult, derivative = 0;
  vector<Z> radial;
  void set(int sign, const Z *gram, const Z *poly, const Z *extra,
           const Z *second) {
    // The first three entries of each grid row give r, t, sqrt(1-t^2).
    // The remaining 27 entries are radial basis values rounded down.
    array<Z, 27> coef{};
    coef[0] = S;
    for (int l = 0; l < 24; ++l)
      coef[l + 1] = -gram[l];
    for (int l = 0; l < 2; ++l)
      coef[l + 25] = sign * poly[e + 378 * (l + 2 * type)] * (S / H);
    I neg = 0, pos = 0;
    for (auto c : coef) {
      neg += min(c, Z(0));
      pos += max(c, Z(0));
    }
    for (int j = 0; j < 600; ++j) {
      I s = pos;
      for (int l = 0; l < 27; ++l)
        s += I(coef[l]) * second[27 * j + l];
      assert(s <= 1000 * I(S) * Q);
      derivative = max(derivative, -floorq(-s, I(S) * Q));
    }
    radial.resize(D + 1);
    for (int i = 0; i <= D; ++i) {
      I s = neg;
      for (int l = 0; l < 27; ++l)
        s += I(coef[l]) * grid[30 * i + 3 + l];
      int j = min(7, i / 1024), a = i - 1024 * j;
      s += I(sign) * ((1024 - a) * extra[j] + a * extra[j + 1]) * (S / H) * Q /
           1024;
      radial[i] = floorq(s, S);
      assert(abs(radial[i]) <= 8 * Q);
    }
  }
};
struct Triangle {
  Axis side[3];
  Z beta[3];
  const Z *acosine;
  Z target = INT64_MAX, low = INT64_MAX;
  Z calls = 0;
  bool marked;
  Z error = 0;
  void curvature() {
    auto mm = minmax_element(beta, beta + 3);
    Z mx = *mm.second, delta = mx - *mm.first;
    Z ang = -floorq(-(marked ? 50 * mx + 160 * delta : 9 * mx + 31 * delta), H);
    for (const Axis &a : side) {
      Z turn = 0;
      if (marked) {
        turn = 3;
        if (a.type) {
          turn = 8;
          if (a.weights) {
            Z diff = 0;
            for (int j = 0; j < 8; ++j)
              diff = max(diff, abs(a.weights[j + 1] - a.weights[j]));
            turn = 1 - floorq(-7 * 8000 * I(diff), 178 * H);
          }
        }
      }
      Z w = a.type ? 178 : 340;
      error += (a.derivative + ang + turn) * w * w;
    }
    assert(error >= 0 && error < 500000000);
  }
  // The test uses only enclosing rational intervals for t, never samples
  // of the supporting-plane inequality.
  int status(const array<int, 3> &x, int n) const {
    constexpr Z W = 1 << 26;
    Z a[3], b[3];
    for (int i = 0; i < 3; ++i) {
      auto g = side[i].grid;
      a[i] = Z(I(g[30 * (x[i] + n) + 1]) * W / den);
      b[i] = Z(I(g[30 * x[i] + 1]) * W / den) + 1;
    }
    constexpr I C = I(W) * W * W;
    I upper = C + 2 * I(b[0]) * b[1] * b[2];
    I lower = C + 2 * I(a[0]) * a[1] * a[2];
    for (int i = 0; i < 3; ++i) {
      upper -= I(W) * a[i] * a[i];
      lower -= I(W) * b[i] * b[i];
    }
    auto ok = [&](I det, Z *t) {
      return (1000000 - 838 * 838) * det >=
             2 * I(838 * 838) * (W - t[0]) * (W - t[1]) * (W - t[2]);
    };
    if (10000 * upper < 441 * C || !ok(upper, b))
      return -1;
    if (10000 * lower < 324 * C)
      return 0;
    return ok(lower, a) ? 2 : 1;
  }
  Z value(const array<int, 3> &x) const {
    Z t[3], s[3], r[3], sum = 0;
    for (int i = 0; i < 3; ++i) {
      const Z *p = side[i].grid + 30 * x[i];
      r[i] = p[0];
      t[i] = p[1];
      s[i] = p[2];
      sum += side[i].radial[x[i]];
    }
    for (int i = 0; i < 3; ++i) {
      int j = (i + 1) % 3, k = (i + 2) % 3;
      I a = I(den) * t[i] - I(t[j]) * t[k];
      I b = I(s[j] + (a < 0)) * (s[k] + (a < 0));
      Z cosine = -floorq(-a * L, b);
      assert(-L < cosine && cosine < L);
      constexpr Z step = L / M;
      Z q = (L + cosine) / step, rem = (L + cosine) % step;
      assert(q * 1000 >= 4 * M && (q + 1) * 1000 <= 1996 * M);
      Z angle = (acosine[q] * (step - rem) + acosine[q + 1] * rem) / step - 200;
      assert(0 < angle && angle < 4 * Q);
      sum += floorq(I(beta[i]) * angle, H);
      if (side[i].type) {
        I numer = r[j] * r[j] + r[k] * r[k] - r[i] * r[i];
        I denom = 2 * r[j] * r[k];
        if (side[i].weights) {
          int l = min(7, x[i] / 1024), d = x[i] - l * 1024;
          auto w = side[i].weights;
          sum += floorq(-numer * (w[l] * (1024 - d) + w[l + 1] * d), denom * 4);
        } else {
          sum += floorq(-numer * side[i].mult * (r[i] - 890 * D) * (Q / 16384),
                        denom * R);
        }
      }
    }
    return sum;
  }
  // The target only influences when to stop. Every returned lower
  // bound is computed from all eight corners and the curvature loss.
  void seed() {
    array<int, 3> center{};
    for (int n = 1024; n >= 4; n /= 2) {
      auto point = center;
      int lo = n == 1024 ? 0 : -1, hi = n == 1024 ? 8 : 1;
      for (int i = lo; i <= hi; i++)
        for (int j = lo; j <= hi; j++)
          for (int k = lo; k <= hi; k++) {
            array<int, 3> y{i, j, k};
            for (int t = 0; t < 3; t++)
              y[t] = clamp(point[t] + n * y[t], side[t].first, side[t].last);
            if (marked && status(y, 0) != 2)
              continue;
            Z v = value(y);
            if (v < target) {
              center = y;
              target = v;
            }
          }
    }
  }
  void visit(const array<int, 3> &x, int n, bool safe) {
    for (int i = 0; i < 3; ++i)
      if (x[i] >= side[i].last || x[i] + n <= side[i].first)
        return;
    int state = safe ? 2 : status(x, n);
    if (state < 0)
      return;
    safe = (state == 2);
    // Even in the ordinary case begin with the nine-knot grid.
    if (n <= 1024 && state > 0) {
      ++calls;
      Z best = INT64_MAX;
      for (int i = 0; i < 8; i++) {
        array<int, 3> y;
        bool within = safe;
        for (int l = 0; l < 3; ++l) {
          y[l] = x[l] + n * ((i >> l) & 1);
          within &= side[l].first <= y[l] && y[l] <= side[l].last;
        }
        Z v = value(y);
        best = min(best, v);
        if (within)
          target = min(target, v);
      }
      Z margin = best + floorq(-I(error) * n * n * Q, 8 * R * R);
      if (n == 1 || margin >= target - Q / 2000000) {
        low = min(low, margin);
        return;
      }
    }
    assert(n > 1);
    for (int i = 0; i < 8; ++i) {
      auto y = x;
      for (int l = 0; l < 3; ++l)
        y[l] += ((i >> l) & 1) * (n / 2);
      visit(y, n / 2, safe);
    }
  }
};
extern "C" void verify(const Z *grid, const Z *second, const Z *cosine,
                       const Z *outside, const Z *domains, const Z *faces,
                       const Z *gram, const Z *h, const Z *poly, const Z *w,
                       const Z *extra, Z *out, int spline, int pieces) {
  assert(pieces == 448);
  for (int i = 0; i < 28; ++i)
    assert(-H <= h[i] && h[i] <= 0);
  for (int i = 0; i < 378 * 4; ++i)
    assert(-H <= poly[i] && poly[i] <= H);
  for (int i = 0; i < 378 * 9; ++i)
    assert(-H <= extra[i] && extra[i] <= H);
  for (int i = 0; i < 378 * 24; ++i)
    assert(-S <= gram[i] && gram[i] <= S);
  for (int e = 0; e < 378; ++e) {
    int k = domains[3 * e];
    assert(-2 <= k && k <= 3);
    if (k < 0)
      continue;
    I neg = 0;
    const Z *c = gram + 24 * e;
    for (int l = 0; l < 24; ++l)
      neg += min(Z(0), -2 * c[l]);
    I least = I(1) << 110;
    const Z *table = outside + 25 * 25 * pieces * k;
    for (int a = 0; a < 25 * pieces; ++a, table += 25) {
      I v = I(S) * table[0];
      for (int l = 0; l < 24; ++l)
        v -= 2 * I(c[l]) * table[l + 1];
      least = min(least, v);
    }
    Z price = floorq(least + neg, S);
    assert(abs(price) < 256 * Q);
    out[0] += price;
  }
  for (int f = 0; f < 52; ++f, faces += 9) {
    Triangle tri{};
    tri.acosine = cosine;
    int changed = 0;
    for (int i = 0; i < 3; ++i) {
      int e = faces[3 + 2 * i];
      int sign = faces[4 + 2 * i];
      Axis &a = tri.side[i];
      a.e = e;
      a.type = -1 - domains[3 * e];
      assert(a.type == 0 || a.type == 1);
      changed += a.type;
      a.first = domains[3 * e + 1];
      a.last = domains[3 * e + 2];
      assert(0 <= a.first && a.first < a.last && a.last <= D);
      a.grid = grid + 30 * (D + 1) * a.type;
      a.set(sign, gram + 24 * e, poly, extra + 9 * e,
            second + 27 * 600 * a.type);
      tri.beta[i] = -h[faces[i]];
      if (a.type && spline) {
        a.weights = w + 9 * e;
        for (int l = 0; l <= 8; ++l) {
          assert(0 <= a.weights[l] && a.weights[l] <= H / 4);
          if (l)
            assert(8000 * abs(a.weights[l] - a.weights[l - 1]) <= 12 * 178 * H);
        }
      } else if (a.type) {
        a.mult = w[e];
        assert(a.mult >= 0 && a.mult <= 16384);
      }
    }
    auto mm = minmax_element(tri.beta, tri.beta + 3);
    assert(10 * (*mm.second - *mm.first) <= 3 * H);
    assert(changed <= 1);
    tri.marked = changed;
    tri.curvature();
    tri.seed();
    tri.visit({0, 0, 0}, D, !changed);
    assert(tri.low != INT64_MAX && abs(tri.low) < 64 * Q);
    out[1] += tri.low;
    out[2] += tri.calls;
  }
}
