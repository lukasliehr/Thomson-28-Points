/* Integer interpolation of three angular terms. The caller supplies
 lower univariate tables and a lower table for acos. */
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <limits>
#include <stdexcept>
using i64 = int64_t;
using wide = __int128;
constexpr int G = 2048, M = 65536;
constexpr i64 S = 1LL << 28, L = 1LL << 30;
static_assert(L % M == 0);
#ifdef NDEBUG
#error Keep assertions enabled.
#endif
struct Bounds {
  const i64 *T, *V, *Y, *p, *h, *box;
  const i64 den = 2LL * 1000000 * G * G;
  int width = 870;
  i64 price = 0;
  bool paid(int i) const {
    return (width-560)*i > (815-560)*G;
  }
  i64 tol, best = INT64_MAX, bottom = INT64_MAX;
  uint64_t leaves = 0;
  i64 angle(int i, int j, int k, i64 h) const {
    wide a = wide(T[i]) * den - wide(T[j]) * T[k];
    if (h < 0) a = -a;
    wide b = wide(V[j] + (a < 0)) * (V[k] + (a < 0));
    // Upper directed division, C++ truncates towards zero.
    wide c = (L * a + (a > 0 ? b - 1 : 0)) / b;
    assert(c >= -L && c < L);
    i64 x = i64(c) + L, span = L / M;
    i64 l = x / span, w = x % span;
    // |acos''|<1600 on [-.996,.996].
    assert(1000 * std::abs(l - M) <= 996 * M &&
           1000 * std::abs(l + 1 - M) <= 996 * M);
    return std::abs(h) * ((Y[l] * (span - w) + Y[l + 1] * w) / span - 13);
  }
  i64 point(int i, int j, int k) const {
    i64 total = S * (p[i] + p[G + 1 + j] + p[2 * (G + 1) + k]);
    return total + angle(i, j, k, h[0]) + angle(j, k, i, h[1]) +
           angle(k, i, j, h[2]);
  }
  // Every child shares corners with its siblings. Reuse 27 lattice points.
  void visit(int i, int j, int k, int n, const i64 *corner=nullptr) {
    if (i + n <= box[0] || i >= box[1] || j + n <= box[2] || j >= box[3] ||
        k + n <= box[4] || k >= box[5]) return;
    i64 grid[27],m=INT64_MAX;
    for(int u=0;u<=1;++u)
      for(int v=0;v<=1;++v)
        for(int w=0;w<=1;++w) {
          int x=i+u*n,y=j+v*n,z=k+w*n;
          int ix=9*u+3*v+w;
          i64 a=corner ? corner[ix] : point(x,y,z);
          grid[2*ix]=a;
          if(x>=box[0] && x<=box[1] && y>=box[2] && y<=box[3] &&
             z>=box[4] && z<=box[5]) best=std::min(best,a+price*(paid(x)+paid(y)+paid(z)));
          m=std::min(m,a);
        }
    i64 denom = 8LL * 1000000 * G * G;
    i64 penalty = i64(
        (wide(3) * (width<=870 ? 30 : 36) * (width-560) * (width-560) * S * S * n * n + denom - 1) /
        denom);
    i64 low = m - penalty + price * (paid(i) + paid(j) + paid(k));
    if (n == 1 || low >= best - tol) {
      bottom = std::min(bottom, low);
      ++leaves;
      return;
    }
    const int hstep=n/2;
    for(int a=0;a<3;++a)
      for(int b=0;b<3;++b)
        for(int c=0;c<3;++c)
          if((a|b|c)&1)
            grid[9*a+3*b+c]=point(i+a*hstep,j+b*hstep,k+c*hstep);
    for(int a=0;a<2;++a)
      for(int b=0;b<2;++b)
        for(int c=0;c<2;++c)
          visit(i+a*hstep,j+b*hstep,k+c*hstep,hstep,&grid[9*a+3*b+c]);
  }
};
extern "C" i64 lower(const i64 *T, const i64 *V, const i64 *Y, const i64 *p,
                     const i64 *h, const i64 *box, i64 tol, uint64_t *leaves,
                     int index, int kprice) {
  Bounds q{T, V, Y, p, h, box};
  assert(index >= 815 && index <= 920);
  q.width = index;
  assert(0 <= kprice && kprice <= 300);
  q.price = i64(wide(kprice)*S*S / 20000);
  q.tol = tol;
  assert(tol > 0 && tol <= S * S);
  for (int i = 0; i < 3; i++) {
    assert(-S <= h[i] && h[i] <= S);
    assert(0 <= box[2 * i] && box[2 * i] < box[2 * i + 1] &&
           box[2 * i + 1] <= G);
  }
  for (int i = 0; i < 3 * (G + 1); i++)
    assert(-8 * S <= p[i] && p[i] <= 8 * S);
  for (int n = G / 4, ib = 0, jb = 0, kb = 0; n >= 1; n /= 2) {
    int bi = ib, bj = jb, bk = kb;
    for (int i = -2; i <= 2; ++i)
      for (int j = -2; j <= 2; ++j)
        for (int k = -2; k <= 2; ++k) {
          int a = std::clamp(ib + n * (i + (n == G / 4 ? 2 : 0)), int(box[0]),
                             int(box[1]));
          int b = std::clamp(jb + n * (j + (n == G / 4 ? 2 : 0)), int(box[2]),
                             int(box[3]));
          int c = std::clamp(kb + n * (k + (n == G / 4 ? 2 : 0)), int(box[4]),
                             int(box[5]));
          i64 v = q.point(a, b, c) + q.price*(q.paid(a)+q.paid(b)+q.paid(c));
          if (v < q.best) {
            q.best = v;
            bi = a;
            bj = b;
            bk = c;
          }
        }
    ib = bi;
    jb = bj;
    kb = bk;
  }
  q.visit(0, 0, 0, G);
  assert(q.leaves && q.bottom != INT64_MAX);
  *leaves = q.leaves;
  return q.bottom;
}
