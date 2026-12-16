/* Floating point search only. C++ L-BFGS follows sieve/engine/search.cpp.
   Simultaneously optimize the minimum bound over a set of marks on T. */
#include <algorithm>
#include <array>
#include <cmath>
#include <random>
#include <vector>
#include <cstdio>
#include <cstdlib>
#include <memory>
#include <cstring>
using namespace std;
#ifndef DEPTH
#define DEPTH 15
#endif
#ifndef RANK
#define RANK 16
#endif
static constexpr int N = 28, P = 378, d = DEPTH, r = RANK, L = N * d * r,
                     hd = L, td = L + N, Q = L + N + 4 * P;
static constexpr double scl = 0.11, hs = 0.32, ts = 0.7;
constexpr double initLegendre[] = {
    .58828, .50365, .41792, .33368, .2533,  .17895, .11264, .05614,
    .001,   .001,   .02823, .03501, .03251, .02413, .01333, .001,
    .001,   .001,   .001,   .001,   .001,   .001,   .001,   .001};
struct alignas(64) Vec {
  double v[Q];
  double &at(int i, int l, int k) { return v[(i * d + l) * r + k]; }
  double dot(const Vec &z) const {
    double y = 0;
    for (int j = 0; j < Q; ++j)
      y += v[j] * z.v[j];
    return y;
  }
  void add(double c, const Vec &z) {
    for (int j = 0; j < Q; ++j)
      v[j] += c * z.v[j];
  }
  void scale(double c) {
    for (double &y : v)
      y *= c;
  }
  void diff(const Vec &a, const Vec &b) {
    for (int j = 0; j < Q; ++j)
      v[j] = a.v[j] - b.v[j];
  }
};
template <int n> struct Grid {
  double a[d + 1][n], v[n], b[n];
  void fill(double lo, double hi) {
    for (int j = 0; j < n; ++j) {
      double x = lo + (hi - lo) * j / (n - 1), t = 1 - x * x / 2;
      v[j] = x - .725;
      b[j] = 6 * v[j] * v[j];
      a[0][j] = 1 / x;
      a[1][j] = t;
      for (int l = 2; l <= d; ++l)
        a[l][j] = ((2 * l - 1) * t * a[l - 1][j] -
                   (l - 1) * (l == 2 ? 1 : a[l - 2][j])) /
                  l;
    }
  }
};
template <int n, int nb> struct Tables {
  static constexpr int w = n * n * n;
  Grid<nb> grid[4];
  Grid<n> sh, lg;
  double h[2][4][w];
  Tables() {
    for (int k = 0; k < 4; k++) {
      double lo = k == 0 ? 1.16 : k == 1 ? .97 : .903;
#ifdef SECOND
      double v =
          k == 0 ? -1 : 2 * k * .595 * .595 / (1 + (k - 1) * .842078) - 1;
#else
      double v = k == 0 ? -1
                 : k == 1
                     ? -1
                     : (2 * (k - 1) * .595 * .595 / (1 + (k - 2) * .8432) - 1);
#endif
      grid[k].fill(lo, sqrt(2 - 2 * v));
    }
    sh.fill(.56, .90);
    lg.fill(.90, 1.078);
    for (int m = 0; m < 2; m++)
      for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
          for (int k = 0; k < n; ++k) {
            int p = (i * n + j) * n + k;
            double x[3] = {(m ? lg : sh).a[1][i], sh.a[1][j], sh.a[1][k]};
            for (int t = 0; t < 3; t++) {
              double a = x[t], b = x[(t + 1) % 3], c = x[(t + 2) % 3];
              h[m][t][p] = acos(clamp(
                  (a - b * c) / sqrt((1 - b * b) * (1 - c * c)), -1., 1.));
            }
            h[m][3][p] = 0;
            if (m) {
              double D = 1 + 2 * x[0] * x[1] * x[2] - x[0] * x[0] -
                         x[1] * x[1] - x[2] * x[2];
              double a = lg.v[i] + .725, b = sh.v[j] + .725, c = sh.v[k] + .725;
              h[m][3][p] =
                  D * (1 - .838 * .838) >=
                          .838 * .838 * 2 * (1 - x[0]) * (1 - x[1]) * (1 - x[2])
                      ? -.25 * (a - .89) * (b * b + c * c - a * a) / (2 * b * c)
                      : 100.;
            }
          }
  }
};
struct Fit {
  struct Face {
    int v[3], e[3], sg[3], mark, parent;
  };
  vector<Face> face;
  int grade[P];
  bool active[P];
  vector<int> marks;
  double margin[P], common;
#ifdef SECOND
  vector<int> changed[P];
  double diff[P][d], turn = .25;
#endif
  void init(const int *idx) {
    int ij[N][N], cnt[P] = {}, n = 0;
    face.clear();
    marks.clear();
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, n++) {
        ij[i][j] = n;
        grade[n] = idx[n];
        active[n] = idx[n] == 5;
        if (active[n])
          marks.push_back(n);
      }
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++)
        if (grade[ij[i][j]] >= 4)
          for (int k = j + 1; k < N; k++)
            if (grade[ij[i][k]] >= 4 && grade[ij[j][k]] >= 4) {
              Face f = {{i, j, k}, {ij[j][k], ij[i][k], ij[i][j]}, {}, -1, -1};
              for (int l = 0; l < 3; l++)
                f.sg[l] = (cnt[f.e[l]]++ ? -1 : 1);
              face.push_back(f);
            }
    for (int q = 0; q < 52; q++)
      for (int l = 0; l < 3; l++)
        if (active[face[q].e[l]]) {
          Face f = face[q];
          swap(f.v[0], f.v[l]);
          swap(f.e[0], f.e[l]);
          swap(f.sg[0], f.sg[l]);
          f.mark = f.e[0];
          f.parent = q;
          face.push_back(f);
        }
#ifdef SECOND
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++)
        ij[j][i] = ij[i][j];
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++) {
        int e = ij[i][j];
        if (grade[e] >= 4)
          continue;
        for (int k = 0; k < N; k++)
          if (k != i && k != j && grade[ij[i][k]] >= 4 &&
              grade[ij[j][k]] >= 4) {
            for (int s : {ij[i][k], ij[j][k]})
              if (active[s])
                changed[e].push_back(s);
          }
      }
#endif
  }
  template <int n, int nb>
  double run(const Vec &x, Vec *g, double t, double tmark) {
    static const auto data = make_unique<Tables<n, nb>>();
    auto &T = *data;
    Vec w = x;
    double cost = 310.491543;
    for (int i = 0; i < N; i++)
      for (int l = 0; l < d; l++)
        w.at(i, l, 0) *= scl;
    for (int i = 0; i < L; i++)
      cost += w.v[i] * w.v[i];
    for (int i = 0; i < N; i++)
      cost -= 2 * M_PI * hs * x.v[hd + i];
    if (g) {
      for (int i = 0; i < L; i++)
        g->v[i] = 2 * w.v[i];
      for (int i = 0; i < N; i++)
        g->v[hd + i] = -2 * M_PI * hs;
      fill(g->v + td, g->v + Q, 0.);
    }
    struct Seg {
      double f[2][n], grad[2][n];
    };
    Seg row[P];
#ifdef SECOND
    for (int e : marks)
      margin[e] = 0;
#endif
    int a = 0;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, a++) {
        double z[d];
        for (int l = 0; l < d; l++) {
          double v = 0;
          for (int k = 0; k < r; k++)
            v += w.at(i, l, k) * w.at(j, l, k);
          z[l] = v;
        }
        if (grade[a] >= 4) {
          for (int m = 0; m <= int(active[a]); m++) {
            auto &seg = m ? T.lg : T.sh;
            for (int k = 0; k < n; k++) {
              row[a].f[m][k] = .5 * seg.a[0][k];
              row[a].grad[m][k] = 0;
            }
            for (int l = 0; l < d; l++)
              for (int k = 0; k < n; k++)
                row[a].f[m][k] -= z[l] * seg.a[l + 1][k];
          }
          continue;
        }
#ifdef SECOND
        double adj = 0;
        for (int q = 0; q <= int(!changed[a].empty()); q++) {
          auto &b = T.grid[grade[a] - q].a;
#else
        auto &b = T.grid[grade[a]].a;
#endif
          double y[nb];
          copy(b[0], b[0] + nb, y);
          for (int l = 0; l < d; l++)
            for (int k = 0; k < nb; k++)
              y[k] -= 2 * z[l] * b[l + 1][k];
          double v = 1e10;
          for (int k = 0; k < nb; k++)
            v = min(v, y[k]);
#ifdef SECOND
          if (!q)
            cost -= v;
#else
        cost -= v;
#endif
          if (g) {
            double s = 0.;
            for (int k = 0; k < nb; k++) {
              y[k] = exp(max(-39., (v - y[k]) / t));
              s += y[k];
            }
#ifdef SECOND
            v -= t * log(s);
            if (!q)
              cost += t * log(s);
#else
          cost += t * log(s);
#endif
            for (int l = 0; l < d; l++) {
              double p = 0;
              for (int k = 0; k < nb; k++)
                p += b[l + 1][k] * y[k];
              p *= 2 / s;
#ifdef SECOND
              if (q) {
                diff[a][l] += p;
                continue;
              }
              diff[a][l] = -p;
#endif
              for (int k = 0; k < r; k++) {
                g->at(i, l, k) += p * w.at(j, l, k);
                g->at(j, l, k) += p * w.at(i, l, k);
              }
            }
          }
#ifdef SECOND
          if (q) {
            for (int e : changed[a])
              margin[e] += v - adj;
          } else
            adj = v;
        }
#endif
      }
    struct R {
      double price, g[3][n], angle[3], wt;
    };
    R st[208];
#ifndef SECOND
    for (int e : marks)
      margin[e] = 0;
#endif
    int q = 0;
    constexpr int W = n * n * n;
    static thread_local double tmp[W];
    for (auto &f : face) {
      int m = f.mark >= 0;
      const auto &h = T.h[m];
      double c[3][n], b[3];
      for (int l = 0; l < 3; l++) {
        int j = l ? 0 : m, e = f.e[l], u = td + 2 * j * P + e;
        auto &seg = j ? T.lg : T.sh;
        b[l] = hs * x.v[hd + f.v[l]];
        for (int k = 0; k < n; k++)
          c[l][k] = row[e].f[j][k] +
                    ts * f.sg[l] * (seg.v[k] * x.v[u] + seg.b[k] * x.v[u + P]);
      }
      double v = 1e10;
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
          int x0 = (i * n + j) * n;
          for (int k = 0; k < n; ++k) {
            int z = x0 + k;
#ifdef SECOND
            double extra = h[3][z];
            tmp[z] = c[0][i] + c[1][j] + c[2][k] +
                     (extra > 50 ? extra : 4 * turn * extra) - h[0][z] * b[0] -
                     h[1][z] * b[1] - h[2][z] * b[2];
#else
            tmp[z] = c[0][i] + c[1][j] + c[2][k] + h[3][z] - h[0][z] * b[0] -
                     h[1][z] * b[1] - h[2][z] * b[2];
#endif
            v = min(v, tmp[z]);
          }
        }
      R &out = st[q++];
      if (g) {
        double s = 0, u = 0, y = 0, z = 0;
        for (int p = 0; p < W; p++) {
          double v1 = exp(max(-40., (v - tmp[p]) / t));
          tmp[p] = v1;
          s += v1;
          u += h[0][p] * v1;
          y += h[1][p] * v1;
          z += h[2][p] * v1;
        }
        out.angle[0] = u / s;
        out.angle[1] = y / s;
        out.angle[2] = z / s;
        memset(out.g, 0, sizeof(out.g));
        for (int i = 0; i < n; i++)
          for (int j = 0; j < n; j++) {
            double u = 0;
            for (int k = 0; k < n; k++) {
              double a = tmp[(i * n + j) * n + k] / s;
              u += a;
              out.g[2][k] += a;
            }
            out.g[0][i] += u;
            out.g[1][j] += u;
          }
        v -= t * log(s);
      }
      out.price = v;
      out.wt = 1.;
      if (m)
        margin[f.mark] += v - st[f.parent].price;
      else
        cost -= v;
    }
    common = -cost;
    double best = 1e10;
    for (int e : marks) {
      best = min(best, margin[e]);
    }
    cost -= best;
    if (!g)
      return cost;
    double s = 0, prob[P];
    for (int e : marks)
      s += prob[e] = exp(max(-40., (best - margin[e]) / tmark));
    cost += tmark * log(s);
    for (int j = 52; j < q; j++)
      st[face[j].parent].wt -= st[j].wt = prob[face[j].mark] / s;
    for (int j = 0; j < q; j++) {
      auto &f = face[j];
      auto &o = st[j];
      for (int l = 0; l < 3; l++) {
        int m = l == 0 && f.mark >= 0, e = f.e[l], u = td + 2 * m * P + e;
        auto &seg = m ? T.lg : T.sh;
        g->v[hd + f.v[l]] += hs * o.angle[l] * o.wt;
        double m1 = 0, m2 = 0;
        for (int k = 0; k < n; k++) {
          double v = o.wt * o.g[l][k];
          m1 += v * seg.v[k];
          m2 += v * seg.b[k];
          row[e].grad[m][k] += v;
        }
        g->v[u] -= ts * f.sg[l] * m1;
        g->v[u + P] -= ts * f.sg[l] * m2;
      }
    }
    a = 0;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, a++)
        if (grade[a] >= 4) {
          for (int m = 0; m <= int(active[a]); m++) {
            auto &seg = m ? T.lg : T.sh;
            for (int l = 0; l < d; l++) {
              double p = 0;
              for (int k = 0; k < n; k++)
                p += row[a].grad[m][k] * seg.a[l + 1][k];
              for (int k = 0; k < r; k++) {
                g->at(i, l, k) += p * w.at(j, l, k);
                g->at(j, l, k) += p * w.at(i, l, k);
              }
            }
          }
#ifdef SECOND
        } else if (!changed[a].empty()) {
          double wt = 0;
          for (int e : changed[a])
            wt += prob[e] / s;
          for (int l = 0; l < d; l++) {
            double p = diff[a][l] * wt;
            for (int k = 0; k < r; k++) {
              g->at(i, l, k) += p * w.at(j, l, k);
              g->at(j, l, k) += p * w.at(i, l, k);
            }
          }
#endif
        }
    for (int i = 0; i < N; i++)
      for (int l = 0; l < d; l++)
        g->at(i, l, 0) *= scl;
    return cost;
  }
  static constexpr int mm = 7;
  Vec DX[mm], DG[mm];
  int evals = 0;
  template <int n, int nb>
  double minimize(Vec &x, double tau, double tau2, int steps, double tol) {
    double alpha[mm], rho[mm];
    Vec g, ng, dir, trial;
    double f = run<n, nb>(x, &g, tau, tau2), gscale = .1;
    int count = 0;
    for (int iter = 0; iter < steps; iter++) {
      dir = g;
      dir.scale(-1);
      for (int i = count - 1; i >= max(0, count - mm); --i) {
        int k = i % mm;
        alpha[k] = rho[k] * DX[k].dot(dir);
        dir.add(-alpha[k], DG[k]);
      }
      dir.scale(gscale);
      for (int i = max(0, count - mm); i < count; ++i) {
        int k = i % mm;
        double beta = rho[k] * DG[k].dot(dir);
        dir.add(alpha[k] - beta, DX[k]);
      }
      double step = 1, fnew = 0, dot = g.dot(dir);
      if (dot > -1e-16)
        break;
      for (;;) {
        trial = x;
        trial.add(step, dir);
        fnew = run<n, nb>(trial, &ng, tau, tau2);
        ++evals;
        if (fnew <= f + 1.e-4 * dot * step)
          break;
        double next = -.5 * dot * step * step / (fnew - f - dot * step);
        step = clamp(next, .1 * step, .5 * step);
        if (step < 1e-12)
          return f;
      }
      int k = count % mm;
      DX[k].diff(trial, x);
      DG[k].diff(ng, g);
      double prod = DX[k].dot(DG[k]);
      if (prod > 1e-16) {
        rho[k] = 1 / prod;
        gscale = prod / DG[k].dot(DG[k]);
        ++count;
      } else
        count = 0;
      f = fnew;
      g = ng;
      x = trial;
      if (f < -tol)
        break;
    }
    return f;
  }
};
#ifdef SECOND
extern "C" int propose(const int *idx, double *data, double *margin, int warm,
                       int phase, int turn) {
#else
extern "C" int propose(const int *idx, double *data, double *margin, int warm,
                       int phase) {
#endif
  auto fit = make_unique<Fit>();
  Fit &A = *fit;
  A.init(idx);
  Vec x{};
  if (warm)
    copy(data, data + Q, x.v);
  else {
    mt19937 gen(42);
    normal_distribution<double> z;
    for (int i = 0; i < N; i++) {
      for (int l = 0; l < d; l++)
        for (int k = 0; k < r; k++)
          x.at(i, l, k) = k ? .0075 * z(gen) : initLegendre[l] / scl;
      x.v[hd + i] = -.02 / hs;
    }
  }
#ifdef SECOND
  A.turn = turn * .25;
  if (phase == 0) {
    A.minimize<6, 64>(x, .00008, .001, 295, .035);
    A.minimize<8, 88>(x, .000018, .00040, 375, .018);
  } else if (phase == 1) {
    A.minimize<11, 120>(x, .000005, .00018, 400, .008);
  } else if (phase == 2) {
    A.minimize<14, 152>(x, .0000012, .000060, 420, .0035);
  } else if (phase == 3) {
    A.minimize<18, 220>(x, .00000028, .000019, 410, .0015);
  } else if (phase == 4) {
    A.minimize<24, 352>(x, .00000008, .000006, 360, .0009);
  } else if (phase == 5) {
    A.minimize<8, 88>(x, .000018, .00040, 115, .018);
    A.minimize<11, 120>(x, .000005, .00018, 120, .008);
  } else if (phase == 6) {
    A.minimize<14, 152>(x, .0000012, .000060, 175, .004);
  } else if (phase == 7) {
    A.minimize<18, 220>(x, .00000028, .000019, 200, .0019);
  } else if (phase == 8) {
    A.minimize<24, 352>(x, .00000008, .000006, 175, .00135);
  } else if (phase == 9) {
    A.minimize<11, 120>(x, .000005, .00018, 25, .010);
  }
#else
  if (phase == 0) {
    A.minimize<5, 48>(x, .00012, .003, 140, .06);
    A.minimize<8, 64>(x, .00003, .001, 225, .019);
  } else if (phase == 1) {
    A.minimize<10, 96>(x, .000008, .0003, 290, .008);
  } else if (phase == 2) {
    A.minimize<14, 136>(x, .000002, .00010, 280, .004);
  } else if (phase == 3) {
    A.minimize<18, 208>(x, .0000004, .000025, 320, .002);
  } else if (phase == 4) {
    A.minimize<24, 288>(x, .00000012, .000008, 440, .00085);
  }
#endif
#ifdef SECOND
  if (phase < 2 || phase == 5 || phase == 6 || phase == 9)
    A.run<32, 640>(x, nullptr, 0., 0.);
#else
  if (phase < 2)
    A.run<32, 640>(x, nullptr, 0., 0.);
#endif
  else
    A.run<48, 1120>(x, nullptr, 0., 0.);
  copy(x.v, x.v + Q, data);
  for (int e : A.marks)
    margin[e] = A.common + A.margin[e];
  return A.evals;
}
