/*
   Floating point oracle. Only the integer replay can exclude a cell.
*/
#include <algorithm>
#include <array>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <omp.h>
#include <random>
#include <string>
#include <vector>
using namespace std;
#ifndef DEPTH
#define DEPTH 8
#endif
#ifndef RANK
#define RANK 8
#endif
static constexpr int N = 28, d = DEPTH, r = RANK, L = N * d * r,
                     P = N * (N - 1) / 2;
constexpr double U = 310.491543;
constexpr double initLegendre[] = {
    .58644, .50095, .41449, .329314, .247817, .172218, .10517, .04926, .001,
    .001,   .0221,  .023,   .0171,   .01,     .004,    .001,   .001};
constexpr int MAXG = 192;
struct alignas(64) Grid {
  double h[d + 1][MAXG];
  void fill(double lo, double hi, int n) {
    for (int j = 0; j < n; ++j) {
      double t = lo + (hi - lo) * j / (n - 1);
      h[0][j] = 1 / sqrt(2 - 2 * t);
      h[1][j] = t;
      for (int l = 2; l <= d; ++l)
        h[l][j] = ((2 * l - 1) * t * h[l - 1][j] -
                   (l - 1) * (l == 2 ? 1 : h[l - 2][j])) /
                  l;
    }
  }
};
struct alignas(64) Vec {
  double v[L];
  double &at(int i, int l, int k) { return v[(i * d + l) * r + k]; }
  double *p() { return v; }
  const double *p() const { return v; }
  double dot(const Vec &z) const {
    double y = 0;
    auto a = p(), b = z.p();
    for (int j = 0; j < L; ++j)
      y += a[j] * b[j];
    return y;
  }
  void add(double c, const Vec &z) {
    auto a = p();
    auto b = z.p();
    for (int i = 0; i < L; ++i)
      a[i] += c * b[i];
  }
  void scale(double c) {
    auto a = p();
    for (int i = 0; i < L; ++i)
      a[i] *= c;
  }
  void diff(const Vec &a, const Vec &b) {
    for (int i = 0; i < L; ++i)
      p()[i] = a.p()[i] - b.p()[i];
  }
};

template <int n>
inline double eval(const Grid &g, const double *z, double tau,
                   double *gradient) {
  alignas(64) double scores[n];
  for (int j = 0; j < n; ++j)
    scores[j] = g.h[0][j];
  for (int l = 0; l < d; ++l)
    for (int j = 0; j < n; ++j)
      scores[j] -= 2 * z[l] * g.h[l + 1][j];
  double m = 1e20;
  for (int j = 0; j < n; ++j)
    m = min(m, scores[j]);
  if (!gradient)
    return m;
  double total = 0;
  for (int j = 0; j < n; ++j) {
    // Limit exp() calls in the line search. Smooth minimum is a search
    // heuristic.
    double a = (m - scores[j]) / tau;
    scores[j] = exp(max(-39., a));
    total += scores[j];
  }
  for (int l = 0; l < d; ++l) {
    double t = 0.;
    for (int j = 0; j < n; ++j)
      t += scores[j] * g.h[l + 1][j];
    gradient[l] = 2 * t / total;
  }
  return m - tau * log(total);
}
struct Oracle {
  int pair[N][N];
#ifdef SHARE
  Grid grid[5][3];
#else
#ifdef ONE_DIAGONAL
  Grid grid[6];
#else
  Grid grid[5];
#endif
#endif
  double sc;
  double sep,contact,gap,longside;

  void init(const unsigned char *typ, int n) {
    int w = 0;
    for (int i = 0; i < N; ++i)
      for (int j = i + 1; j < N; ++j)
        pair[i][j] = typ[w++];
#ifdef ONE_DIAGONAL
    grid[5].fill(1 - 1.078 * 1.078 / 2, longside, n);
#endif
    for (int k = 0; k < 5; ++k) {
      double t = k == 4   ? longside
                 : k == 0 ? -1
                          : 2 * k * longside * longside / (1 + (k - 1) * sep) - 1;
      double v = k == 4 ? sep : k == 0 ? gap : contact;
#ifdef SHARE
#ifdef PRIMAL
      grid[k][0].fill(t, v, n);
      if (k == 4)
        grid[k][1].fill(.4112, .595, n);
      else
        for (int m = 1; m <= min(k, 2); m++) {
          double l = 2 * k * .595 - m * (.595 - .4112);
          double lo = l * l / (2 * k * (1 + (k - 1) * .83122)) - 1;
          if (k > m)
            lo = max(
                lo, 2 * (k - m) * longside * longside / (1 + (k - m - 1) * .83122) - 1);
          grid[k][m].fill(lo, k == m ? .3728 : .595, n);
        }
#else
      grid[k][0].fill(t, v, n);
      if (k == 4)
        grid[k][1].fill(.4112, .595, n);
      else
        for (int m = 1; m <= 2 && k >= 1; m++) {
          double l = 2 * k * .595 - m * (.595 - .4112);
          double lo = l * l / (2 * k * (1 + (k - 1) * .83122)) - 1;
          if (k > m)
            lo = max(
                lo, 2 * (k - m) * longside * longside / (1 + (k - m - 1) * .83122) - 1);
          grid[k][m].fill(lo, k <= m ? .3728 : .595, n);
        }
#endif
#else
      grid[k].fill(t, v, n);
#endif
    }
  }
  template <int n> double run(const Vec &x, Vec *g, double tau) {
    Vec w = x;
    for (int i = 0; i < N; ++i)
      for (int l = 0; l < d; ++l)
        w.at(i, l, 0) *= sc;
    double cost = w.dot(w) + U;
    if (g) {
      *g = w;
      g->scale(2);
    }
    for (int i = 0; i < N; ++i) {
      for (int j = i + 1; j < N; ++j) {
        double z[d], b[d];
        for (int l = 0; l < d; ++l) {
          double v = 0;
          for (int a = 0; a < r; ++a)
            v += w.at(i, l, a) * w.at(j, l, a);
          z[l] = v;
        }
#ifdef SHARE
#ifdef PRIMAL
        int k = pair[i][j];
        constexpr double p = SHARE;
        double B[3][d];
        double lp[3] = {1., 0., 0.};
        int s = k == 4 ? 1 : min(2, k);
        if (k == 4) {
          lp[0] = 1 - p;
          lp[1] = p;
        } else if (k) {
          lp[2] = k * (k - 1) * 2 * p * p;
          lp[1] = k * 2 * p - 2 * lp[2];
          lp[0] = 1 - lp[1] - lp[2];
        }
        for (int u = 0; u <= s; u++)
          cost -= lp[u] * eval<n>(grid[k][u], z, tau, B[u]);
        for (int l = 0; l < d; l++) {
          b[l] = 0;
          for (int u = 0; u <= s; u++)
            b[l] += lp[u] * B[u][l];
        }
#else
        int k = pair[i][j];
        constexpr double p = SHARE;
        double B[3][d];
        double lp[3] = {1., 0., 0.};
        int s = k == 4 ? 1 : (k > 0 ? 2 : 0);
        if (k == 4) {
          lp[0] = 1 - p;
          lp[1] = p;
        } else if (k) {
          lp[2] = (k == 2 ? 2 : 1) * p * p;
          lp[1] = k * 2 * p - (k == 2 ? 6 : 2) * p * p;
          lp[0] = 1 - lp[1] - lp[2];
        }
        for (int u = 0; u <= s; u++)
          cost -= lp[u] * eval<n>(grid[k][u], z, tau, B[u]);
        for (int l = 0; l < d; l++) {
          b[l] = 0;
          for (int u = 0; u <= s; u++)
            b[l] += lp[u] * B[u][l];
        }
#endif
#else
        cost -= eval<n>(grid[pair[i][j]], z, tau, g ? b : nullptr);
#endif
        if (g)
          for (int l = 0; l < d; ++l) {
            for (int a = 0; a < r; ++a) {
              g->at(i, l, a) += b[l] * w.at(j, l, a);
              g->at(j, l, a) += b[l] * w.at(i, l, a);
            }
          }
      }
    }
    if (g)
      for (int i = 0; i < N; ++i)
        for (int l = 0; l < d; ++l)
          g->at(i, l, 0) *= sc;
    return cost;
  }
  static constexpr int mm = 6;
  Vec DX[mm], DG[mm];
  int evals = 0;
  template <int n> double minimize(Vec &x, double tau, int steps, double tol) {
    double alpha[mm], rho[mm];
    Vec g, ng, dir, trial;
    double f = run<n>(x, &g, tau), gscale = 0.1;
    int count = 0;
    for (int iter = 0; iter < steps; ++iter) {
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
        fnew = run<n>(trial, &ng, tau);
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

int main(int argc, char **argv) {
  if (argc != 13)
    return 1;
  int budget = atoi(argv[1]);
  double scale = atof(argv[2]), randscale = atof(argv[3]), tol = atof(argv[4]);
  int jobs = atoi(argv[5]);
  int workers = atoi(argv[6]);
  if (!freopen(argv[7], "rb", stdin))
    return 2;
  FILE *out = fopen(argv[8], "wb");
  if (!out)
    return 3;
  mt19937 gen(42);
  normal_distribution<double> z;
  Vec init;
  for (int i = 0; i < N; ++i)
    for (int l = 0; l < d; ++l)
      for (int k = 0; k < r; ++k)
        init.at(i, l, k) = k ? z(gen) * randscale : initLegendre[l] / scale;
  auto start = chrono::steady_clock::now();
  vector<unsigned char> data(jobs * P);
  size_t ns = fread(data.data(), P, jobs, stdin);
  if (int(ns) != jobs)
    return 4;
  for (auto u : data)
#ifdef ONE_DIAGONAL
    if (u > 5)
#else
    if (u > 4)
#endif
      return 5;
  constexpr int batch = 512;
  vector<int32_t> result(batch * L);
  for (int base = 0; base < jobs; base += batch) {
    int m = min(jobs - base, batch);
#pragma omp parallel for num_threads(workers) schedule(dynamic, 2)
    for (int job = 0; job < m; ++job) {
      auto typ = data.data() + P * (job + base);
      Oracle A;
      A.sc = scale;
      A.sep=atof(argv[9]); A.contact=atof(argv[10]); A.gap=atof(argv[11]); A.longside=atof(argv[12]);
      Vec x = init;
      A.init(typ, 24);
      auto f = A.minimize<24>(x, .001, budget / 4, tol);
      if (f >= -tol) {
        A.init(typ, 32);
        auto h = A.minimize<32>(x, .00012, budget / 4, tol);
        if (h >= -tol) {
          A.init(typ, 48);
          auto z = A.minimize<48>(x, .000018, budget / 4, tol);
          if (z >= -tol) {
            A.init(typ, 80);
            A.minimize<80>(x, .000003, budget / 4, tol);
          }
        }
      }
      for (int i = 0; i < N; ++i)
        for (int l = 0; l < d; ++l)
          x.at(i, l, 0) *= scale;
      for (int i = 0; i < L; ++i) {
        double v = x.p()[i];
#ifdef SHARE
        result[job * L + i] = int32_t(nearbyint(65536 * clamp(v, -3., 3.)));
#else
        result[job * L + i] = int32_t(nearbyint(131072 * clamp(v, -3., 3.)));
#endif
      }
    }
    if (fwrite(result.data(), sizeof(int32_t) * L, m, out) != size_t(m))
      return 5;
  }
  if (fclose(out))
    return 6;
  double all =
      chrono::duration<double>(chrono::steady_clock::now() - start).count();
  fprintf(stderr, "%.4fs %.4fms/pass %d jobs x%d\n", all, all * 1.e3 / jobs,
          jobs, workers);
}
