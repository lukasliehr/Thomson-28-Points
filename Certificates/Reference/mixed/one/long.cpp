#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstring>
#include <vector>
using namespace std;
constexpr int N = 28, P = 378;
struct Score {
  int n, d, r, nb, t; // edge grid, degree, rank, nonedge grid, triangle count
  struct Face {
    int v[3], e[3], sign[3];
  };
  int grade[P];
  int mapij[N][N];
  vector<Face> face;
  struct Interval {
    vector<double> y;
  };
  Interval grids[6];
  vector<double> extra;
  double lmin=.900,lmax=1.092,kturn=0;
  vector<double> angles;
  double center[P], mult = 0;
  int mode;
  int tag[P];
  double slope=0, cutoff=.84;
  double edge=.87, contact=.62155, gap=.62155;
  double split = 0.82025;
  void setup(const int *idx, int num, int degree, int rank, int size, int ab,
             int mode0) {
    n = size;
    d = degree;
    r = rank;
    nb = ab;
    mode = mode0;
    face.clear();
    copy(idx, idx + P, grade);
    for (int i = 0; i < P; ++i) {
      tag[i] = grade[i];
      if (grade[i] > 5)
        grade[i] = 4;
    }
    int labels = 0;
    for (int i = 0; i < N; ++i)
      for (int j = i + 1; j < N; ++j)
        mapij[i][j] = mapij[j][i] = labels++;
    int cnt[P] = {};
    for (int i = 0; i < N; ++i)
      for (int j = i + 1; j < N; ++j)
        if (grade[mapij[i][j]] >= 4)
          for (int k = j + 1; k < N; ++k)
            if (grade[mapij[i][k]] >= 4 && grade[mapij[j][k]] >= 4) {
              Face F = {{i, j, k},
                        {mapij[j][k], mapij[i][k], mapij[i][j]},
                        {0, 0, 0}};
              for (int l = 0; l < 3; ++l)
                F.sign[l] = (cnt[F.e[l]]++ == 0 ? 1 : -1);
              for(int l=1;l<3;l++) if(grade[F.e[l]]==5){
                swap(F.e[l],F.e[0]);swap(F.sign[l],F.sign[0]);swap(F.v[l],F.v[0]);
              }
              face.push_back(F);
            }
    for (int k = 0; k < 6; ++k) {
      auto &S = grids[k].y;
      int m = k >= 4 ? n : nb;
      S.resize((d + 2) * m);
      double low=1-.5*edge*edge;
      double lo = k == 4   ? low
                  : k == 0 ? -1
                           : 2 * k * low * low / (1 + (k - 1) * .8432) - 1;
      double hi = k == 4 ? .8432 : k == 0 ? gap : k==1 ? (1-.97*.97/2) : contact;
      for (int q = 0; q < m; ++q) {
        double rho = sqrt(2 - 2 * hi) +
                     (sqrt(2 - 2 * lo) - sqrt(2 - 2 * hi)) * q / (m - 1);
        double t = 1 - rho * rho / 2;
        if (k == 4) {
          rho = .56 + (edge - .56) * q / (m - 1);
          if (split > 0 && q == int(round((split - .56) / (this->edge - .56) * (m - 1))))
            rho = split;
          t = 1 - rho * rho / 2;
        }
        if (k==5){
          rho=lmin+(lmax-lmin)*q/(m-1);
          t=1-rho*rho/2;
        }
        S[q] = 1 / rho;
        S[m + q] = t;
        for (int l = 2; l <= d; ++l)
          S[l * m + q] = ((2 * l - 1) * t * S[(l - 1) * m + q] -
                          (l - 1) * (l == 2 ? 1 : S[(l - 2) * m + q])) /
                         l;
        S[(d + 1) * m + q] = rho - .725;
      }
    }
    int w=n*n*n;
    angles.resize(6*w);
    extra.resize(w);
    auto &T=grids[4].y;
    auto &G=grids[5].y;
    for(int q=0;q<2;q++){
      int h=0;
      for(int i=0;i<n;++i)
        for(int j=0;j<n;++j)
          for(int k=0;k<n;++k,++h){
            double t[3]={q?G[n+i]:T[n+i],T[n+j],T[n+k]};
            if(q){
              double D=1+2*t[0]*t[1]*t[2]-t[0]*t[0]-t[1]*t[1]-t[2]*t[2];
              double L=sqrt(2-2*t[0]),b=sqrt(2-2*t[1]),c=sqrt(2-2*t[2]);
              double C=(b*b+c*c-L*L)/(2*b*c);
              bool good=D*(1-.838*.838)>=.838*.838*2*(1-t[0])*(1-t[1])*(1-t[2]);
              extra[h]=good?-kturn*C*max(0.,L-.89):100.;
            }
            for(int m=0;m<3;m++){
              double a=t[m],b=t[(m+1)%3],c=t[(m+2)%3];
              angles[(3*q+m)*w+h]=acos(clamp((a-b*c)/sqrt((1-b*b)*(1-c*c)),-1.,1.));
            }
          }
    }
  }
  double val(const double *x, double *g, double tau, double tau2, double scale,
             double s2, double s3) {
    int L = d * r * N;
    vector<double> W(x, x + L), f(P * n), grad(P * n);
    const double *lambda = x + L, *trans = lambda + N;
    double *gl = g + L, *gt = gl + N;
    int LL = L + N + P * 2;
    fill(g, g + LL, 0.);
    double cost = 310.491543;
    for (int i = 0; i < N; i++) {
      cost -= 2 * M_PI * s2 * lambda[i];
      gl[i] = -2 * M_PI * s2;
      for (int l = 0; l < d; l++)
        W[(i * d + l) * r] *= scale;
    }
    for (int i = 0; i < L; ++i) {
      cost += W[i] * W[i];
      g[i] = 2 * W[i];
    }
    int q = 0;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, q++) {
        bool edge = grade[q] >= 4;
        int m = edge ? n : nb;
        const double *A = grids[grade[q]].y.data();
        double tmp[2048], *H = edge ? &f[q * n] : tmp;
        copy(A, A + m, H);
        for (int l = 0; l < d; l++) {
          auto a = &W[(i * d + l) * r], b = &W[(j * d + l) * r];
          double z = 0;
          for (int u = 0; u < r; u++)
            z += a[u] * b[u];
          for (int u = 0; u < m; u++)
            H[u] -= 2 * z * A[(l + 1) * m + u];
        }
        for (int h = 0; h < m; h++) {
          double delta = A[m + h] - center[q];
          if(edge) H[h]+=slope * (A[(d+1)*m + h]+.725 > cutoff+1e-10);
          H[h] -= mult >= 0 ? mult * delta * delta : -mult * center[q] * A[m + h];
        }
        if (edge && tag[q] > 5) {
          int b = int(round((split - .56) / (this->edge - .56) * (m - 1)));
          for (int u = 0; u < m; ++u)
            if ((tag[q] == 6 && u > b) || (tag[q] == 7 && u < b))
              H[u] += 100;
        }
        if (!edge) {
          double best = 1e30;
          for (int u = 0; u < m; u++)
            best = min(best, H[u]);
          double s = 0;
          for (int u = 0; u < m; u++) {
            H[u] = exp(max(-45., (best - H[u]) / tau));
            s += H[u];
          }
          cost -= best - tau * log(s);
          for (int l = 0; l < d; l++) {
            double h = 0;
            for (int u = 0; u < m; u++)
              h += A[(l + 1) * m + u] * H[u];
            int a = (i * d + l) * r, b = (j * d + l) * r;
            for (int u = 0; u < r; u++) {
              g[a + u] += 2 * h / s * W[b + u];
              g[b + u] += 2 * h / s * W[a + u];
            }
          }
        }
      }
    int w = n * n * n;
    vector<double> tmp(w);
    const double *T = &grids[4].y[(d + 1) * n];

    for (auto &t : face) {
      bool marked=grade[t.e[0]]==5;
      double *al=angles.data()+(marked?3*w:0),*be=al+w,*ga=be+w;
      double a[3][64];
      for (int l = 0; l < 3; l++)
        for (int i = 0; i < n; i++){
          const double *T = &grids[grade[t.e[l]]].y[(d+1)*n];
          a[l][i] = .5 * f[t.e[l] * n + i] +
                    s3 * t.sign[l] *
                        (trans[t.e[l]] + trans[P + t.e[l]] * T[i] * 6) * T[i];
        }
      double best = 1.e30;
      double a0 = s2 * lambda[t.v[0]], a1 = s2 * lambda[t.v[1]],
             a2 = s2 * lambda[t.v[2]];
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
          double h = a[0][i] + a[1][j];
          int b = i * n * n + j * n;
          for (int k = 0; k < n; k++) {
            tmp[b + k] =
                h + a[2][k] + (marked?extra[b+k]:0.) - al[b + k] * a0 - be[b + k] * a1 - ga[b + k] * a2;
            best = min(best, tmp[b + k]);
          }
        }
      double s = 0, g0 = 0, g1 = 0, g2 = 0;
      double z[3][64] = {};
      for (int i = 0; i < w; i++) {
        double h = exp(max(-43., (best - tmp[i]) / tau2));
        tmp[i] = h;
        s += h;
        g0 += h * al[i];
        g1 += h * be[i];
        g2 += h * ga[i];
      }
      for (int i = 0; i < n; i++)
        for (int j = 0; j < n; j++) {
          int b = i * n * n + j * n;
          double v = 0;
          for (int k = 0; k < n; k++) {
            v += tmp[b + k];
            z[2][k] += tmp[b + k];
          }
          z[0][i] += v;
          z[1][j] += v;
        }
      cost -= best - tau2 * log(s);
      gl[t.v[0]] += s2 * g0 / s;
      gl[t.v[1]] += s2 * g1 / s;
      gl[t.v[2]] += s2 * g2 / s;
      for (int l = 0; l < 3; l++) {
        int e = t.e[l];
        const double *T = &grids[grade[e]].y[(d+1)*n];
        double m1 = 0, m2 = 0;
        for (int i = 0; i < n; i++) {
          double u = z[l][i] / s;
          grad[e * n + i] += u;
          m1 += u * T[i];
          m2 += u * T[i] * T[i];
        }
        gt[e] -= s3 * t.sign[l] * m1;
        gt[e + P] -= s3 * t.sign[l] * 6 * m2;
      }
    }
    q = 0;
    auto &A = grids[4].y;
    for (int i = 0; i < N; i++)
      for (int j = i + 1; j < N; j++, q++)
        if (grade[q] >= 4) {
          auto &A=grids[grade[q]].y;
          for (int l = 0; l < d; l++) {
            double h = 0;
            for (int k = 0; k < n; k++)
              h += grad[q * n + k] * A[(l + 1) * n + k];
            int a = (i * d + l) * r, b = (j * d + l) * r;
            for (int k = 0; k < r; k++) {
              g[a + k] += h * W[b + k];
              g[b + k] += h * W[a + k];
            }
          }
        }
    for (int i = 0; i < N; i++)
      for (int l = 0; l < d; l++)
        g[(i * d + l) * r] *= scale;
    return cost;
  }
};
static Score master;
extern "C" int prepare(int *types, int d, int r, int n, int nb) {
  master.setup(types, 0, d, r, n, nb, 0);
  return master.face.size();
}
extern "C" double fit(double *x, double *g, double t, double t2, double sc,
                      double sc2, double sc3) {
  return master.val(x, g, t, t2, sc, sc2, sc3);
}

extern "C" void set_split(double s) { master.split = s; }

extern "C" void set_mu(double mu, double *p) {
  master.mult = mu;
  copy(p, p + P, master.center);
}
extern "C" void set_limits(double h, double c, double g) {
    master.edge=h;
    master.contact=1-.5*c*c;
    master.gap=1-.5*g*g;
}
extern "C" void set_count(double c, double q) {master.slope=c;master.cutoff=q;}

extern "C" void set_long(double a,double b,double c){master.lmin=a; master.lmax=b; master.kturn=c;}
