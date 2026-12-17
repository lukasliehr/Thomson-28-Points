/* Integer verification. Ignore all search-side scores. */
#include <algorithm>
#include <array>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <fstream>
#include <iostream>
#include <omp.h>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
#ifndef DEPTH
#define DEPTH 8
#endif
#ifndef RANK
#define RANK 8
#endif
#ifndef PIECES
#define PIECES 16
#endif
constexpr int n = 28, d = DEPTH, r = RANK, q = PIECES * (2 * d + 2),
              L = n * d * r, K = n * (n - 1) / 2;
constexpr int64_t S = 1LL << 17, B = 1LL << 25;
using Big = __int128;
using Row = array<int32_t, L>;
using Labels = array<unsigned char, K>;
void check(bool v) {
  if (!v)
    throw runtime_error("invalid input");
}
Labels readgraph(const string &code, int mode) {
  int N = mode + n;
  uint32_t G[29]{};
  size_t pos = 0;
  for (int i = 0; i < N; ++i) {
    check(pos < code.size());
    int deg = code[pos++] - 'A';
    check(deg >= 3 && deg <= 10 && pos + deg <= code.size());
    for (int a = 0; a < deg; ++a) {
      int j = code[pos++] - 'a';
      check(j >= 0 && j < N && i != j && !(G[i] >> j & 1));
      G[i] |= 1u << j;
    }
  }
#ifdef ONE_DIAGONAL
  check(mode == 0 && pos + 2 == code.size());
  int u = code[pos] - 'a', v = code[pos+1] - 'a';
  check(0 <= u && u < v && v < n);
  check((G[u] >> v & 1) && (G[v] >> u & 1));
  G[u] ^= 1u << v;
  G[v] ^= 1u << u;
  check(popcount(G[u] & G[v]) == 2);
#else
  check(pos == code.size());
#endif
  for (int i = 0; i < N; ++i)
    for (int j = 0; j < N; ++j)
      check(((G[i] >> j) ^ (G[j] >> i)) % 2 == 0);
  Labels out;
  int col = 0;
  for (int i = mode; i < N; ++i)
    for (int j = i + 1; j < N; ++j) {
      int k = popcount(G[i] & G[j] & ~uint32_t(mode));
#ifdef ONE_DIAGONAL
      if (i == u && j == v) {
        out[col++] = 5;
        continue;
      }
#endif
      if (G[i] >> j & 1)
        out[col++] = 4;
      else
        out[col++] = min(k, 3);
    }
  return out;
}
#ifdef ONE_DIAGONAL
alignas(64) int64_t T[6][d + 1][q];
#else
alignas(64) int64_t T[5][d + 1][q];
#endif
static_assert(d <= 20 && r <= 16 && q < 16384);
bool accept(const Labels &labels, const Row &F) {
  int64_t trace = 0;
  for (int32_t v : F) {
    if (v < -4 * S || v > 4 * S)
      return false;
    trace += int64_t(v) * v;
  }
  Big total = -Big(trace) * B;
  int col = 0;
  for (int i = 0; i < n; ++i)
    for (int j = i + 1; j < n; ++j) {
      const auto &U = T[labels[col++]];
      alignas(64) int64_t V[q];
      for (int t = 0; t < q; ++t)
        V[t] = S * S * U[0][t];
      int64_t corr = 0, mag = S * S;
      for (int l = 0; l < d; ++l) {
        int64_t z = 0;
        for (int a = 0; a < r; ++a)
          z -= 2LL * int64_t(F[(i * d + l) * r + a]) * F[(j * d + l) * r + a];
        mag += abs(z);
        // Avoid any signed overflow, whatever the proposal.
        if (mag > INT64_MAX / (2 * B + 1))
          return false;
        corr += min(z, int64_t(0));
        for (int t = 0; t < q; ++t)
          V[t] += z * U[l + 1][t];
      }
      int64_t m = INT64_MAX;
      for (int t = 0; t < q; ++t)
        m = min(m, V[t]);
      total += Big(m) + corr;
    }
  return total * 1000000000 > Big(310491543000LL) * S * S * B;
}
int main(int argc, char **argv) {
  // Encode unpadded graphs, or verify a matching list of proposed factors.
  check(argc == 8);
  int mode = atoi(argv[1]), workers = atoi(argv[2]);
  check((mode == 0 || mode == 1) && workers >= 1 && workers <= 256);
  ifstream input(argv[3]);
  check(input.good());
  vector<Labels> puzzles;
  string s;
  while (getline(input, s)) {
    puzzles.push_back(readgraph(s, mode));
  }
  check(input.eof() && !puzzles.empty());
  if (string(argv[4]) == "labels") {
    ofstream out(argv[7], ios::binary);
    for (auto &z : puzzles)
      out.write((char *)z.data(), K);
    out.close();
    check(out.good());
    return 0;
  }
  check(string(argv[4]) == "verify");
  ifstream tbl(argv[5], ios::binary);
  tbl.read((char *)T, sizeof(T));
  check(tbl.good() && tbl.peek() == EOF);
  for (auto &A : T)
    for (auto &R : A)
      for (auto &v : R)
        check(v >= -2 * B && v <= 2 * B);
  ifstream proposals(argv[6], ios::binary);
  check(proposals.good());
  ofstream receipt(argv[7], ios::binary);
  check(receipt.good());
  const int batch = 512;
  vector<Row> F(batch);
  vector<unsigned char> good(batch);
  for (size_t st = 0; st < puzzles.size(); st += batch) {
    int m = min(size_t(batch), puzzles.size() - st);
    proposals.read((char *)F.data(), sizeof(Row) * m);
    check(proposals.good());
#pragma omp parallel for num_threads(workers) schedule(static)
    for (int i = 0; i < m; ++i)
      good[i] = accept(puzzles[st + i], F[i]);
    receipt.write((char *)good.data(), m);
  }
  check(proposals.peek() == EOF);
  receipt.close();
  check(receipt.good());
}
