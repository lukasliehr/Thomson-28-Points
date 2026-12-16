#include <algorithm>
#include <bit>
#include <cstdint>
#include <set>

#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <string>
#include <vector>

using namespace std;
using Mask = uint32_t;
// The two face modes add a temporary vertex in the unique exceptional face.
constexpr int capacity = 29;
int N = 28, rootDegree = 5;
bool artificial = false, special = false;
int target5 = 12, target6 = 16;
set<string> roots;
Mask bit(int a) { return Mask(1) << a; }
struct Graph {
  Mask row[capacity]{};
  int degree(int i) const { return popcount(row[i]); }
  bool edge(int a, int b) const { return row[a] & bit(b); }
  void join(int a, int b) {
    row[a] |= bit(b);
    row[b] |= bit(a);
  }
  int common(int a, int b) const { return popcount(row[a] & row[b]); }
};
struct Disk {
  int n{};
  int p[capacity]{};
  int get(int i) const { return p[(i + n) % n]; }
};
void check(bool b) {
  if (!b)
    throw runtime_error("invalid input or unexplained branch");
}
string code(const Graph &g, int x, int y, int z) {
  // Label from a marked ordered face. Walk through each oriented adjacency
  // once and discover its next neighbor across an edge.
  vector<int> v;
  int id[capacity]{}, first[capacity]{}, second[capacity]{};
  auto add = [&](int a, int b, int c) {
    if (id[a])
      return;
    v.push_back(a);
    id[a] = v.size();
    first[a] = b;
    second[a] = c;
  };
  add(x, y, z);
  add(y, z, x);
  add(z, x, y);
  string out;
  for (int i = 0; i < int(v.size()); ++i) {
    int a = v[i], b = first[a], c = second[a];
    out.push_back('A' + g.degree(a));
    Mask used = 0;
    for (int k = 0; k < g.degree(a); ++k) {
      check(g.edge(a, b) && g.edge(a, c) && g.edge(b, c) && !(used & bit(b)));
      used |= bit(b);
      out.push_back('a' + id[b] - 1);
      add(c, a, b);
      Mask sides = g.row[a] & g.row[c] & ~bit(b);
      check(popcount(sides) == 1);
      b = c;
      c = countr_zero(sides);
    }
    check(b == first[a] && c == second[a]);
  }
  check(int(v.size()) == N);
  return out;
}
map<string, int> book;
vector<uint64_t> hits;
uint64_t nodes, leaves;
void readbook(string path) {
  ifstream f(path);
  int n;
  string s;
  while (f >> n >> s) {
    check(n == N);
    Graph g;
    int a = 0;
    for (char c : s) {
      if (c == ',') {
        ++a;
        continue;
      }
      int b = int(c) - 'a';
      check(a < N && b >= 0 && b < N && b != a && !g.edge(a, b));
      g.row[a] |= bit(b);
    }
    check(a == N - 1);
    int index = hits.size();
    hits.push_back(0);
    for (int i = 0; i < N; ++i) {
      check(g.degree(i) == 5 || g.degree(i) == 6);
      for (int j = 0; j < N; ++j)
        if (g.edge(i, j)) {
          check(g.edge(j, i) && g.common(i, j) == 2);
          if (g.degree(i) != 5)
            continue;
          Mask m = g.row[i] & g.row[j];
          while (m) {
            auto [it, ok] = book.emplace(code(g, i, j, countr_zero(m)), index);
            check(ok || it->second == index);
            m &= m - 1;
          }
        }
    }
  }
  check(f.eof() && hits.size() == 437);
}
struct Patch {
  Graph g;
  int n = 6;
  vector<Disk> holes;
  void subdisk(const Disk &d, int start, int length) {
    if (length <= 3)
      return;
    Disk h;
    h.n = length;
    for (int i = 0; i < length; ++i)
      h.p[i] = d.get(start + i);
    holes.push_back(h);
  }
  int degree(int i) const {
    return g.degree(i) - int(artificial && 1 <= i && i <= rootDegree);
  }
  bool join(int a, int b) {
    if (g.edge(a, b) || degree(a) == 6 || degree(b) == 6)
      return false;
    Mask m = g.row[a] & g.row[b];
    if (popcount(m) > 2)
      return false;
    for (; m; m &= m - 1) {
      int c = countr_zero(m);
      if (g.common(a, c) >= 2 || g.common(b, c) >= 2)
        return false;
    }
    g.join(a, b);
    return true;
  }
  void step() {
    ++nodes;

    int occurrences[capacity]{};
    for (auto &d : holes)
      for (int j = 0; j < d.n; ++j)
        ++occurrences[d.p[j]];
    int fives = 0, sixes = 0;
    for (int j = special ? 1 : 0; j < n; ++j) {
      int k = degree(j);
      if (!occurrences[j] && k < 5)
        return;
      if (k == 5 && !occurrences[j])
        ++fives;
      if (k == 6)
        ++sixes;
    }
    if (fives > target5 || sixes > target6)
      return;
    if (holes.empty()) {
      if (n != N)
        return;
      ++leaves;
      string key = code(g, 0, 1, 2);
      if (!special) {
        check(book.count(key));
        ++hits[book.at(key)];
      } else {
        // Canonical code at the unique exceptional vertex or added face center.
        for (int i = 1; i <= rootDegree; ++i) {
          int j = i % rootDegree + 1;
          key = min(key, code(g, 0, i, j));
          key = min(key, code(g, 0, j, i));
        }
        roots.insert(key);
      }
      return;
    }
    int best = -1, id = 0, pos = 0;
    for (int i = 0; i < int(holes.size()); ++i) {
      auto &d = holes[i];
      for (int j = 0; j < d.n; ++j) {
        int a = d.get(j), b = d.get(j + 1);
        int score = max(degree(a), degree(b)) * 100 +
                    min(degree(a), degree(b)) * 5 - d.n;
        if (score > best) {
          best = score;
          id = i;
          pos = j;
        }
      }
    }
    Disk d = holes[id];
    holes.erase(holes.begin() + id);
    int a = d.get(pos), b = d.get(pos + 1);
    // The third point of the face in the chosen hole is new or on its boundary.
    if (n < N && degree(a) < 6 && degree(b) < 6 && d.n < N) {
      Patch p = *this;
      int c = p.n++;
      if (p.join(a, c) && p.join(b, c)) {
        Disk h;
        h.n = d.n + 1;
        h.p[0] = c;
        for (int i = 1; i <= d.n; ++i)
          h.p[i] = d.get(pos + i);
        p.holes.push_back(h);
        p.step();
      }
    }
    for (int j = 2; j < d.n; ++j) {
      int c = d.get(pos + j);
      Patch p = *this;
      if (j > 2 && !p.join(b, c))
        continue;
      if (j < d.n - 1 && !p.join(c, a))
        continue;
      p.subdisk(d, pos + 1, j);
      p.subdisk(d, pos + j, d.n - j + 1);
      p.step();
    }
  }
};
int main(int argc, char **argv) {
  check(argc == 2 || argc == 3);
  string arg = argv[1];
  if (arg == "face4" || arg == "face5") {
    special = artificial = true;
    N = 29;
    rootDegree = arg.back() - '0';
    target5 = 12 + 2 * (rootDegree - 3);
    target6 = 28 - target5;
  } else if (arg == "degree4" || arg == "degree7") {
    special = true;
    rootDegree = arg.back() - '0';
    target5 = 12 - (6 - rootDegree);
    target6 = 27 - target5;
  } else {
    check(argc == 2);
    readbook(arg);
    cout << "root codes " << book.size() << endl;
  }
  Patch p;
  Disk d;
  d.n = rootDegree;
  p.n = 1 + rootDegree;
  for (int j = 1; j <= rootDegree; ++j) {
    d.p[j - 1] = j;
    p.g.join(0, j);
    p.g.join(j, j % rootDegree + 1);
  }
  p.holes.push_back(d);
  p.step();
  if (!special) {
    check(leaves == book.size() &&
          all_of(hits.begin(), hits.end(), [](auto n) { return n > 0; }));
    cout << "nodes " << nodes << " leaves " << leaves << " matched "
         << hits.size() << endl;
  } else {
    cout << arg << " nodes " << nodes << " leaves " << leaves << " codes "
         << roots.size() << endl;
    if (argc == 3) {
      ofstream out(argv[2]);
      for (auto &key : roots)
        out << key << '\n';
      check(out.good());
    }
  }
}
