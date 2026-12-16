/* Rooted triangulations of a polygon. See README.md for the degree convention.
 */
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <string>
#include <unordered_map>
#include <vector>
#ifdef NDEBUG
#error Keep assertions enabled
#endif
using namespace std;
using Count = uint64_t;
using Word = vector<int>;
unordered_map<uint64_t, Count> saved;
void add(Count &s, Count x, Count y) {
  Count v;
  assert(!__builtin_mul_overflow(x, y, &v));
  assert(!__builtin_add_overflow(s, v, &s));
}
Count count_disk(Word d, int n) {
  int k = d.size();
  assert(k >= 2 && n >= 0 && k + n <= 28);
  if (k == 2)
    return n == 0 && d[0] <= -1 && d[1] <= -1;
  int slack = n + 2 * k - 6;
  uint64_t a = 0, b = 0;
  for (int &v : d) {
    v = max(v, 0);
    assert(v <= 3);
    slack -= v;
    a = 4 * a + v;
  }
  if (slack < 0)
    return 0;
  for (int j = k - 1; j >= 0; --j)
    b = 4 * b + d[j];
  // Choose the least word among rotations and reversals. Base four digits.
  const uint64_t lim = uint64_t(1) << (2 * k);
  uint64_t key = lim;
  for (int i = 0; i < k; ++i) {
    key = min(key, min(a, b));
    a = (a * 4) % lim + (a * 4) / lim;
    b = (b * 4) % lim + (b * 4) / lim;
  }
  const uint64_t state = (lim + key) * 32 + n;
  if (auto it = saved.find(state); it != saved.end())
    return it->second;
  for (int j = k - 1; j >= 0; --j) {
    d[j] = key % 4;
    key /= 4;
  }
  // Root edge between positions k-1 and 0, with smallest demand at k-1.
  rotate(d.begin(), d.begin() + 1, d.end());
  Count result = 0;
  // New interior vertex on the root triangle. Exclude a repeated root edge.
  --d.front();
  --d.back();
  if (n > 0) {
    d.push_back(3);
    result = count_disk(d, n - 1);
    d.pop_back();
    Word un = d;
    un.front() = un.back() = 0;
    for (int u = 1; u < n; ++u) {
      Count bad = 0, tri = count_disk({0, 0, 3}, u);
      if (tri)
        add(bad, tri, count_disk(un, n - 1 - u));
      assert(result >= bad);
      result -= bad;
    }
  }
  // The third vertex is on the boundary. Glue the two resulting disks.
  for (int i = 1; i + 1 < k; ++i) {
    Word l(d.begin(), d.begin() + i + 1), r(d.begin() + i, d.end());
    int t = d[i] - 2;
    if (l.size() > r.size()) {
      swap(l, r);
      reverse(l.begin(), l.end());
      reverse(r.begin(), r.end());
    }
    if (l.size() == 2) {
      // No interior vertices on the left. The shared excess there is -1.
      if (l.front() <= -1) {
        r.front() = t + 1;
        add(result, 1, count_disk(r, n));
      }
      continue;
    }
    for (int j = 0; j <= n; ++j) {
      // Tail differences at the vertex shared between the two disks.
      l.back() = 0;
      Count prev = count_disk(l, j);
      for (int m = 0; prev > 0; ++m) {
        Count next = 0;
        if (m < t) {
          l.back() = m + 1;
          next = count_disk(l, j);
          assert(prev >= next);
        }
        if (prev > next) {
          r.front() = max(0, t - m);
          add(result, prev - next, count_disk(r, n - j));
        }
        prev = next;
      }
    }
  }
  saved.emplace(state, result);
  return result;
}

// Each input word gives the cyclic order of the neighbours of every vertex.
constexpr int N = 28;
using Code = array<uint8_t, 7 * N - 12>;
struct Map {
  int n, deg[N]{}, at[N][N]{}, adj[N][N]{};
  explicit Map(int order, const string &line) : n(order) {
    assert(line.size() == size_t(7 * n - 10));
    assert(line.substr(0, 3) == to_string(n) + " ");
    int x = 0, edges = 0;
    for (int p = 3; p < int(line.size()); ++p) {
      if (line[p] == ',') {
        ++x;
        assert(x < n);
        continue;
      }
      int y = line[p] - 'a';
      assert(y >= 0 && y < n && y != x && !at[x][y] && deg[x] < n - 1);
      adj[x][deg[x]++] = y;
      at[x][y] = deg[x]; // 1-based position
      ++edges;
    }
    assert(x + 1 == n && edges == 6 * n - 12);
    for (x = 0; x < n; ++x)
      assert(deg[x] >= 5);
    // All oriented edge walks following the rotation are triangles.
    for (x = 0; x < n; ++x)
      for (int j = 0; j < deg[x]; ++j) {
        int y = adj[x][j], z = adj[x][(j + 1) % deg[x]];
        assert(at[z][x] && adj[z][at[z][x] % deg[z]] == y);
        assert(at[y][z] && adj[y][at[y][z] % deg[y]] == x);
      }
  }

  Code rooted(int x, int j, int dir) const {
    int vertex[N], label[N]{}, first[N];
    int q = 1, p = 0;
    vertex[0] = x;
    label[x] = 1;
    first[0] = j;
    Code code{};
    for (int t = 0; t < q; ++t) {
      int a = vertex[t], u = first[t];
      code[p++] = deg[a];
      for (int i = 0; i < deg[a]; ++i) {
        int b = adj[a][u];
        if (!label[b]) {
          assert(at[b][a] && q < n);
          first[q] = at[b][a] - 1;
          vertex[q] = b;
          label[b] = ++q;
        }
        code[p++] = label[b];
        u += dir;
        if (u < 0)
          u += deg[a];
        if (u == deg[a])
          u = 0;
      }
    }
    assert(q == n && p == 7 * n - 12);
    return code;
  }
  Count account(vector<Code> &keys) const {
    // Among roots with maximal ordered face degrees use the least complete
    // code.
    Code best{};
    int high = *max_element(deg, deg + n), ties = 0, priority = -1;
    for (int x = 0; x < n; ++x)
      if (deg[x] == high)
        for (int j = 0; j < deg[x]; ++j)
          for (int dir : {1, -1}) {
            int y = adj[x][j], z = adj[x][(j + dir + deg[x]) % deg[x]];
            int score = N * deg[y] + deg[z];
            if (score < priority)
              continue;
            Code trial = rooted(x, j, dir);
            if (score > priority || trial < best) {
              best = trial;
              priority = score;
              ties = 1;
            } else if (trial == best)
              ++ties;
          }
    int roots = 12 * (n - 2);
    assert(ties > 0 && roots % ties == 0);
    keys.push_back(best);
    return roots / ties;
  }
};

int main(int argc, char **argv) {
  assert(argc == 3);
  for (int n : {27, 28}) {
    Count total = count_disk({3, 3, 3}, n - 3), seen = 0;
    ifstream input(argv[n - 26]);
    assert(input.good());
    vector<Code> keys;
    keys.reserve(n == 27 ? 330000 : 1205000);
    string line;
    while (getline(input, line))
      add(seen, 1, Map(n, line).account(keys));
    assert(input.eof() && !input.bad());
    sort(keys.begin(), keys.end());
    assert(adjacent_find(keys.begin(), keys.end()) == keys.end());
    printf("Order %d, %zu distinct maps, %lu rooted, disk recurrence %lu\n", n,
           keys.size(), seen, total);
    fflush(stdout);
    assert(total == seen);
  }
  puts("PASS  Both parent lists are complete.");
}
