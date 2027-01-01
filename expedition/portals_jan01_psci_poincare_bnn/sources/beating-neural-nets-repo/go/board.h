#pragma once

#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <stdexcept>
#include <string>

namespace go19 {
constexpr int stride = 23, extent = stride * stride, limit = 1536;
constexpr int dirs[] = {-stride, 1, stride, -1};
constexpr int ring[] = {-stride, 1, stride, -1, 1 - stride, 1 + stride, stride - 1, -1 - stride};
constexpr int point(int i) { return i == 361 ? 0 : (2 + i / 19) * stride + 2 + i % 19; }
constexpr int index(int p) { return p ? (p / stride - 2) * 19 + p % stride - 2 : 361; }
constexpr int side(int t) { return 1 + (t & 1); }
constexpr float komi = 7.5f;

struct Bits {
  std::array<uint64_t, 8> w{};
  bool has(int p) const { return (w[p / 64] >> (p % 64)) & 1; }
  void put(int p) { w[p / 64] |= 1ULL << (p % 64); }
  void drop(int p) { w[p / 64] &= ~(1ULL << (p % 64)); }
  Bits& operator|=(const Bits& b) {
    for (int i = 0; i < 8; ++i) w[i] |= b.w[i];
    return *this;
  }
  bool operator==(const Bits& b) const { return w == b.w; }
  int count() const {
    int n = 0;
    for (auto v : w) n += __builtin_popcountll(v);
    return n;
  }
  template <class F>
  void each(F f) const {
    for (int i = 0; i < 8; ++i)
      for (uint64_t v = w[i]; v; v &= v - 1) f(i * 64 + __builtin_ctzll(v));
  }
};
static_assert(point(360) < 512);

inline uint64_t mix(uint64_t x) {
  x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
  x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
  return x ^ (x >> 31);
}
struct Geometry {
  uint8_t loc[extent]{}, dist[extent][extent]{};
  uint64_t zobrist[3][extent]{};
  Bits local[extent], all;
  Geometry() {
    for (int i = 0; i < 361; ++i) {
      int p = point(i);
      all.put(p);
      int x = 9 - abs(p % stride - 11), y = 9 - abs(p / stride - 11);
      loc[p] = 10 * std::min(x, y) + std::max(x, y);
      for (int s : {1, 2}) zobrist[s][p] = mix(s * extent + p);
      dist[0][p] = dist[p][0] = 60;
      for (int j = 0; j < 361; ++j) {
        int q = point(j), a = abs(p % stride - q % stride), b = abs(p / stride - q / stride);
        dist[p][q] = a + b + std::max(a, b);
        if (dist[p][q] <= 4) local[p].put(q);
      }
    }
  }
};
inline const Geometry geo;

using Position = std::array<Bits, 2>;
struct Record {
  Position position;
  uint64_t hash;
  uint16_t link;
};
// Immutable real-game prefix. A rollout overwrites only its own suffix.
using History = std::array<Record, limit + 2>;

struct Board {
  uint8_t color[extent];
  uint16_t id[extent]{}, next[extent]{}, size[extent]{}, num[extent]{};
  Bits air[extent], changed;
  uint64_t keys[extent]{}, hash = 0;
  uint16_t head[2048]{};
  Position position;
  int ply = 0, last = 0, prev = 0, passes = 0, occupied = 0;
  Board() {
    std::fill_n(color, extent, 3);
    for (int i = 0; i < 361; ++i) color[point(i)] = 0;
  }
  int us() const { return side(ply); }
  bool done() const { return passes == 2; }
  template <class F>
  void stones(int g, F f) const {
    int q = g;
    do {
      f(q);
      q = next[q];
    } while (q != g);
  }
  template <class F>
  void adjacent(int p, F f) const {
    int seen[4], n = 0;
    for (int d : dirs) {
      int g = id[p + d];
      if (!g || std::find(seen, seen + n, g) != seen + n) continue;
      seen[n++] = g;
      f(g);
    }
  }
  bool repeats(int p, const History& h) const {
    if (!p) return false;
    uint64_t v = hash ^ geo.zobrist[us()][p];
    for (int d : dirs)
      if (num[id[p + d]] == 1 && color[p + d] != us()) {
        adjacent(p, [&](int g) {
          if (color[g] != us() && num[g] == 1) v ^= keys[g];
        });
        break;
      }
    for (int j = head[v & 2047]; j; j = h[j].link) {
      if (h[j].hash != v) continue;
      Position after = position;
      after[us() - 1].put(p);
      adjacent(p, [&](int g) {
        if (color[g] != us() && num[g] == 1) stones(g, [&](int q) { after[2 - us()].drop(q); });
      });
      if (after == h[j].position) return true;
    }
    return false;
  }
  bool legal(int p, const History& h) const {
    if (done() || ply >= limit) return false;
    if (!p) return true;
    if (p < 0 || p >= extent || color[p]) return false;
    for (int d : dirs) {
      int q = p + d;
      if (!color[q] || (id[q] && ((color[q] == us()) == (num[id[q]] > 1)))) return !repeats(p, h);
    }
    return false;
  }
  void touch(int g) {
    if (num[g] <= 4) changed |= air[g];
  }
  void free(int g, int q) {
    if (!air[g].has(q)) {
      air[g].put(q);
      ++num[g];
    }
  }
  void merge(int a, int b) {
    stones(b, [&](int q) { id[q] = a; });
    std::swap(next[a], next[b]);
    air[a] |= air[b];
    num[a] = air[a].count();
    size[a] += size[b];
    keys[a] ^= keys[b];
  }
  void play(int p, History& h) {
    assert(legal(p, h));
    int s = us();
    changed = geo.local[p];
    passes = p ? 0 : passes + 1;
    prev = last;
    last = p;
    ++ply;
    if (!p) return;
    int ours[4], dead[4], n = 0, m = 0, root = p;
    size[p] = 1;
    adjacent(p, [&](int g) {
      air[g].drop(p);
      --num[g];
      touch(g);
      if (color[g] == s) {
        ours[n++] = g;
        if (size[g] >= size[root]) root = g;
      } else if (!num[g])
        dead[m++] = g;
    });
    position[s - 1].put(p);
    hash ^= geo.zobrist[s][p];
    ++occupied;
    color[p] = s;
    id[p] = root;
    if (root == p) {
      next[p] = p;
      air[p] = {};
      num[p] = 0;
      keys[p] = 0;
    } else {
      next[p] = next[root];
      next[root] = p;
      ++size[root];
    }
    keys[root] ^= geo.zobrist[s][p];
    for (int i = 0; i < n; ++i)
      if (ours[i] != root) merge(root, ours[i]);
    for (int d : dirs)
      if (!color[p + d]) free(root, p + d);
    for (int j = 0; j < m; ++j) {
      int enemy = dead[j];
      hash ^= keys[enemy];
      occupied -= size[enemy];
      stones(enemy, [&](int q) {
        changed |= geo.local[q];
        color[q] = id[q] = 0;
        position[2 - s].drop(q);
        for (int d : dirs)
          if (color[q + d] == s) {
            int g = id[q + d];
            touch(g);
            free(g, q);
          }
      });
    }
    touch(root);
    auto& top = head[hash & 2047];
    h[ply] = {position, hash, top};
    top = ply;
  }

  // Count stones and monochromatically bordered empty regions on the actual board.
  int area() const {
    int value = position[0].count() - position[1].count();
    uint8_t visited[extent]{};
    int stack[361];
    for (int i = 0; i < 361; ++i) {
      int p = point(i);
      if (color[p] || visited[p]) continue;
      stack[0] = p;
      visited[p] = 1;
      int n = 1, owners = 0;
      for (int j = 0; j < n; ++j)
        for (int d : dirs) {
          int q = stack[j] + d;
          if (color[q]) {
            if (color[q] != 3) owners |= color[q];
          } else if (!visited[q]) {
            stack[n++] = q;
            visited[q] = 1;
          }
        }
      if (owners == 1) value += n;
      if (owners == 2) value -= n;
    }
    return value;
  }
};
}  // namespace go19
