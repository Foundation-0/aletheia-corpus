#pragma once
#include "api.h"
#include <cmath>
#include <cstring>
#include <istream>
#include <limits>
#include <ostream>

namespace learner {
using namespace go19;

struct Model {
    void load(std::istream&) {}
    void ablate(unsigned) {}
    void fit(const std::vector<task::Game>&, uint64_t) {}
    void save(std::ostream&) const {}
};

struct Random {
    uint64_t state;
    explicit Random(uint64_t seed) : state(mix(seed) | 1) {}
    uint32_t draw() {
        uint64_t x = state;
        x ^= x >> 12;
        x ^= x << 25;
        x ^= x >> 27;
        state = x;
        return uint32_t((x * 2685821657736338717ULL) >> 32);
    }
    float unit() { return (draw() >> 8) * (1.0f / 16777216.0f); }
    int index(int n) { return int((uint64_t(draw()) * uint32_t(n)) >> 32); }
};

struct Surroundings {
    uint8_t distance[3][extent]{};
    explicit Surroundings(const Board& b) {
        for (int s = 1; s <= 2; ++s) {
            auto& dist = distance[s];
            std::fill_n(dist, extent, uint8_t(30));
            int queue[361], start = 0, end = 0;
            for (int i = 0; i < 361; ++i) {
                int p = point(i);
                if (b.color[p] == s) {
                    queue[end++] = p;
                    dist[p] = 0;
                }
            }
            while (start < end) {
                int p = queue[start++];
                if (dist[p] >= 10) continue;
                for (int d : dirs) {
                    int q = p+d;
                    if (b.color[q] == 3 || dist[q] <= dist[p]+1) continue;
                    dist[q] = dist[p]+1;
                    queue[end++] = q;
                }
            }
        }
    }
};

struct Shape {
    int room = 0, friends = 0, enemies = 0, walls = 0;
    int groups = 0, opposing = 0, mass = 1, capture = 0, save = 0;
    int liberties = 0, attack = 0, pressure = 0, defend = 0;
    int diagonal = 0, enemy_diagonal = 0, weak_links = 0;
    bool eye = false;
};

inline Shape inspect(const Board& b, int p) {
    Shape a;
    int s = b.us(), seen[4], n = 0;
    Bits air{};
    for (int d : dirs) {
        int q = p+d, c = b.color[q];
        if (!c) {
            air.put(q);
            ++a.room;
            continue;
        }
        if (c == 3) { ++a.walls; continue; }
        if (c == s) ++a.friends;
        else ++a.enemies;
        int g = b.id[q];
        if (std::find(seen, seen+n, g) != seen+n) continue;
        seen[n++] = g;
        int libs = b.num[g], cnt = b.size[g];
        if (c == s) {
            ++a.groups;
            a.mass += cnt;
            air |= b.air[g];
            if (libs == 1) a.save += cnt;
            if (libs == 2) a.defend += cnt;
            if (libs <= 4) ++a.weak_links;
        } else {
            ++a.opposing;
            if (libs == 1) a.capture += cnt;
            if (libs == 2) a.attack += cnt;
            if (libs == 3) a.pressure += cnt;
        }
    }
    for (int j = 4; j < 8; ++j) {
        int c = b.color[p+ring[j]];
        a.diagonal += c == s;
        a.enemy_diagonal += c == 3-s;
    }
    air.drop(p);
    a.liberties = air.count();
    if (a.capture) {
        for (int d : dirs) {
            int q = p+d;
            if (b.color[q] == 3-s && b.num[b.id[q]] == 1) ++a.liberties;
        }
        if (a.groups && a.capture >= 2) a.liberties = std::max(2,a.liberties);
    }
    a.eye = !a.room && !a.enemies && a.enemy_diagonal < (a.walls ? 1 : 2);
    return a;
}

inline float capped_log(int v) {
    static const auto values = [] {
        std::array<float, 65> t{};
        for (int i = 0; i <= 64; ++i) t[i] = std::log1p(float(i));
        return t;
    }();
    return values[std::min(v,64)];
}

inline float move_value(const Board& b, const Surroundings& env, int p, const Shape& a) {
    int s = b.us(), own = env.distance[s][p], enemy = env.distance[3-s][p];
    int loc = geo.loc[p], line = loc/10, other = loc%10;
    float early = std::max(0.0f, 1.0f - b.occupied/110.0f);
    float v = 0;
    if (line == 0) v -= enemy <= 2 && own <= 2 ? 1.8f : 4.5f;
    if (line == 1) v -= 1.35f + 0.9f*early;
    if (line == 2 || line == 3) v += 0.5f + early;
    if (line >= 5) v -= 1.2f*early;
    int near = std::min(own,enemy);
    if (line >= 2 && line <= 3 && other <= 4 && near >= 5)
        v += early*(3.0f - 0.32f*std::abs(other-3) - 0.22f*std::abs(line-3));
    if (near >= 3 && line >= 2 && line <= 4)
        v += early*(near <= 6 ? 0.8f : 0.45f);
    if (enemy <= 3 && own <= 4) v += 1.2f;
    if (own == 2 && enemy <= 3) v += 0.55f;
    if (own < enemy-2 && own <= 2) v -= 2.0f;
    if (enemy < own-2 && enemy <= 2) v -= 1.25f;
    if (a.room <= 1 && !a.enemies) v -= 1.5f;
    if (a.groups == 1 && !a.save && !a.defend && a.friends >= 2) v -= 1.0f;
    if (a.friends == 1 && !a.enemies && a.diagonal == 0 && own+2 < enemy) v -= 0.75f;
    if (a.groups >= 2 && (a.enemies || a.enemy_diagonal))
        v += 1.1f + 0.4f*a.weak_links;
    if (a.opposing >= 2 && (a.friends || a.diagonal)) v += 1.35f;
    if (a.diagonal && a.room >= 2 && enemy <= 3) v += 0.50f;
    if (!a.groups && a.enemies >= 2 && a.room <= 2 && !a.capture) v -= 1.6f;
    if (a.enemies && a.groups && a.room >= 2) v += 0.40f;
    if (a.eye && !a.save) v -= 13.0f;
    if (a.liberties <= 1 && !a.capture) v -= 6.5f + capped_log(a.mass);
    else if (a.liberties == 2 && !a.capture && a.room <= 1) v -= 0.85f;
    if (a.capture) v += 3.9f + 1.4f*capped_log(a.capture) + (a.save ? 1.2f : 0.0f);
    if (a.save && a.liberties >= 2)
        v += 2.6f + 1.55f*capped_log(a.save) + (a.liberties > 2 ? 1.2f : -0.7f);
    if (a.attack && a.liberties > 1)
        v += 1.35f + 0.73f*capped_log(a.attack) + 0.40f*(a.opposing > 1);
    if (a.defend && a.liberties >= 3) v += 0.9f + 0.53f*capped_log(a.defend);
    if (a.pressure && a.liberties >= 2) v += 0.32f + 0.28f*capped_log(a.pressure);
    if (b.last && near <= 3) {
        int r = geo.dist[b.last][p];
        v += r <= 3 ? 0.65f : (r <= 6 ? 0.32f : 0.0f);
    }
    return v;
}

struct Player {
    Random random;
    Player(const Model&, uint64_t seed) : random(seed) {}
    void clear() {}
    void advance(int) {}
    int search(const Board& b, const History& h, int, task::Counts& out) {
        Surroundings env(b);
        float best = -100.0f;
        task::Counts choices{};
        int chosen = 0;
        for (int i = 0; i < 361; ++i) {
            int p = point(i);
            if (!b.legal(p,h)) continue;
            Shape a = inspect(b,p);
            float v = move_value(b,env,p,a);
            if (a.eye || (a.liberties == 1 && !a.capture)) v -= 4;
            v += random.unit()*0.45f;
            choices[p] = std::max(1,int(100*std::exp(std::min(8.0f,v)*0.80f)));
            if (v > best) { best = v; chosen = p; }
        }
        if (best < -2.8f || (b.passes && b.occupied > 160 && (b.area()-komi)*(b.us()==1?1:-1) > 0)) {
            out[0] = 1;
        } else {
            for (int i = 0; i < 361; ++i) {
                int p = point(i);
                if (choices[p] >= choices[chosen]/2 && choices[p] > 0) out[p] = choices[p];
            }
        }
        return 0;
    }
};
}
