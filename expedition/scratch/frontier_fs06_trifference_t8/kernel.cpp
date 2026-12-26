// Exact ternary extension search. All masks use the low bit for index zero.
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <iostream>
#include <set>
#include <stdexcept>
#include <thread>
#include <vector>
using namespace std;
using Code = vector<int>;
using List = set<Code>;
using U = uint64_t;
using Count = long long;

int power(int n) {
    int r = 1;
    while (n--)
        r *= 3;
    return r;
}
int weight(int x) {
    return popcount(unsigned(x));
}
int take(int &x) {
    int i = countr_zero(unsigned(x));
    x &= x - 1;
    return i;
}

template <int N> struct Mask {
    static constexpr int blocks = (N + 63) / 64;
    U v[blocks];
    void put(int i) { v[i / 64] |= U(1) << (i % 64); }
    bool has(int i) const { return (v[i / 64] >> (i % 64)) & 1; }
    Mask &operator&=(const Mask &b) {
        for (int i = 0; i < blocks; i++)
            v[i] &= b.v[i];
        return *this;
    }
    int size() const {
        int s = 0;
        for (U x : v)
            s += popcount(x);
        return s;
    }
};
template <int N> struct Cube {
    using Bits = Mask<N>;
    int n;
    array<array<int, 7>, N> word{};
    Bits all{}, letter[7][3]{};
    int packed[N]{};
    vector<Bits> table;
    Cube(int d) : n(d), table(1 << (2 * n)) {
        if (power(n) != N)
            throw logic_error("dimension");
        for (int i = 0; i < N; i++) {
            all.put(i);
            for (int t = i, j = 0; j < n; j++, t /= 3) {
                word[i][j] = t % 3;
                letter[j][t % 3].put(i);
                packed[i] |= (1 + t % 3) << (2 * j);
            }
        }
        // With nonzero two-bit letters, XOR is zero or the missing letter.
        for (int i = 0; i < (1 << (2 * n)); i++)
            for (int j = 0; j < n; j++) {
                int a = (i >> (2 * j)) & 3;
                if (a)
                    for (int h = 0; h < Bits::blocks; h++)
                        table[i].v[h] |= letter[j][a - 1].v[h];
            }
    }
    const Bits &good(int x, int y) const { return table[packed[x] ^ packed[y]]; }
};

// A column key sorts its three (class size, multiset of prefixes) records.
// Minimise that key recursively, branching at all tied columns and letters.
// Only actual isometries can identify two inputs.
Code normal(Code C, int n) {
    int m = int(C.size()), a[16][7]{}, prefix[16]{};
    for (int i = 0; i < m; i++)
        for (int j = 0, x = C[i]; j < n; j++, x /= 3)
            a[i][j] = x % 3;
    Code best;
    auto rec = [&](auto &&self, int left) -> void {
        if (!left) {
            Code out(prefix, prefix + m);
            sort(out.begin(), out.end());
            if (best.empty() || out < best)
                best = out;
            return;
        }
        array<array<int, 17>, 3> least{};
        least[0][0] = 100;
        int ties[7], len = 0;
        array<int, 3> order[7];
        for (int s = left; s;) {
            int j = take(s);
            array<array<int, 17>, 3> sig{};
            for (int i = 0; i < m; i++) {
                auto &r = sig[a[i][j]];
                r[++r[0]] = prefix[i];
            }
            for (auto &r : sig)
                sort(r.begin() + 1, r.begin() + 1 + r[0]);
            array<int, 3> p{0, 1, 2};
            sort(p.begin(), p.end(), [&](int x, int y) { return sig[x] < sig[y]; });
            auto key = sig;
            for (int i = 0; i < 3; i++)
                key[i] = sig[p[i]];
            if (key < least) {
                least = key;
                len = 0;
            }
            if (key == least) {
                ties[len++] = j;
                order[j] = p;
            }
        }
        for (int t = 0; t < len; t++) {
            int j = ties[t];
            array<int, 3> p{0, 1, 2};
            do {
                int r[3];
                bool ok = true;
                for (int h = 0; h < 3; h++) {
                    if (least[p[h]] != least[h]) {
                        ok = false;
                        break;
                    }
                    r[order[j][h]] = p[h];
                }
                if (!ok)
                    continue;
                for (int i = 0; i < m; i++)
                    prefix[i] = prefix[i] * 3 + r[a[i][j]];
                self(self, left ^ (1 << j));
                for (int i = 0; i < m; i++)
                    prefix[i] /= 3;
            } while ((least[0] == least[1] || least[1] == least[2]) &&
                     next_permutation(p.begin(), p.end()));
        }
    };
    rec(rec, (1 << n) - 1);
    return best;
}
template <int N> struct Base {
    using Bits = Mask<N>;
    const Cube<N> &cube;
    const Code &b;
    int q;
    Bits link[N];
    bool seen[N]{};
    Base(const Cube<N> &c, const Code &B) : cube(c), b(B), q(int(B.size())) {}
    const Bits &near(int x) {
        if (!seen[x]) {
            Bits z = cube.all;
            for (int i : b)
                z &= cube.good(x, i);
            link[x] = z;
            seen[x] = true;
        }
        return link[x];
    }
    // Increasing combinations. Keep compatibility with every old row and
    // require every triple internal to the added class.
    template <class F> void add(Bits s, int k, int *chosen, int depth, F &emit) {
        if (depth >= 8 || k < 1)
            throw logic_error("invalid recursion depth");
        for (int h = 0; h < Bits::blocks; h++)
            while (s.v[h]) {
                int x = 64 * h + countr_zero(s.v[h]);
                s.v[h] &= s.v[h] - 1;
                chosen[depth] = x;
                if (k == 1)
                    emit(chosen);
                else {

                    Bits v = s;
                    v &= near(x);
                    for (int i = 0; i < depth; i++)
                        v &= cube.good(x, chosen[i]);
                    if (v.size() >= k - 1)
                        add(v, k - 1, chosen, depth + 1, emit);
                }
            }
    }
    // The first row breaks the complement symmetry. Every pair on a
    // common side needs a suffix rainbow with each proposed addition.
    template <class F> void splits(int k, int a, int d, int i, Bits s, F &visit) {
        if (i == q) {
            visit(a, s);
            return;
        }
        for (int side : {a, d}) {
            if (weight(side) >= (q - k))
                continue;
            Bits v = s;
            for (int l = side; l;)
                v &= cube.good(b[i], b[take(l)]);
            if (v.size() >= k)
                splits(k, a + (side == a ? (1 << i) : 0), d + (side == d ? (1 << i) : 0), i + 1,
                       v, visit);
        }
    }
    template <class F> void lifts(int k, Bits allowed, F visit) {
        int row[8];
        auto go = [&](int a, Bits s) {
            auto done = [&](int *x) { visit(a, x); };
            add(s, k, row, 0, done);
        };
        splits(k, 1, 0, 1, allowed, go);
    }
    Code image(int a, int k, const int *x) {
        Code out;
        for (int i = 0; i < q; i++)
            out.push_back(b[i] + N * ((a >> i) & 1));
        for (int i = 0; i < k; i++)
            out.push_back(x[i] + 2 * N);
        return out;
    }
};
using Profile = array<int, 3>;
Profile sorted(int x, int y, int z) {
    Profile p{x, y, z};
    sort(p.begin(), p.end());
    return p;
}
List start() {
    Cube<27> c(3);
    List result;
    Code cur{0};
    auto walk = [&](auto &&self, int lo) -> void {
        if (cur.size() >= 4)
            result.insert(normal(cur, 3));
        if (cur.size() >= 6)
            return;
        for (int x = lo; x < 27; x++) {
            bool ok = true;
            for (int i : cur)
                for (int j : cur)
                    if (i < j && !c.good(i, j).has(x))
                        ok = false;
            if (ok) {
                cur.push_back(x);
                self(self, x + 1);
                cur.pop_back();
            }
        }
    };
    walk(walk, 1);
    return result;
}

constexpr int workers = 6;
template <class F> void distribute(const List &prev, F task) {
    vector<const Code *> jobs;
    for (auto &b : prev)
        jobs.push_back(&b);
    atomic<size_t> index{0};
    thread pool[workers];
    for (int w = 0; w < workers; w++)
        pool[w] = thread([&, w]() {
            for (;;) {
                size_t i = index++;
                if (i >= jobs.size())
                    break;
                task(w, *jobs[i]);
            }
        });
    for (auto &p : pool)
        p.join();
}
template <int N> List build(Cube<N> &c, const List &prev, int lo, int hi) {
    List local[workers], result;
    distribute(prev, [&](int w, const Code &b) {
        Base<N> base(c, b);
        int q = base.q;
        for (int m = max(q + 1, lo); m <= hi && 2 * (m - q) <= q; m++) {
            int k = m - q;
            auto allowed = c.all;
            int counts[7][3]{};
            for (int i : b)
                for (int j = 0; j < c.n; j++)
                    counts[j][c.word[i][j]]++;
            bool least = (m == 15);
            if (least && k == 5)
                for (int j = 0; j < c.n; j++)
                    for (int t = 0; t < 3; t++) {
                        if (counts[j][t] > 5)
                            allowed = {};
                        if (counts[j][t] == 5)
                            for (int h = 0; h < Mask<N>::blocks; h++)
                                allowed.v[h] &= ~c.letter[j][t].v[h];
                    }
            if (allowed.size() < k)
                continue;
            base.lifts(k, allowed, [&](int a, int *x) {
                if (m == hi && m != 9)
                    throw logic_error("upper bound failure");
                auto profile = sorted(k, weight(a), q - weight(a));
                for (int j = 0; j < c.n; j++) {
                    int r[3] = {counts[j][0], counts[j][1], counts[j][2]};
                    for (int h = 0; h < k; h++)
                        r[c.word[x[h]][j]]++;
                    auto other = sorted(r[0], r[1], r[2]);
                    if (least ? other < profile : other > profile)
                        return;
                }
                local[w].insert(normal(base.image(a, k, x), c.n + 1));
            });
        }
    });
    for (auto &part : local)
        result.merge(part);
    for (int m = lo; m <= hi; m++) {
        int count = 0;
        for (auto &b : result)
            count += (int(b.size()) == m);
        cout << count << " ";
        if (!count && m < hi)
            throw logic_error("empty level");
    }
    cout << endl;
    return result;
}

// In a balanced code choose two classes with largest intersection r.
// A lift gives the binary split of the core and the new suffixes.
using Six = Cube<729>;
using Bits = Mask<729>;
struct Lift {
    int a;
    array<int, 4> x{};
};
struct Totals {
    Count by_size[8][8][8]{};
    Count raw = 0, lifts = 0, pairs = 0, cells = 0, crosses = 0, finals = 0;
    void absorb(const Totals &t) {
        for (int i = 0; i < 8; i++)
            for (int j = 0; j < 8; j++)
                for (int h = 0; h < 8; h++)
                    by_size[i][j][h] += t.by_size[i][j][h];
        raw += t.raw;
        lifts += t.lifts;
        pairs += t.pairs;
        cells += t.cells;
        crosses += t.crosses;
        finals += t.finals;
    }
    void print() const {
        cout << raw << " " << lifts << " " << pairs << " " << cells << " " << crosses << " "
             << finals << endl;
    }
};
struct Join {
    const Six &c;
    const Code &b;
    int q, k, r, f;
    Base<729> base;
    vector<Lift> lifts;
    Totals &count;
    int index[729]{};
    vector<unsigned short> clash;
    int width = 1;
    int conflicts(int x, int y) {
        auto &slot = clash[index[x] * width + index[y]];
        if (!slot) {
            int val = 0;
            const Bits &g = c.good(x, y);
            for (int i = 0; i < q; i++)
                val |= int(!g.has(b[i])) << i;
            slot = val + 1;
        }
        return slot - 1;
    }
    int freq[6][3]{};
    int labels[14][16]{}, top[14]{};
    Join(const Six &C, const Code &B, Totals &t)
        : c(C), b(B), q(int(B.size())), k(14 - q), r(q - 7), f((1 << q) - 1), base(c, b),
          count(t) {
        for (int x : b)
            for (int j = 0; j < 6; j++)
                freq[j][c.word[x][j]]++;
        for (int a = k; a <= 7; a++)
            for (int p = 0; p < (1 << k); p++)
                if (weight(p) + a == 7)
                    labels[a][top[a]++] = p;
    }
    void keep(int a, int *x) {
        count.raw++;
        Lift L{a, {}};
        for (int i = 0; i < k; i++)
            L.x[i] = x[i];
        // The missing seven words can add at most r to a suffix class.
        for (int j = 0; j < 6; j++) {
            int row[3] = {freq[j][0], freq[j][1], freq[j][2]};
            for (int h = 0; h < k; h++)
                row[c.word[x[h]][j]]++;
            for (int n : row)
                if (n < k || n > 7 || n > 2 * r)
                    return;
        }
        count.lifts++;
        lifts.push_back(L);
    }
    void run() {
        for (auto &row : freq)
            for (int n : row)
                if (n > 7 || n > 2 * r)
                    return;
        if (r == 3) {
            int class_mask[18]{};
            for (int i = 0; i < q; i++)
                for (int j = 0; j < 6; j++)
                    class_mask[3 * j + c.word[b[i]][j]] |= 1 << i;
            for (int i = 0; i < 18; i++)
                for (int j = 0; j < i; j++)
                    if (weight(class_mask[i] & class_mask[j]) > r)
                        return;
            auto go = [&](int a, Bits pool) {
                for (int m : class_mask)
                    if (weight(a & m) > 3 || weight((f ^ a) & m) > 3)
                        return;
                int row[8];
                auto done = [&](int *x) { keep(a, x); };
                base.add(pool, k, row, 0, done);
            };
            base.splits(k, 1, 0, 1, c.all, go);
        } else
            base.lifts(k, c.all, [&](int a, int *x) { keep(a, x); });
        if (lifts.size() < 2)
            return;
        for (auto &L : lifts)
            for (int i = 0; i < k; i++)
                if (!index[L.x[i]])
                    index[L.x[i]] = width++;
        clash.resize(width * width);
        for (size_t i = 0; i < lifts.size(); i++)
            for (size_t j = 0; j < i; j++)
                test(lifts[i], lifts[j]);
    }
    // The two binary splits cannot coincide because q>2r.
    // Their order is immaterial under exchange of the two coordinates.
    void test(const Lift &L, const Lift &D) {
        int a = L.a, d = D.a;
        count.pairs++;
        if (weight(a & d) > r || weight(a & ~d) > r || weight(d & ~a) > r ||
            weight(f ^ (a | d)) > r)
            return;
        count.cells++;
        int u = weight(a), v = weight(d);
        // Failures with a core word force a forbidden pair of binary labels.
        for (int h = 0; h < top[v]; h++) {
            int p = labels[v][h];
            int forced = 0, zeros = 0;
            for (int j = 0; j < k; j++) {
                int mask = 0;
                for (int i = 0; i < k; i++) {
                    mask |= conflicts(L.x[i], D.x[j]) & (((p >> i) & 1) ? d : (f ^ d));
                }
                if (mask & a)
                    zeros |= 1 << j;
                if (mask & (f ^ a))
                    forced |= 1 << j;
                if (zeros & forced)
                    break;
            }
            if (zeros & forced)
                continue;
            for (int l = 0; l < top[u]; l++) {
                int s = labels[u][l];
                if (!(s & zeros) && !(~s & forced))
                    finish(L, D, p, s);
            }
        }
    }
    // L adds positions (2,p_i), D adds (s_j,2). Build the last
    // candidate pool by intersecting over all unseparated pairs.
    void finish(const Lift &L, const Lift &D, int p, int s) {
        count.crosses++;
        Bits z = c.all;
        for (int i = 0; i < k; i++)
            for (int j = 0; j < i; j++) {
                if (((p >> i) & 1) == ((p >> j) & 1)) {
                    const Bits &g = c.good(L.x[i], L.x[j]);
                    for (int h = 0; h < k; h++)
                        if (!g.has(D.x[h]))
                            return;
                    z &= g;
                }
                if (((s >> i) & 1) == ((s >> j) & 1)) {
                    const Bits &g = c.good(D.x[i], D.x[j]);
                    for (int h = 0; h < k; h++)
                        if (!g.has(L.x[h]))
                            return;
                    z &= g;
                }
            }
        for (int i = 0; i < k; i++) {
            for (int h = ((p >> i) & 1) ? D.a : (f ^ D.a); h;)
                z &= c.good(L.x[i], b[take(h)]);
            for (int h = ((s >> i) & 1) ? L.a : (f ^ L.a); h;)
                z &= c.good(D.x[i], b[take(h)]);
            // A word at (2,2) gets no help with (2,p) and (s,2).
            for (int h = 0; h < k; h++)
                z &= c.good(L.x[i], D.x[h]);
            if (z.size() < r)
                return;
        }
        for (int i = 0; i < q; i++)
            for (int j = 0; j < i; j++)
                if (!((((L.a >> i) ^ (L.a >> j)) | ((D.a >> i) ^ (D.a >> j))) & 1))
                    z &= c.good(b[i], b[j]);
        if (z.size() < r)
            return;
        count.finals++;
        count.by_size[weight(L.a)][weight(D.a)][weight(L.a & D.a)]++;
        int row[8];
        auto done = [&](int *w) {
            for (int i = 0; i < r; i++)
                for (int j = 0; j < i; j++) {
                    const Bits &g = c.good(w[i], w[j]);
                    for (int h = 0; h < k; h++)
                        if (!g.has(L.x[h]) || !g.has(D.x[h]))
                            return;
                }
            throw logic_error("balanced extension");
        };
        base.add(z, r, row, 0, done);
    }
};

int main() {
    Cube<27> c3(3);
    auto a = start();
    cout << a.size() << endl;
    auto b = build(c3, a, 5, 9);
    Cube<81> c4(4);
    auto d = build(c4, b, 7, 11);
    Cube<243> c5(5);
    auto e = build(c5, d, 10, 14);
    Cube<729> c6(6);
    auto f = build(c6, e, 15, 17);
    for (auto &B : f)
        if (B.size() == 16) {
            for (int i : B)
                cout << i << " ";
            cout << endl;
            break;
        }
    Cube<2187> c7(7);
    Count trials[workers]{};
    distribute(f, [&](int w, const Code &B) {
        Base<2187> base(c7, B);
        int k = 21 - base.q;
        auto visit = [&](int, Mask<2187> s) {
            trials[w]++;
            int row[8];
            auto fail = [](int *) { throw logic_error("unbalanced extension"); };
            base.add(s, k, row, 0, fail);
        };
        base.splits(k, 1, 0, 1, c7.all, visit);
    });
    Count sum = 0;
    for (auto n : trials)
        sum += n;
    cout << sum << endl;
    Totals parts[workers][4]{};
    distribute(e, [&](int w, const Code &B) { Join(c6, B, parts[w][B.size() - 10]).run(); });
    for (int j = 0; j < 4; j++) {
        Totals total;
        for (auto &part : parts)
            total.absorb(part[j]);
        total.print();
        for (int u = 0; u < 8; u++)
            for (int v = 0; v < 8; v++)
                for (int h = 0; h < 8; h++)
                    if (total.by_size[u][v][h])
                        cout << u << " " << v << " " << h << " " << total.by_size[u][v][h] << " ";
        cout << endl;
    }
}
