// Compile-time cp.async / wait_group schedule synthesizer. C++20, header only, host and CUDA (nvcc -std=c++20).
//
// Every wait depth is a template argument, so it reaches PTX as an immediate. No run-time switch(k) can appear.
//   using S = bronze::Lag<64, 8>;            // 64 tiles, 8 slots, depth min(8, B_SAT)
//   bronze::emit<S>(warp);                   // warp.template read<I,Slot>(), wait<K>(), sink<Slot>()
// `Lag` is optimal under the tile law  f_i >= f_{i-1} + g,  f_i >= f_{i-B} + L  (BronzeDialQueueTheorem.lean).
// `Lowered<"RRWRW...",B>` lowers any FIFO read/sink order with the loosest sufficient waits.
#pragma once
#include <cstddef>
#include <cstdint>
#include <utility>

#if defined(__CUDACC__)
#define BRONZE_FN __host__ __device__ __forceinline__
#else
#define BRONZE_FN inline
#endif

namespace bronze {

enum class Kind : std::uint8_t { Read, Wait, Sink };
struct Op {
    Kind kind{};
    std::uint16_t tile = 0;   // Read, Sink: tile index. Wait: unused.
    std::uint16_t arg = 0;    // Read, Sink: slot. Wait: literal K.
    constexpr bool operator==(const Op&) const = default;
};

inline constexpr int MaxGroups = 8;           // wait_group immediates used here: 0..7
inline constexpr int MeasuredBSat = 6;        // sm_86, 2 KiB tiles: ceil(322.7 / 64.1)

constexpr int ceil_div(int a, int b) { return (a + b - 1) / b; }
// Saturation depth: least B with B * drain >= hold.
constexpr int b_sat(int hold, int drain) { return ceil_div(hold, drain); }

template <std::size_t Cap> struct Program {
    Op op[Cap]{};                             // plain array: usable from device code without host calls
    std::size_t size = 0;
    bool ok = true;
    constexpr void push(Op x) { if (size < Cap) op[size++] = x; else ok = false; }
};

enum class Fail { None, SlotBusy, NotLanded, BadImmediate, Credits, Order, Incomplete, SlotMismatch };
struct Report { Fail fail = Fail::None; int peak_live = 0, peak_groups = 0, waits = 0; };

// Independent checker. Knows nothing of how the program was built.
template <std::size_t Cap> constexpr Report verify(const Program<Cap>& p, int n, int b) {
    Report q;
    int r = 0, w = 0, done = 0;
    auto bad = [&](Fail f) { q.fail = f; return q; };
    if (!p.ok || n < 1 || b < 1) return bad(Fail::Incomplete);
    for (std::size_t i = 0; i < p.size; ++i) {
        const Op x = p.op[i];
        if (x.kind == Kind::Read) {
            if (x.tile != r) return bad(Fail::Order);
            if (x.arg != r % b) return bad(Fail::SlotMismatch);
            if (r - w >= b) return bad(Fail::SlotBusy);
            if (r - done >= MaxGroups) return bad(Fail::Credits);
            ++r;
        } else if (x.kind == Kind::Wait) {
            if (x.arg >= MaxGroups) return bad(Fail::BadImmediate);
            if (r - x.arg > done) done = r - x.arg;
            ++q.waits;
        } else {
            if (x.tile != w) return bad(Fail::Order);
            if (x.arg != w % b) return bad(Fail::SlotMismatch);
            if (w >= done) return bad(Fail::NotLanded);
            ++w;
        }
        if (r - w > q.peak_live) q.peak_live = r - w;
        if (r - done > q.peak_groups) q.peak_groups = r - done;
    }
    return r == n && w == n && done == n ? q : bad(Fail::Incomplete);
}

// Lower any FIFO order ('R' read, 'W' sink). Loosest waits: K = r-w-1 at a sink, 7 when all credits are out.
template <std::size_t Cap> constexpr Program<Cap> lower(const char* order, std::size_t len, int b, bool full_drain = false) {
    Program<Cap> p;
    int r = 0, w = 0, done = 0;
    auto wait = [&](int k) { p.push({Kind::Wait, 0, static_cast<std::uint16_t>(k)}); done = r - k; };
    for (std::size_t i = 0; i < len; ++i) {
        if (order[i] == 'R') {
            if (r - w >= b) { p.ok = false; return p; }
            if (r - done == MaxGroups) wait(full_drain ? 0 : MaxGroups - 1);
            p.push({Kind::Read, static_cast<std::uint16_t>(r), static_cast<std::uint16_t>(r % b)});
            ++r;
        } else {
            if (order[i] != 'W' || w >= r) { p.ok = false; return p; }
            if (done <= w) wait(full_drain ? 0 : r - w - 1);
            p.push({Kind::Sink, static_cast<std::uint16_t>(w), static_cast<std::uint16_t>(w % b)});
            ++w;
        }
    }
    return p;
}

// Depth-d interleave in b slots: d reads, then (wait d-1, sink, read)*, then drain with d-1 .. 0.
template <std::size_t Cap> constexpr Program<Cap> lag(int n, int b, int d) {
    Program<Cap> p;
    if (n < 1 || d < 1 || d > b || d > MaxGroups) { p.ok = false; return p; }
    if (d > n) d = n;
    auto rd = [&](int i) { p.push({Kind::Read, static_cast<std::uint16_t>(i), static_cast<std::uint16_t>(i % b)}); };
    auto sk = [&](int i, int k) {
        p.push({Kind::Wait, 0, static_cast<std::uint16_t>(k)});
        p.push({Kind::Sink, static_cast<std::uint16_t>(i), static_cast<std::uint16_t>(i % b)});
    };
    for (int i = 0; i < d; ++i) rd(i);
    for (int i = d; i < n; ++i) { sk(i - d, d - 1); rd(i); }
    for (int k = d - 1; k >= 0; --k) sk(n - 1 - k, k);
    return p;
}

// Tile law, any integer time unit. Closed form of f_i = max(f_{i-1}+drain, f_{i-B}+hold), f_0 = 0.
constexpr std::int64_t finish(std::int64_t i, std::int64_t b, std::int64_t hold, std::int64_t drain) {
    return b * drain <= hold ? hold * (i / b) + drain * (i % b) : drain * i;
}

template <int N, int B, int TileBytes = 2048, int BSat = MeasuredBSat> struct Lag {
    static_assert(N >= 1 && N <= 4096, "tile count");
    static_assert(B >= 1 && BSat >= 1, "slot count");
    static_assert(TileBytes >= 512 && TileBytes % 512 == 0, "one warp moves 512 bytes per LDGSTS.128");
    static constexpr int cap = B < BSat ? B : BSat;
    static constexpr int depth_limit = cap < MaxGroups ? cap : MaxGroups;
    static constexpr int tiles = N, slots = depth_limit, depth = depth_limit < N ? depth_limit : N;
    static constexpr std::size_t smem_bytes = std::size_t(slots) * TileBytes;
    static constexpr auto program = lag<std::size_t(3 * N)>(N, slots, depth_limit);
    static constexpr Report report = verify(program, N, slots);
    static_assert(report.fail == Fail::None, "schedule rejected by the independent checker");
    static_assert(report.peak_live <= BSat && report.peak_live <= B, "live slots exceed B or B_sat");
    static_assert(report.peak_groups <= MaxGroups, "outstanding groups");
};

template <std::size_t M> struct Order {
    char s[M]{};
    constexpr Order(const char (&x)[M]) { for (std::size_t i = 0; i < M; ++i) s[i] = x[i]; }
    static constexpr std::size_t len = M - 1;
};
template <Order O, int B> struct Lowered {
    static constexpr int tiles = int(O.len / 2), slots = B;
    static constexpr auto program = lower<2 * O.len + 1>(O.s, O.len, B);
    static constexpr Report report = verify(program, tiles, B);
    static_assert(report.fail == Fail::None, "illegal order");
};

namespace detail {
template <Op X, class V> BRONZE_FN void one(V& v) {
    if constexpr (X.kind == Kind::Read) v.template read<X.tile, X.arg>();
    else if constexpr (X.kind == Kind::Wait) v.template wait<X.arg>();
    else v.template sink<X.arg>();
}
template <class S, class V, std::size_t... I> BRONZE_FN void all(V& v, std::index_sequence<I...>) {
    (one<S::program.op[I]>(v), ...);
}
}  // namespace detail

// Straight-line emission. The visitor interface matches warp.cuh of step0b_static_cp_async.
template <class S, class V> BRONZE_FN void emit(V& v) { detail::all<S>(v, std::make_index_sequence<S::program.size>{}); }

}  // namespace bronze
