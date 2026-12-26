# Bronze Dial implementation blueprint

**Status of every number here.** "Checked" means a check in `dial_scheduler_ref.py` (61 checks; tags such as [M1.10]) or a listing in this file that was compiled. All results are about an exact *model*. No DMA engine, SRAM or RTL was timed. Gates in §6 are proposals until run on hardware.

## 1. Recommendation

**Build a certifying schedule compiler, and emit its result as an ordinary in-order program.** Do not start with RTL.

1. **The 2.83x needs no new hardware.** For N=16, B=4, L=4 on one read and one write port, simple order takes 65 cycles, batching 29, retiming 23. Retiming is usually described as needing separate read and write queues. It does not when latencies are fixed: sort any legal schedule by issue time and you get an in-order program that runs at least as fast. Checked on 6,048 of 6,048 machines [M1.10]. The argument is short: in-order issue starts each transfer as early as possible, so by induction no transfer starts later than in the schedule it came from.
2. **Split queues earn little even with variable latency, if you plan for the worst case.** With read latency 4 + uniform{0..J}, the best split-queue gain over a fixed order was about 11% (B=4, J=32), and about 7% for B >= 8 [M2.09]. Compare against a fixed order planned for the *minimum* latency and the same hardware seems to gain 26–43% at B=8. That is the wrong baseline.
3. **Size buffers by B = P(a+b)**, issue rate times hold time. That reaches the port limit; one fewer is slower on long runs [M1.13]. In the example, going from 4 to 5 buffers takes 23 cycles to 20, and a sixth gives nothing.
4. **Trust a certificate, not a rule of thumb.** Every plan carries its cycle count, a lower bound, and a legality check. Three of the threshold rules in the request fail on real inputs (§2).

This is software pipelining, a known technique. What the dial work adds is exact closed forms, a matching lower bound, and a cheap certificate for the copy-through-buffers case.

## 2. Corrections to the supplied invariants

I re-derived each one before building on it. Most hold exactly. These need changing, and the code implements the right-hand column.

| Supplied | Finding | Implement |
|---|---|---|
| Below B_c, doubling buffers beats reordering | False as stated: batching wins 199 of 810 cases with B < B_c. (N,B,a,b) = (4,2,2,3) gives 10 against 11 [M1.04] | Doubling strictly wins when **N > B and 2B <= B_c** (652/652). Otherwise compare the closed forms |
| `#blk Ask - #blk Wait = J` is steady-state conservation | It counts over the whole choice tree. Along single runs the 159 schedules give 833 blocked Waits and 308 blocked Asks [M2.07] | Tree law: offline test. In a running system: **early waits = blkWait - blkAsk + bubbles** (bubbles = empty cycles on that run; 0 at unit latency) [M2.08] |
| Prefetch margin min(b[i+B]-b[i]-L-1) >= 0 gives zero stalls | Necessary only. 542 of 5,000 random streams pass it and still stall, from start-up or port limits [M3.04] | Full forward plan, O(N), which also names the cause |
| Signed `#I-#O` is lossless | It fixes H, but 9 groups among the 159 schedules share a signed stream [M4.15] | Log the **pair (#I, #O)** per beat: no clashes |
| Box + extremum separates PTE collisions | It separates the three given pairs, then fails at 13 transfers (1131124 / 1211314) [M4.13] | Summary may answer DIFFERENT or UNKNOWN, never EQUAL |
| Cyclic overlap breaks total unimodularity | C_3 and C_5 do; C_4 does not [M1.20] | Treat a wrap as "LP not guaranteed" and use the exact ring algorithm |
| Unrolling past the *port count* is useless | True at unit latency. With latency L the cap is **P·L** [M1.15] | `port_saturation_guard` uses P·L |
| 168-line register | 129 rows; 168 is in the file name. 129 × 20 = 2,580 B [M4.03] | Row count is read from the data |
| XOR swizzle is the safe alternative (0.11) | Only on power-of-two strides. Strides 31, 33, 62, 66 cost about 15.3 stalls per access, and its mean over strides 1–256 is the worst of the three maps [M5.06] | Choose by measuring the declared strides |

## 3. The five modules

Notation: N tiles, B buffers, read latency a (or L), write latency b, P issues per cycle in each direction.

### M1. Regime-switching schedule compiler

`synthesize(Machine) -> Plan{action, order, cycles, bound, optimal, hold, limit}`

- **Method:** simulate the simple order, every batch size from 2 to B, and the linearized split-queue schedule. Keep the fastest, then the lowest H, then the simplest. The regime is an *output*, so a wrong threshold cannot cause a wrong plan.
- **Bound:** max over j of j(a+b) + floor((N-1-jB)/P), plus a+b; with shared ports also ceil(2N/P) - 1 + b.
- **Coverage:** 4,032/4,032 machines with separate ports are certified optimal. With shared ports 1,849 of 2,016 are; the rest are labelled "not proven" [M1.11].

| Machine (N=16, B=4) | Action | T | Why |
|---|---|---:|---|
| 1R+1W, L=1 | KEEP_ORDER | 17 | Port bound already met; batching would cost 25 |
| 1R+1W, L=4 | RETIME | 23 | Buffers limit; add one buffer for 20 |
| Free ports, L=1 | BATCH | 8 | Same-direction transfers overlap |

- **Cost:** O(N·B) simulation steps when ports are not congested. Measured once in Python: 0.2 ms (N=16, B=4), 3.7 ms (256, 8), 30 ms (1024, 16). For long loops, plan a prologue, one period and an epilogue instead of the whole run.
- **Barriers:** dependencies in a straight-line program are intervals, so greedy right-endpoint placement is exact in O(D log D) for D dependencies. In a loop, try each gap of the shortest arc, cut there and run the greedy: exact, no LP or ILP, matches brute force on 1,500 rings [M1.21].
- **Pareto selector:** keys (T, B, H, A/pi) keep 3 of the 159 dial schedules, all with H=0. In production drop A/pi; T, B and H are what you pay for.

### M2. Max-plus timing and stall verifier

`violations(machine, reads, writes) -> list` is the trusted core. It is separate from the compiler and checks data, buffer and port constraints. It agrees with an independent cycle replay on 6,000 perturbed schedules, 3,639 of them illegal [M2.04].

- `maxplus(a[], b[], B, in_order)` gives exact start times for per-tile costs in O(N).
- **Serial-port collapse guard:** with serial stations and simple order, any B >= 2 behaves exactly like two buffers. If a design asks for a third, report it as wasted unless the order changes.
- **Timing margin:** for a fixed order, a transfer that is d cycles late delays the end by at most d [M2.03]. This does *not* carry over to dynamic arbitration.
- **Counter:** export `early_waits = blkWait - blkAsk + bubbles`. Without the bubble term it is wrong whenever latency exceeds one cycle. Target 0 unless the plan waits on purpose.

### M3. Prefetch buffer sizer

`prefetch(need[], B, L, P) -> issue times | reason`, and `size_prefetch(need[], L, P) -> least B`

- Periodic stream: B = ceil((L+1)/R). For R=4 and L=4/8/12 this gives 2/3/4.
- Irregular stream: forward plan in O(N), binary search over B in O(N log N). It matches an independent backward test on 5,000 streams.
- **Failure reasons:** STARTUP (start earlier), PORT (more buffers may only help by reading ahead), BUFFER (add buffers), ORDER.
- **Burst example:** four tiles needed at cycle 10 and four at 12, L=1. The margin test says B=4. The true need is 7 with one read port, 6 with two and 4 with unlimited ports.
- Pass the **maximum** latency. A mean gives no zero-stall guarantee.

### M4. Trace codec and telemetry

**Codec.** Per row, a 20-bit mask of active channels, then the non-zero cells. 2,580 B becomes 323 + 696 = 1,019 B, or 1,031 B with header and CRC. Raw fallback limits growth to 12 bytes. All 8,248 single-bit flips and all truncations of the register file are refused.

**Be honest about the ratio:** `zlib -9` gives 918 B, and an extra row bitmap gives 968 B. Choose the mask codec for bounded, table-free decoding in firmware or RTL. For files on disk, use a general compressor.

**Telemetry tiers**

| Tier | Record | It can answer |
|---|---|---|
| Exact | (#I, #O) per beat | Everything, including H = Σ(live) - N |
| Identity | 64-bit hash of the exact stream | "Same trace?" up to hash collisions |
| Enclosure | T, W1, W2, box and extremum positions | DIFFERENT or UNKNOWN |
| Never alone | A/pi or any second-moment summary | Collides: 113112 and 121131 both give 5657/486 |

More moments do not help. For each k tested, 1 to 6, there are distinct sets that agree on every moment up to k [M4.14].

### M5. Credit arbiter and bank guard

`grant(a, b)`: one add and one compare per slot. Credit moves only when both clients ask.

- 8:5 gives service error 12/13, the minimum over all 1,287 frames. Any coprime p:q reaches (m-1)/m with m = p+q, so the golden ratio is not special. Client p waits at most ceil(m/p) slots under contention.
- With random requests no slot was wasted, and contended slots kept the 12/13 bound [M5.03].
- **Three or more clients:** this proof does not cover them. Use earliest-deadline credit scheduling and test its error separately.
- `bank_guard(strides, M)` measures low-order bits and XOR fold on the declared strides and refuses golden-angle hashing by default. Golden loses 2–5 banks in every 32-access window at unit stride; low bits lose none.
- Low bits never stall for odd strides, so **pad arrays to an odd stride where you can; no swizzle does better**. Strides {1, 32, 33} together defeat both maps.

## 4. Where each part belongs

Ranked by leverage for effort. S, M and L are relative sizes.

| Rank | Component | Layer | Effort | Why here |
|---:|---|---|:--:|---|
| 1 | Compiler, barrier placement, linearizer | Python planner at build time | S | All of the static speedup. The reference is a working start |
| 2 | Verifier and prefetch sizer | C++20 header, `constexpr` | S | Runs in CI, firmware and the runtime. §5.1 is complete |
| 3 | (#I, #O) telemetry, `early_waits` | C++ runtime | S | Tells you whether anything else is needed |
| 4 | Certificate checker | Lean 4 | S–M | Small trusted base for safety cases. §5.2 is complete for 1-cycle writes |
| 5 | Bank guard | Python lint | S | Prevents a bad default; no runtime cost |
| 6 | Mask codec | C++ | S | Only if trace bandwidth is a real limit |
| 7 | Credit arbiter | RTL | S | Only for two clients sharing a port at a fixed ratio |
| 8 | Split read and write queues | RTL | L | Only after the gate in §6 shows a gain on real latency traces |

**Rust or C++?** Pick C++20: DMA drivers, HLS flows and firmware already take C++ headers, and `static_assert` proves a table at compile time. Port to Rust only for a Rust host.
**Why not run Lean in production?** The compiler can stay untrusted. It emits a schedule, and the C++ checker accepts or rejects it. Use Lean to show the acceptance rule is right and the bound is real.

**Flow:** machine description → Python `synthesize` → `Plan` + schedule → C++ `verify` in CI (reject on any fault) → Lean check for release tables → static descriptor table → runtime counters → recalibrated latencies.

## 5. Interfaces

### 5.1 C++20 core

Compiled as printed with `g++ -std=c++20 -Wall -Wextra -Wconversion -Werror`. `t_first` and `t_optimal` match the Python on 115,200 values. `verify` ran at about 0.95 ns per tile (N = 2^20, one run on this workstation).

```cpp
#pragma once
#include <algorithm>
#include <cstdint>
#include <optional>
#include <span>

namespace dial {
using i64 = std::int64_t;
constexpr i64 cdiv(i64 a, i64 b) { return (a + b - 1) / b; }

struct Machine { i64 n, buffers, read_lat, write_lat, read_ports, write_ports; };

// Preconditions for everything below: all fields >= 1 and n * (read_lat + write_lat) < 2^62.
constexpr bool valid(const Machine& m) {
  return m.n >= 1 && m.buffers >= 1 && m.read_lat >= 1 && m.write_lat >= 1 && m.read_ports >= 1 && m.write_ports >= 1 &&
         m.read_lat < (i64{1} << 30) && m.write_lat < (i64{1} << 30) && m.n < (i64{1} << 30);
}
// X_m = max_j [ j*hold + floor((m - jB)/P) ]
constexpr i64 retime_start(i64 m, i64 B, i64 hold, i64 P) {
  const i64 J = m / B, k = std::min(J, P);
  i64 best = 0;
  auto at = [&](i64 j) { best = std::max(best, j * hold + (m - j * B) / P); };
  for (i64 j = 0; j <= k; ++j) { at(j); at(J - j); }
  return best;
}
constexpr i64 t_first(const Machine& m) {     // free ports, read-write-read-write order
  return std::max(m.n * m.read_lat + m.write_lat,
                  cdiv(m.n, m.buffers) * (m.read_lat + m.write_lat) + (m.n - 1) % m.buffers * m.read_lat);
}
constexpr i64 t_optimal(const Machine& m) {   // separate read and write ports
  const i64 h = m.read_lat + m.write_lat;
  return retime_start(m.n - 1, m.buffers, h, std::min(m.read_ports, m.write_ports)) + h;
}
constexpr i64 saturating_buffers(const Machine& m) {
  return std::min({m.read_ports, m.write_ports, m.n}) * (m.read_lat + m.write_lat);
}

enum class Fault : std::uint8_t { none, length, data, buffer, port };
// Schedules in tile order: r and w non-decreasing. O(n), no allocation.
constexpr Fault verify(const Machine& m, std::span<const i64> r, std::span<const i64> w) {
  const auto n = static_cast<std::size_t>(m.n), B = static_cast<std::size_t>(m.buffers);
  const auto PR = static_cast<std::size_t>(m.read_ports), PW = static_cast<std::size_t>(m.write_ports);
  if (r.size() != n || w.size() != n || r[0] < 0) return Fault::length;
  for (std::size_t i = 0; i < n; ++i) {
    if (w[i] < r[i] + m.read_lat) return Fault::data;
    if (i >= B && r[i] < w[i - B] + m.write_lat) return Fault::buffer;
    if (i && (r[i] < r[i - 1] || w[i] < w[i - 1])) return Fault::port;
    if ((i >= PR && r[i] <= r[i - PR]) || (i >= PW && w[i] <= w[i - PW])) return Fault::port;
  }
  return Fault::none;
}
// Fills issue[] with a zero-stall prefetch plan, or returns the first tile that must stall.
constexpr std::optional<std::size_t> prefetch(std::span<const i64> need, std::size_t B, i64 L, std::size_t P,
                                              std::span<i64> issue) {
  for (std::size_t i = 0; i < need.size(); ++i) {
    i64 t = i ? issue[i - 1] : 0;
    if (i >= P) t = std::max(t, issue[i - P] + 1);
    if (i >= B) t = std::max(t, need[i - B] + 1);
    if (t + L > need[i]) return i;
    issue[i] = t;
  }
  return std::nullopt;
}
class CreditArbiter {                          // p:q shares, already reduced
  std::uint32_t p_, m_, acc_ = 0;
 public:
  constexpr CreditArbiter(std::uint32_t p, std::uint32_t q) : p_(p), m_(p + q) {}
  constexpr int grant(bool a, bool b) {        // 0 = A, 1 = B, -1 = idle
    if (!(a && b)) return a ? 0 : b ? 1 : -1;
    acc_ += p_;
    if (acc_ >= m_) { acc_ -= m_; return 0; }
    return 1;
  }
};

static_assert(t_first({16, 4, 1, 8, 1, 1}) == 39);
static_assert(t_optimal({16, 4, 1, 1, 1, 1}) == 17);
static_assert(t_optimal({16, 4, 4, 1, 1, 1}) == 23);
static_assert(t_optimal({16, 5, 4, 1, 1, 1}) == 20 && saturating_buffers({16, 4, 4, 1, 1, 1}) == 5);
static_assert([] {
  constexpr i64 r[] = {0, 1, 5, 6}, w[] = {4, 5, 9, 10}, late[] = {0, 1, 4, 6};
  const Machine m{4, 2, 4, 1, 1, 1};
  return verify(m, r, w) == Fault::none && verify(m, late, w) == Fault::buffer;
}());
static_assert([] {
  constexpr i64 need[] = {10, 10, 10, 10, 12, 12, 12, 12};
  i64 s[8]{};
  return prefetch(need, 7, 1, 1, s) == std::nullopt && prefetch(need, 6, 1, 1, s).has_value();
}());
static_assert([] {
  CreditArbiter a(8, 5);
  int bits = 0;
  for (int i = 0; i < 13; ++i) bits = bits * 2 + (a.grant(true, true) == 0);
  return bits == 0b0101101011011;
}());
}  // namespace dial
```

`verify` requires tile order within each direction. Use the Python `violations` for arbitrary order or shared ports.

### 5.2 Lean 4 certificate checker

Accepted as printed by Lean 4.37.1, core library only, no `sorry`. `optimal_23` proves that **no** legal tile-order schedule for N=16, B=4, L=4, 1R+1W finishes before cycle 23, and `retimed_ok` shows that 23 is reached. Write latency is fixed at 1.

```lean
structure Cert where
  n : Nat
  b : Nat
  l : Nat
  p : Nat
  rd : Array Nat
  wr : Array Nat

def Cert.r (c : Cert) (i : Nat) : Nat := c.rd.getD i 0
def Cert.w (c : Cert) (i : Nat) : Nat := c.wr.getD i 0

/-- What tile `i` must satisfy: data ready, buffer freed, read port free, write port free. -/
def Cert.Legal (c : Cert) (i : Nat) : Prop :=
  c.r i + c.l ≤ c.w i ∧
  (i + c.b < c.n → c.w i + 1 ≤ c.r (i + c.b)) ∧
  (i + c.p < c.n → c.r i + 1 ≤ c.r (i + c.p)) ∧
  (i + c.p < c.n → c.w i + 1 ≤ c.w (i + c.p))

instance (c : Cert) (i : Nat) : Decidable (c.Legal i) := by
  unfold Cert.Legal; infer_instance

def Cert.check (c : Cert) : Bool :=
  c.rd.size == c.n && c.wr.size == c.n && (List.range c.n).all fun i => decide (c.Legal i)

theorem Cert.sound {c : Cert} (h : c.check = true) {i : Nat} (hi : i < c.n) : c.Legal i := by
  simp only [Cert.check, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h.2 i hi

/-- `k` port steps cost at least `k` cycles. -/
theorem Cert.port_chain {c : Cert} (h : c.check = true) (k : Nat) :
    k * c.p < c.n → k ≤ c.r (k * c.p) := by
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    rw [Nat.succ_mul] at hk ⊢
    have a := ih (by omega)
    have s := (Cert.sound h (i := k * c.p) (by omega)).2.2.1 hk
    omega

/-- `j` buffer reuses cost at least `j (L+1)` cycles more. -/
theorem Cert.chain {c : Cert} (h : c.check = true) (k j : Nat) :
    k * c.p + j * c.b < c.n → k + j * (c.l + 1) ≤ c.r (k * c.p + j * c.b) := by
  induction j with
  | zero => intro hk; simpa using Cert.port_chain h k (by simpa using hk)
  | succ j ih =>
    intro hj
    rw [Nat.succ_mul, ← Nat.add_assoc] at hj
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc (k * c.p)]
    have a := ih (by omega)
    have s := Cert.sound h (i := k * c.p + j * c.b) (by omega)
    have d := s.1
    have f := s.2.1 hj
    omega

/-- Retiming lower bound: every accepted schedule has a write that ends no earlier than X + L + 1. -/
theorem Cert.lower_bound {c : Cert} (h : c.check = true) (k j : Nat)
    (hi : k * c.p + j * c.b < c.n) :
    k + j * (c.l + 1) + c.l + 1 ≤ c.w (k * c.p + j * c.b) + 1 := by
  have a := Cert.chain h k j hi
  have d := (Cert.sound h hi).1
  omega

/-- N=16, B=4, L=4, 1R+1W: the 23-cycle schedule. -/
def retimed : Cert where
  n := 16
  b := 4
  l := 4
  p := 1
  rd := #[0,1,2,3, 5,6,7,8, 10,11,12,13, 15,16,17,18]
  wr := #[4,5,6,7, 9,10,11,12, 14,15,16,17, 19,20,21,22]

theorem retimed_ok : retimed.check = true := by decide

/-- No legal schedule for this machine finishes before cycle 23. -/
theorem optimal_23 (c : Cert) (h : c.check = true)
    (hn : c.n = 16) (hb : c.b = 4) (hl : c.l = 4) (hp : c.p = 1) : 23 ≤ c.w 15 + 1 := by
  have := Cert.lower_bound h 3 3 (by omega)
  simpa [hb, hl, hp] using this

#print axioms optimal_23
#print axioms retimed_ok
```

### 5.3 RTL arbiter

**Not simulated or synthesized:** no Verilog tool is installed here. It is the same add-compare-subtract step as the checked Python class. Compare the two over 13-slot frames before use.

```systemverilog
module credit_arbiter #(parameter int P = 8, parameter int Q = 5, localparam int M = P + Q,
                        localparam int W = $clog2(2 * M)) (
  input  logic clk, rst_n, req_a, req_b,
  output logic gnt_a, gnt_b);
  logic [W-1:0] acc, sum;
  logic both, a_wins;
  assign both   = req_a & req_b;
  assign sum    = acc + W'(P);
  assign a_wins = sum >= W'(M);
  assign gnt_a  = req_a & (~req_b | a_wins);
  assign gnt_b  = req_b & (~req_a | ~a_wins);
  always_ff @(posedge clk or negedge rst_n)
    if (!rst_n)    acc <= '0;
    else if (both) acc <= a_wins ? sum - W'(M) : sum;
endmodule
```

### 5.4 Edge-case guards

| Guard | Trigger | Response |
|---|---|---|
| Ring wrap | No gap is free of spanning arcs | Exact ring algorithm; never round an LP |
| Serial-port collapse | Serial stations, simple order, B > 2 | Flag buffers beyond 2 as unused |
| Over-unrolling | Batch > P·L | Cap the batch; report the added H |
| Non-optimal plan | cycles > bound | Ship it, marked "not proven" |
| Bad input | Zero, bool or float fields; decreasing release times | `SpecError`, active under `python -O` |
| Corrupt trace | CRC, length, padding bits or a zero cell in the body | Refuse to decode |
| Overflow | C++ fields >= 2^30 | `valid()` is false; callers must check it first |

## 6. Benchmarks and kill gates

Fix these thresholds before running. The thresholds are my proposals.

| Claim | Benchmark | Baseline | Kill or change if |
|---|---|---|---|
| Model fits the engine | Predicted against measured cycles, 200 or more (N, B, L, P) points | none | Median error > 5% or any order ranking reversed by > 3%: **stop everything and fix the model** |
| Retiming pays | Copy loop, L >= 4, 1R+1W | Best of simple and batched, *not* simple alone | Gain < 10% (the model gives 21% for 29 → 23) |
| Buffer sizing saves SRAM | B = P(a+b) against current allocation | Current B at equal T | Less than one buffer saved on half the kernels, or T worse by > 1% |
| Zero-stall prefetch | Recorded release traces, maximum latency | Current depth | Any stall inside the declared latency limit |
| Proof coverage | Share of shipped tables with cycles = bound | none | < 90% with separate ports. Any verifier escape blocks release |
| Split queues in RTL | Replay **real** latency traces | Fixed order planned for worst-case latency | Gain < 10% at the B you will ship |
| Codec | Decode rate and bytes per event | zlib, zstd and raw | Not at least 3x faster to decode than zstd, or larger than raw/2 |
| Arbiter | Service error and longest wait under recorded requests | Round-robin and weighted round-robin | Error >= 1 slot, or no tail-latency change against weighted round-robin |
| Bank guard | Stalls per access on real strides | Low-order bits | Chosen map worse than low bits on any declared stride set |

**First experiment:** the model-fit row. It is cheap, and everything else depends on it.

## 7. Where not to use this

- **Coherent caches and out-of-order CPUs.** Issue order is not yours to control.
- **Bandwidth-limited links.** The model gives each transfer a fixed latency. If transfers slow each other down, both the bound and the ranking can be wrong.
- **Tiles with a long compute stage.** There is no compute stage here. Folding a fixed compute time into a is valid only if compute is fully pipelined.
- **Unknown or unbounded latency.** Use dynamic queues; a static zero-stall proof does not exist.
- **Large descriptor or barrier cost.** Retimed programs interleave directions and can need more barriers than batches. Add that cost to the simulator first.
- **Already at the port bound.** If simple order reaches it (1R+1W, L=1), leave it alone.
- **A/pi as energy.** At fixed T its correlation with H is about -0.14. Use H + 2N buffer-beats.
- **Half-rate writeback.** `12221` is R RW RW RW W with H=0; nothing in it runs at half rate.
- **Golden-angle hashing or pacing as a default.** The balanced word does the arbitration work at any ratio.

## 8. Build order

1. Run the model-fit gate on one real copy engine, using the Python planner as is.
2. Put the C++ verifier in CI in front of existing hand-written schedules. This finds bugs before it changes anything.
3. Ship linearized plans for static kernels, with (#I, #O) counters.
4. Size prefetch depths from recorded traces with maximum latency.
5. Add Lean certificates for release tables if a proof has a customer.
6. Decide on RTL only from the traces collected in step 3.
