# Systems Implementation Consultation: Hardware & Pipeline Architecture for the Bronze Dial Scheduling Insights
ALETHEIA-SCOPE: systems

## Scope & Domain Boundary
Pure hardware/systems engineering, DMA/buffer pipeline scheduling, static timing analysis, wire-format trace compression, and formal schedule verification ONLY.
Work solely from your own Round 2 pure hardware-timing report (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/round2_opus56/ROUND2_OPUS56_REPORT.md`, `FINDINGS.md`, `schedules_159.csv`) and the verified mathematical timing invariants below.
Write all outputs ONLY under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/opus56_impl_consult/`.
Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (note: pure Python + NumPy/SciPy only; no PIL/matplotlib; do NOT create any `.venv` or `.uv` directory; ZERO bare `assert`s; pass `3x` R4 checks `-I -B`, `-I -O -B`, `-I -B -W error`). Do NOT touch `door2_zeta_record` or run any GPU commands.

## Verified Round-2 Timing & Scheduling Invariants to Implement
1. **Asymmetric Critical Buffer & Optimal Batching:**
   - Read latency $a$, write latency $b \implies$ critical buffer count $B_c = 1 + b/a$. Above $B_c$, extra buffers yield zero throughput gain; below $B_c$, buffer doubling beats reordering (e.g. `39` vs `72` at `N=16, B=2, a=1, b=8`).
   - Optimal batching achieves $T_{\min}^*(N,B) = 2\lceil N/B \rceil$ (strictly tighter than $\lceil 2N/B \rceil$ at `6,4 -> 4 > 3`).
   - Interval hitting-set constraint matrix is totally unimodular (LP exact), whereas cyclic overlap (`C_5`) breaks TU (`|det|=2`, LP `5/2 < 3`).
2. **$P$-Port Retiming vs `1R+1W` Reversal & Port Saturation:**
   - Exact $P$-port retiming bound: $X_m = \max_{0 \le j \le \lfloor m/B \rfloor}[j(L+1) + \lfloor(m - jB)/P\rfloor]$, $T_{\text{opt}}(B) = X_m + L + 1$ beats naive buffer doubling $T_{\text{first}}(2B) = N L + 1$ iff $X_m < m L$ (with $m = N - 1$).
   - Regime reversal: at `1R+1W, L=1` (`N=16, B=4, L=1, P=1`), in-order (`17`) beats batched (`25`); at `1R+1W, L=4` (`N=16, B=4, L=4, P=1`), doubling (`65`) -> batching (`29`) -> retiming (`23`, `2.83x`).
   - Shared-$P$ unrolling past port count inflates holding time $H = N(B/P - 1)$ with zero throughput benefit.
3. **`H=0` Pareto Front, Backlog Integral $A/\pi$, PTE Collisions & Animated Tile Holding Time:**
   - Among all 159 schedules, only 3 are Pareto-optimal over `(T, B, H, A/pi)`: `A` `(8,1,0,43/3)`, `story.AB` `(4,2,0,43/6)`, `story.ABCD` `(2,4,0,43/12)` (all `H=0`, `A/pi = 43/(3B)`).
   - $8A/\pi = \int(1 + 5R/8)^2\,dt = T + \frac{5}{4}W_1 + \frac{25}{64}W_2$ measures unfinished backlog work (NOT buffer energy: `r = -0.144` at fixed `T`). Because it keeps only moments $\le 2$, Prouhet-Tarry-Escott triples `{-3,1,2}` and `{-2,-1,3}` cause exact collisions (`2141 <-> 1412`, `13112 <-> 21131`; non-reversal clash at 9 transfers `113112 == 121131`, value `5657/486`).
   - Per-tile holding time $h_i$ is exact across `761/761` play pages (`766 = 761 + 5` named views).
4. **Dial-Marionettes Max-Plus Coupling & Stall-Bubble Conservation:**
   - $I_i = \max(I_{i-1}+a, O_{i-B}+b, O_{i-1})$, $O_i = \max(I_i+a, O_{i-1}+b)$ (`200/200` random profiles exact); serial write port collapses in-order $B \ge 2$ to free $B = 2$.
   - Conservation law: `#blk Ask - #blk Wait = J` (`224 - 224 = 0` steady-state on dial).
5. **Irregular / Slow-Clock Prefetch Sizing & Compact Event-Stream Wire Codec:**
   - Periodic slow-clock stride $R$ with latency $L$ requires $B \ge \lceil(L+1)/R\rceil$ (`L=4/8/12, R=4 -> B=2/3/4`) for zero stalls; irregular release offsets $b_i$ require $\min_i (b_{i+B} - b_i - L - 1) \ge 0$.
   - Lossless `20`-bit channel-mask encoding compresses the 168-line event register `2,580 B -> 1,019 B` (`2.53x`).
6. **Honest Exclusions (Do NOT Implement Falsified Heuristics):**
   - `8:5` balanced-carry / Sturmian pacing achieves `<1` (`12/13`) service error for rate-matched credit arbitration, whereas the golden angle itself LOSES on fixed `M=32` SRAM banks (`2-5` collisions vs unit-stride `0` / XOR `0.11`).
   - Do not assume half-rate writeback (`12221` is `R RW RW RW W`, `H=0`) or moment-2 energy proxies.

## Deliverables Requested
1. **`BRONZE_DIAL_IMPL_BLUEPRINT.md`** — Deep, opinionated, concrete systems architecture answering: *What is the best, highest-leverage way to turn these verified Bronze Dial timing/scheduling principles into real production systems?*
   Cover:
   - Exact **5-module architecture** (Regime-Switching Static Schedule Compiler, Max-Plus Timing & Stall-Bubble Verifier, Irregular/Burst Prefetch Buffer Sizer, Lossless 20-bit Channel-Mask Trace Codec + PTE-Safe Exact/Enclosure Telemetry, and Sturmian Credit Arbiter with explicit Bank-Swizzle Guardrail).
   - **Layering & Implementation Stack:** What belongs in a zero-dependency C++20/Rust core header/crate vs Python compile-time planner vs Lean 4 schedule-certificate verifier vs Verilog/RTL DMA arbiter — ranked by leverage-to-effort ratio.
   - **Exact APIs, Data Structures, Complexity & Edge-Case Guards** (cyclic TU-break detection `C_5`, serial-port collapse detection, PTE collision immunity, signed `#I-#O` vs box+extremum enclosures).
   - **Where NOT to apply it** (honest anti-patterns and failure modes) + **Falsifiable Systems Benchmarks & Kill Gates** (latency, buffer SRAM savings, stall-free proof coverage, codec throughput, arbitration jitter).
2. **`dial_scheduler_ref.py`** — Clean, self-contained, zero-bare-assert reference implementation in pure Python (using exact `int`/`fractions.Fraction` where exact!) implementing:
   - Exact regime classifier & schedule synthesizer (`B_c = 1 + b/a`, $T_{\min}^*$, $P$-port retiming $X_m$, split-queue `1R+1W` reversal switch, `H=0` Pareto front selector, port-saturation guard $H = N(B/P - 1)$)
   - Max-plus static timing verifier & stall-bubble conservation checker (`#blk Ask - #blk Wait = J`)
   - Irregular & slow-clock prefetch zero-stall sizer (`min_i(b[i+B] - b[i] - L - 1) >= 0`, `B >= ceil((L+1)/R)`)
   - Exact lossless `20`-bit channel-mask encoder/decoder (round-trip tested on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/artifacts/braille_register_168_T2b6d.txt`)
   - PTE degree-2 moment-collision witness verifier (`{-3,1,2}` vs `{-2,-1,3}` and `113112` vs `121131`) proving why moment-2 summaries fail and signed stream / box+extremum tracking separates them
   - `8:5` Sturmian balanced-carry arbiter vs fixed-bank `M=32` collision guardrail
   Verify `dial_scheduler_ref.py` passes `3x` R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) with byte-identical stdout!
3. **`FINDINGS.md` (`<=40L`)** — Concise executive summary of the recommended implementation plan, ranked build order, verification pass counts, R4 SHA-256, and `SHA256SUMS` of all files in `opus56_impl_consult/`.
