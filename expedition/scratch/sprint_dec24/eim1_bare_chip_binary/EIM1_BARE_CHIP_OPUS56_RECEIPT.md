# EIM-1 bare-chip receipt (claude-opus-5-6, 2026-12-26)

**Outcome: no EIM-1 artifact beats known wire codes, clocks, bank maps or clockless logic. There is no N2 claim.**

| Axis | Verdict | Exact numbers |
|---|---|---|
| 1. Dot wire | Collapses (N0) | Dot wire = NRZ. Clock grammar = (0,k-1) run-length code at capacity. `R_B` counts erased bits, not rate. Vow tags (0.946 bit/slot, 88.18 % detection) lose to a counted 75/77 block with parity (0.974, 100 %). |
| 2a. Golden bank map | Loses | Stride 610: 32 of 32 lanes in one bank. All 16,384 multipliers have a stride with 31 or more; 11,463 beat golden on the mean. |
| 2b. Golden pulses | Trade | Largest possible spectral peak. Ripple at f = 1/64: 1.07 against 13.24 for an LFSR and 0.50 for a plain clock. |
| 3. `[1,2,2,2,1]` | Optimal only up to 52 cycles of latency | Machine latency is 252.25. Depth 2 takes 10,527 recorded cycles, depth 8 takes 4,490. |
| 4. Hume clock | Collapses (N0) | `(h-d)+` = one extra timing pass (33,792 cases). Slack is identical over 80 retimings. Dot/no-dot cannot be self-timed. |

**Useful side results (none needs the golden ratio)**
- `bank = (x + 23*(x>>5) + 31*(x>>10)) & 31`: one pass at every power of two to 1024 from aligned bases. Worst stride 8 passes, against 32 for XOR. N1.
- With 32 banks, at most one power-of-two stride can be free from *every* base, for any map. N1, in Lean.
- A 32-bank map free at every stride from base 0 exists, but its row index needs a full table. In Lean.
- One wait per tile removes the `w` penalty. Recorded: 9,851 to 8,665 (12.0 %) and 8,186 to 6,752 (17.5 %).

**Corrections**
- `12641/14336` belongs to the vow tags, not the Lear cube.
- Odd `a*n+b mod 32` conflicts exactly like plain low bits.
- Law S2 puts depth 6 ahead of 8 by 18 cycles; the recorded run has 8 ahead by 16.

**Limits:** bank maps were not run on a GPU; ripple uses one resonance model; prior art was checked from abstracts.

Lean 4.37.1: 22/22 theorems, 0 warnings, 0 `sorry`, standard axioms, `leanchecker --fresh` exit 0. Simulator: 38,582 checks, 0 bare asserts.
R4 3/3 modes identical, stdout sha256 `348c18c2e99daa0840de9e6f837d32d50599e7b451bb74fed72e656e894f258f`. GPU runs 0, pushes 0, no files changed outside this folder.
