# Brief: SOP-25/27 Phase-0 Surprise Why-Peel + Exact Modal Phase-1 Patch Spec

You are `@definition-root` (Neon XHigh). Do NOT touch the local GPU (`CUDA_VISIBLE_DEVICES=""` — CPU-only analysis, `$0` cloud spend).

## Primary Artifacts to Inspect (T^0)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/PHASE0_LOCAL_RECEIPT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phase0_crystalspec/results.json` (and `gateA.json`, `gateB.json`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phase0_crystalspec/kernels.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phase0_crystalspec/epistasis.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/LPI332_TURING_NEON.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/phase1_modal_crystalspec/modal_stage1_app.py`

## Mandatory Deliverables -> `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/PHASE0_SURPRISE_WHYPEEL_NEON.md`
Write a tight, exact, code-backed `SOP-25` + `SOP-27` Why-Peel answering 3 concrete questions:

1. **Surprise 1 (Gate 0B `B=1` `0.9341×`):**
   - `Q2 {-3,-1,+1,+3}` crushed ternary by **56.34% WT2 / 73.76% C4** (`36.92 / 52.18` vs `84.55 / 198.84`), and beat `W4` at `B=4` (`1.1023×`) & `B=8` (`1.0829×`), YET ran `0.9341×` at `B=1` (`4.069 ms` vs `3.800 ms` W4) and `0.9756×` at `B=32`.
   - Inspect `kernels.py` & `gateB.json`: isolate the exact **T1 prototype friction** (unfused `H_128` activation rotations? `BK=128` 4-warp vs striped `K=16` W4 kernel? extra grid launches?) vs **T4 bedrock** (unpack ALU / scale-load vs HBM bytes) with exact byte/launch/FLOP arithmetic.
   - Compute exact **H200 `Qwen3-4B` (`d=2560, ff=9728, L=36, P=132` SMs)** roofline for: (a) `W4A16_g128` (Marlin/striped), (b) `Q2` unfused `H_128`, (c) `Q2` with `G3` fused `RMSNorm+H_128` & `GateUp+SwiGLU+H_128` + `G6` non-pow2 `split_K`. Give an honest GO/NO-GO on whether `Q2` or `W4A16_g128` should be primary base in Modal Phase 1.

2. **Surprise 2 (Gate 0A `+34.31%` / `+29.39%` C4 Beat Despite `max |I(l,m)| = 0.0289`):**
   - `first3 {0,21,22}` crushed `greedy3 {25,26,27}` by `+34.31%` C4 (`47.32` vs `72.04`) and beat `hand {0,26,27}` by `+9.31%`. `first5/free5 {0,6,10,21,22}` crushed `greedy5 {1,2,25,26,27}` by `+29.39%` C4 (`40.57` vs `57.46`) and was actually faster than hand `k=3` (`0.9984×`)!
   - Inspect the exact `28×28` `I(l,m)` matrix & `delta_l` vector in `gateA.json`/`results.json` using a short CPU Python script:
     - Peel why pairwise epistasis chooses **depth-spaced W4 "repeater/re-anchoring" islands** (`0, 6, 10, 21, 22`) instead of endpoint-bunched greedy (`1, 2, 25, 26, 27`). Check sign distribution (`I(l,m) > 0` vs `< 0`), adjacent vs distant pairs, cumulative pairwise sum vs unary sum, and spectral modes of `I`.
     - Run your `G1` exact Dinic QPBO `s-t` min-cut solver directly on the REAL measured `28×28` `I(l,m)` matrix (exact `int`/`Fraction` or micro-nat integer scaling) and report exact persistency fraction + exact global optimum vs `Verge-Bees`!
     - Check whether `W1` (Weft `E8` RMSNorm `eta_l`) or `T1` (Turing-1948 Cholesky condition number `N(R)`) predicts those exact islands `{0, 6, 10, 21, 22}` WITHOUT running `378` pairwise forward passes!

3. **Concrete Phase-1 Modal H200 (`<= $2.50` cap) Patch Spec:**
   - Read `phase1_modal_crystalspec/modal_stage1_app.py` and list the exact minimal, surgical upgrades to fold in before spending `$1.50–$1.80` on H200:
     - `T1` Turing-1948 Block-Trace + Intra-Block-128 Pivoted Equilibrated Cholesky (`0.0 ns` decode tax)
     - `G6` Non-pow2 `split_K` (`P=132` H200)
     - `Q2` fused-`H_128` vs `W4A16_g128` decision
     - Astra Rank-4 Shared-$E_0$ (`11 MB`, 152K vocab) vs W4 1L Manifold Drafter (`83.8 MB`) + `astra-w6u` exact depth-stopping cert.

Finish by posting a `<=8L` (`<=1,500 B`) `[done]` message to the board with output path, SHA-256, and key verdicts, then call `swarm_wait`.
