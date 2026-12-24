# Brief: Independent Cross-Family SOP-25 × SOP-27 Why-Peel on Strike 3 (Orthogonal Primitives on HF Cloud L4)

**Priority:** HIGH — Independent cross-family audit & Why-Peel of Strike 3 (`scratch/sprint_dec24/strike3_orthogonal_primitives/`).
**Tools:** Read-only file inspection (do NOT run GPU jobs or modify Strike 3 files; write ONLY your two report files below).

## 1. Inspect Primary Files First
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/SUMMARY_STRIKE3_ORTHOGONAL.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/STAGE1_VERDICT.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/bayes.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/scope.cu` and `scope.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/learned.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/equilibrium.py`

## 2. SOP-25 × SOP-27 Why-Peel Across All 4 Experiments (Mandatory T1–T4 False-Bedrock Sieve)
1. **Experiment A — Answer-Directed Bayesian Design (CLEAN PASS: `>=94.60%`, `+91.21 pp` over World IG, `100%` reversal, `0` sham shifts, `<=4.91 ms`):**
   - Peel WHY World IG collapsed to `~3.1%` (`249-278/8192`) while Answer-Directed Bayes (`EIG(Y; O | H)`) hit `94.60%–94.93%`: exact mutual-information decomposition `I(W; O) = I(Y; O) + I(N; O | Y)` showing nuisance-bit domination.
   - Check for ANY hidden fragility or benchmark bias in `bayes.py` (e.g., exact discrete table tractability vs continuous/combinatorial hypothesis spaces, greedy 1-step suboptimality vs optimal policy, sensitivity to misspecified noise rate `5%`).
   - Identify the highest-leverage Stage-2 unlock: where does Answer-Directed Bayes directly upgrade our active research (e.g., active probe selection in ML mechanistic interpretability, experimental gate routing in Aletheia/Verge, or world-modeling)?
2. **Experiment 3a — Packed `S_5` Parallel Prefix Scan (`scope.cu`: `0/99,287,040` errors, `10.71x` at `L=65536`, `0.61x` at `L=1024`):**
   - Diagnose the exact `L=1024` crossover (`0.61x -> 2.45x` at `4096 -> 10.71x` at `65536`): kernel launch overhead vs Blelloch/work-efficient tree scan depth vs serial baseline in `scope.cu`.
   - Identify whether `scope.cu` can be fused/warp-shuffled at `L<=1024` to beat serial even at short `L`, AND verify readiness for a clean PR to `Moissanite-Labs/kernels`.
3. **Experiment 3b — Learned `SO(4)` Prefix Scan (`0.7487%` on `S_5` at `L=128`, `~0.9%` EVEN AT `L=32`, `50.0%` coin-flip on Dyck-4, `3.45x` RoPE latency):**
   - **CRITICAL EXACT SYMMETRY AUDIT (SOP-25(b)):** Inspect `learned.py` carefully!
     - Does `S_5` even HAVE a faithful representation inside `SO(4)`? Check the irrep dimensions of `S_5` (`1, 1', 4, 4', 5, 5', 6`): EVERY 4D irrep of `S_5` sends transpositions to `det = -1` (in `O(4) \ SO(4)`), and twisting a 4D rep by `sgn` multiplies `det` by `(-1)^4 = +1`, leaving `det = -1` invariant! So ANY homomorphism `phi: S_5 -> SO(4)` factors through `S_5/A_5 = Z_2` (abelian)!
     - ALSO check `learned.py` for how multi-head `SO(4)` blocks, input token parameterization, output head, and training steps (`400` updates) interact: could multi-head direct sum of `SO(4)` blocks still fail because each block is individually `SO(4)` (so a direct sum of `SO(4)` blocks STILL has `det = +1` per block and STILL kills `A_5` in every single block?! Wait: check whether `A_5` embeds in `SO(3) subset SO(4)` — YES, `A_5` embeds in `SO(4)` with `det = +1`, whereas `S_5` does NOT embed in ANY single `SO(4)` block, only `O(4)` or `SO(5)`!).
     - Separate **T1** (400-step under-training / LR / parameterization in `learned.py`), **T2** (exact `O(4) \ SO(4)` chirality obstruction!), and **T3** (non-abelian composition credit-assignment / gradient vanishing through `L`-step associative scan).
4. **Experiment C — Skew-Safe L2 Monotone Equilibrium (`100%` vs `0.02%` Transformer, `34 KB` weights, `0` skew blowups vs `5.06e6` forward blowup, `1.54e-12` IFT error; failed strict `K=16<32<64` saturation & restricted Nsight DRAM counters):**
   - Peel why `K=16` already hit `100%` on 12–24 variable unique signed-path 2-SAT while residual fell `3.31 -> 2.37 -> 1.51` — and identify the exact scope boundary (signed-Laplacian resolvent is a specialized graph-path solver; what genuinely harder general/cyclic 2-SAT or constraint-propagation test proves whether monotone equilibrium generalizes beyond signed paths without smuggling the graph structure?).

## 3. Deliverables
1. Write full report to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/SOP27_WHY_PEEL_STRIKE3.md`
2. Write compact `<=20L` executive brief to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/strike3_orthogonal_primitives/WHY_PEEL_EXEC_BRIEF.md`
