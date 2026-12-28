# SOP-27 Recursive Why-Peel + T1–T4 False-Bedrock Sieve — GPU_STRIKE6

Method: recursively ask "why?" until each pillar rests on a certified bedrock fact (a raw-telemetry number independently recomputed in Gate 4, or an exact algebraic identity). At each level, apply the false-bedrock sieve: name the tempting stopping point that is *not* actually proven, and keep peeling.

---

## T1 — SphereMap `v5` vs `NF4`: why does AWQ equalization fused into the Hadamard sign vector crush both KL and raw PPL at zero runtime cost?

**Peel.**

1. *Why does v5 beat NF4 on KL and Top-1 while NF4 previously beat v4/BF16 on raw PPL?* Because raw PPL (mean NLL of the observed token) and teacher agreement (KL / Top-1) are **different functionals** of the same logit perturbation. They can move in opposite directions.
2. *Why can they diverge?* Exact per-prediction identity (verified to 1e-6 in Gate 4):
   `ΔL_text = KL(p_teacher ‖ p_quant) + E[(p_teacher − y_onehot) · Δl]`.
   The second term — the residual, `(p−y)·Δl` — can be large and negative even when KL is positive. NF4 vs adaptive on Qwen: KL `+0.00708` but residual `−0.01612`, net `−0.00904` (NF4 *lower* text loss despite *higher* KL). On Gemma vs BF16, NF4 paid `+0.31453` KL but gained `−0.38713` residual. **So "lower raw PPL" did not mean "closer to teacher"; NF4's raw-PPL wins were residual-driven, not fidelity-driven.**
3. *Why does v5 improve BOTH?* v5 is activation-aware weight equalization (AWQ-style): each projection's input-column RMS `r` (measured on validation text from the dense model) is raised to a power `α` (`scales = r.clamp_min(1e-6)^α`, `src/tomography.py:106`), the weight columns are multiplied by that factor *before* fitting the lookup table, and the decoder divides the **already-present random Hadamard sign vector** by the same factor. Because `W·x = (W·s)·(x/s)`, the transform is output-preserving in real arithmetic; it only redistributes quantization error across channels **in proportion to activation magnitude**. High-activation (outlier) columns — which dominate output error — get finer effective resolution.
4. *Why zero runtime cost?* The inverse scale `1/s^α` is folded into the sign vector that the input transform already reads once (`rot = (z @ H) * sign`, `src/quant.py`). No new kernel launch, no new vector read. The bit ceiling (4.35 bpw) is unchanged; v5 = 4.2625 bpw, same as v4.
5. *False-bedrock sieve.* Tempting stop: "v5 wins because group size 64 is better." **False** — NF4 and v4 already used groups of 64, and row-scaling *hurt* Qwen NF4 (8.643→9.276) while *helping* Gemma raw PPL but doubling KL. Group size alone cannot explain the ordering. Deeper stop: "it's just temperature calibration." **False** — calibration is a separate diagnostic; v5's gain persists in raw (uncalibrated) PPL and KL. Certified bedrock: the **activation-outlier variance equalization before spherical/Hadamard quantization**, validated by the column-sensitivity tomography (top-1% columns carried 60.59% of v4's weighted error vs 7.87% of v5's on Qwen) and by the repair ablation (restoring top-1% columns flips the NF4/adaptive ranking — the mechanism is causal, not correlational). α is selected per model/layout by validation loss (Qwen α=0.50, Gemma α=0.25), not assumed.

**Bedrock (certified):** `ΔL = KL + E[(p−y)·Δl]` identity + activation-RMS^α equalization fused into the existing Hadamard sign vector. Both recomputed/verified in Gate 4.

---

## T2 — Equilibrium Arm B `1.863×`: what is actually proven, and what is the false-bedrock trap?

**Peel.**

1. *Why does Arm B hit 1.863× speed / 1.861× tok/J at 3072/3072 with zero flips?* Arm B adds early-pass prediction losses plus a strong step-length cap (next step ≤ 1.2% of previous, `cap=0.012`). The cap damps later-pass updates so heavily that passes 3–4 barely change the hidden state (observed max step ratios `Max2/1=Max3/2=0.012`), so the early-exit gate can stop at pass 2 with zero observable flips.
2. *Why is this not yet a Pareto win?* **False-bedrock trap (honestly disclosed in the receipt):** "beating K=4 fixed depth proves early-exit superiority." **False.** Strong damping makes passes 3–4 nearly redundant *on static language modeling*, so a fixed K=4 baseline is a strawman. Beating K=4 does **not** establish advantage over a *matched fixed K=2 shallow model* trained from scratch — that is a different training-efficiency question the experiment does not answer. The receipt itself states: "This comparison does not establish an advantage over training a fixed shallow model" and "A separately trained two pass baseline would answer a different question."
3. *What would certify it?* A matched fixed-K=2 control trained identically, plus a variable-difficulty multi-step task where later passes actually do work (so the cap isn't trivially satisfied). Neither is present.
4. *False-bedrock sieve.* Tempting stop: "1.863× with 0 flips = free speedup." **False** — the speedup is real *relative to the damped K=4 arm*, but the damping is precisely what makes later passes redundant; the comparison confounds the early-exit *policy* with the *training cap*. Certified bedrock: the measured per-seed speed/efficiency/match numbers (recomputed in Gate 4) are accurate **as a statement about Arm B vs its own K=4 fixed decode**; any claim beyond that (Pareto superiority over shallow models) is **open**.

**Bedrock (certified):** Arm B budget = 1.863×/1.861×, 3072/3072, 0 flips — *relative to matched K=4*. **Open:** matched K=2 control + variable-difficulty task.

---

## T3 — Dory live early-exit failure: why 379/384 replay but 170/384 live?

**Peel.**

1. *Why does teacher-forced replay score 379/384 (98.7%) while live autoregressive decode collapses to 170/384?* Because replay feeds the **fixed decoder's generated prefixes** (no feedback), while live decode **consumes its own output**. The gap (379→170, i.e. 5 missed on fixed prefixes vs 214 missed on own prefixes for margin) is a *state-continuity* failure, not a *readout* failure.
2. *Which state component is the dominant obstruction?* The isolated perturbation control (alternating-exit schedule, bridge output held fixed) decomposes the fourth-pass state into two groups: attention KV cache (3 pairs) vs the other recurrent tensors (22: Conv1D + DeltaNet state). Result (recomputed in Gate 4): KV substitution alone flips **1/64** (KL 0.003609) — minor; freezing pass-4 Conv1D + DeltaNet recurrent state flips **10/64** (KL 0.105222) — dominant; both = 10/64 (KL 0.113454).
3. *What does this separate?* **Readout continuity** (mapping the third-pass state to a correct next-token distribution) is *solved* by the Rank-256 bridge (348/512 isolated probe matches, lowest KL 0.4248). **Recurrent state-advance continuity** (keeping the cache/recurrent state consistent across an exit so the *next* step starts from the right state) is *not* solved — a correct early token can still leave a wrong state for the next step (all 9 conservative-rule fixed-prefix errors occurred on full passes following earlier exits).
4. *False-bedrock sieve.* Tempting stop: "the bridge readout is inaccurate, fix the bridge." **False** — replay on fixed prefixes is 98.7% accurate; the readout is fine. The obstruction is state-advance continuity. Certified bedrock: the perturbation table isolates recurrent-state freezing (10/64, KL 0.1052) as dominant over KV (1/64). **Open:** an MLP-skip / state-preserving pass 4, or a learned state-transition, to maintain recurrent-state continuity across exits.

**Bedrock (certified):** readout continuity solved (Rank-256 bridge); recurrent state-advance continuity is the dominant obstruction (dynamic 10/64 vs kv 1/64). **Open:** state-preserving pass-4 / learned transition.

---

## T4 — Certified bedrock boundary: proven vs open for Strike #7

**Proven (certified bedrock, independently recomputed in Gate 4):**
- T1: `ΔL = KL + E[(p−y)·Δl]`; v5's activation-RMS^α equalization fused into the Hadamard sign vector improves KL *and* raw PPL at zero runtime cost (Qwen 7/8, Gemma 26/32 windows vs NF4).
- T2: Arm B budget 1.863×/1.861× at 3072/3072, zero flips — *relative to matched K=4 only*.
- T3: Dory readout continuity solved (Rank-256); recurrent state-advance continuity is the dominant live-decode obstruction (dynamic 10/64 ≫ kv 1/64); live margin 170/384 vs replay 379/384.
- Hygiene/repro: 75/75 manifest, weight-free, strict-clean CUDA, 3-mode byte-identical CPU replay, 0 number discrepancies, apros 0/0.

**Open (false bedrock explicitly excluded — do not claim these):**
- T2: Pareto superiority over a matched fixed-K=2 shallow model (needs matched K=2 control + variable-difficulty multi-step task).
- T3: a state-preserving pass 4 / learned state transition that restores live early-exit agreement (the 170/384 collapse is unsolved).
- T1: a single cross-model cause for the NF4/v4 ordering (the repair ablation shows column sensitivity is causal but "does not identify a single cause across models").
- Energy numbers: uncontrolled-laptop board-only measurements, not guaranteed consistent (disclosed).

**Strike #7 targets (derived from the open bedrock):** (a) matched fixed-K=2 control + variable-difficulty task for T2; (b) MLP-skip / state-preserving pass 4 or learned state transition for T3 live decode.
