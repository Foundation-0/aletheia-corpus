# ASTRA-65: Exact Streaming Theory, Multi-Constraint Gate Geometry & O(1)-Memory Cross-Clause Discourse Register for `Moissanite-Labs/kernels#103`

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra65_discourse_theory`
**Engine / Policy:** Codex `gpt-6.3-astra` (`xhigh`, **CPU-only**, `CUDA_VISIBLE_DEVICES=""` — do NOT touch the GPU; `ASTRA-64` owns the RTX 3080 right now!). Non-Claude `H4`-clean.

## Mission
The PI directed the team to focus hard on `Moissanite-Labs/kernels#103` because its architecture (graph-aware causal tokenization `T_span` + bounded clause-local transformer `F_local` + constant-size global graph ledger `G_mem` + recurrent state `R_state`, with ZERO full-conversation KV cache) is our sharpest path to breaking the long-context wall.

While `ASTRA-64` runs the RTX 3080 GPU short-gate experiment for `#103` comment `#8235303550` (clause-local scope/polarity over fixed `SPAN-PTR-v2` + 32-slot ledger), **your mission (CPU-only)** is to attack the **two deeper structural walls** exposed by `#103`, `ASTRA-61`, and `ASTRA-62` — with exact mathematics (`int`/`Fraction`, zero float in core proofs) and a clean CPU-verified architectural blueprint ready for the very next RTX 3080 wave:

### Primary Local Inputs (Read Directly)
1. `../RAW_KERNELS_103.md` and `../KERNELS_103_DELTA_AND_CORE_IDEA.md` (`#103` issue + comment `#8235303550`).
2. `../ASTRA61_GPU_KERNELS103_REPORT.md` (specifically: why `Arm 3b` cross-clause delayed retrieval scored **`0/144`** even on the `24/144` trials where ALL required names were live in memory, and why `Arm 1` scored `0/72` on negations).
3. `../../portals_dec30_chiasm_grqc/chiasm_transfer/ASTRA62_CHIASM_TRANSFER_REPORT.md` (specifically: score-level `A/R` separation on survivors `max R = 0.486607 < 1.712818 = min A`, yet `OOD-58` scored `0/72` because all `180/180` required proposals were rejected under syntax shift, AND `RETRACT` deletes by key so stale-object overwrites remain a risk).
4. `../../astra58_gpu_prompt_cascade_512k/ASTRA58_GPU_REPORT.md` (constant 32-slot VRAM at 512K).

## Required Deliverables (Exact Math + Clean Architecture — Zero Hand-Waving!)

### Part 1: Exact Streaming & Communication-Complexity Characterization of `#103` (Law 5 Stage A->B + SOP-27 Why-Peel)
Strip `#103` to bare operators `(T_span, F_local, G_mem, R_state)` and prove **exact theorems** (verified by zero-float `int`/`Fraction` oracles!):
1. **Exact Sufficiency & Necessity for `O(1)`-Memory Long-Context Retrieval:** Characterize precisely which multi-hop relational streams with updates, negations, hypotheticals, quotes, and revocations are solvable with **strictly constant memory `O(S log V)`** (no global KV cache!) and window width `W`, vs. where an exact streaming lower bound forces state growth (e.g., unresolved forward coreference chains, unbounded nested epistemic frames, or unkeyed pronoun binding).
2. **Exact Multi-Constraint Gate Feasibility Theorem (Neyman–Pearson Polytope):** Formulate the exact feasible region for a 4-way gate `{WRITE, RETRACT, REJECT, ABSTAIN}` under simultaneous `#8235303550` constraints:
   - current-fact recall `>= 1 - alpha`,
   - false additions `<= beta_add`,
   - actual false deletions `<= beta_del` (explicitly modeling the key-match masking `P(del) = P(hat_y = R, has_live_key = 1)` vs unmasked `P(hat_y = R)`!),
   - true update/retraction recall `>= 1 - gamma`.
   Prove the exact algebraic condition under which **conditioning on the 2-bit causal ledger state `(has_live_key, value_matches_live)` + object-guarded `RETRACT(key, expected_obj)`** strictly expands the feasible polytope and eliminates stale-object false deletions (`ASTRA-62` §7 open risk!). Verify on exact rational distributions & synthetic stress instances!

### Part 2: Solving `ASTRA-61`'s `0/144` Cross-Clause Delayed-Reference Wall with a Constant-Size Causal Discourse Register (`D_reg`)
Diagnose why `ASTRA-61` `Arm 3b` got **`0/144`** delayed cross-clause hits (even on `24/144` where every required entity was live in memory!) AND design the exact minimal **`O(1)`-memory causal Discourse Register `D_reg`** (e.g., fixed `K_disc <= 8` typed recency slots storing `(entity_id, role_type, last_rel, last_triple_key, epistemic_frame_bit)`) that bridges:
- Cross-clause anaphora (`"Maya is Ali's mentor. She later became Sam's advisor."`),
- Cross-clause corrections & revocations (`"Maya is Ali's mentor. Actually, scratch that."` / `"That was only a rumor."`),
- Multi-clause epistemic scope (`"Suppose for a moment that... [clause 2] ... Back to reality: ..."`),
WITHOUT restoring a growing global KV cache!
- Build a **clean, standalone, deterministic CPU Python prototype & exact stress harness** (`discourse_register_sim.py` + `verify_kernels103_theory.py` + `mutate_kernels103_theory.py`) testing:
  1. Exact zero-float proofs of Part 1 (streaming lower/upper bounds, multi-constraint feasibility polytope, key-only vs object-guarded `RETRACT` exact error bounds, `has_live_key` masking gap),
  2. Exact deterministic evaluation of `D_reg` on the **exact `ASTRA-61` delayed-reference failure patterns** (showing how `0/144` -> concrete recovery rate under strictly causal `O(1)` memory, zero gold offsets, zero test-entity lookup, plus explicit adversarial failure modes where `D_reg` MUST abstain!).
  3. Exact specification of the **Stage-2b GPU experiment (`LocalScopeTx + D_reg + Object-Guarded RETRACT`)** ready to drop onto the RTX 3080 right after `ASTRA-64` finishes!

### Part 3: Strict Verification, Hygiene & Honest Scope
- **Zero floats in core theorems/verifiers** (`int`, `fractions.Fraction` only!), **0 bare `assert` statements**, **3× R4 parity** (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout via `run_r4.py`), **`100%` mutation kill** (`mutate_kernels103_theory.py` covering causality leaks, future peeking, object-guard bypass, and polytope threshold tampering), `sha256sum -c SHA256SUMS`.
- **Law-4 honest novelty accounting:** clearly distinguish exact mathematical theorems (`N0`/`N1_provisional`), architectural proposals (`HYPOTHESIS` until GPU-verified), and exact failure/impossibility boundaries.
- **Deliverables in this directory:**
  - `ASTRA65_KERNELS103_DISCOURSE_THEORY_REPORT.md` (`<= 35`-line Executive Summary at top),
  - `verify_kernels103_theory.py`, `discourse_register_sim.py`, `mutate_kernels103_theory.py`, `run_r4.py`, `R4.json`, `SHA256SUMS`.
