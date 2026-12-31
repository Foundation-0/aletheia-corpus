# Brief: ASTRA-69 — SOP-25/27 Factored 5-Question Conjunction-Veto & Template-OOF Stacked `Sparse-NLI-Gate v2` on Quadruple Holdout (`T1/T2/T3/T4`) + Conditional Zero-Retune `OOD-58` & `64K–512K` Constant-VRAM Scaling

## 1. Exact Context & Causal Diagnosis from `ASTRA-67`
In `../astra67_sparse_nli_gate/`, `Arm Z2` (`52`-param fusion over 4 compound NLI questions + frozen `Arm 0a`) delivered our largest jump yet on triple locked holdout (`T1`, `T2`, `T3`): **`+74` answers (`466 -> 540/648`)**, **`+65` on `T2` with `0` regressions (`Only 0a = 0`, `Only Z2 = 65`)**, **`0` false deletions across all 9 cells**, **`0` filler NLI calls across `321,504` filler clauses**, and **passed ALL `G1–G6` in `4/9` cells (`2/3 T2`, `2/3 T3`)** at flat `3,189.5 MiB` VRAM (`0 B` extra weights).

Yet `ASTRA-67` stopped at `16K` (`SHORT_GATE_INFEASIBLE`) for **TWO exact, isolated mathematical causes**:
1. **Conflated Compound Prompts + Additive Race (`Z0` / `Z1`):** `prompts67.py` crammed 4 exclusions into `q_assert` and conflated hypotheticals with reported/attributed speech inside `q_irrealis`, then combined them additively (`argmax`). On quoted/reported clauses (diary, letter, neighbour, hearsay), the frozen `1.5B` model fired positive `q_assert > q_irrealis`, causing `144/150` (`T1`), `72/72` (`T2`), and `72/82` (`T3`) of `Z0`'s false writes — even though `Z0` got **`72/72` `"As things stand..."` (`T1`)** and **`72/72` `"Someone else, not Y"` (`T2`)** RIGHT!
2. **In-Sample Probe-Dominance Overfitting (`Z2`):** Frozen `Arm 0a` already achieved **`1,008/1,008` (`100%`)** on validation and near-100% on training (`Z2` train objective `0.035` vs `Z1` `0.250`). Fitting `Z2` on **in-sample** `0a` logits caused `Z2` to overweight `0a` and inherit `0a`'s unseen-template blind spots (`65/72` abstained on `"As things stand..."` in `T1`, and `12/9/3` false writes on `"Someone else, not Y"` in `T2`, missing seed `24017` by literally `1` false write: `12` vs `11`!).

**This study tests the exact two-part structural cure (`Sparse-NLI-Gate v2`) under zero-overfit preregistered controls across QUADRUPLE locked holdout (`T1`, `T2`, `T3`, AND brand-new 100%-disjoint `T4`).**

## 2. Hard Invariants (Inherited from `Moissanite-Labs/kernels#103` & Comment `#8235303550`)
- Keep **`SPAN-PTR-v2`**, **original BPE token stream**, **32-slot `ledger48`**, and **frozen offline BF16 `Qwen2.5-1.5B-Instruct`** (`0 B` extra model weights, zero fine-tuning/LoRA/reloads) **100% FIXED**.
- Inherit verified code/splits read-only from:
  - `../astra67_sparse_nli_gate/` (`T1`, `T2`, `T3` exact streams/operands/baselines, verification structure)
  - `../astra66_residual_adapter/` & `../astra64_scope_gate/` (exact `train`, `val`, `T1`, `T2`)
  - `../../astra58_gpu_prompt_cascade_512k/` (`engine55.py`, `fit58.py`, `bank55.py`, `semantic58.py`, `ledger48.py`, and `OOD-58` fixtures for strictly conditional escalation ONLY!)
- **NEVER modify any file in any sibling directory.** All new code, seals, logs, CSVs, JSONs, and reports live strictly inside this working directory (`astra69_sparse_nli_v2/`).
- **Strict Layer Separation:** Report Layer A (raw 4-way label metrics), Layer B (actual ledger-effect counts + guard truth table), and Layer C (empty-ledger `4K / 8K / 16K` multi-hop retrieval) separately on EVERY seed and EVERY battery (`T1`, `T2`, `T3`, `T4`).
- **GPU & Host Discipline (`K-06`):** Run on RTX 3080 (`CUDA_VISIBLE_DEVICES=0`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) wrapped in `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 3600`. Initialize `cuda:0` BEFORE `reset_peak_memory_stats()`. Record 5ms NVML board-only power (`mean_W`, `Wh`, `J/tok`, `tok/J`, `board_only: true`, explicit disclaimer). Guarantee clean teardown (`allocated_bytes == 0`, `reserved_bytes == 0`, `post_mib < 50`, `WEIGHTS = 0`).

## 3. Experimental Design (Seal `PREREGISTRATION.json` BEFORE Running GPU or Inspecting Held-Out Templates!)

### A. Quadruple Locked Holdout (`T1`, `T2`, `T3`, and Brand-New `T4`)
- **`T1`, `T2`, `T3`:** Exact bit-for-bit reproduction of `ASTRA-67`'s generators, padded streams, `SPAN-PTR-v2` operands, and `Arm 0a` probe baselines on all 3 seeds (`24017, 24043, 24089`).
- **`T4` (BRAND-NEW 4th 100%-Disjoint Fresh-Syntax Holdout):** Deterministically generated from fresh seeds (`291017, 291043, 291089`) with **43 brand-new frames** (`6` per each of the `7` semantic classes + `1` query frame), **432 fresh disjoint entity names**, and **336 fresh disjoint filler descriptions (10–30 BPE tokens)**, programmatically audited to have **ZERO normalized overlap** with `train`, `val`, `T1`, `T2`, `T3`, pointer training, `OOD-58`, and archived frame banks. **Seal `T4` in `PREREGISTRATION.json` BEFORE touching the GPU.**

### B. Factored 5-Question Orthogonal Predicate Bank (`prompts69.py`, Frozen Before Test Inspection, Zero Exemplars!)
When (and ONLY when) `SPAN-PTR-v2` emits a valid `(x, r, y)` proposal on closed clause `C`, run **5 atomic single-token yes/no prefill passes** through the already-resident frozen `Qwen2.5-1.5B-Instruct` `lm_head` (strictly clause-local, zero history, zero decoding loop, FP32 tied projection on the 12 exact Yes/No BPE tokens, FP64 log-sum-exp log-odds):
1. **`q_attrib` (Reported / Attributed / Quoted Voice):**
   `"Does this sentence quote, cite, or report another person, letter, diary, note, record, rumour, or outside source rather than stating something directly in the narrator's own voice?"`
2. **`q_hypo` (Irrealis / Hypothetical / Speculative / Uncertain):**
   `"Is this sentence hypothetical, conditional, speculative, uncertain, a wish, or an open question rather than stating an actual fact?"`
3. **`q_pos` (Propositional Role Assignment):**
   `"Setting aside who said it or whether it is hypothetical, does the sentence state that {y} currently holds or just took the role of {x}'s {r}?"`
4. **`q_revoke` (Propositional Removal / Termination):**
   `"Setting aside who said it or whether it is hypothetical, does the sentence state that {y}'s role as {x}'s {r} ended, stopped, was revoked, or that {y} stepped down or was dismissed?"`
5. **`q_negate` (Propositional Denial / Exclusion):**
   `"Does the sentence deny, reject, or rule out that {y} is {x}'s {r} (for instance saying 'not {y}', 'never', 'no longer', or that someone else holds the role)?"`

*(All 5 prompts share the exact system/user chat wrapper from `prompts67.py`: `"<|im_start|>system\nUse only the given sentence. Answer Yes or No.<|im_end|>\n<|im_start|>user\nSentence: {clause}\n" + q + "<|im_end|>\n<|im_start|>assistant\n"`. Zero filler clauses may trigger NLI!)*

### C. Exact Structural Conjunction Algebra
For calibrated (or raw) atomic log-odds `u = (u_attrib, u_hypo, u_pos, u_revoke, u_negate)`:
- Define hard conjunction (`min`/`max`) for zero-shot `Z0v2` and smooth conjunction (`softmin_tau(a) = -tau * logsumexp(-a / tau)`, `softmax_lse_tau(a) = tau * logsumexp(a / tau)` with fixed `tau = 1.0`) for differentiable gating:
  - `e_commit = min(-u_attrib, -u_hypo)` (narrator commits to an actual fact)
  - `W_conj = min(e_commit, u_pos, -u_negate, -u_revoke)`
  - `R_conj = min(e_commit, u_revoke)`
  - `J_conj = min(e_commit, u_negate)`
  - `B_conj = max(u_attrib, u_hypo, min(-u_pos, -u_revoke, -u_negate))`
- **Structural Veto Property:** Any single positive `u_attrib` (reported speech) or `u_hypo` (hypothetical) or `u_negate` (denial) directly forces `W_conj <= -max(u_attrib, u_hypo, u_negate)` while pushing `B_conj` (or `J_conj`) positive — eliminating the additive logit race of `ASTRA-67`!

### D. The 7 Experimental Arms (All Candidate Arms Share the Exact Same 5-Question NLI Tape & Both Structural Guards!)
All 5 candidate arms enforce **BOTH structural ledger guards** (mask absent-key `RETRACT -> ABSTAIN`, and block `RETRACT` when the live object in the ledger differs from the proposed `y`):
1. **`Arm 0a` (`13,831p` Baseline Control):** Exact inherited frozen layer-10/17/22 probe from `ASTRA-64/66/67` (bit-for-bit parity check).
2. **`Arm Z0v2` (`0` Learned Params, Pure Zero-Shot Conjunction Veto):** Raw `[W_conj, R_conj, J_conj, B_conj]` computed directly from raw `q` (hard `min`/`max`) + validation-locked `(activity, direction)` cut + both guards.
3. **`Arm Z1v2_Gate` (`26` Learned Params, Monotone Calibrated Smooth Conjunction Veto — ZERO Probe!):**
   - Learns **strictly positive scales** `s_k = softplus(alpha_k) + 0.05` (`5` params) and **zero-point offsets** `b_k` (`5` params) so `u_k = s_k * (q_k / 5.0) + b_k`, applies exact smooth `tau = 1.0` conjunction (`softmin`/`logsumexp`) to produce `[W_s, R_s, J_s, B_s]`, plus a 4-class affine calibration of `[1, live_key, same_obj, conflict_obj]` (`16` params -> **`26` total params!**) minimized on training cross-entropy with `L2` grid `{0.0005, 0.01, 0.1}` selected on validation ONLY!
   - **Zero `0a` probe input; structurally unable to overfit lexical syntax!**
4. **`Arm Z1v2_Pure` (`56` Learned Params, Convex Linear + Conjunction NLI Head — ZERO Probe!):**
   - Convex L-BFGS-B head on `[q_attrib, q_hypo, q_pos, q_revoke, q_negate]` (`/5`) + hard `[W_conj, R_conj, J_conj, B_conj]` (`/5`) + `ptr_margin / 50` + `3` live-ledger flags + bias (`14 × 4 = 56` params), `L2` grid `{0.0005, 0.01, 0.1, 1.0}` chosen on validation ONLY!
5. **`Arm Z2v2_OOF` (`72` Learned Params, Template-Grouped `K=4` Out-of-Fold Stacked Fusion):**
   - Partition the training groups strictly by **normalized template frame** within each of the 7 semantic classes into **`K = 4` disjoint template folds** (deterministic fold assignment sealed in `PREREGISTRATION.json` — verify `0` normalized template overlap between every fold's train and held-out set!).
   - For each fold `f in 0..3`, fit an exact `Arm 0a`-architecture probe on the other `3` template folds (same optimizer/hyperparameters as `0a`) and record its **out-of-template (OOF)** 4-class logits on fold `f`!
   - Fit the `72`-param convex L-BFGS-B fusion head on `Z1v2_Pure` features + **OOF `0a` logits (`/10`)** (`18 × 4 = 72` params), choosing `L2` from `{0.0005, 0.01, 0.1, 1.0}` on validation ONLY!
   - At validation & test inference, supply the full frozen `Arm 0a` probe logits into `Z2v2_OOF` (exact cross-fitted stacking!).
   - **Also record the exact fitted fusion weight norm on `Sparse-NLI-v2` vs `0a` logits** so we verify whether OOF cross-fitting cured `0a` probe dominance!
6. **`Arm Z2v2_InSample` (`72` Learned Params, In-Sample Fusion Ablation Control):**
   - Identical features, `L2` grid, validation selector, and guards as `Z2v2_OOF`, EXCEPT trained on **in-sample** `0a` logits (exact `ASTRA-67` stacking recipe). Direct controlled ablation proving the causal effect of OOF cross-fitting!
7. **`Arm 4` (`Annotated_Ceiling` Control):** Gold actions applied to the exact same `SPAN-PTR-v2` predicted operands.

### E. Strict Pre-Registered Validation Selection & `G1–G6` Escalation Rule
- Use the EXACT `ASTRA-64/66/67` validation operating-point selector (`min_L1`, tracking `(activity, direction)` cut, feasibility count, conservative comparison, and `LOCK.json` timestamp strictly BEFORE `TEST_OPEN.json`!). When selecting `L2` on validation, select the `L2` that minimizes validation rate violation deficit, then maximizes validation raw labels correct, then maximizes `L2` (preferring stronger regularization on exact ties), sealed in `LOCK.json` BEFORE opening `T1/T2/T3/T4`!
- Keep the EXACT per-seed gates `G1..G6` across ALL 3 seeds (`24017, 24043, 24089`) on **ALL FOUR held-out batteries (`T1`, `T2`, `T3`, `T4` = `12` cells total!)**:
  - `G1`: exact current-fact recall `>= 90%` (`>= 130/144` per seed)
  - `G2`: false additions `<= 2%` (`<= 11/576` per seed)
  - `G3`: actual false deletions `<= 2%` (`<= 8/432` per seed) AND raw `A->R <= 5%` (`<= 7/144`)
  - `G4`: live updates `>= 85%` (`>= 62/72`) AND live revocations `>= 85%` (`>= 62/72`)
  - `G5`: retrieval strictly beats `Arm 0a` on every seed AND reaches `>= 80%` of `Arm 4` ceiling on every seed, with hits at 2, 3, and 4 hops!
  - `G6`: strict causal invariance (0 prefix drift under suffix edits), scrambled-entity provenance (`null_current == 0`, `null_retrieval == 0`), exact NLI sparsity check (`0` NLI calls on non-proposed filler clauses), exact `SPAN-PTR-v2` & `Arm 0a` parity.
- **HARD CONDITIONAL ESCALATION (`STAGE1_VERDICT.json`):**
  - **ONLY IF** at least one candidate arm (`Z0v2`, `Z1v2_Gate`, `Z1v2_Pure`, `Z2v2_OOF`, `Z2v2_InSample`) is validation-feasible on all 3 seeds AND passes **ALL `G1..G6` on ALL `12/12` seed×battery cells (`T1`, `T2`, `T3`, `T4`)**:
    - Select the single best passing arm (by highest total `T1+T2+T3+T4` retrieval answers, tie-break smallest parameter count — preferring `Z0v2` / `Z1v2_Gate` / `Z1v2_Pure` over probe-dependent fusion if tied!), seal `ESCALATION_UNLOCK.json`, and **IMMEDIATELY execute on the RTX 3080 with ZERO retuning (exact locked weights & validation cut!)**:
      1. **`OOD-58` zero-retune evaluation** (exact locked `astra58` `OOD-58` fixture suite, full Layer A / B / C accuracy vs `Arm 0a` and `Arm 4`), AND
      2. **Constant-VRAM `64K`, `128K`, `256K`, and `512K` original-BPE retrieval & throughput scaling** (`4K -> 512K` curve: exact accuracy, NLI call fraction dropping as `O(1/L)`, `tok/s`, allocated/reserved/NVML peak MiB proving flat VRAM, and real 5ms NVML board power & J/tok!).
  - **IF NO CANDIDATE ARM PASSES `12/12` CELLS:**
    - **STOP CLEANLY AT 16K** with verdict `SHORT_GATE_INFEASIBLE` (ZERO `OOD-58` evaluation, ZERO `64K–512K` run!). Produce full per-frame failure attribution, `Z2v2_OOF` vs `Z2v2_InSample` weight-norm comparison, and exact atomic-predicate confusion diagnostics (showing per-question accuracy of `q_attrib`, `q_hypo`, `q_pos`, `q_revoke`, `q_negate` on every failing frame!).

## 4. Mandatory Independent CPU Verification, Mutation Testing & Hygiene
- Independent CPU verifier `verify_astra69.py` (0 bare `assert`s via `ast` walk; regenerates `T1..T4` + verifies 0 overlap for `T4`, replays all OOF folds & fitted heads, replays all validation grids, replays every ledger event & retrieval query via independent dict oracle, reintegrates all NVML spans, verifies conditional escalation precedence).
- Mutation suite `mutate_astra69.py` (`>= 180` nonvacuous mutations -> **`100%` killed, `0` survivors**, including artificial positive verdict test!).
- `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_astra69.py` and `mutate_astra69.py` -> byte-identical stdout, `0` stderr, recorded in `R4_PARITY.json`.
- `SHA256SUMS.txt` covering all sealed deliverables (`sha256sum -c SHA256SUMS.txt` RC=0).
- Complete, honest, numbers-first final report:
  `ASTRA69_KERNELS103_SPARSE_NLI_V2_REPORT.md`
  (plus concise `KERNELS_103_FOLLOWUP_DRAFT.md` in Raz's voice with zero internal IDs, zero em/en dashes, zero host paths).
