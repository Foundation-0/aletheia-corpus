# Brief: ASTRA-66 — SOP-25 Zero-Shock Multi-Layer Residual Clause-Local Adapter + Dual Held-Out Short Gate (RTX 3080 GPU)

## Context & Exact SOP-25 Mechanistic Diagnosis
In the completed `ASTRA-64` short-gate study (`../astra64_scope_gate/ASTRA64_KERNELS103_SCOPE_GATE_REPORT.md` & `models64.py`), fixing `SPAN-PTR-v2`, frozen `Qwen2.5-1.5B-Instruct`, clause-reset tokenization, and the 32-slot `ledger48` exposed a striking expectation-mismatch inversion:
1. **`Arm 0` (`E.Gate`, `13,831` params)** achieved **`1,008/1,008` (100.0%) on ALL 3 validation seeds**, **`2,950/3,024` (97.55%) on held-out test syntax**, **`0/1,728` false writes**, **`0/1,296` false deletions**, **`72/72` `"X's r is not Y"` negations rejected**, **`216/216` live corrections**, **`202/206` extractable live revocations**, and **`2,190–3,146` feasible test cuts on ALL 3 seeds**! It failed `G1` (`368/432 = 85.2%` vs `>=90%`) ONLY because its `min(|act|+|dir|)` tie-breaker picked `(0.0, 0.0)` on the edge of the `6,500`-cell validation plateau and abstained `62/72` on one unseen framing template (`"As things stand..."`).
2. **`Arm 3a` (`Scope`, `124,618` params)** collapsed to **`61/216`** (`2,476/3,024` labels, `230` false writes, `21` false deletions, **`72/72` `"X's r is not Y"` written as facts**, `0/3` test-feasible seeds) due to THREE structural defects visible directly in `models64.py` vs `engine55.py`:
   - **(D1) Single mid-layer tap (`layer 17` only)** vs `Arm 0`'s learned softmax mix over **3 frozen layers `(10, 17, 22)`** (missing layer 22 where deep negation/epistemic scope consolidates).
   - **(D2) Destructive random `1,536 -> 24 -> 64` bottleneck (`self.proj`)** with **zero per-dim whitening (`adapt`)** and **zero dropout**, trained from scratch on 57 synthetic frames — projecting out Qwen2.5's `1,536`-d pretrained negation/scope subspace and memorizing training surface cues.
   - **(D3) Zero residual anchor to `Arm 0`'s uncompressed `3,072 -> 4` semantic readout**, plus degenerate `(0.0, 0.0)` boundary tie-breaking on a 100%-separable validation plateau.

## Mission (Falsifiable SOP-25 Repair Under Strict Dual Held-Out Short Gate)
Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra66_residual_adapter`.
Source modules available at:
- `../astra64_scope_gate/` (`design64.py`, `models64.py`, `calibrate64.py`, `replay64.py`, `sweep64.py`, etc.)
- `../../astra58_gpu_prompt_cascade_512k/` (`engine55.py`, `fit58.py`, `fit_utils.py`, `bank55.py`, `semantic58.py`, `ledger48.py`, `inputs/`, `raw/`)

Build, pre-register (BEFORE fitting!), execute on the RTX 3080 GPU via `host_resource_guard.py`, and rigorously verify **`ASTRA-66`**:

### 1. Fixed Infrastructure (Identical to ASTRA-64)
- Frozen `Qwen2.5-1.5B-Instruct` encoder (`HF_HUB_OFFLINE=1` from local cache; `WEIGHTS=0` saved on disk!).
- Reconstructed `SPAN-PTR-v2` per seed (`24017, 24043, 24089`), verified bit-exact `384/384` dev operand parity against archived `raw/dev{seed}.json`.
- Original BPE tokenizer + clause-reset boundary (zero attention across clauses; zero gold spans/entity lists at inference).
- Original 32-slot `ledger48` (plus one explicit isolated arm testing deterministic object-guarded `RETRACT`).
- Exact same `ASTRA-64` training set (`224 x 14` probes/seed) and validation set (`72 x 14` probes/seed across `4K/8K/16K`).

### 2. Anti-Overfit Dual Held-Out Test Battery (`T1` + Brand-New `T2`)
Because `ASTRA-64`'s `T1` test results have already been observed (`"As things stand..."`), evaluating ONLY on `T1` would create researcher-degrees-of-freedom bias. You MUST pre-register and lock **TWO** held-out test batteries BEFORE training:
- **Battery `T1`:** Exact `ASTRA-64` held-out test split (`3` seeds x `1,008` matched probes = `3,024` opportunities + `3 x 72 = 216` empty-ledger retrieval queries across `4K/8K/16K`).
- **Battery `T2` (BRAND-NEW Disjoint Fresh-Syntax Holdout):** Generated deterministically from a fresh seed (`seed + 66000`) with:
  - **100% disjoint surface templates** across all 7 semantic classes + query frame (verified programmatically: ZERO normalized template overlap with `ASTRA-64` train, `ASTRA-64` val, `ASTRA-64` `T1`, OR `OOD-58`!).
  - **100% disjoint generated entity names** (zero overlap with train/val/`T1`/archived pointer train) and held-out neutral prose chunks.
  - Genuine linguistic diversity across all 7 classes: epistemic/present framing (`current`), explicit updates (`correction`), explicit dismissals/terminations (`revocation`), possessive + verbal + contrastive negations (`negation`), conditional/counterfactual clauses (`hypothetical`), third-party attribution/rumors (`quoted`), and vague/off-schema mentions (`ambiguous`).
  - Same scale as `T1`: `72 x 14 = 1,008` matched probes/seed (`3,024` total) + `72` retrieval queries/seed (`216` total) across `4K/8K/16K` and `1..4` hops (`Clean`, `Stress`, `Edit+Stress`).

### 3. Matched Experimental Arms (Zero Bottleneck Crush + Exact Ablations)
All learned heads train on the exact same `384` batches of `64` (AdamW, `weight_decay=0.01`, `clip_grad_norm_=1.0`, identical batch order):
- **`Arm 0a` (`Probe_OrigCut`):** Exact `ASTRA-64` `Arm 0` (`E.Gate`, `13,831` params, layers `10,17,22`, whitened `1,536`-d, `dropout=0.35`) with original `min(|act|+|dir|)` validation tie-breaker (`(0.0, 0.0)`). Must reproduce `ASTRA-64` closely.
- **`Arm 0b` (`Probe_MaxMargin`):** Exact same trained `Arm 0` weights, paired ONLY with the **Validation-Only Max-Margin / Chebyshev Interior Point** selector below. Isolates pure calibration with zero architecture change!
- **`Arm 3a_ref` (`BottleneckTx_MaxMargin`):** Exact `ASTRA-64` `Arm 3a` (`124,618` params, layer-17 `1536->24->64`) paired with the same Validation-Only Max-Margin selector. Confirms whether calibration alone could rescue the crushed bottleneck.
- **`Arm 3R_NoLedger` (`ZeroShock_MultiLayer_ResidualAttn_NoLedger`):**
  - Anchored directly on the full-width `Arm 0` backbone (`E.Gate` over whitened multi-layer `(10, 17, 22)` `1,536`-d representations -> base logits `z_base ∈ R^4`, `dropout=0.35`).
  - Adds a **zero-shock residual clause-local span-conditioned cross-attention branch** (`z = z_base + z_res`):
    - Reads the **same whitened multi-layer `(10, 17, 22)` word states** (NEVER a raw unwhitened single-layer `1536->24` crush!).
    - Forms a span-anchored query from the whitened `[subj, rel, obj]` pooled word states + terminal state (with predicted word-type markers, zero gold spans) and runs lightweight multi-head clause-local cross-attention (with `dropout=0.35`, residual norm, and bounded low-rank projection ONLY inside the residual delta branch!) over all clause words so it can attend directly to polarity/modality/framing words (`"As things stand"`, `"not"`, `"Suppose"`, `"allegedly"`, `"amend"`, `"dismissed"`).
    - **Zero-Shock Init:** Final output projection `out_res -> 4` initialized to **`0`** (`nn.init.zeros_`), so at step 0 `z == z_base` identically!
    - Zeros all ledger flags (strictly invariant to `has_live_key` / `same_value` / `conflicting_value` — verified by `G6`).
- **`Arm 3R_Full` (`ZeroShock_MultiLayer_ResidualAttn_Ledger`):**
  - Exact same architecture and parameter count as `Arm 3R_NoLedger`, PLUS ledger flags `[has_live_key, same_value, conflicting_value]` fed into the span query + a zero-initialized ledger-state residual bias `B(flags) -> R^4` (so ledger conditioning can cleanly adjust `WRITE`/`RETRACT`/`REJECT`/`ABSTAIN` margins without disturbing `z_base`), AND **structural key-gated `RETRACT`** at decision/execution (if `has_live_key == 0`, `RETRACT` cannot delete a non-existent key; log BOTH raw pre-mask logits and ledger-gated decisions cleanly in Layer A/B!).
- **`Arm 3R_Full_ObjGuard` (`Full + Object-Guarded RETRACT`):**
  - Uses the EXACT same trained `Arm 3R_Full` weights and validation-locked cut, PLUS deterministic **object-guarded `RETRACT(key, expected_obj)`** in ledger execution: when the clause proposes an explicit valid object `y` and the live ledger holds `(x, r, live_y)` with `live_y != y`, `RETRACT` does NOT delete the mismatched live edge (preventing cross-object false deletions while keeping true revocations intact!). Verify zero degradation on true revocations (`G4`) and measure exact `G3` / retrieval delta.
- **`Arm 4` (`Annotated_Ceiling`):** Same `SPAN-PTR-v2` + gold actions on `T1` and `T2`.

### 4. Principled Validation-Only Max-Margin / Chebyshev Interior Cut Selector
- Strictly computed on **validation ONLY** BEFORE opening `T1` or `T2` (locked in `LOCK.json` with SHA-256 fingerprints of every model and cut!).
- Over the exact empirical 2D `(activity_cut, direction_cut)` grid from `ASTRA-64`:
  1. Restrict to feasible validation cells (satisfying `G1–G4` + `A->R` cap on validation; if none, fall back to minimum total violation as in `ASTRA-64` and flag infeasible).
  2. Among feasible validation cells with minimum total error (or exact validation optimum — e.g. on a 100%-accurate plateau like `Arm 0`'s `6,500` cells), **DO NOT** collapse to `(0, 0)` on the edge of the plateau! Instead select the **validation max-margin interior point**:
     - For each feasible validation point `(a, d)`, compute the exact **validation margin to nearest violation / misclassification boundary**:
       - `m_act(a) = min(a - max_{val_inactive_or_nonfact_below_a} s_act, min_{val_active_above_a} s_act - a)` (i.e. largest symmetric margin in activity-score space around `a` that stays inside the exact feasible validation band `[a_low, a_high]` — midpoint `(a_low + a_high) / 2`!),
       - `m_dir(d) = midpoint` of the exact feasible validation band `[d_low, d_high]` at `a`,
       - More precisely: define the exact **normalized 2D interior margin (Chebyshev center)** of the optimal validation feasible cell-set in score units (`maximize min(a - a_min_feas, a_max_feas - a, d - d_min_feas(a), d_max_feas(a) - d)` with deterministic tie-breaks: larger `min_margin`, then larger `a_margin + d_margin`, then smaller `|a| + |d|`).
     - Log BOTH the locked validation Max-Margin cut AND plain `(0.0, 0.0)` argmax in `OPERATING_POINTS.csv` for full transparency! Zero test cut substitution!

### 5. Exact Pre-Registered Pass/Fail & Conditional Escalation Gate
- Keep the EXACT `ASTRA-64` thresholds `G1` (`>=90%` current), `G2` (`<=2%` false additions), `G3` (`<=2%` actual false deletions & `<=5%` raw `A->R`), `G4` (`>=85%` live updates AND `>=85%` live revocations), `G5` (retrieval strictly beats `Arm 0a` on every seed AND `>= 80%` of `Arm 4` ceiling on every seed, with hits at 2, 3, and 4 hops), and `G6` (causal prefix invariance + scrambled-name provenance + `Arm 3R_NoLedger` ledger-flag invariance + constant-abstainer null failure).
- **Primary Pass Condition (`SHORT_GATE_PASS`):** A learned arm passes ALL `G1–G6` on **ALL 3 SEEDS** across **BOTH `T1` AND `T2`** using ONLY its validation-locked cut!
- **Strict Conditional Escalation to Zero-Retune `OOD-58` + `64K / 256K / 512K` RTX 3080 Benchmark:**
  - **ONLY IF** at least one learned arm clears ALL `G1–G6` on all 3 seeds across **BOTH `T1` AND `T2`** (strictly locked before test opening):
    - Pick the highest-ranking qualifying arm per pre-registered precedence (`Arm 3R_Full_ObjGuard` > `Arm 3R_Full` > `Arm 3R_NoLedger` > `Arm 0b`, and if `Arm 3R*` qualifies AND `Arm 0b` also qualifies, evaluate BOTH on `OOD-58` + `64K/256K/512K` head-to-head so we measure whether the residual local-attention + ledger head beats calibrated `Arm 0b` at 512K and on `OOD-58`!).
    - Run the **ZERO-RETUNE** `OOD-58` (`72` queries) + `64K / 256K / 512K` RTX 3080 stress test using the exact frozen weights and validation-locked cut (ZERO `OOD-58` threshold tuning, ZERO training on `OOD-58`!).
    - Measure exact accuracy (`OOD-58` `??/72`, clean/stress `64K/256K/512K`), `tok/s`, peak VRAM (`MiB` across `4K -> 16K -> 64K -> 256K -> 512K` proving `O(1)` memory!), and real NVML board power/energy (`mean W`, `J/correct`, `Wh`, with board-only disclaimer).
  - **IF NO ARM CLEARS ALL `G1–G6` ON ALL 3 SEEDS ACROSS BOTH `T1` AND `T2`:**
    - **STOP CLEANLY AT 16K** with verdict `SHORT_GATE_INFEASIBLE` (ZERO `OOD-58` run, ZERO 512K run!). Diagnose exact minimal observed failure clauses on `T1` and `T2`!

### 6. Execution, GPU Guard, Verification & Deliverables
- Use `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`).
- Wrap ALL GPU execution via:
  `time env CUDA_VISIBLE_DEVICES=0 HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1800 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run66.py`
  (Initialize CUDA before `reset_peak_memory_stats`, collect real NVML board telemetry at 5ms cadence, flush `STAGE1_VERDICT.json` and `GPU_TEARDOWN.json` before exit, verify `memory_allocated()==0`, `memory_reserved()==0`, `nvidia-smi < 50 MiB`, and `WEIGHTS=0`!).
- Build independent CPU-only `verify_astra66.py` and `mutate_astra66.py` (`>= 60` mutations, `100%` kill rate, `0` bare `assert`s across ALL local `.py` files, `3x R4` parity `-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, `SHA256SUMS.txt` verified `RC=0`).
- Write complete report: `ASTRA66_KERNELS103_RESIDUAL_ADAPTER_REPORT.md` (with Layer A raw labels, Layer B ledger effects, Layer C retrieval by hop/condition/length for BOTH `T1` and `T2`, `Arm 0a` vs `Arm 0b` vs `Arm 3a_ref` vs `Arm 3R_NoLedger` vs `Arm 3R_Full` vs `Arm 3R_Full_ObjGuard` vs `Arm 4`, conditional `OOD-58` + `64K/256K/512K` results if unlocked, NVML board-only telemetry, Law-4 novelty/scope tag, and minimal counterexamples), plus crisp external-ready `KERNELS_103_FOLLOWUP_DRAFT.md` (zero internal IDs, zero em/en dashes, zero host paths, zero vendor names).
