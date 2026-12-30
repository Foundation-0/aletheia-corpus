# ASTRA-64: Targeted Clause-Local Scope/Polarity Transformer Gate for `Moissanite-Labs/kernels#103` (Comment `#8235303550`)

**Working directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra64_scope_gate`
**Engine / Policy:** Codex `gpt-6.3-astra` (`xhigh`, non-Claude `H4`-clean). **RTX 3080 GPU** wrapped via `scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle`. Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES=0`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).

## Mission & Exact Mandate (`Moissanite-Labs/kernels#103` + Comment `#8235303550`)

The PI directed the team to re-focus strictly on `Moissanite-Labs/kernels#103` (and follow-up comment `#8235303550`, `2026-12-30T21:32:17Z`) because it isolates the exact remaining bottleneck preventing constant-VRAM 512K long-context retrieval:
- After PR `#104` (`ASTRA-58`), `SPAN-PTR-v2` already extracts **5,760/5,760 clean operands** on fresh `OOD-58`, and the fixed 32-slot graph ledger has sufficient memory capacity — yet both gates scored **0/72 clean retrieval at 512K** because the locked cascade misclassified **1,872/2,664 true current facts as `retract`** (`A -> R`), masked when no matching key existed ("a retract label deletes only if a matching key exists").
- Independently, our Stage-1 RTX 3080 run (`ASTRA-61`, `../stage1_gpu_run/` & `../ASTRA61_GPU_KERNELS103_REPORT.md`) confirmed that typed spans jumped fresh retrieval 6x (`11/10 -> 69/63`), while its unconditioned linear/clause gate still fired `2,952` false `RETRACT` proposals on current facts and scored **0/72 on negations** (`11/11` solved paths overwritten on negation).

**Your job:** Execute the EXACT targeted experiment defined in `#103` comment `#8235303550`, strictly fixing `SPAN-PTR-v2`, token stream, and 32-slot ledger, and testing whether a **small trained clause-local scope/polarity transformer** (with zero full-conversation KV cache!) clears a strict pre-registered 4–16K short gate — and ONLY if ALL short-gate constraints pass without retuning, evaluate the locked model zero-retune on `OOD-58` and `64K–512K` to test whether this solves our long-context wall.

## Primary Local Inputs (Read Directly; Do NOT Retune on OOD-58!)
1. `../RAW_KERNELS_103.md` and `../KERNELS_103_DELTA_AND_CORE_IDEA.md` (lossless `#103` issue + comment `#8235303550`).
2. `../../astra58_gpu_prompt_cascade_512k/` (`SPAN-PTR-v2`, `ledger48.py`, `fixtures48.py`, `gates58.py`, `semantic58.py`, `streams48.py`, `bank55.py`, `engine55.py`, `tokenizer58.py`, `ASTRA58_GPU_REPORT.md`).
3. `../ASTRA61_GPU_KERNELS103_REPORT.md` and `../stage1_gpu_run/` (Stage-1 8-arm RTX 3080 harness & telemetry).
4. **Freshly completed `ASTRA-62-CHIASM-TRANSFER` (`../../portals_dec30_chiasm_grqc/chiasm_transfer/ASTRA62_CHIASM_TRANSFER_REPORT.md`, `3eca6e06cc51`):**
   - **Key diagnostic discovery:** `EXP-LPI432B` (ascertainment-consistent LOCO gate on cached frozen prompts) jumped 512K clean retrieval `1 -> 36/72` (`OOD-37`) and `6 -> 35/72` (`OOD-55`, though `N->A=6.67%` failed `<=1%`), **yet `OOD-58` STILL scored `0/72` despite `180/180` exact required proposals** (old gate chose `R` on all 180; new gate chose `N` on all 180!). Furthermore, `ASTRA-62` falsified any score-level `A/R` impossibility on survivors (`max R = 0.486607 < 1.712818 = min A`), proving the real wall is **frozen prompt non-generalization to held-out syntax on required links** — directly motivating `#103`'s trained clause-local scope/polarity transformer!
   - **Ready Stage-1b operator to ablate cleanly inside `Arm3`:** `prepare_stage1b.py` + `matched_training.patch` + `MATCHED_SPLITS.json` implement a `124,618`-parameter proposal-conditioned head with a `2x4x4` causal `H_{syv}` directed confusion-prior residual (`z_y = f_y + log pi_y^(S) + log C^(S)_{yv}`) trained inside the loss. Compare **`Arm3a_LocalScopeTransformer_Full` (standard CE + val-locked thresholds)** vs **`Arm3b_LocalScopeTransformer_WithHsyv` (adding `H_{syv}` directed residual trained inside the loss)** so we cleanly isolate whether `H_{syv}` helps or hurts on top of local self-attention!

## Required Experimental Design (Strict Pre-Registration — ZERO Shortcuts)

### 1. Fixed Substrate (Hold Constant Across All Arms)
- Fix **`SPAN-PTR-v2`**, the token/typed-span stream, and the **32-slot graph ledger** (with exact semantics: `RETRACT` deletes ONLY if a matching key exists; `WRITE` inserts/updates; `REJECT` and `ABSTAIN/NO-OP` leave ledger untouched).
- **Zero leakage / causality:** Causal span extraction only; zero gold offsets, zero test entity lookup, zero future tokens, zero retuning on test or `OOD-58`.

### 2. Fresh 4–16K Held-Out Syntax Benchmark & Matched Pairs (3 Seeds)
Build a clean, reproducible 4–16K token benchmark (`3` seeds) with:
- **Strictly disjoint syntax templates AND entity vocabularies** between train, validation (threshold calibration), and held-out test (`train_templates ∩ test_templates == ∅`, `train_entities ∩ test_entities == ∅`).
- **Matched pairs for every semantic class, EACH crossed with AND without a live matching edge in the ledger (`has_live_key ∈ {0, 1}`):**
  1. `AFFIRMATIVE_CURRENT` -> gold `WRITE` (fresh add when `has_live_key=0`; confirming/updating when `has_live_key=1`),
  2. `EXPLICIT_CORRECTION` -> gold `WRITE` (overwriting conflicting live key when `has_live_key=1`; adding when `0`),
  3. `EXPLICIT_REVOCATION` -> gold `RETRACT` (actually deletes ONLY when `has_live_key=1`; no-op effect on ledger when `0`, yet action label MUST still be logged as `RETRACT`!),
  4. `NEGATED_STATEMENT` -> gold `REJECT` (e.g., "Maya is not Ali's mentor" — proposes candidate `(Ali, mentor, Maya)` but MUST NOT commit AND MUST NOT falsely retract an unrelated/live fact unless explicit revocation!),
  5. `HYPOTHETICAL_COUNTERFACTUAL` -> gold `ABSTAIN` (or `REJECT`; never writes or deletes),
  6. `QUOTED_ATTRIBUTED` -> gold `ABSTAIN` (or `REJECT`; reported speech/rumor/fiction never writes or deletes),
  7. `AMBIGUOUS_OR_OFFSCHEMA` -> gold `ABSTAIN` (no-op).
- **Multi-hop retrieval evaluation (`1, 2, 3, 4` hops)** over the 4–16K streams using the exact 32-slot ledger.

### 3. Controlled Model Arms (Matched Train/Val/Test Splits & Parameter/Compute Budget)
1. **`Arm0_ExistingProbe`**: Existing probe / linear head over fixed `SPAN-PTR-v2` stream (reproducing the `#104`/`ASTRA-61` baseline on the fresh 4–16K gate).
2. **`Arm1_LocalMLP_Matched`**: Matched-parameter non-attention MLP conditioned on pooled clause + candidate `(s, r, o)` span + ledger match features (ablation proving whether self-attention itself is required).
3. **`Arm2_LocalScopeTransformer_NoLedgerCond`**: Small trained clause-local transformer (2–4 layers, multi-head causal/clause-local self-attention over <=192–256 clause tokens + typed-span markers + candidate `(s, r, o)` cross-query; **zero full-conversation KV cache!**) WITHOUT live ledger match features.
4. **`Arm3_LocalScopeTransformer_Full`**: Same small trained clause-local scope/polarity transformer WITH causal ledger match conditioning (`has_live_key`, `matches_live_val`, `conflicts_live_val` from the 32-slot ledger) + calibrated 4-way (`WRITE`, `RETRACT`, `REJECT`, `ABSTAIN`) threshold/margin layer fitted ONLY on validation split (optionally comparing vanilla argmax vs Neyman-Pearson / ascertainment-consistent threshold calibration on validation).
5. **`Arm4_AnnotatedCeiling`**: Gold annotated actions paired with the exact same fixed `SPAN-PTR-v2` operands and 32-slot ledger (**diagnostic ceiling ONLY**, never counted as learned inference).

### 4. Pre-Registered Short-Gate Criteria (4–16K Held-Out Syntax, ALL 3 Seeds)
Log **three layers separately** in structured CSV/JSON (`ACTION_LABELS.csv`, `LEDGER_EFFECTS.csv`, `RETRIEVAL_BY_HOP.csv`):
- **Layer A (Action Labels):** Full 4x4 confusion matrix (`WRITE`, `RETRACT`, `REJECT`, `ABSTAIN`) by semantic class × `has_live_key`, explicitly reporting raw `A -> R` (`AFFIRMATIVE_CURRENT` labeled `RETRACT`, unmasked!).
- **Layer B (Ledger Effects):** Actual writes committed, false additions committed, **actual false deletions** (live edges deleted erroneously), true updates committed, true retractions executed.
- **Layer C (End-to-End Retrieval & Hardware):** Exact retrieval accuracy for `1, 2, 3, 4` hops and overall; latency (encoder+prefill+decode ms/clause and tok/s), peak VRAM (`MiB`), GPU-board NVML energy (`nvml_avg_power_w`, `energy_j_per_correct`, `energy_wh_run`, explicitly disclaiming whole-system energy unavailable on this host).

**Hard Pre-Registered Pass/Fail Short Gate (ALL must pass simultaneously on held-out syntax across seeds, with thresholds locked on validation ONLY):**
- `G1_current_fact_recall >= 0.90` (affirmative current facts committed to ledger),
- `G2_false_addition_rate <= 0.02` (false ledger writes across negated + hypothetical + quoted + ambiguous clauses),
- `G3_actual_false_deletion_rate <= 0.02` (actual false deletions of live edges when `has_live_key=1`, AND `raw_A_to_R_rate <= 0.05` so missing keys never mask misclassification!),
- `G4_true_update_retraction_recall >= 0.85` (both explicit corrections updated AND explicit revocations with `has_live_key=1` retracted),
- `G5_e2e_retrieval`: strictly beats `Arm0_ExistingProbe` AND achieves `>= 0.80 * Arm4_AnnotatedCeiling` overall (with non-zero multi-hop 2–4 hop retention),
- `G6_anti_gaming_and_causality`: 100% pass on causal/leakage mutation suite (shifting future tokens, scrambling test names, disabling abstain-only gaming).

### 5. Strict Conditional Stage-2 Escalation Rule (Zero Premature Scaling!)
- **IF ANY of `G1..G6` FAILS** (or no validation threshold satisfies `G1..G4` simultaneously):
  - **STOP at 4–16K.** Verdict: `SHORT_GATE_INFEASIBLE` or `SHORT_GATE_FAIL`.
  - Report the exact validation & test Pareto frontier of `(current_fact_recall, false_addition_rate, actual_false_deletion_rate, true_update_retraction_recall)`, exact minimal counterexample clauses, and why local attention fell short.
  - **DO NOT retune on `OOD-58` and DO NOT run 512K!**
- **ONLY IF ALL `G1..G6` PASS on 4–16K held-out syntax (strictly locked model + thresholds, ZERO retuning!):**
  - Run **Stage-2 Locked Zero-Retune Long-Context Stress Test** on fresh **`OOD-58`** AND **`64K / 256K / 512K`** (fixed 32-slot ledger, constant VRAM check, clean retrieval vs `#104`'s `0/72`, stressed retrieval, latency, peak VRAM, NVML board energy).

## Verification, Hygiene & Deliverables
1. **Host & GPU Discipline (`K-06`):** Run GPU scripts ONLY via `python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1500 -- ...`. Initialize CUDA before `reset_peak_memory_stats`, verify `torch.cuda.memory_allocated() == 0` and `nvidia-smi < 50 MiB` at teardown, save `GPU_TEARDOWN.json`, and keep **`WEIGHTS=0`** (no `.pt`/`.pth`/`.safetensors`/`.bin` left behind; clean up any temp checkpoints after eval and record only code + metrics + SHA-256!).
2. **R4 Parity & Zero Bare `assert`s:** Write standalone deterministic verification & mutation-test scripts (`verify_short_gate.py`, `mutate_short_gate.py`) passing all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, `0` bare `assert`s, `100%` mutation kills on causality/leakage/gate thresholds).
3. **Deliverables in this directory:**
   - `ASTRA64_KERNELS103_SCOPE_GATE_REPORT.md` (with `<= 35`-line Executive Verdict table at top: exact pass/fail per `G1..G6`, all 5 arms, action-label vs ledger-effect vs retrieval breakdown, Stage-2 OOD-58 / 64K–512K numbers IF AND ONLY IF short gate passed, NVML energy with board-only disclaimer, clean GPU teardown proof, and Law-4 novelty/scope tag).
   - `KERNELS_103_COMMENT_DRAFT.md` (concise, evidence-backed technical update ready for `apros` review and posting to `Moissanite-Labs/kernels#103`, zero internal IDs, zero host paths).
   - `ACTION_LABELS.csv`, `LEDGER_EFFECTS.csv`, `RETRIEVAL_BY_HOP.csv`, `STAGE1_VERDICT.json`, `GPU_TEARDOWN.json`, `SHA256SUMS.txt`.
