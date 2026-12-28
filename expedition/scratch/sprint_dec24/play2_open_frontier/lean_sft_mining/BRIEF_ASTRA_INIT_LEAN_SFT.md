# Astra ML/Data Systems Strike — `Init`-Only Lean 4.37.1 5-Exercise-Type SFT Corpus Miner (`LPI-414` / `Riemann-8K` Transfer)

You are building and verifying a clean-room, deterministic **5-exercise-type `Init`-only Lean 4.37.1 SFT dataset & mining pipeline**, transferring the core bare operator of `waltonfuture/Riemann-8K` (`arXiv:2612.32252`) onto our own verified, zero-`Classical.choice`, zero-Mathlib `Init`-only Lean 4.37.1 theorem corpora (`LubellRigidity`, `Eim1Cert`, `Foundation-0/math0`, `[REDACTED_SECRET:private_org_ref]`).

**Scope:** Clean-room ML/data pipeline (zero copied code/data from `Riemann-8K`, which has no GitHub license; cite `arXiv:2612.32252` honestly as methodological inspiration only!).

## Directories & Storage Hygiene (`SOP-13` / `SOP-20`)
- Miner code, receipts, tests, and executive report under:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/`
- Final concise executive report (`<= 35` lines at top) at:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/ASTRA_INIT_LEAN_SFT_REPORT.md`
- Stage the public HF dataset release package (JSONL/Parquet shards + `README.md` dataset card + `SHA256SUMS` + `DATASET_CARD_CHECK.log`) strictly OUTSIDE `expedition/` at:
  `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/` (do NOT upload to HF yet — stage cleanly for blinded audit + Nano `SOP-13` publish!).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` if `pyarrow`/`datasets`/`numpy` is needed (system Python has minimal packages; `HF_HUB_OFFLINE=1`).
- **Lean Pool Hygiene:** Two Opus 5.6 Lean jobs are currently sharing `--pool lean`. Wrap EVERY `lake build` / `lean` / `leanchecker` batch via `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --pool lean --exec --timeout-seconds 300 -- <cmd>` and NEVER hold the Lean pool for long stretches or spawn > 2 parallel Lean processes! Keep temporary workdirs inside `lean_sft_mining/work/` (NOT `/tmp`) and delete temp build dirs before finishing.

## Phase 1 — Verified Source Corpus Census (`T^0`, Zero Fabrication)
Locate and hash ONLY verified, clean-license (`MIT` / `Apache-2.0` / our own `Foundation-0` org repos) `Init`-only Lean 4.37.1 packages locally (shallow-clone `Foundation-0/math0` and/or `[REDACTED_SECRET:private_org_ref]` `--depth 1` into `lean_sft_mining/work/repos/` if needed, PLUS include our audited `LubellRigidity` at `scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures/deliverable/` and sealed `Eim1Cert` at `scratch/sprint_dec24/play2_open_frontier/opus56_eim1_cert_math0/deliverable/lean/`!):
1. Enumerate EVERY `theorem` and `lemma` across the collected `Init`-only Lean 4.37.1 modules.
2. Record exact module count, theorem count, line count, source repo + commit SHA / SHA-256, and verify ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO `Classical.choice`, ZERO custom axioms.

## Phase 2 — Clean-Room 5-Exercise-Type Deterministic Miner (Zero LLM Hallucination!)
Implement `miner/build_init_lean_sft.py` (clean stdlib Python 3, R4-compliant across `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s!) generating all **5 verified exercise types** from each qualifying multi-step theorem/lemma:
1. **`full_proof`:** Given exact imports + local declarations/context + theorem signature up to `:= by` (or `:=`), supply the complete proof.
2. **`proof_continuation`:** Given context + theorem signature + deterministic prefix of the proof (`~30%–60%` of tactic/term lines, split cleanly at valid syntax boundaries), supply the exact remaining suffix.
3. **`proof_with_hints`:** Given context + theorem signature + automatically extracted list of key helper lemmas/rewrite targets actually referenced inside the ground-truth proof body (sorted, deduplicated, strictly inside scope — zero leakage of the proof text itself!), supply the complete proof.
4. **`intermediate_lemma`:** For theorems with explicit `have h : T := ...` intermediate subgoals (or multi-theorem chains where `lemma_i` is called by `theorem_j`), hide the intermediate helper statement/proof (or ask to state & prove the bridge lemma needed by the downstream proof).
5. **`proof_repair`:** Programmatically inject realistic, verified-failing single-point mutations into the proof (e.g., dropped rewrite step, swapped tactic argument, wrong lemma name, missing `simp` arg, truncated tactic block — confirming the mutated proof ACTUALLY FAILS Lean compilation!), then pair `(broken_proof, exact_lean_error_diagnostic)` -> `repaired_verified_proof`!

## Phase 3 — Machine-Checked Reconstruction & Trust-Boundary Verification (CRITICAL!)
No unverified rows allowed!
1. **100% Reconstructibility Gate:** Every single emitted exercise MUST deterministically reconstruct the exact original compilable Lean file when `completion` is substituted into `prompt_prefix` + `prompt_suffix`, with exact byte/AST integrity against the original theorem statement (zero statement alteration!).
2. **Real Lean 4.37.1 Verification + `leanchecker --fresh` Axiom Audit:**
   - Run real Lean 4.37.1 verification on every source package AND run real Lean failure+repair confirmation on a stratified verified set (or 100% if fast!) of `proof_repair` exercises so EVERY `proof_repair` row carries a **real Lean 4.37.1 compiler error message** (zero synthetic fake error strings!).
   - Verify axiom footprint strictly `⊆ {propext, Quot.sound}` (ZERO `Classical.choice`, ZERO `sorryAx`, ZERO `Lean.ofReduceBool`, ZERO custom axioms!) across every included theorem.
3. **Train / Val / Test Split by Source Study/Module (Zero Leakage Across Splits!):**
   - Split strictly at the **study/module group level** (NEVER random row split across exercise types of the same theorem — that would leak the proof between train and test!). Verify `0` theorem-ID overlap between `train`, `val`, and `test`.

## Phase 4 — Pre-Registered Kill Gates & `SOP-27` Why-Peel
- `K-1 (Scale & Coverage)`: `>= 2,000` verified exercises across `>= 400` distinct `Init`-only theorems spanning all 5 exercise types (report exact numbers honestly if lower!).
- `K-2 (100% Reconstruction & Axiom Purity)`: `100.0%` of emitted rows pass exact reconstruction check, `0` `Classical.choice`, `0` `sorryAx`, `0` `train/val/test` theorem overlap.
- `K-3 (Real Repair Errors)`: `100.0%` of `proof_repair` rows verified to fail Lean 4.37.1 before repair and compile cleanly after repair, carrying authentic compiler diagnostics!
- Apply **SOP-27 Why-Peel (T1-T4)** on why `Init`-only Lean SFT data behaves structurally differently from Mathlib-heavy SFT data (compile speed per check, zero-choice constructive discipline, helper-lemma locality, and honest limitations such as smaller Mathlib tactic coverage!).

## Phase 5 — Stage Public HF Dataset & Local Deliverable
1. Stage under `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/`:
   - `data/train.jsonl`, `data/validation.jsonl`, `data/test.jsonl` (and `.parquet` if `pyarrow` is available in `aletheia-gpu` venv!),
   - `README.md` (HF YAML frontmatter + honest, plain-English dataset card passing `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` `0/0`, ZERO internal IDs `Track S*`/`EXP-Q*`/`SOP-*`/`LPI-*`/`CS-*`/`PLAY*`, ZERO host paths, ZERO em dashes, clear MIT/Apache-2.0 provenance & `arXiv:2612.32252` citation!),
   - `SHA256SUMS` (100% verified!).
2. Keep miner code, tests (`3`-mode R4 PASS!), and summary metrics in `lean_sft_mining/deliverable/` (`SHA256SUMS` OK, `apros 0/0`, ZERO large data shards inside `expedition/`!).
3. Clean up `lean_sft_mining/work/` and write `ASTRA_INIT_LEAN_SFT_REPORT.md` (`<= 35` lines executive summary at top!).
