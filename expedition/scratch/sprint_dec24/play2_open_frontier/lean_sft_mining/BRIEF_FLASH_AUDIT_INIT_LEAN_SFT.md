# Blinded 7-Gate Independent Audit: `Init`-Only Lean 4.37.1 SFT Dataset (`init-lean-437-sft-v1`) & Miner

IMPORTANT VIBE EXECUTION RULE: NEVER call `self.wait`. Run synchronous bash commands only.

## Strict Discipline & Rules
- Finish within `<= 15` minutes total.
- Read-only on BOTH target directories — NEVER mutate anything inside `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/deliverable/`!
- Use `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/init_lean_sft_audit/` as your ONLY scratch directory (NEVER `/tmp/`). Clean it up completely (`chmod -R u+w ... && rm -rf ...`) before finishing.
- Python venv for Parquet/datasets/pandas/pyarrow checks: `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`.
- Exact `apros` gate script: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py`.
- Wrap any Lean compilation with `host_resource_guard.py --exec --pool lean --wait-seconds 600 --min-mem-gib 4 --timeout-seconds 300 -- ...` (note: flag is `--wait-seconds`, NOT `--pool-wait`!).
- ZERO model/vendor/tier/CLI names anywhere in the audit report.

## Targets
1. Staged HF Dataset: `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/`
2. Miner deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/deliverable/`
3. Report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/ASTRA_INIT_LEAN_SFT_REPORT.md`

## Mandatory 7 Independent Gates
1. **Gate 1 — Checksums, Clean Tree & Offline Loading:**
   - Run `sha256sum -c SHA256SUMS` inside BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/` and `.../deliverable/` (before AND after audit!).
   - Verify 1:1 file census, zero `__pycache__`, zero `.pyc`, zero `.lake/`, zero weights inside `deliverable/`, zero bare `assert`s in Python files.
   - Using `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`, independently load EVERY split (JSONL and Parquet) in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/`, verifying exact row counts (`1,307` train / `597` validation / `817` test = `2,721` total), exact column schema, zero null/empty required fields, and 100% JSONL-vs-Parquet row parity!

2. **Gate 2 — Leak, Secret, Host-Path & Internal-ID Scan (R1):**
   - Scan ALL text/markdown/JSON/JSONL/code files in BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/` and `.../deliverable/` for: `/home/`, `shahid`, `hf_`, `ghp_`, `sk-`, `AIza`, em dashes (`—`), `Track S`, `EXP-Q`, `KG-`, `SOP-`, `CS-`, `AUDIT-`, `LPI-`, `PLAY1`, `PLAY2`, `PLAY3`, `OPUS`, `ASTRA`, `CLAUDE`, `CODEX`, `sprint_dec24`, `expedition`, `../`.
   - Zero real hits allowed (note any benign math substring false positives separately if any occur).

3. **Gate 3 — `apros` Prose Gate & HF Card Metadata:**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on EVERY `.md` file in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/` (`README.md`) and `.../deliverable/`. Must pass `0` failures, `0` warnings.
   - Verify YAML frontmatter in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/README.md` parses cleanly as valid YAML (license, task_categories, language, tags, configs/data_files if present), accurately cites `Riemann-8K` (inspiration only, no copied data/code), and accurately states attribution / provenance for both source studies (`LubellRigidity` + `Eim1Cert`).

4. **Gate 4 — Independent Zero-Shared-Code Structural, Split-Leakage & Reconstruction Verification (R2):**
   - Write an independent Python verifier in `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/init_lean_sft_audit/audit_rows.py`:
     - Verify exact task-type distribution across all 2,721 rows (`553` full proof, `443` continuation, `501` hinted proof, `671` intermediate lemmas, `553` repair — and all 5 task types present in every split).
     - Verify **ZERO theorem-ID overlap** AND **ZERO module-name overlap** across `(train, validation, test)` splits!
     - Verify **ZERO forbidden axioms** (`sorryAx`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler`, custom axioms) in every row's metadata/axiom field AND check for accidental `sorry`/`admit`/`native_decide` inside gold solutions!
     - Independently verify **100% (2,721/2,721) exact byte reconstruction** of the source files by re-applying each row's prompt/prefix + gold solution + suffix (using whatever reconstruction schema the dataset defines) against the actual source Lean modules (read-only)!
     - Verify `553/553` repair rows have non-empty, genuinely distinct buggy code vs gold solution AND non-empty authentic Lean compiler diagnostics!

5. **Gate 5 — Independent Live Lean 4.37.1 Spot Verification (under Lean admission pool):**
   - Pick a deterministic stratified sample of `10` rows (2 per exercise type, spanning train/val/test, including at least 3 repair rows) and verify in an isolated Lean 4.37.1 copy under `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/init_lean_sft_audit/lean_spot/` wrapped in `host_resource_guard.py --exec --pool lean --wait-seconds 600 --min-mem-gib 4 --timeout-seconds 300`:
     - Reconstructed gold file compiles cleanly with Lean 4.37.1 (`RC=0`), AND
     - For the sampled repair rows, the buggy mutated file ACTUALLY fails in Lean 4.37.1 (`RC != 0`) with an error matching the stored diagnostic!

6. **Gate 6 — Miner Code R4 Parity & Tests:**
   - Copy `.../deliverable/` to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/init_lean_sft_audit/miner_copy/` and run the miner's 6 unit tests across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`). Confirm all 3 modes pass with identical results.

7. **Gate 7 — Scope Honesty, Cleanup & Final Verdict:**
   - Confirm `README.md` makes ZERO overclaims (no training/generalization claims, no unmeasured Mathlib speedup ratio claim, honest note on `Eim1Cert` provenance/Git revision — note whether `Eim1Cert` PR hash should be added to the card before HF upload!).
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/init_lean_sft_audit/` (`chmod -R u+w ... && rm -rf ...`).
   - Re-verify `sha256sum -c SHA256SUMS` in BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v1/` and `.../deliverable/` (100% OK).
   - Write concise blinded report (`<= 70` lines, ZERO model/vendor/tier/CLI names) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining/BLINDED_AUDIT_INIT_LEAN_SFT.md`
   - Begin with `## VERDICT: PASS`, `## VERDICT: PASS_WITH_CAVEATS`, or `## VERDICT: FAIL` and a 7-gate table.
