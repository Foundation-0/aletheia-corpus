# Independent Blinded 7-Gate Pre-Publication Audit: `init-lean-437-sft-v2` Dataset Release

## Role & Strict Blinded Independence
You are an independent adversarial dataset auditor conducting a 7-gate pre-publication audit of a Lean 4.37.1 (`Init`-only) supervised fine-tuning dataset release and its companion mining deliverable:
- **Staged Hugging Face dataset directory:** `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/`
- **Companion deliverable directory:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/deliverable/`
- **Summary report:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/ASTRA_INIT_LEAN_SFT_V2_REPORT.md`

Do NOT edit ANY file inside `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` or `deliverable/`. Place any temporary audit files inside `$HOME/.cache/aletheia-snaps/init_lean_sft_v2_audit/` and delete that directory completely (`chmod -R u+w` + `rm -rf` + `rmdir`) before finishing.

## 7 Mandatory Verification Gates
1. **Gate 1 — Integrity, License Provenance & Zero-Leak Scan:**
   - Run `sha256sum -c SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` (confirm `123/123` OK, exact count, zero unlisted stray files) and inside `deliverable/` (confirm `26/26` OK, `WEIGHTS=0`, zero stray build directories).
   - Verify `LICENSE` (Apache-2.0) and `NOTICE_UPSTREAM_LICENSE.txt` exist and match the 7 included repositories/PRs.
   - Scan ALL files in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` and `deliverable/` for forbidden leaks: `[REDACTED_SECRET:unix_home_path]`, `lean437v2.`, `aletheia`, internal IDs (`LPI-`, `SOP-`, `CS-`, `EXP-Q`, `Track S`, `AUDIT-`, `Co-Authored-By`, model/vendor/CLI names). Confirm `0` hits!
2. **Gate 2 — Independent JSONL Schema, Deduplication, Split Disjointness & Exact Count Audit:**
   - Write an independent zero-shared-code Python script (`PYTHONDONTWRITEBYTECODE=1`) in `$HOME/.cache/aletheia-snaps/init_lean_sft_v2_audit/` inspecting EVERY row in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/data/*.jsonl` (and Parquet if present):
     - Confirm exact row counts match `verification_receipt.json` and `README.md` (`train: 3171`, `validation: 1689`, `test: 1194`, total `6054` exercises across `1288` theorems and `7` studies).
     - Confirm exact per-task-type counts (`full_proof: 1288`, `proof_continuation: 952`, `hinted_proof: 1201`, `intermediate_lemma: 1325`, `proof_repair: 1288`).
     - Verify **STRICT zero train/val/test theorem leakage**: zero shared `(study, module, theorem_name)` OR identical prompt/target pairs across splits! (Check whether splits are module-grouped or study-grouped and reconcile explicitly against `README.md`!)
     - Verify zero empty/null required fields, zero `sorry`/`admit`/`axiom`/`native_decide`/`ofReduceBool`/`Classical`/`Mathlib` in any target completion or source module!
     - Verify YAML dataset card metadata in `README.md` (`dataset_info`, `splits`, `dataset_size`, `download_size`, `configs`) matches the actual files on disk!
3. **Gate 3 — Independent Reconstruction & Live Lean 4.37.1 Compile Spot-Check (Anti-Vacuity):**
   - From `data/test.jsonl` (and `data/train.jsonl`), independently reconstruct the full Lean module for at least **2 exercises from EACH of the 7 included studies (`>= 14` exercises across all 5 task types, including `proof_repair`)** and verify exact byte-for-byte reconstruction against the corresponding file in `sources/`.
   - Copy ONE complete included study from `sources/` (e.g. `CycleWilf` or `LubellRigidity`) into `$HOME/.cache/aletheia-snaps/init_lean_sft_v2_audit/spot_lean/` and run a real cold Lean 4.37.1 build + axiom check under the host guard Lean pool:
     ```bash
     python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- lake build --wfail
     python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --wait-seconds 900 -- lake env lean AxiomAudit.lean
     ```
     (If RC=2 due to transient pool contention, wait 30s and retry.) Confirm RC=0 and axioms strictly $\subseteq \{\text{propext}, \text{Quot.sound}\}$ (zero `Classical.choice`).
4. **Gate 4 — Claim-by-Claim Reconciliation (`README.md` vs `verification_receipt.json` vs Disk):**
   - Reconcile EVERY number, table cell, study name, PR/commit SHA, excluded-study witness, split count, byte count, and verification stat in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/README.md` and `ASTRA_INIT_LEAN_SFT_V2_REPORT.md` against `verification_receipt.json` and disk files. Confirm `0` mismatches!
5. **Gate 5 — R4 Miner Unit Tests (All 3 Modes):**
   - Run the miner tests inside `deliverable/` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and confirm 100% PASS with zero `__pycache__` created.
6. **Gate 6 — External Writing Quality (`apros --dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/README.md` AND `deliverable/README.md`. Confirm `0 failure(s), 0 warning(s)` on both.
7. **Gate 7 — Clean Teardown & Post-Audit Integrity:**
   - Delete `$HOME/.cache/aletheia-snaps/init_lean_sft_v2_audit/` completely (`chmod -R u+w` + `rm -rf` + `rmdir`).
   - Re-run `sha256sum -c SHA256SUMS` inside BOTH `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` and `deliverable/` confirming zero mutation.

## Output
Write a concise, evidence-backed audit report (<= 75 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/BLINDED_AUDIT_INIT_LEAN_SFT_V2.md`
Include the 7-row Gate table, exact JSONL split/leakage/count reconciliation, spot-check Lean build/axiom output, any minor notes, and a clear top-line `VERDICT: PASS` or `VERDICT: FAIL`.
