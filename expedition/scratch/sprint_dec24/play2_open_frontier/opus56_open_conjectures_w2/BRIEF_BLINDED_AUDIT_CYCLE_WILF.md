# Blinded Independent 7-Gate Audit: `CycleWilf` (`Init`-Only Lean 4.37.1)

Perform a strict, independent, blinded audit of the `Init`-only Lean 4.37.1 formalization staged at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/deliverable/`

This package is proposed as a new study (`studies/cycle-wilf-nontrivial-equivalence/`) in `Foundation-0/math0`, explicitly framed as a complete standalone `Init`-only Lean 4.37.1 formalization crediting earlier public written proofs (`Caleshu/math-conjectures`, `blakestone-x/math`, `Matthew-Eucaristo/math-problems`). Do NOT trust any summary report — verify every gate directly from source files, commands, and clean build outputs.

## Strict Audit Rules
- **Isolated Audit Copy:** Create `$HOME/.cache/aletheia-snaps/cycle_wilf_audit/` (if it exists, `chmod -R u+w` and remove it first). Copy ONLY the files listed in `deliverable/SHA256SUMS` plus `deliverable/SHA256SUMS` itself into the audit copy. Do NOT modify anything inside `deliverable/`.
- **Lean Pool & Synchronous Execution:** Wrap EACH Lean command separately using `--exec --pool lean`:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --wait-seconds 600 -- <cmd>`
  Execute `lake build --wfail`, `lake env lean AxiomAudit.lean`, and `lake env "$HOME/.local/bin/leanchecker" --fresh CycleWilf` as **THREE SEPARATE SYNCHRONOUS COMMANDS** (zero background loops, zero `sleep`).
- Set `PYTHONDONTWRITEBYTECODE=1`.

## The 7 Mandatory Audit Gates
1. **Checksum & Manifest Integrity:**
   - Run `(cd deliverable && sha256sum -c SHA256SUMS)` and verify 100% OK.
   - Verify `deliverable/lean-toolchain` is `leanprover/lean4:v4.37.1`, `deliverable/lake-manifest.json` has `"packages": []`, and `deliverable/` has ZERO `.lake/`, `__pycache__/`, `*.pyc`, or ELF binaries.
   - Copy ONLY checksummed files + `SHA256SUMS` into `$HOME/.cache/aletheia-snaps/cycle_wilf_audit/` and verify `sha256sum -c SHA256SUMS` passes inside the audit copy.
2. **Clean Build & Independent Kernel Checker (in audit copy):**
   - Command 1: `lake build --wfail` (`BUILD_RC=0`).
   - Command 2: `lake env lean AxiomAudit.lean` (`AUDIT_RC=0`).
   - Command 3: `lake env "$HOME/.local/bin/leanchecker" --fresh CycleWilf` (`LEANCHECKER_RC=0`).
3. **Axiom & Trust Boundary Audit:**
   - Read `AxiomAudit.lean` line-by-line to confirm it inspects EVERY declaration in the `CycleWilf` namespace via `Lean.collectAxioms`, rejects any axiom outside `{propext, Quot.sound}`, rejects any import outside `Init`, and fails if declaration count is 0.
   - Grep every `*.lean` file in the audit copy for `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `native_decide`, `ofReduceBool`, `trustCompiler`, `Classical.choice`, `@[extern` (require zero actual hits outside comments/audit checks).
4. **Mathematical Non-Vacuity, Exact Definition Fidelity & Law-4 Credit:**
   - Read the core definitions (`CycleContains`, `cav`, `IsCard`, `rc`, inverse, involution `phi`) and main theorems (`nontrivial_equivalence`, `nontrivial_equivalence_sets`, `cav_plus_rc`, `nontrivial_every_size`, `witness_values`, `isCard_cav`, `IsCard.unique`) and compare them directly against `raw/finalists_exact_diffs.txt` (`#12709` diff) and `raw/arxiv_2612.29990.txt` (§2.1, Question 7.1):
     - Confirm `CycleContains` faithfully matches the exact cycle-pattern containment definition (strictly monotone embedding `f : Fin k -> Fin n` preserving first-return transitions inside `range f`), with zero vacuity or hidden degeneracy.
     - Confirm `σ = (0,2,3,5,1,4)` and `τ = (0,2,5,1,3,4)` are genuinely verified to satisfy `τ ∉ {σ, σ⁻¹, rc(σ), rc(σ)⁻¹}` and `cav_n(σ) = cav_n(τ)` for ALL `n`.
     - Confirm `deliverable/README.md` honestly credits the earlier written answers (`Caleshu/math-conjectures`, `blakestone-x/math`, `Matthew-Eucaristo/math-problems`) and does NOT falsely claim priority on the mathematical answer itself (framing accurately as a complete standalone `Init`-only Lean 4.37.1 formalization).
5. **External Prose Gate (`apros`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict deliverable/README.md` -> require `0` failures and `0` warnings.
6. **Hygiene:**
   - Scan all files in `deliverable/` for `/home/`, `shahid`, secrets, em dash `—`, broken `../`, or internal IDs (`Track S`, `LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `PLAY1`, `PLAY2`) -> require ZERO hits.
7. **Cleanup & Source Re-Check:**
   - `chmod -R u+w "$HOME/.cache/aletheia-snaps/cycle_wilf_audit"` and delete it cleanly (`rm -rf` + verify absent).
   - Re-run `(cd deliverable && sha256sum -c SHA256SUMS)` to confirm source deliverable is unmodified.

## Deliverable Output
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_open_conjectures_w2/BLINDED_AUDIT_CYCLE_WILF.md` (<= 30 lines) starting with:
`## VERDICT: PASS` or `## VERDICT: FAIL`
followed by a 7-row Markdown table with exact observed command RCs, runtimes, counts, and any non-blocking notes or blocking defects.
