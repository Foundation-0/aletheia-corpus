# Resume & Seal Deliverable (`v15_rigidity_prestress_collapse/deliverable/`)

Your previous run wrote all 14 Lean modules in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/deliverable/lean/RigidityCollapse/` (`Toolkit`, `LinAlg`, `Rigidity`, `Conic`, `Prestress`, `Definite`, `Global`, `Column`, `Cusp`, `Collapse`, `Toppling`, `Local`, `Embed`, `Checker`) before hitting the wall-clock timeout while finishing `Checker.lean` / `Suite.lean`, the exact-rational Python certificate checker, the prose docs, and `SHA256SUMS`.

## Critical Rule
**PRESERVE all existing verified files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v15_rigidity_prestress_collapse/deliverable/` — do NOT start over or discard any working Lean modules! Inspect what already compiles and finish from there.**

## Exact Remaining Steps to Complete & Seal
1. Finish `Checker.lean`, root module `RigidityCollapse.lean`, `Suite.lean` (kernel-verified genuine + tampered certificate theorems), and `check.sh` inside `deliverable/lean/`.
2. Ensure ZERO `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`, Mathlib imports, or compiler warnings across all `.lean` files.
3. Run `bash lean/check.sh` (`lake build`, `leanchecker --fresh` — NEVER `leanchecker --help`! — and `#print axioms` on EVERY declared theorem confirming only `propext`, `Classical.choice`, `Quot.sound`) and save full output to `deliverable/lean_replay.txt`.
4. Write pure-stdlib exact-rational Python scripts (`deliverable/rigidity_collapse_cert_checker.py`, `deliverable/verify_rigidity_collapse.py`, ZERO `ast.Assert` statements!) and `deliverable/certificates.json` covering all 4 pillars (genuine accepted, tampered rejected with exact structured fault tags, malformed refused, matching Lean kernel verdicts). Verify 3-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) exits 0 with 0 stderr and identical output, writing `deliverable/receipt.json`.
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write `deliverable/FINDINGS.md` (`<=35` lines), `deliverable/README.md`, and `deliverable/RIGIDITY_PRESTRESS_COLLAPSE_REPORT.md` with honest `N0`/`N1` accounting (no `N2` claims, zero internal IDs `V1..V20`/`LPI-`/`SOP-`/`EXP-Q`/`Track S`/`CS-`/`AUDIT-`/`WHY_PEEL`, zero `/home/` paths, zero usernames, zero em-dashes U+2014, zero model/vendor/CLI names).
6. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on all 3 Markdown files and fix until `0 failures, 0 warnings`.
7. Ensure ZERO `.html`, `.lake/`, `__pycache__/`, or `.pyc` files remain inside `deliverable/` (delete `deliverable/lean/.lake` and any `__pycache__` BEFORE generating `SHA256SUMS`!).
8. Generate `deliverable/SHA256SUMS` covering every file in `deliverable/` (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` reports 100% OK.
