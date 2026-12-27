# Finish Sealing Lean 4 Formal-Conjectures Proofs (Continuants, FranelValuations, BinaryCertificate, PolygonalScreening)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/portal_dec26_conjectures_laver/deliverable/`

`lean4/` ALREADY has ALL 4 Lean modules compiled (`BUILD.log`, `AXIOM_AUDIT.txt` showing 17/17 theorems with ONLY standard axioms `[propext, Classical.choice, Quot.sound]`, zero `sorry`) AND `leanchecker-BinaryCertificate.log` and `leanchecker-PolygonalScreening.log` ALREADY passed. The previous run hit wall-clock timeout right during the final `leanchecker --fresh` replay on `Continuants` and `FranelValuations`.

## Exact Steps to Complete and Seal
1. Inside `lean4/` (with `CUDA_VISIBLE_DEVICES="" LEAN_NUM_THREADS=4` and `ulimit -s 65536`):
   - Generate `leanchecker-Continuants.log` and `leanchecker-FranelValuations.log` in the EXACT format expected by `verify.sh` (using `lake env "$HOME/.local/bin/leanchecker" --fresh <Module>`).
   - Run `bash verify.sh` end-to-end and confirm exit code `0` across ALL 4 modules (`BinaryCertificate`, `Continuants`, `FranelValuations`, `PolygonalScreening`), `GenerateBinary.py` byte match, `lake --wfail build`, `AXIOM_AUDIT.txt` byte match, and `check_audit.py` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`).
2. Check 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `lean4/GenerateBinary.py` (just stdout check/syntax/cmp), `lean4/check_audit.py`, AND `../round2/verify_round2.py` + `../round2/verify_round2_laver.py` (if present). Confirm zero bare `assert` statements in all Python files under `deliverable/`.
3. Write `deliverable/FINDINGS_ROUND2_LEAN.md` (`<= 40` lines):
   - Concise summary of all 17 kernel-verified Lean 4 theorems across the 4 modules (`Continuants` = Formal Conjectures #12502 / MathOverflow 487169; `FranelValuations` + `BinaryCertificate` = Formal Conjectures #12529; `PolygonalScreening` = Formal Conjectures #9678 `optimum_5 = 40` and `optimum_7 = 25`), exact axiom audit (`[propext, Classical.choice, Quot.sound]`, zero `sorry`, `leanchecker --fresh` RC=0 on all 4 modules), exact `GenerateBinary.py` deterministic certificate reproducibility, and exact 3-mode Python parity status.
   - NO em-dashes (U+2014), NO `/home/` paths, NO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `R4`, `Wave-*`, `Round-*`), NO promotional fluff.
   - Verify with `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/FINDINGS_ROUND2_LEAN.md --dupes --strict` (`0/0` PASS).
4. Seal `deliverable/SHA256SUMS` covering all deliverable files EXCLUDING `.lake/` and `__pycache__/` and `SHA256SUMS` itself, and verify `sha256sum -c SHA256SUMS` exits `0` from `deliverable/`.
5. Confirm zero stray `lean` or `lake` processes remain running when done.
