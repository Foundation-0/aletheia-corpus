# PR J Receipt — Foundation-0/math0#628 (Wave 3D: Stepanov-Wronskian Roth/Vojta & Elliptic-Motive Converse)

- **PR URL:** https://github.com/Foundation-0/math0/pull/628
- **Branch:** `wave3d/roth-vojta-converse-motives`
- **Commit SHA:** `33e8e016ac0699edb7d409d3eb68145d725bd281`
- **State:** `OPEN`
- **Lean Kernel Verification:** `RothVojtaConverseMotivesEngine.lean` (`3,493L`, `import Std`, `268` theorems, `0` sorry/custom axioms/`native_decide`, `54/54` `#print axioms` clean, `lean -o` + `leanchecker --fresh RC=0`).
- **Dual R4 Verifiers:** `verify_roth_vojta_converse.py` & `independent_oracle_roth_vojta.py` — 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`), byte-identical `578 B` stdout (`be24917106f34b101cc2c31abd320d1f4837e57573dfd83938e3a965445a2834`), `0` floats, `0` bare `assert`s.
- **Live `apros` Read-Back:** `gh pr view 628 --repo Foundation-0/math0 --json body -q .body` -> `verify_apros_gate.py --dupes --strict`: **`PASS` (`0 failure(s), 0 warning(s)`)**.
- **Source Bundle:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_roth_vojta_converse_motives/` (`5/5 sha256sum -c OK`).
