# Worker Brief: `track3-hotfix-r2` — Close R1 `P1-1`, `P1-2` & `12/12` `P2`s on `Foundation-0/aletheia-frontier-specs`

Load profile: `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.
Follow **The Aletheia Method** (`SOP-11b`, `SOP-20`, `H4` zero Claude, `$0.00` CPU/Lean, `WEIGHTS=0`, `ELF=0`, keep repo **private**).

## 1. Read R1 Audit Report First
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_TRACK3_SPECS_R1_DEC05.md` (`sha256:1e9cc1ea`) via `<=120L` slices.

## 2. Close BOTH `P1`s + All `12` `P2`s in `$HOME/Projects/expedition/repos/aletheia-frontier-specs/`
1. **`P1-1` (`LICENSE`):** Replace the 17-line boilerplate notice with the complete official 201-line Apache License 2.0 text (so GitHub API resolves `spdx_id: "Apache-2.0"`).
2. **`P1-2` (`scripts/verify_specs_exact_q.py` + `specs/03`):** Cover ALL 5 missing/exact rows (`h=3`, `h=6`, `h_ctrl=2`, `h_ctrl=6`, sink-only `72.4801%`), tighten `av_mean == 0` exact check (instead of `< 4/10`), and align exact rounding parity on `raw_avalanche_mean_q` (0 floats, 0 `ast.Div`, 0 bare `assert`s!).
3. **Close all `12` `P2`s** (`DI-2` `2.00->0.40`, `+65.67pp` footnote, 12 comparators, Lean table preconds, `T1`/`T1b` split, RTX 3080 Laptop, Thm 17 ref, `bend2/` path, drop `ncclRedOpCreatePreMulSum`, dead `gershgorin_row_geom`, AST/DetReduce hardening, `specs/04:34` split).

## 3. Re-Verify & Push (`SOP-11b`)
- Re-run `lake build` + `leanchecker --fresh RC=0` (`38/38 []` axioms), `3x -I` bit-exact on `scripts/verify_specs_exact_q.py`, `>= 13` `R5` controls, `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene` (`0` leaks/host paths/internal IDs/`Bend2`).
- Commit & push to private **`Foundation-0/aletheia-frontier-specs`** `main` via standalone `git -C ... push` command (verify `gh api repos/Foundation-0/aletheia-frontier-specs/license --jq .license.spdx_id` returns `Apache-2.0` after push!).
- Write receipt `$HOME/Projects/expedition/scratch/TRACK3_HOTFIX_R2_RECEIPT.md` + append to `verification/AUDIT_LOG.md`.
- Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, commit SHA, `spdx_id`, P1/P2 closures, `3x -I`/`RC=0`/`R5` verdicts, receipt SHA) + `swarm_wait`.
