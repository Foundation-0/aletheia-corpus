# Worker Brief: `fix-pure-init-r1` (Close All `10/10 P1 + 7/7 P2` on `EXP-PURE-INIT-AXIOM-TOMOGRAPHY`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first.
Work strictly inside `$HOME/Projects/expedition/studies/pure_init_axiom_tomography/` (0 local GPU, 0 git writes to `wc-spec` or `wc-opti`).

## Task
Read `$HOME/Projects/expedition/verification/reports/AUDIT_PURE_INIT_TOMO_R1.md` and `$HOME/Projects/expedition/scratch/BLIND_AUDIT_PURE_INIT_TOMO_R1.md` in full.
Close EVERY SINGLE `P1` (`P1-1..P1-10`) and `P2` (`P2-1..P2-7`) honestly and completely:
1. **Claim & Data Fidelity (`P1-1, P1-2, P1-8, P1-9`):**
   - `P1-1`: Remove hardcoded `license_verified_live_gh_api=True`; record exact live-verified MIT license provenance / SHA-256 of raw MIT lemmas (or honestly state local MIT cache + license SHA without pretending a live API call occurred inside static `--check`!).
   - `P1-2`: Ensure `Int.instLinearOrderPackage` is genuinely probed and present in `data/axiom_tomography_matrix.json` (live Lean 4.36.0 execution!) or align prose 1:1 with exact matrix output!
   - `P1-8`: Fix `arm_c_lean_live` verification mode (`--live-lean` vs `--static-lean` scope labeling; never let `--static-lean` claim live `VerifyAxioms RC=0` without running live Lean; fix `[Quot.sound]` bucket check cleanly!).
   - `P1-9`: Scope §2 theorems in `STUDY_REPORT.md` & docstrings honestly to exact abstract rank / `Eq` model (zero overclaiming!).
2. **Verifier & Lexer Guards (`P1-3..P1-7, P1-10`):**
   - `P1-3..7`: Fix static `--check` so it ALWAYS rederives & enforces `overall_pass`, all `kill_gates`, and `arm_d` (R5 tamper test: `overall_pass=True` with `KG4=False` MUST FAIL!); tighten `parse_finite_float` against `1e-999` subnormal underflow-to-`0.0` & `-0.0` (`math.copysign`); tighten `validate_*` to check `r_choice == 0`, MIT `leanchecker_rc == 0`, raw `axioms`, exact summary parity, and zero silent `.get(..., [])` fallbacks!
   - `P1-10`: Fix depth-0 `let :=` header splitting in `src/pure_init_rewriter.py` (with regression test!).
3. **All `7/7 P2` items:** Fix `58+1` vs `59` prose, `88` vs `91` docstring, `s!"{...}"` / `hr"` lexer edge cases, `Classical.*`/`native_decide` static scan, missing unit/R5 tests, full `17/17` file SHAs, and Stage-4 duplicate `task_id`s / `Gemma-31B` wording.
4. **Full Verification Gates:**
   - Live `lake build` + `leanchecker --fresh RC=0` on BOTH `PureInitTomo` and `VerifyAxioms` (`0` choice/sorry/warn!).
   - `3x -I -B` bit-identical (`test_pure_init_tomo.py` + `--check` + `--live-lean --check`, `0` bare `assert`s, domain-valid R5 controls testing every single closed P1!).
   - `aletheia mutate` **`100.0%` (`0` survivors!)**.
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/studies/pure_init_axiom_tomography" --safety-scan --lean-audit --allow-project-import PureInitTomo` **`0` findings** (`PYCACHE=0`, `0` host paths, `0` secrets!).

## Done Criteria & Handoff (`SOP-17`)
Post `<=8` lines (`<=1,500 B`) `[done]` to `@coordinator` with: `10/10 P1 + 7/7 P2` closure checklist, Lean thm count + `leanchecker --fresh RC=0`, `3x -I` + `--live-lean --check` + `mutate` kill %, `audit-check` findings, and updated `STUDY_REPORT.md` & `STAGE1_VERDICT.json` SHAs. End final turn with `post_message` + `swarm_wait`.
