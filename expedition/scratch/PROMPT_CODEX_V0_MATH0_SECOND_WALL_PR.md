Execute a fast `V0` 1-pass PR package & ship to `Foundation-0/math0` (branch-protected org repo; reviewed before merge).

TASK:
1. Create a fresh clean clone of `Foundation-0/math0` at `/var/tmp/math0_second_wall_pr` on branch `feat/second-wall-artin-hasse-kummer` (from up-to-date `main`).
2. Add directory `projects/second-wall-artin-hasse-kummer/` containing TWO closely related verified discoveries:
   (A) **Quasimodular Second-Wall Quadratic Congruence (`M_2 = p - 1`) — Pure-Init Lean 4.36.0 + Exact-Z/Q Verifier:**
       - `Paper3SecondWallM2.lean` — copied from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_paper3_m2_lean/Paper3SecondWallM2.lean`, stripping ONLY the internal ID `U-LPI93-PAPER3-M2:` in the line-2 header comment so zero internal IDs appear in the public repo. Also add `#print axioms` verification checks in a scratch check (or verify via `lake env lean` on a temp check file outside git) confirming EVERY one of the 16 theorems prints `does not depend on any axioms` (`[]` — NO `propext`, `Quot.sound`, or `Classical.choice`!).
       - `lean-toolchain` (`leanprover/lean4:v4.36.0`) and `lakefile.toml` (`[[lean_lib]] name = "Paper3SecondWallM2"`).
       - `verify_paper3_m2.py` & `PAPER3_M2_CERT.json` — copied from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_paper3_m2_lean/` (strip any internal IDs `U-LPI93`/`LPI-`/`SOP-`/`Track`/`AUDIT-` or `/home/` host paths if present, keeping math/logic identical, and re-run `3× -I`!).
   (B) **Artin–Hasse `p^2`-Wall Cure & Kummer Irregular-Prime Selection Rule (`K = p - 2k - 1`):**
       - `verify_artin_hasse_kummer_w4.py` & `artin_hasse_kummer_cert.json` — copied from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_artin_hasse_kummer_w4/{verify_artin_hasse_kummer_w4.py,CERT.json}` (strip any internal IDs or `/home/` host paths ONLY if present, keeping math/logic identical, and re-run `3× -I`!).
   (C) **`README.md`** — concise, dense, direct mathematical prose in Ahraz Arifuddin's `apros` register (read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_lpi93_artin_hasse_kummer_w4/FINDINGS.md` and inspect `PAPER3_M2_CERT.json` summary for exact `p in {5..19}` figures!).
       - ZERO internal IDs (`U-LPI93`, `LPI-`, `SOP-`, `U-E6`, `Track`, `AUDIT-`, `EXP-`, `Wave 4`), ZERO AI/vendor/model/CLI names, ZERO `/home/` host paths!
       - Clearly report:
         1. Exact quadratic congruence at $M_2 = p - 1$ ($\Psi_{p,p-1}(q) \equiv -p L_{p-1}(q) + \frac{p^2}{2} L_{(p-1)/2}(q)^2 \pmod p$), its `p in {5..19}` exact-$\mathbb{Q}$ findings (including cusp-form / third-wall results from `PAPER3_M2_CERT.json`), and the `16` Pure-`Init` Lean `v4.36.0` kernel-certified theorems (`[]` axioms, `leanchecker --fresh RC=0`).
         2. Exact depth-invariant Fermat-quotient cure equation $R_r + h A \equiv 0 \pmod p$ (`30/30` unique genus-0 roots, honest non-existence of universal $C_s$, and CM Frobenius depth-drift obstruction), complete Artin–Hasse cure of BOTH the $p$-wall and the $p^2$-wall (`p=5, K=23, 24, d=25`: raw order `19 -> 27`, `D3 [292,317,316] -> [299,323,323]`), and exact Kummer irregular-prime selection rule $K = p - 2k - 1$ (`(37,32) -> 4`, `(59,44) -> 14`, `(67,58) -> 8`) with the $d = 9 = 3 + 3 + 3$ log-vs-exp masking threshold (`log T` gains `+1` for all three; `T` preserves only `p = 37` at `d = 5 < 9`, while cubic odd products mask `p = 67` at `d = 9` and `p = 59` at `d = 15`; plus honest regular `p = 11` signed falsifier).

3. VERIFICATION GATES (ALL MANDATORY):
   - In `projects/second-wall-artin-hasse-kummer/`:
     `flock /tmp/lean_build.lock lake build` (`RC=0`)
     `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh Paper3SecondWallM2` (`RC=0`)
     Verify `#print axioms` = `[]` (`does not depend on any axioms`) on ALL 16 theorems (via temporary check file outside git, then delete temp check file).
   - Run `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on BOTH `verify_paper3_m2.py` and `verify_artin_hasse_kummer_w4.py` (`RC=0`, `0` bare asserts, identical JSON SHA-256).
   - Remove `.lake` and any `__pycache__` before `git add` (add `.gitignore` with `.lake/` and `__pycache__/`).
   - Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan <file>` on EVERY staged file (`PASS` on all!).
   - Commit cleanly, push to `origin feat/second-wall-artin-hasse-kummer` (never force-push), and open PR via `gh pr create --repo Foundation-0/math0` (zero internal IDs, zero AI/vendor mentions).
4. Write a `<= 10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_math0_second_wall_pr_receipt.txt` with live PR URL, commit SHA, exact `p in {5..19}` + third-wall results, Lean theorem count & `#print axioms []` verdict, `leanchecker --fresh RC=0`, `3× -I PASS`, and `audit-check PASS`.
