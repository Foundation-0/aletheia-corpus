# Phase-2 Trophy PR Package: Complete Multipartite Generic Global Rigidity in All Dimensions (`Foundation-0/math0`)

You are staging a clean, publication-grade Phase-2 PR package for `Foundation-0/math0` under `./math0_pr_stage/studies/complete-multipartite-global-rigidity/`.

Read:
- `./MULTIPARTITE_GLOBAL_RIGIDITY_BREAKTHROUGH.md` (complete proof + 7-branch $\rho$ formula + Hendrickson classification)
- `./NEON_AUDIT_GLOBAL_RIGIDITY.md` (cross-family audit — incorporate ALL 3 minor referee polish notes: `b=0` ref, `b=1` centre uniqueness, `d=1` $\lambda = y_e$ interior fold!)
- `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (mandatory external prose rules for `README.md` and `PR_BODY.md`).

## REQUIRED DELIVERABLES inside `./math0_pr_stage/studies/complete-multipartite-global-rigidity/`
1. **`CompleteMultipartiteGlobalRigidity.lean`** (standalone pure-`Init` Lean `4.37.1`, **ZERO imports**, **ZERO `sorry`/`admit`/`axiom`/`native_decide`/`bv_decide`**, every major theorem `#print axioms`-clean on standard axioms only):
   - Formalize the exact parameter algebra (`m`, `b`, `t`, `sigma`, `theta`, `mu`), the complete 7-branch maximum stress-matrix rank function $\rho \in \{0, m, 4\lfloor t/2\rfloor, 2b\}$, total-order / disjointness / exhaustiveness proofs across all $d \ge 1$,
   - Formalize the global rigidity criterion (`Corollary 1`), Hendrickson counterexample & coloop classification (`Corollary 2`), odd-$t$ star-vs-triangle tie separation (`4\lfloor t/2\rfloor < 2b` vs even-$t$ equality), inactive-leaf rank jump, and exact kernel-checked arithmetic/modular certificates for the flagship witnesses ($K_{12,9,6,2}$ at $d=13$, $K_{16,12,9}$ at $d=15$, $K_{16,12,9,5}$ at $d=19$, $K_{21,18,12}$ at $d=20$, plus minimal Hendrickson counterexamples).
   - **CRITICAL HOST SAFETY (`K-06`):**
     - NEVER run `leanchecker --help` or `leanchecker -h` (17.7 GiB OOM bug in Lean 4.37.1!).
     - Wrap `lean -M 4096 -o` and `leanchecker --fresh` with `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --min-mem-gib 6.0 --exec -- ...` (retry every 10s up to 180s if `ERROR[POOL_FULL]`).
     - Record exact `lean -M 4096 -o` and `leanchecker --fresh` timings + `#print axioms` output in `VERIFY_RECEIPT.txt`.
2. **`PROOF.md`**: Complete, self-contained mathematical manuscript incorporating the 3 referee polish notes from `NEON_AUDIT_GLOBAL_RIGIDITY.md`, clearly attributing prior art (`k=2` bipartite Connelly–Gortler–Theran 2021 / Jordán 2022; GHT / Derksen) and stating exact scope (`N2` on $k \ge 3$ global rigidity, closed-form $\rho$, and coloop/Hendrickson classification for all $d \ge 1$).
3. **Dual R4 3-Mode Parity Verifiers (ZERO bare `assert`s — raise explicit `ValueError`/`RuntimeError`!):**
   - `verify_rigidity_formula.py`: pure-stdlib exact rational/modular equilibrium-stress rank verifier checking the 7-branch $\rho$ formula, Hendrickson counterexamples, and all flagship witnesses (`<10s` CPU).
   - `verify_gale_duality.py`: independent zero-shared-code Gale-transform / cubic-vanishing verifier (`<10s` CPU).
   - Run BOTH under all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and verify identical SHA-256 stdout digests across all 3 modes!
4. **`SHA256SUMS.txt`**: checksums of all study files (`sha256sum -c SHA256SUMS.txt` PASS).
5. **`README.md` & `PR_BODY.md`**:
   - MUST pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` with `0 errors / 0 warnings`!
   - ZERO `/home/` host paths, ZERO internal IDs (`LPI-*`/`SOP-*`/`K-*`/`N0`/`N1`/`N2`), ZERO vendor/model/CLI names, British English, ASCII punctuation only (`-` not em/en dash, straight quotes), include the standard automated-posting blockquote in `PR_BODY.md`.
6. Write a concise summary receipt to `./math0_pr_stage/STAGE_RECEIPT.md` (`<=60` lines). Do NOT push or open the PR on GitHub (orchestrator handles `git push` / `gh pr create` cleanly).
