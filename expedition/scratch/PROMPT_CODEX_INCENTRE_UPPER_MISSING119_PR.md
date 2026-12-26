Build, verify, and ship a Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study in `Foundation-0/incentre-lattices` closing BOTH the unformalized `144 <= n <= 511` finite cover in `mgpai22/math` (`upper-spectrum/REVIEW.md`) AND the triple-prime $n \equiv 23 \pmod{24}$ obstruction in `mgpai22/math` (`missing-119/REVIEW.md`)!

Study path: `studies/polycube-upper-cover-and-prime-gaps`
Target repo: `Foundation-0/incentre-lattices`
Branch name: `feat/polycube-upper-cover-and-prime-gaps-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/incentre_upper_missing119`

Primary certified reference inputs (read FIRST; ZERO internal IDs or host paths in the repo!):
1. `$HOME/Projects/expedition/scratch/mgpai22_upper_missing119/verify_upper_missing119.py` (`747/747` exact checks, `CERT_SHA256=89dd14d25813cf2160843c59c4c888d1c9e833b7826f4d694aa9d9e34fbae47f`).
2. `$HOME/Projects/expedition/scratch/mgpai22_upper_missing119_receipt.txt`.
3. `$HOME/.cache/aletheia-work/mgpai22_math_portal/math-sprint/results/{upper-spectrum,missing-119}/REVIEW.md` and their Lean files.
4. Existing `studies/` sibling layout (`studies/perfect-polycube-cycle-obstruction`, `studies/polyiamond-leaf-defect-exact`, `studies/odd-polygon-spectral-stability`) and `.github/workflows/` in `Foundation-0/incentre-lattices`.

Mathematical & Formalization Scope (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **Kernel-Checked Finite Cover for `144 <= n <= 511` (and Sharper Boundary `n = 143`!):**
   - Formalize the exact `upper-spectrum` interval-covering parameters (`top_interval`, `fixed_interval`, staircase / parameter-existence witnesses) in Pure-`Init` Lean `v4.36.0` and **prove by kernel-checked decision / algebraic induction** that EVERY integer $n \in [143, 511]$ (including the entire `144 <= n <= 511` transition range previously outside Lean!) has ZERO gaps in the upper polycube spectrum cover!
   - Also prove the exact algebraic monotonicity / interval overlap lemmas guaranteeing the `n >= 512` asymptotic staircase covers without gaps, plus the exact small-`n` onset witness (`n = 68`)!
2. **Exact Triple-Prime Congruence & `missing-119` Excess-16 Obstruction:**
   - Formally prove in Pure-`Init` Lean (`[]` axioms):
     - **Congruence Forcing Theorem:** If $n \ge 12$ and all three numbers $(n+3)/2$, $(n+5)/4$, and $(n+4)/3$ are integers AND primes (strictly $> 3$), then necessarily **`n ≡ 23 (mod 24)`** (exact modular proof: $4 \mid (n+5) \implies n \equiv 3 \pmod 4$, $(n+5)/4$ odd $\implies n \equiv 7 \pmod 8$, $(n+4)/3$ odd & $3 \mid (n+4) \implies n \equiv 2 \pmod 3$, hence by CRT $n \equiv 23 \pmod{24}$!!)!
     - **Exact `n = 119` Obstruction & Hull Volume:** Formally prove `61`, `31`, `41` are prime (`(119+3)/2 = 61`, `(119+5)/4 = 31`, `(119+4)/3 = 41`), exact convex-hull volume `365/3`, and exact excess `m = 6*(365/3 - 119) = 16`!
     - **Exact First-Exception Minimalities & `143` Separation:** Formally prove `n = 119` is the **UNIQUE smallest** triple-prime exception ($n \ge 12$: `23, 47, 71, 95` all fail via explicit composite factors!), prove `n = 143` is achievable via `(143+4)/3 = 49 = 7 * 7`, AND prove `n = 839` is the **second** triple-prime exception (`(839+3)/2 = 421`, `(839+5)/4 = 211`, `(839+4)/3 = 281`, all prime, with every intervening $n \equiv 23 \pmod{24}$ cleanly factored)!
     - Also prove the exact non-vacuity / realizability witnesses connecting the parameter space to the polycube volume spectrum!
3. **Standalone Exact Python Verifier (`verify_polycube_upper_cover_prime_gaps.py`):**
   - ZERO bare `assert`s, ZERO floats, deterministic JSON cert `POLYCUBE_UPPER_COVER_PRIME_GAPS_CERT.json` + `SHA256SUMS`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` failures.
   - Include full `12..100,000` triple-prime sweep (`49` exceptions, all $\ge 119$ and $\equiv 23 \pmod{24}$) AND full `143..1024` zero-gap cover verification!
4. **Verification, Hygiene & Shipping:**
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` -> `RC=0`.
   - EVERY theorem `#print axioms` MUST report `[]`.
   - Run `$HOME/.local/bin/aletheia audit-check studies/polycube-upper-cover-and-prime-gaps` -> MUST `PASS`.
   - `README.md` and PR description in Raz's direct technical voice (author **Ahraz Arifuddin**, citing `mgpai22/math` `upper-spectrum` & `missing-119`, ZERO internal IDs, ZERO host paths, ZERO AI/vendor mentions, ZERO `Co-Authored-By`).
   - Commit on branch `feat/polycube-upper-cover-and-prime-gaps-lean`, push (`git push -q -u origin feat/polycube-upper-cover-and-prime-gaps-lean`), open PR on `Foundation-0/incentre-lattices` using `gh pr create --body-file - <<'EOF'`.
5. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/incentre_upper_missing119_pr_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
