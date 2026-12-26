# Finish PR on Foundation-0/continuum (`studies/h4-600cell-isotropy-audit`) — FAST SURGICAL FIX

ROOT CAUSE OF PREVIOUS TIMEOUT IDENTIFIED:
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph/studies/h4-600cell-isotropy-audit/H4IsotropyCert.lean` line 103:
`theorem microcanonical_Z : fact 20 = 775200 * fact 3 * fact 14 * fact 3 := by decide`
Unfolding `fact 20` inside `decide` blew up `leanchecker --fresh` to 14.8 GiB RAM and timed out!

FIX IMMEDIATELY (takes <5 seconds in Lean & leanchecker!):
Prove `microcanonical_Z` by cancelling `fact 14` algebraically without unfolding `fact 14`, e.g.:
```lean
theorem fact_20_eq : fact 20 = (20 * 19 * 18 * 17 * 16 * 15) * fact 14 := by
  simp only [fact, Nat.mul_assoc]
theorem microcanonical_Z : fact 20 = 775200 * fact 3 * fact 14 * fact 3 := by
  rw [fact_20_eq]
  have h3 : fact 3 = 6 := by decide
  rw [h3]
  have hmul : 20 * 19 * 18 * 17 * 16 * 15 = 775200 * 6 * 6 := by decide
  rw [hmul]
  simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
```
Also verify ALL theorems in `H4IsotropyCert.lean` use small-integer arithmetic (replace any `by decide` on large `Int`/`Nat` > 10^6 with `by omega` or `by norm_num`-free algebraic steps so `lake build` AND `lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh H4IsotropyCert` BOTH complete in <10 seconds and <500 MiB RAM!).

Be maximally efficient (batch shell commands so you finish in <=15 turns!):
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST (mandatory for `README.md` and PR body).
2. Fix `microcanonical_Z` (and check all other theorems in `H4IsotropyCert.lean` + `VerifyAxioms.lean`; ensure `chmod 644` on all tracked files). Also check `verify.py` is 100% standalone (zero `/home/` paths, zero internal IDs, passes standalone without needing any external scratch files).
3. Run in ONE batched shell command:
   - `cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph/studies/h4-600cell-isotropy-audit`
   - `lake build && timeout 60s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh H4IsotropyCert && timeout 60s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh VerifyAxioms`
   - Check 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`, standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).
4. Run 3x R4 parity on `verify.py` in ONE batched shell command (`PYTHONDONTWRITEBYTECODE=1`, `-I -B`, `-I -O -B`, `-I -B -W error`), asserting identical stdout SHA-256, 0 bare `assert`s, 0 `__pycache__`.
5. Write crisp `studies/h4-600cell-isotropy-audit/README.md` in Raz's voice (`apros` style, zero internal IDs, zero `/home/` paths) covering:
   - Exact $H_4$ / 600-cell (120 icosians in $\mathbb{Z}[\phi]^4$) spherical design & projected 3D stencil isotropy: $B_6 = B_8 = B_{10} = 0$, exact $\mathbb{Q}(\sqrt{5})$ weights (`25:32` port:seam, `25:27` McLaren port:face, `625:512:243` all-orbits 11-design).
   - Finite Jacobson stationarity audit on OPH federation models: exact identity $\mathrm{d}(S+K)[e_i - e_j] = (C_i - C_j)\ln 5$ (stationary iff $\mathrm{d}\langle C\rangle = 0$; microcanonical partition $Z = 775{,}200$; explicit fixed-volume non-stationarity witness $\mathrm{d}(S+K)[e_{0111}-e_{1111}] = \ln 5 \neq 0$).
   - Global gauge-group holonomy audit: Brauer commutator $\kappa = (1, -1_2, 1)$ lies in no $\Gamma \le \mathbb{Z}_6$, so $2.A_5$ embeds in all four quotients $G_\Gamma$, meaning seam-net holonomy does not single out $\mathbb{Z}_6$ on its own.
   - Reproducibility commands (`lake build`, `leanchecker --fresh`, `python3 -I -B verify.py`).
6. Run leak scan: `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus' studies/h4-600cell-isotropy-audit` -> 0 hits! Ensure `.gitignore` ignores `.lake/` and `__pycache__/`, `git status` shows ONLY files under `studies/h4-600cell-isotropy-audit/`.
7. Commit, `git push -u origin feat/h4-600cell-b6-cancellation-and-oph-audit`, open PR on `Foundation-0/continuum` (`gh pr create` with `apros` prose body, zero internal IDs/host paths).
8. Remove the temporary worktree safely (check parent repo from `cat [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph/.git` and `git -C <parent> worktree remove --force [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph`).
9. Write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_CONTINUUM_H4_OPH_RECEIPT.md` with PR URL, commit SHA, Lean files + `leanchecker --fresh` RC=0 + elapsed time + axioms, `verify.py` 3x R4 SHA-256 + gate count, leak scan=0, worktree removed=YES.
