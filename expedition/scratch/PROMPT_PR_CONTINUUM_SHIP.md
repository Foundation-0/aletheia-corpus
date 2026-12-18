# Ship Foundation-0/continuum PR (`studies/h4-600cell-isotropy-audit`) — CLEAN FINISH

The worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph` (branch `feat/h4-600cell-b6-cancellation-and-oph-audit`) ALREADY has `H4IsotropyCert.lean`, `VerifyAxioms.lean`, and `verify.py` (already clean of internal paths/IDs!).

IMPORTANT:
- First delete any leftover probe files: `rm -f [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph/studies/h4-600cell-isotropy-audit/Probe_*.lean [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph/studies/h4-600cell-isotropy-audit/.lake/build/lib/lean/Probe_*`
- Note: `leanchecker --fresh` on Lean 4.36.0 checks the entire `Init` library, so it normally takes 20–90 seconds! DO NOT panic or write probe files — allow `timeout 180s`!
- ALSO: Before running `leanchecker`, make sure NO theorem in `H4IsotropyCert.lean` uses `by decide` on any integer/natural > 1000 — use `by omega` or `by rfl` (on `Nat`) or algebraic `Nat.mul_assoc`/`Nat.mul_comm` so kernel checking of `H4IsotropyCert` itself is instant (<1s on top of `Init`)!

Batch shell commands to finish in <=12 turns:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` (mandatory for `README.md` and PR body).
2. Clean up `Probe_*`, audit `H4IsotropyCert.lean` so large integer/Nat equalities (`> 1000`) use `by rfl` or `by omega` (zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`), and `chmod 644` all tracked files.
3. Run ONE batched build+verify command:
   ```bash
   cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph/studies/h4-600cell-isotropy-audit
   lake build
   timeout 180s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh H4IsotropyCert
   timeout 180s lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh VerifyAxioms
   ```
   (Confirm RC=0 and `#print axioms` shows ONLY `[propext, Classical.choice, Quot.sound]`!)
4. Run 3x R4 parity on `verify.py` in ONE batched command (`PYTHONDONTWRITEBYTECODE=1`, `-I -B`, `-I -O -B`, `-I -B -W error`), confirming identical stdout SHA-256 across all 3 runs, 0 bare `assert`s, 0 `__pycache__`.
5. Write `studies/h4-600cell-isotropy-audit/README.md` in Raz's voice (`apros` style, zero internal IDs, zero `/home/` paths) covering:
   - Exact $H_4$ / 600-cell (120 icosians in $\mathbb{Z}[\phi]^4$) spherical design & projected 3D stencil isotropy: $B_6 = B_8 = B_{10} = 0$, exact $\mathbb{Q}(\sqrt{5})$ weights (`25:32` port:seam, `25:27` McLaren port:face, `625:512:243` all-orbits 11-design).
   - Finite Jacobson stationarity audit on OPH federation models: exact identity $\mathrm{d}(S+K)[e_i - e_j] = (C_i - C_j)\ln 5$ (stationary iff $\mathrm{d}\langle C\rangle = 0$; microcanonical partition $Z = 775{,}200$; explicit fixed-volume non-stationarity witness $\mathrm{d}(S+K)[e_{0111}-e_{1111}] = \ln 5 \neq 0$).
   - Global gauge-group holonomy audit: Brauer commutator $\kappa = (1, -1_2, 1)$ lies in no $\Gamma \le \mathbb{Z}_6$, so $2.A_5$ embeds in all four quotients $G_\Gamma$, meaning seam-net holonomy does not single out $\mathbb{Z}_6$ on its own.
   - Reproducibility commands (`lake build`, `leanchecker --fresh`, `python3 -I -B verify.py`).
6. Run leak scan: `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus' studies/h4-600cell-isotropy-audit` -> 0 hits! Verify `git status` shows ONLY clean files under `studies/h4-600cell-isotropy-audit/` (no `Probe_*`, no `.lake/`, no `__pycache__/`).
7. Commit, `git push -u origin feat/h4-600cell-b6-cancellation-and-oph-audit`, open PR on `Foundation-0/continuum` (`gh pr create` with `apros` prose body, zero internal IDs/host paths).
8. Remove the temporary worktree safely (read parent repo from `cat [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph/.git` and `git -C <parent> worktree remove --force [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_continuum_h4_oph`).
9. Write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_CONTINUUM_H4_OPH_RECEIPT.md` with PR URL, commit SHA, Lean files + `leanchecker --fresh` RC=0 + axioms, `verify.py` 3x R4 SHA-256 + gate count, leak scan=0, worktree removed=YES.
