# Ship Foundation-0/math0 PR for Erdős #361 (`studies/erdos-open-progress/erdos-361/`)

The worktree `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361` (branch `feat/erdos-361-involution-reduction`) ALREADY has `Erdos361Involution.lean` compiled (`Erdos361Involution.olean` exists!). Be maximally efficient (batch bash calls so you finish in <=15 tool turns!).

Steps:
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/source-examples.md` FIRST (mandatory for `README.md` and PR body).
2. Copy the REAL exact verifiers into `studies/erdos-open-progress/erdos-361/` (replacing the 5974 B files currently there!):
   - `cp [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/verify_erdos361_wall.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361/studies/erdos-open-progress/erdos-361/verify_erdos361_wall.py`
   - `cp [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_q3_proof/verify_q3_and_neighbors.py [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361/studies/erdos-open-progress/erdos-361/verify_q3_and_neighbors.py`
   - Ensure `chmod 644` on both scripts. Check both for any `/home/` paths, internal IDs (`LPI-`/`SOP-`/`W2-`/`CS-`/`EXP-`/`Track S`), or bare `assert`s, and clean any strings/comments cleanly without changing any mathematical check.
   - Run 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) on BOTH scripts in a single batched command, asserting identical stdout SHA-256 across all 3 runs and `0` `__pycache__`.
3. Verify the Lean proof inside `studies/erdos-open-progress/erdos-361/lean/` in one batched command:
   - Check 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe` in `Erdos361Involution.lean`.
   - Run `lake build && lake env [REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh Erdos361Involution`.
   - Confirm `#print axioms` shows ONLY standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
4. Add `studies/erdos-open-progress/erdos-361/.gitignore` ignoring `.lake/` and `__pycache__/`.
5. Write `studies/erdos-open-progress/erdos-361/README.md` in Raz's voice (`apros` style, zero internal IDs, zero `/home/` paths) covering:
   - Exact $d > 1/2$ involution reduction: for every finite abelian group $G$, target $\nu \in G$, and $1/2 < d < 1$, $V_G(\nu; d) = (d - 1/2) + B_G(\nu; 1-d)$ via $\phi(z)=(1,\nu)-z$ (attained by composite $\Omega = \langle M \cup R \rangle$; 9,696/9,696 exact gates + Lean 4 theorem).
   - Open Question Q3 ($F_{1/2}(n) = \lceil n/6 \rceil + 1$ for even $n \ge 32$): verified 100% exact and uncapped for all even $32 \le n \le 112$, exact finite exception set $\{2,12,16,18,22,24,30\}$; explicit witness $F_{1/2}(42)=8$ ($4/21 < 1/3$); honest reduction to the charging lemma with falsification of naive closing inequalities at $N=17$, $A_{\mathrm{lo}}=\{2,10,11\}$.
   - Non-abelian and two-target neighbor extensions: for $S_3, D_4, Q_8$, $\phi(g)=g^{-1}\nu$ fails involution yet all $\phi$-cycles remain even-length (upper bound survives while lower-bound construction bites); two-target union of two matchings costs zero extra density; cylinder defect $\le |G|$.
   - Reproducibility commands (`lake build`, `leanchecker --fresh`, `python3 -I -B verify_erdos361_wall.py`, `python3 -I -B verify_q3_and_neighbors.py`).
6. Run full hygiene leak scan:
   `rg -n '/home/|shahid|LPI-|SOP-|CS-|W2-|EXP-|Track S|AUDIT_LOG|aletheia-corpus' studies/erdos-open-progress/erdos-361` -> must be 0 hits!
   Check `git status` shows ONLY files under `studies/erdos-open-progress/erdos-361/` (0 `.lake/`, 0 `__pycache__`).
7. Commit, `git push -u origin feat/erdos-361-involution-reduction`, open PR on `Foundation-0/math0` (`gh pr create` with `apros` prose body, zero internal IDs/host paths).
8. Remove the temporary worktree cleanly: check parent git repo from `cat [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361/.git` and run `git -C <parent_repo> worktree remove --force [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361`.
9. Write compact <=25L receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_MATH0_361_RECEIPT.md` with PR URL, commit SHA, Lean files + `leanchecker --fresh` RC=0 + axioms, both Python scripts' 3x R4 SHA-256 + gate counts, leak scan=0, worktree removed=YES.
