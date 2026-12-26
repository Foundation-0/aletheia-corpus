# Task: Formalize Reflection Law in Pure-Init Lean 4 & Open Clean `apros` PR on `Foundation-0/math0` for Erdős #361 (`vibe/mistral-5-0-flash`)

**MANDATORY FIRST STEP (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE drafting ANY README or PR prose!

## Source Artifacts (Already Verified, 3x R4 PASS!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_qwen/{FINDINGS.md, REPORT.md, verify_erdos361_wall.py}` (9,696/9,696 exact gates PASS: $V_G(\nu;d)=(d-1/2)+B_G(\nu;1-d)$ for $1/2<d<1$, `Q3` exact & uncapped through $n=112$, `erdosproblems.com/361` $n/3$ vs $n/6$ witness $F_{1/2}(42)=8$).
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_erdos361_q3_proof/{FINDINGS.md, REPORT.md, verify_q3_and_neighbors.py}` (43/43 exact gates PASS: reflected-model charging lemma reduction, non-abelian $S_3/D_4/Q_8$ all-even $\phi$-cycles upper-bound survival, two-target zero-extra-density, discrete cylinder defect $\le |G|$).

## Exact Steps
1. Check existing repo layout in `[REDACTED_SECRET:unix_home_path]/Projects/math0` (`git fetch origin`, match exact Erdős folder convention used in PRs `#181`–`#185`).
2. Create an isolated git worktree off `origin/main` at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wt_math0_361` on branch `feat/erdos-361-involution-reduction`.
3. **Pure-Init Lean 4.36.0 Formalization (`Erdos361Involution.lean`):** Write a clean, self-contained, zero-Mathlib (`leanprover/lean4:v4.36.0` pure `Init` — fast 5-second build!) Lean 4 module certifying:
   - The discrete involution pairing upper bound on any finite abelian group/cylinder window $(1-d, d)$ (at most one element per involution pair $\{z, \phi(z)\}$, excluding fixed points),
   - The discrete cylinder reflection identity $G_{\text{cyl}}(\nu; m) = |G|(m - \lfloor L/2 \rfloor) + G_{\text{cyl}}(\nu; L - m - 1)$ / exact half-density independent-set upper bound for any fixed-point-free involution or union of two matchings (even-cycle bipartite MIS bound),
   - Exact constructive lower bound witness for `Q3` ($A = [\lfloor 2N/3 \rfloor, N]$ avoids $2N$ for all $N \ge 16$, with $|A| = \lceil N/3 \rceil + 1$)!
   Verify `0 sorry`, `0 admit`, `0 native_decide`, `0 warnings`, `[propext, Classical.choice, Quot.sound]` only, `lake build` RC=0, and `$HOME/.local/bin/leanchecker --fresh` RC=0 under `host_resource_guard.py --pool lean --min-mem-gib 8`!
4. Stage `verify_erdos361_wall.py` (clean copy, scrub any internal paths/IDs), `verify_q3_and_neighbors.py` (clean copy, scrub any internal paths/IDs), `Erdos361Involution.lean` (+ `lakefile.toml` + `lean-toolchain`), and a clean `apros`-voiced `README.md` (honestly noting what is proved — $d>1/2$ involution reduction for all finite abelian $G$, non-abelian upper-bound survival, exact `Q3` through $n=112$ — and what remains open: full `Q3` upper bound for $n > 112$).
5. **Verify INSIDE the worktree BEFORE pushing:**
   - 3x R4 parity on BOTH Python scripts (`-I -B`, `-I -O -B`, `-I -B -W error`, RC=0, identical SHA-256, 0 bare asserts, 0 `__pycache__`),
   - `lake build` + `leanchecker --fresh` RC=0 on `Erdos361Involution`,
   - Zero `[REDACTED_SECRET:unix_home_path]`, zero internal IDs (`LPI-*`/`SOP-*`/`CS-*`/`W2-*`/`EXP-*`/`Track S*`/`KG-*`), zero `.lake/` tracked, zero secrets!
6. Commit cleanly, push `feat/erdos-361-involution-reduction` to `origin`, open a clean `apros`-voiced PR on `Foundation-0/math0`, and remove the temporary worktree!
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PR_MATH0_361_RECEIPT.md` (`<=25` lines) with PR URL, branch, commit SHA, 3x R4 & `leanchecker --fresh` receipts, and clean-scan confirmation!
