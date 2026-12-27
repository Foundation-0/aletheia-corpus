You are working in an isolated clean directory on a pure mathematics & Diophantine approximation audit/fix for **PR `#22` of `[REDACTED_SECRET:private_org_ref]`** (golden-ratio / Fibonacci / continued-fraction rational lattice approximation).

**STRICT RULES (CPU-ONLY, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, ZERO floats in exact integer/rational verifiers, ZERO bare `assert`s!):**
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST so your GitHub PR comment passes `verify_apros_gate.py --dupes --strict` (`0/0` PASS, checking existing comments on `[REDACTED_SECRET:private_org_ref]#22` so you NEVER duplicate an automated footer!).
2. Clone `[REDACTED_SECRET:private_org_ref]` into your current isolated working directory (`./definition_repo`), check out PR `#22`'s branch (`gh pr checkout 22 -R [REDACTED_SECRET:private_org_ref]`), and read the full peer audit comment `gh api repos/[REDACTED_SECRET:private_org_ref]/issues/comments/8105254902 --jq .body`.
3. Independently verify EVERY single finding raised in comment `#8105254902`:
   - `112.13x` jump occurring specifically at `q=113` (classic $\pi \approx 355/113$ convergent jump!), with $\sqrt{2}$ showing `100.7x` and `q <= 112` giving `6.16x`
   - Matched uniform grid tying or beating $\varphi$ on all 4 Fibonacci rows
   - Label discrepancy `1/\varphi^2` vs `1/\sqrt{5}` (Hurwitz constant!)
   - `4/12` mutation kills in the test suite.
4. **Apply strict epistemic honesty:**
   - Separate genuine mathematical facts (e.g., exact Hurwitz/Markov constant $1/\sqrt{5}$ vs $1/\varphi^2$, exact worst-case Diophantine badly-approximable optimality of $\varphi$ vs matched-denominator uniform grids, exact $q=113$ convergent jump for $\pi$) from overclaimed empirical ratios or mislabeled constants!
   - Fix EVERY label bug (`1/\sqrt{5}` vs `1/\varphi^2`), tighten ALL `12/12` mutation tests so zero mutations survive (`0` bare asserts, exact `fractions.Fraction` / `int` arithmetic), add the exact matched uniform-grid and $\sqrt{2}$ / $q \le 112$ baseline controls directly into the PR's verification script and writeup, and revise any overclaimed ratio honestly to its true exact mathematical scope!
5. Run **`3x R4`** bit-exactness (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on the PR's verification & mutation suite, commit cleanly to PR `#22`'s branch, push (`git push`), and post a concise, grateful, exact `apros 0/0` reply on `[REDACTED_SECRET:private_org_ref]#22` citing the exact new commit SHA, honest scope tightening, and `12/12` mutation kill receipt (verify live read-back!).
6. Write a compact `FINDINGS_DEF22_FIX.md` (`<=25L`) + `SHA256SUMS` in your current working directory.
