# LPI-191 Build & Kernel-Verify 3 Clean, Conflict-Free PR Branches for `1337isnot1337/bsd-further`

You are building and Lean-verifying 3 surgical, high-value, conflict-free PR patches against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo` (HEAD `7dea51c0`, Lean `v4.34.1`, **9,590 `.olean`s ALREADY WARMED** in `.lake/`).

**CRITICAL BUILD RULES (READ FIRST):**
- **NEVER run `lake clean`, `lake update`, `lake exe cache get`, or bare `lake build`!** That would wipe or rebuild 9,800 modules.
- ONLY run **targeted** `lake build <Specific.Module.Name>` commands (which compile in 5–60 seconds using the warmed `.olean` cache!).
- Do NOT push to GitHub or open PRs (`git push` / `gh pr create` FORBIDDEN here). Save clean commits on separate branches AND export `.patch` files into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/ready_prs/`.
- Author & committer for every commit MUST be `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
- ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `AUDIT-*`, `Track S*`), ZERO model/CLI/vendor names, ZERO `Co-Authored-By`, ZERO `sorry` / `admit` / `axiom` / `native_decide`.
- Verify `git diff --name-only origin/main...origin/shared-costs` has **ZERO file overlap** with every branch you touch!

## Inputs
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/SUBQ_EXCAVATION_BLUEPRINT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/terra_deliverables/UNIQUE_HIGH_VALUE_BRIDGES.md`
- Ensure `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo` starts clean on `main` (`git status`, do not delete `.lake/`!).

## Branch 1: `refactor/c15-small-polynomial-mass` (Resolves Issue #1)
1. Checkout new branch `refactor/c15-small-polynomial-mass` from `main`.
2. In `OAI/NumberTheory/BSD/RADCOM/C15/SmallPolynomial.lean`, replace the opaque private `mass` proof (around lines 32–62) with the clean forward-greedy stopping-time proof (`SubQ` blueprint §2), leaving the signature of `mass` and `exists_many` (and all public signatures) **100% unchanged**!
3. Run targeted `lake build OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial` — MUST exit `0` with 0 warnings!
4. Run a targeted `#print axioms` check on `exists_many` (and check any direct caller of `SmallPolynomial` via targeted `lake build` if fast) confirming only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and 0 `sorry`.
5. Commit cleanly (author `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`) and export `ready_prs/01_issue1_small_polynomial.patch` via `git format-patch -1 --stdout`.

## Branch 2: `refactor/tensor-rate-triangle-behrend` (Resolves Issue #2)
1. Return to `main` (without touching `.lake/`) and checkout new branch `refactor/tensor-rate-triangle-behrend`.
2. In `OAI/NumberTheory/Transcendence/TensorRate/Triangle.lean`, extract the clean quantitative Behrend input lemma (`behrend_log` per `SubQ` blueprint §3) and rewire `Triple.tri` cleanly so `Triple.tri` and `Triple.pull` keep their exact public signatures unchanged!
3. Run targeted `lake build OAI.NumberTheory.Transcendence.TensorRate.Triangle` — MUST exit `0` with 0 warnings!
4. Verify `#print axioms` on `Triple.tri` (only standard axioms, 0 `sorry`).
5. Commit cleanly and export `ready_prs/02_issue2_triangle_behrend.patch`.

## Branch 3: `feat/bsd-algebraic-leading-term-and-sym2-bridges` (Our Unique High-Value Bridges!)
1. Return to `main` (without touching `.lake/`) and checkout new branch `feat/bsd-algebraic-leading-term-and-sym2-bridges`.
2. Add **THREE strictly algebraic, zero-smuggling Lean `v4.34.1` bridge modules** inspired by our independent breakthroughs (`math0#284`, `#285`, `#286`, `#288`), explicitly scoping every theorem to proven exact algebra/interfaces (ZERO unproved analytic claims, ZERO conflation of local quotients with full BSD quotients):
   - `OAI/NumberTheory/BSD/LeadingTerm/SensorSeparation.lean`: exact formal power series / logarithmic-derivative scale invariance of $L'/L$ vs leading-coefficient scaling $c_r$ — isolating algebraically why a rank sensor cannot detect the leading term without an external normalization!
   - `OAI/NumberTheory/BSD/LeadingTerm/HeightIndex.lean`: exact quadratic-form polarization identity $4\det G = q(e_1+e_2)q(e_1-e_2) - (q(e_1)-q(e_2))^2$ and finite-index lattice determinant scaling $\det(M^\top G M) = (\det M)^2 \det G$ for height-pairing regulators!
   - `OAI/NumberTheory/BSD/AtlasEuler/SymSquareDefect.lean`: exact arithmetic identity $4p - a^2 = 3p - b$ (with $b = a^2 - p$), sharp box bounds $-p \le b \le 3p - 3$ when $|a| \le 2\sqrt{p}$ (stated purely over $\mathbb{Z}$ as $a^2 \le 4p - 3$ / $a^2 < 4p$), and exact degree-3 Euler factor splitting $(1 - pY)(1 - (a^2 - 2p)Y + p^2 Y^2)$!
   - *(Bonus only if effortless & 100% clean: a short exact-operator `Witt.Chains` interface corollary in `SensorSeparation` or a 4th tiny lemma showing filtration-independent valuation bounds via `Chain.unique` / `Chain.kills` ONLY if importing `Witt.Chains` compiles in <30s — skip if slow or fragile!)*
3. Run targeted `lake build` on each new module — ALL MUST exit `0` with 0 warnings, 0 `sorry`, 0 custom axioms!
4. Run `#print axioms` on all exported theorems of all 3 modules — ONLY standard Lean axioms!
5. Commit cleanly and export `ready_prs/03_unique_bsd_algebraic_bridges.patch`.

## Final Cleanup & Receipt
1. Return the checkout cleanly to `main` (`git checkout main`, keep `.lake/` intact!).
2. Run a strict leak scan (`rg`) over all `.patch` files in `ready_prs/` confirming `RG_EXIT=1` (ZERO host paths, internal IDs, model/CLI names, `Co-Authored-By`, `sorry`).
3. Write a crisp `<= 30`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/RECEIPT_READY_PRS.md` reporting for each of the 3 branches: branch name, commit SHA, patch file path, exact `lake build` RC + time, exact `#print axioms` result, exact theorem counts, and confirmation of zero overlap with `shared-costs` and `RG_EXIT=1`.
