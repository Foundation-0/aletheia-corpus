You are working inside `alpoge-lean-deobfuscated` on branch `feat/bl-hypersurface-sized-data` to improve mathematical exposition in `Guides/BombieriLangHypersurface.md`.

### Task
1. Read `Guides/BombieriLangHypersurface.md` in full, and read the exact Lean source files already in this repository:
   - `Edition/P/Vojta/G/GeneralTypeChartPresentation.lean` (this is `P.M79390` — note any line-offset header/comment at top so your `P.M79390 L1–L2` citations match the original module lines or verify exact line numbers from the file!)
   - `Edition/Statements/BombieriLangHypersurfaceProved.lean`
   - Optionally `Edition/P/Arithmetic/B/BoundedPolynomialVanishingForms.lean` (`P.M52178`) if helpful for cross-linking.
2. Add ONE crisp, deeply grounded subsection (`32–42` lines) inside `Guides/BombieriLangHypersurface.md` right under `## Where the presentation comes from` (before the `Use parts 5 and 6...` closing paragraph) explaining **how `P.M79390` builds `SizedDataExist`**:
   - How it selects a non-vanishing coordinate chart `X_b ∉ I` (why at least one coordinate lies outside the homogeneous prime ideal `I`),
   - How it extracts a primitive element `θ` of `k/ℚ` and selects an `n`-element coordinate transcendence basis `t_l = X_{T(l)} / X_b` over `k`,
   - How it expresses every remaining coordinate ratio `X_i / X_b` (and the generator / relation polynomials) with explicit size bounds feeding into `SizedDataExist` (and how `Statements.BombieriLangHypersurfaceProved` wires that into `w800559`, `w457810`, `w521295`, etc.).
3. Match the exact terse, precise, direct mathematical style of `Guides/BombieriLangHypersurface.md` and `Guides/BogomolovMiyaokaYau.md` (NO generic intros, NO hype, NO AI/tool mentions, NO internal IDs).
4. **STRICT CITATION ACCURACY:** ONLY cite exact identifier names, lemmas, and line numbers that you actually read in `Edition/P/Vojta/G/GeneralTypeChartPresentation.lean` (`P.M79390`) and `Edition/Statements/BombieriLangHypersurfaceProved.lean`! Note carefully how `Edition/P/...` maps to original `P.M79390` line numbers (check the module's line numbering / doc header!). If original line numbers differ from file line numbers due to header comments or line wrapping, cite the exact original line numbers or theorem names honestly without guessing.
5. Edit ONLY `Guides/BombieriLangHypersurface.md`. Do NOT touch any `.lean` file, `scripts/`, or other files. Do NOT attempt to run shell commands or git commands (the host harness will run `scripts/check.py`, commit, and open the PR right after you finish).
6. Reply concisely with the exact lines added and the exact lemma/line references verified.
