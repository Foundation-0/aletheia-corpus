You are working inside `alpoge-lean-deobfuscated` on branch `docs/shafarevich-varieties-step` to improve mathematical exposition in `Guides/ShafarevichVarieties.md`.

### Task
1. Read `Guides/ShafarevichVarieties.md` in full, and read the exact Lean source files already in this repository:
   - `Edition/P/Hypersurfaces/H/HeightBoundsFromGoodReduction.lean` (`P.M54145`)
   - `Edition/P/Hypersurfaces/B/BoxCountingForForms.lean` (`P.M72386`)
2. Add a concise subsection `### How the height and counting exponents are assembled` (~32–42 lines) inside `Guides/ShafarevichVarieties.md` immediately after line 45 (`in P.M72386 6–25 and P.M72386 28–42.`) and right before `## B · A homogeneous ideal`. Trace cleanly from the two Lean files:
   - How `P.M54145 8–24` and `P.M54145 64–89` compose the two coordinate changes and absorb the scaling integers $b, b' \le U_{c_g}(\Delta)$ into $M = b b' P_S$, tracking the exact logarithmic / exponent algebra that produces the chosen exponent $2 c_m + 2 c_g + 4$ (`P.M54145 28–30`),
   - How `P.M72386 6–25` and `P.M72386 28–42` lift the coordinate height bound $B$ to a finite cover of polynomials on $\{0,\dots,d\}^n$, tracking the exact inequality $16 r^2 (d+1)^n \le (2r)^{\sigma^2+4}$ and the exponent addition $G_{\rm ct}(\sigma) = G_{\rm ht}(\sigma) + \sigma^2 + 4$,
   - Match the terse, precise, direct mathematical style of `Guides/ShafarevichVarieties.md` (NO generic intros, NO hype, NO AI/tool mentions, NO internal IDs; double-check all LaTeX braces and Lean identifiers!).
3. **STRICT CITATION ACCURACY:** ONLY cite exact identifier names, lemmas, and original `P.Mxxxxx` line numbers verified directly from the files above! Pay careful attention to the reading-edition header comment at the top of each `Edition/P/...` file when mapping file line numbers back to original `P.Mxxxxx` line numbers (cross-check against the line numbers already cited in `Guides/ShafarevichVarieties.md`: `P.M54145 8–24`, `26–63`, `28–30`, `64–89`, `P.M72386 6–25`, `28–42`!).
4. Edit ONLY `Guides/ShafarevichVarieties.md`. Do NOT touch any `.lean` file, `scripts/`, or other files. Do NOT attempt to run shell or git commands (the host harness will verify line numbers, run `scripts/check.py`, commit, and open the PR right after you finish).
5. Reply concisely with the exact lines added and exact lemma/line references verified.
