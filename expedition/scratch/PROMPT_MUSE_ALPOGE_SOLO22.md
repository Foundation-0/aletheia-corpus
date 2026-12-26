You are working inside `alpoge-lean-deobfuscated` on branch `docs/mordell-plane-curves-step` to improve mathematical exposition in `Guides/MordellPlaneCurves.md`.

### Task
1. Read `Guides/MordellPlaneCurves.md` in full, and read the exact Lean source files already in this repository:
   - `Edition/P/ExplicitBounds/H/HomogenizedQuotientCharacteristicRelation.lean` (`P.M70076`)
   - `Edition/P/ExplicitBounds/E/ExplicitHeightBoundAssembly.lean` (`P.M96308`)
   - `Edition/P/ExplicitBounds/E/EffectiveMordellBoundAssembly.lean` (`P.M00823`)
2. Add a concise subsection `### Specialization at the discriminant locus and final exponent assembly` (~34–42 lines) inside `Guides/MordellPlaneCurves.md` immediately after the paragraph ending with "`P.M00823 37–51` and `P.M00823 63–69` absorb these factors into the two final exponents." and before the closing `For the genus calculation...` paragraph. Trace cleanly from the Lean files:
   - How `P.M70076` and `P.M96308` branch between the discriminant locus $\Delta(t_0)=0$ (retaining a direct small-height alternative without dividing by $\Delta(t_0)$) and the regular case $\Delta(t_0)\ne 0$ where $s$ specializes and recovers the coordinate height bound $(\delta+2)^6(1+\eta+h(t_0))$,
   - How `P.M00823` (around lines 20–69) combines the transformed-equation height bound on $h(t_0)$ with $\Sigma \le (\delta d+2)^{200}(1+\eta)$ and $Y_\ast \le X_\ast^{10}$, explicitly tracking the intermediate algebra/inequalities that absorb those factors into the two final exponents in the stated Mordell plane-curve theorem,
   - Match the terse, precise, direct mathematical style of `Guides/MordellPlaneCurves.md` (NO generic intros, NO hype, NO AI/tool mentions, NO internal IDs).
3. **STRICT CITATION ACCURACY:** ONLY cite exact identifier names, lemmas, and original `P.Mxxxxx` line numbers verified directly from the files above! Pay careful attention to the reading-edition header comment at the top of each `Edition/P/...` file when mapping file line numbers back to original `P.Mxxxxx` line numbers (cross-check against the line numbers already cited in `Guides/MordellPlaneCurves.md`: `P.M70076 247–255`, `P.M96308 182–187`, `P.M00823 20–29`, `P.M00823 37–51`, `P.M00823 63–69`!).
4. Edit ONLY `Guides/MordellPlaneCurves.md`. Do NOT touch any `.lean` file, `scripts/`, or other files. Do NOT attempt to run shell or git commands (the host harness will verify line numbers, run `scripts/check.py`, commit, and open the PR right after you finish).
5. Reply concisely with the exact lines added and exact lemma/line references verified.
