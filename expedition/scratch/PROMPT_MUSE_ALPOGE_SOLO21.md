You are working inside `alpoge-lean-deobfuscated` on branch `feat/uniform-mordell-sharp-index18` to improve mathematical exposition in `Guides/UniformMordellCountSharp.md`.

### Task
1. Read `Guides/UniformMordellCountSharp.md` in full, and read the exact Lean source files already in this repository:
   - `Edition/P/Vojta/A/AckermannBoundsForEffectiveGrowth.lean` (`P.M12325`)
   - `Edition/P/Vojta/E/EffectiveHeightBoundsFromPrimeSelection.lean` (`P.M51912`)
   - `Edition/P/Consequences/N/NearMinimalModelHeightAndGrowthBounds.lean` (`P.M69241`)
2. Expand the currently two-sentence `### Where index 18 comes from` section in `Guides/UniformMordellCountSharp.md` (adding ~32–42 lines right inside that section, before the `The [source inventory]...` closing paragraph) explaining precisely how the Ackermann index `18` is assembled across `P.M51912`, `P.M12325`, and `P.M69241`:
   - How `w347205` in `P.M51912` is defined and bounded in `P.M12325` by $A_4^{[5]}$ (including how the Ackermann iterates / shift parameters are composed in `P.M12325`),
   - How the model-route growth function $G'$ and height-comparison algebra in `P.M69241` lift that bound to the final index `18` (tracking the exact increment / composition steps from `P.M12325` through `P.M69241`!),
   - Match the terse, precise, direct mathematical style of `Guides/UniformMordellCountSharp.md` and `Guides/BombieriLangHypersurface.md` (NO generic intros, NO hype, NO AI/tool mentions, NO internal IDs).
3. **STRICT CITATION ACCURACY:** ONLY cite exact identifier names, lemmas, and original `P.Mxxxxx` line numbers verified directly from the files above! Pay careful attention to the reading-edition header comment at the top of each `Edition/P/...` file when mapping file line numbers back to original `P.Mxxxxx` line numbers (cross-check against the line numbers already cited in `Guides/UniformMordellCountSharp.md`: `P.M51912 92–95`, `P.M12325 77–89`, `P.M69241 143–214`!).
4. Edit ONLY `Guides/UniformMordellCountSharp.md`. Do NOT touch any `.lean` file, `scripts/`, or other files. Do NOT attempt to run shell or git commands (the host harness will verify line numbers, run `scripts/check.py`, commit, and open the PR right after you finish).
5. Reply concisely with the exact lines added and exact lemma/line references verified.
