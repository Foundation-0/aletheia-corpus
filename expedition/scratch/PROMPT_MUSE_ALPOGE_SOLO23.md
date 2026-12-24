You are working inside `alpoge-lean-deobfuscated` on branch `docs/vojta-conjecture-step` to improve mathematical exposition in `Guides/VojtaConjecture.md`.

### Task
1. Read `Guides/VojtaConjecture.md` in full, and read the exact Lean source files already in this repository:
   - `Edition/P/Arithmetic/W/WeilFunctionHeightBoundTransfer.lean` (`P.M95354`)
   - `Edition/P/Arithmetic/E/EffectiveHeightInequalityAssembly.lean` (`P.M11458`)
2. Add a concise subsection `### How S and the three moduli enter the Weil comparison and lower bound` (~32–42 lines) inside `Guides/VojtaConjecture.md` immediately BEFORE `### Why the sign of $h_A$ decides the choice of $j$` (after item 5 of the numbered list). Trace cleanly from the two Lean files:
   - How `P.M95354 106–139` transfers the local chart-equation inequality to Weil functions using coordinate control (`S` places vs non-`S` places, how the local term compares to the Weil function and where the auxiliary constant / modulus enters),
   - How `P.M11458 95–103` defines the finite-prime norm product (twice the product of norms in `S`, giving the auxiliary $R$ whose logarithm becomes the second summand of $W$),
   - How `P.M11458 165–195` combines the three moduli with the section $\sigma_0$ estimate to produce the lower bound on $h_A$ used in the $\varepsilon > 1$ branch of the next subsection,
   - Match the terse, precise, direct mathematical style of `Guides/VojtaConjecture.md` (NO generic intros, NO hype, NO AI/tool mentions, NO internal IDs; double-check all LaTeX braces like `10^{14}` and exact Lean identifiers!).
3. **STRICT CITATION ACCURACY:** ONLY cite exact identifier names, lemmas, and original `P.Mxxxxx` line numbers verified directly from the files above! Pay careful attention to the reading-edition header comment at the top of each `Edition/P/...` file when mapping file line numbers back to original `P.Mxxxxx` line numbers (cross-check against the line numbers already cited in `Guides/VojtaConjecture.md`: `P.M95354 106–139`, `P.M11458 95–103`, `P.M11458 165–195`!).
4. Edit ONLY `Guides/VojtaConjecture.md`. Do NOT touch any `.lean` file, `scripts/`, or other files. Do NOT attempt to run shell or git commands (the host harness will verify line numbers, run `scripts/check.py`, commit, and open the PR right after you finish).
5. Reply concisely with the exact lines added and exact lemma/line references verified.
