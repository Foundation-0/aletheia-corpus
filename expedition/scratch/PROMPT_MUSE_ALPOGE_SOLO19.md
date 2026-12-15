Work inside `/tmp/alpoge_v0_solo19` (clean `main` checkout of `1337isnot1337/alpoge-lean-deobfuscated`).

### Goal
Make ONE focused, genuinely helpful, crystal-clear mathematical exposition improvement in ONE of these guides (do NOT touch `Guides/PolynomialValues.md` or `Guides/EffectiveMordell.md` or `Guides/BombieriLangHeights.md`!):
- `Guides/EffectiveRoth.md`
- `Guides/EffectiveSubspace.md`
- `Guides/EffectiveShafarevich.md`
- `Guides/BogomolovMiyaokaYau.md`
- `Guides/ArtinHolomorphy.md`
- `Guides/FourTermEquation.md`
- `Guides/FueterPolyaExplicit.md`

Add a short subsection (~25–45 lines) explaining ONE non-obvious formalization step in the chosen guide, citing exact `P.M*` module names and line ranges verified directly from the Lean source files in `/tmp/alpoge_v0_solo19`!

### Strict Rules
1. Inspect `git log -15 --oneline` and the chosen `Guides/*.md` file first to make sure the step is NOT already explained.
2. Read the ACTUAL cited `P/M*.lean` file(s) directly to verify EVERY symbol, equation, and line range (`P.Mxxxxx L1–L2`) verbatim — ZERO invented line numbers or identifiers!
3. Do NOT modify any `.lean`, `scripts/`, or `data/` files — ONLY edit ONE `Guides/*.md` file.
4. Create a descriptive branch (`git checkout -b feat/<short-slug>`) and commit cleanly with a concise imperative title (ZERO AI/vendor/CLI mentions, ZERO `Co-Authored-By` trailers, ZERO internal IDs!).
5. Do NOT run `lake build` and do NOT push (the host runs `PYTHONPATH=scripts python3 -B scripts/check.py`, pushes, and opens the PR).
