SINGLE agent; 0 workflow tools.

You are contributing a focused mathematical prose upgrade to `Guides/ClassGroupsAndFields.md` in `1337isnot1337/alpoge-lean-deobfuscated` (working directory is the git clone on branch `guide/class-groups-malle-derivation`).

### Scope & Strict Style Rules
1. Edit ONLY `Guides/ClassGroupsAndFields.md` (do NOT touch any `.lean` files or any other files).
2. Focus ONLY on replacing the raw `P.M...` hash citations and deepening the mathematical derivation in TWO adjacent parts of `Guides/ClassGroupsAndFields.md`:
   - Line 49 (`**Remove the extra cutoff.**`) and
   - Lines 51–62 (`## How the other four bounds follow`: `**Fixed discriminant and nearly linear growth.**` and `**The Malle-type upper bound.**`).
   Keep lines 1–48 and lines 63–109 completely untouched (except if line 99's single `P.M76920 36–40` reference is upgraded to a verified `Edition/P/ExplicitBounds/F/FiveExponentialCountingAssembly.lean#L...` link — verify exact line numbers first!).
3. Read ONLY the relevant sections of these exact deobfuscated Lean files under `Edition/P/ExplicitBounds/`:
   - `Edition/P/ExplicitBounds/D/DiscriminantDividesPower.lean` (for `P.M79783`: how `Δ_K ≤ m^{d²+1}` is proved)
   - `Edition/P/ExplicitBounds/D/DiscriminantStatementDefinitions.lean` (for `P.M41859`: discriminant divisibility & inertia-index wrapper)
   - `Edition/P/ExplicitBounds/R/RamificationCountFromCoreEstimate.lean` (for `P.M09632`: substituting `M = m^{d²+1}` and rescaling `g+1 ↦ (d²+1)(g+1)`)
   - `Edition/P/ExplicitBounds/F/FiveExponentialCountingAssembly.lean` (for `P.M76920`: absorbing into `C(d,g)` and final assembly)
   - `Edition/P/ExplicitBounds/M/MultiplicityFromRamificationSupport.lean` (for `P.M50657`: setting `m = D` for fixed discriminant)
   - `Edition/P/ExplicitBounds/N/NearlyLinearCountFromMultiplicity.lean` (for `P.M58567`: summing over `1 ≤ D ≤ ⌊X⌋`)
   - `Edition/P/ExplicitBounds/I/InertiaIndexAssembly.lean` (for `P.M53185`: normal-closure inertia automorphism of index `b` with `p^b | Δ_K`)
   - `Edition/P/ExplicitBounds/M/MalleUpperBoundFromRamification.lean` (for `P.M64306`: radical bound `rad(Δ_K)^a ≤ Δ_K ≤ X` and union bound)
4. Write ~30–45 crisp net added lines in clean mathematical guide prose (matching `### Counting power classes by adjoining roots` right below it!):
   - Add precise relative markdown links `[...](../Edition/P/ExplicitBounds/...#L...-L...)` with **verified exact line numbers** matching the actual `theorem`/`lemma` definitions in those `.lean` files.
   - Explain clearly (in plain math notation, NOT Lean code dumps):
     (a) How `Δ_K ≤ m^{d²+1}` arises from the local exponent bound at each ramified prime and why replacing `g+1` by `(d²+1)(g+1)` cancels the `d²+1` exponent cleanly back to `m^ε`.
     (b) How fixed-discriminant multiplicity (`m = D`) sums over `1 ≤ D ≤ ⌊X⌋` to yield `X^{1+ε}` (keeping the explicit `Finset` / interval summation clean).
     (c) How the normal-closure inertia subgroup at `p | Δ_K` produces a nontrivial automorphism of index `b ≥ a` with `p^b | Δ_K`, forcing `rad(Δ_K)^a ≤ Δ_K ≤ X` and reducing the Malle-type count to a union bound over `1 ≤ m ≤ ⌊X^{1/a}⌋`.
   - Use proper LaTeX math (`^{...}` braces for multi-character exponents, clean math notation, NO backticked Lean syntax inside `$...$`, NO `P.M...` hashes left in the edited paragraphs, NO internal IDs, NO AI/model names).
5. Run verification:
   - `PYTHONPATH=scripts python3 -B scripts/check.py` (MUST exit 0!)
   - `git diff --stat Guides/ClassGroupsAndFields.md`
6. Do NOT commit or push yet — leave the edited `Guides/ClassGroupsAndFields.md` cleanly on disk for quick line-by-line review, and write a compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/v0_alpoge_solo25_draft_receipt.txt` with:
   - `CHECK_PY=RC0`
   - `DIFF_STAT=<one-line git diff --stat>`
   - `LINKS_ADDED=<count>`
   - `FILES_CITED=<comma-separated short filenames>`
