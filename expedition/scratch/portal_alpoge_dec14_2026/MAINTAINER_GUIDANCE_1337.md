# Maintainer guidance from 1337isnot1337 on #152/#153/#156/#157 (read 2026-12-15)

Sources read: `gh pr view 156/157 --comments`, `pulls/156|157/reviews`, `pulls/156|157/comments`
(no inline comments on either PR), `gh issue view 152/153 --comments`, open issue/PR lists, and the
merge-commit diffs `4882c220f^2..4882c220f` (ERH) and `7fbda1282^2..7fbda1282` (Artin), which show
exactly what she changed before merging.

## 1. What she praised and merged

**#156 (ERH passages 1–2, merged 2026-12-15T12:56Z, APPROVED)**
> "I checked the witness construction, exceptional-prime term and endpoint argument against
> project-zeros, and matched the dictionary signatures to the cited Lean."
> "The guide keeps the two sets of hypotheses and the scope of the source review clear."

Correction applied in the merge (one character of maths):
> "In P.M14558 at line 118, w855708 includes a final +1, so the exponent at line 143 is
> 20(g+u) + j(4d+1) + 1. I've included that fix in the merge."

**#157 (Artin passages 1–2, merged 2026-12-15T13:00Z, APPROVED)**
> "I matched the six Lean excerpt blocks to the archived declarations and reviewed the sign of the
> integral against P.M50667. I've included a few corrections in the merge."
> "P.M71019 chooses e2, then m, then e1. The tolerance β must be positive and ψ is a bounded function."
> "The error in P.M32764 also contains a quadratic term, so the conclusion needs the strict coefficient
> comparison from P.M45707 lines 66–146. I've added that calculation and distinguished δ from the later
> shift δ′."

Merge diff on #157 (her edits, verbatim intent):
- Column header "Exact Lean signature (excerpt)" → "Lean excerpt or abbreviated form" (do not call an
  abbreviation exact).
- "bounded test character" → "bounded test function".
- "`β ≤ 1/(4m)`" → "`0 < β ≤ 1/(4m)`" (state positivity hypotheses).
- Step 4 rewritten to the true dependency order: first `e2`, then integer `m`, only then the second
  scale, then `e1`.
- Step 15: "grow slower than … as T increases" replaced by the exact strict inequality and where it is
  applied (`P.M71019:53`).
- Rhetorical "causal core … — …" paragraph replaced by **"Why the parameter order matters."** with an
  explicit displayed error term and a quantified order of choices (`L`, then `ε`, then `δ`, then `T`).
- Removed `w783792` from the black-box list (do not list as un-inspected what is not a called input).

## 2. Style, workflow, citation, claim and scope preferences

- **Claim workflow (CONTRIBUTING.md):** "For a larger translation, look for an existing claim and comment
  on the issue before starting. Otherwise open a passage claim with the project, module, lines and
  intended result. If you stop, leave a short handoff." She answered both claims (#152, #153) directly.
- **Line references beside each step (#152):** "Please keep the archive line references beside those
  steps so readers can check them."
- **Point at the exact transition (#152):** "A useful detail for the second passage is where the
  exceptional primes stop contributing to the tail estimate."
- **Traced vs cited (#153):** "Please distinguish the statements you trace in the source from the inputs
  you cite."
- **No Lean build needed for a guide (#153):** "A guide contribution can stand on that source review
  without claiming a Lean build."
- **Scope honesty (#156 review):** praised keeping "the scope of the source review clear" and keeping
  separate hypothesis sets separate.
- **Arithmetic exactness:** she re-derives constants and exponents (the `+1`), quantifier and choice
  order (`e2 → m → e1`), signs of integrals, positivity of tolerances, and every error term
  (the quadratic term). Expect every formula to be checked against the archive.
- **House prose (CONTRIBUTING + guides she wrote):** short declarative sentences; bold only for the
  quantifier distinction that matters; no em-dash rhetoric; record sources as
  `-- Project 11 · P.M58480 · lines 6–93` in Lean, and in guides as `P.Mxxxxx a–b`.
- **Do not overclaim names:** "Explain inferred names in the relevant module"; a match "suggests a name.
  Lean must still check any claimed equality."

## 3. Next targets she recommended or prioritised

- Explicit "useful next translation" pointers in her guides:
  - `Guides/DedekindConjecture.md:142` → `P.M15249 31–81` — **claimed** (#159; parallel worker branch
    `feat/translate-dedekind-quotient-character` in `/var/tmp/alpoge_free_w1_savant`).
  - `Guides/ZilberPinkHeights.md:140` → `P.M09161 169–175` — **claimed** (#160, opened 13:14Z).
- Remaining unclaimed pointer in her own prose: `Guides/TorsionConjecture.md:64`, "The proof of this
  implication in `P.M58824` is worth reading separately", followed at line 68 by "The substantial input
  is a bounded projection for the trace pairing", and line 72, a single sentence on `P.M98369 31–65`
  and `P.M35410 118–123`. `P.M58824` itself is already traced step by step at lines 74–85, so the gap is
  the projection input and where its bound enters.
- Open claims to avoid: #159 Dedekind, #160 ZilberPinkHeights, #145 (36 Notes modules), #122 Szpiro over
  Q, #99 ClassGroupsAndFields, #81/#158 EffectiveSubspace, #48 MordellPlaneCurves, #46/#20/#8 project-11
  rational abc stages, #45 ReadingLibrary build audit.
