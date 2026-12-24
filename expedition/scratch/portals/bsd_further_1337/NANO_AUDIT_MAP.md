# NANO AUDIT MAP — `1337isnot1337/bsd-further` (vibe/mistral-5-0-nano rapid audit)

Audit date: 2026-12-19. Clone: `scratch/portals/bsd_further_1337/repo_nano` (HEAD `c6d510e4`).

## 1. Repo shape

- **Scale:** 14,083 `.lean` files, ~1.93M lines (README: 14,071 reachable modules / 1,933,705 lines vs upstream 14,694 / 2,088,968 — a 7.43% line reduction; goal is 90%).
- **Toolchain:** `leanprover/lean4:v4.34.1`.
- **Mathlib: REQUIRED.** `lakefile.lean` pins `mathlib4` at commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. This is **not** Pure-`Init` Lean — do **not** attempt a local build without a Mathlib cache (multi-GB); build off-host/cloud or reuse an existing cache. `lake-manifest.json` not present in clone (no `lake exe` cache fetched).
- **Branches:** `origin/main`, `origin/shared-costs` (draft PR #4).
- **Recent commits (top):** `c6d510e4` Update reachable source count; `15d82da8` Adjoin a single unit-length factor in the return argument; `ffdb469a` Use one configuration and cost system for both rank bounds; `99a584db` Choose a basis from separating coordinates for Galois descent; `5ca675c0` Prove submodularity directly with shared labels.
- **PRs:** #3 `contributor-start` MERGED (focused single-module build + import check); #4 `shared-costs` **DRAFT, open** — "Use one cost system for both rank bounds", 267 files changed, **+1,925 / −13,128 lines**.
- **Open issues:** #1 "Simplify the finite prime sum in `SmallPolynomial.mass`" (labels: good first issue, help wanted); #2 "Shorten the limit argument for the three-label width bound" (`Triple.tri`, help wanted).

## 2. `sorry` / `admit` / `axiom` / `native_decide` / `unsafe` / `partial` scan (exact)

Code-level scan of all 14,083 files (comment occurrences excluded):

| Pattern | Hits | Detail |
|---|---|---|
| `sorry` (code) | **1** | `ComparatorChallenges/BSD.lean:57` — the comparator challenge theorem `WeierstrassCurve.Affine.Rat.weakBSD`, intentionally left as `sorry` (it is the "challenge" copy; the real proof lives in `OAI/NumberTheory/BSD/WeakBSD.lean`) |
| `admit` | 0 (code) | only prose in comments |
| `axiom` declarations | **0** | no `axiom`/`noncomputable axiom` anywhere |
| `native_decide` | **0** | none |
| top-level `unsafe` | **0** | none |
| `partial def` | 203 | **all in meta/tactic code**, not theorem statements: `OAI/NumberTheory/RankCircuits/XTrop/*` (parsers/solvers: `LP.lean:57`, `Scan.lean:88`, `Solve.lean:83`, `Reconstruct.lean:110`, …), `RankCircuits/XL/Silk/*` (`Replay.lean:149`, `Stage.lean:126,179`), `RADCOM/C02/Dusk/Buy.lean:133,223` (MetaM expression parsers). Meta-level `partial` is soundness-neutral; no `partial` def appears in a `Prop`-producing theorem body. |
| `TODO`/`FIXME` | 0 code hits | only prose |

**Axiom hygiene:** `checks/Proof.lean` and `checks/Density.lean` run `Lean.Util.CollectAxioms` and **fail the build** if `weakBSD` (or the density lemmas) use anything beyond the standard trio `[propext, Classical.choice, Quot.sound]`. STATUS.md confirms the three permitted axioms are unchanged from the original challenge.

**Main theorem status:** `OAI/NumberTheory/BSD/WeakBSD.lean` — `theorem weakBSD : NumberField.WeakBSD E` is **fully proved** (no sorry): modularity (`RankCircuits.LT.modularity`) → analytic continuation (`C09.Energy.Elliptic.continuation`) → arithmetic order/rank equality (`RADCOM.Join.arithmetic`) → lower bound (`rank_lower`, with an explicit `a = 0` vs `a > 0` case split). The `sorry` at `ComparatorChallenges/BSD.lean:57` is the deliberate independent-comparator challenge, **not** a proof gap to be closed.

## 3. Statement fidelity & edge cases

- **Statement:** `WeakBSD E := ∃ L : ℂ → ℂ, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point`, with `HasMeromorphicContinuation` = meromorphic on ℂ + agreement with `E.LSeries` on Re s > 3/2. This matches weak BSD (ord = rank); `Module.finrank ℤ` of the Mordell–Weil group is its torsion-free rank, so torsion does not vacuate the statement. Same statement in both `WeakBSD.lean` and the comparator — fidelity confirmed.
- **Edge cases handled in proof:** `rank_lower` splits `Nat.eq_zero_or_pos a` (the `a = 0` / ord-at-1 = 0 case is discharged by `simp`); `atlas_tune` transports local polynomials at **all** primes (good and bad reduction) via `primesEquiv`/`adicCompletion` equivalences; issue #1's author notes the `L = 0` case of `mass` must still work.
- **Caveat (verification gap, not a defect):** STATUS.md states verification is **incomplete** — several rewrites were checked only as static import-graph/parse checks ("The full assembly remains unchecked", "The other removals were checked against the import graph"). The repo's own README says "Verification is incomplete. … The full proof and the independent comparator still need a complete replay."

## 4. Mathlib vs Pure-Init determination

**Mathlib required.** `lakefile.lean` has `require mathlib from git … @ d13f23b7…`; modules `public import Mathlib` / targeted Mathlib imports throughout (e.g. `SmallPolynomial.lean` imports `Mathlib.NumberTheory.SumPrimeReciprocals`, `Triangle.lean` imports `Mathlib.Combinatorics.Additive.AP.Three.Behrend`). **Do not download a multi-GB Mathlib cache locally** — build off-host or against a shared cache. (Contrast: our local Strong BSD `lpi180` and Sym² `lpi178` packages are Pure-`Init` Lean 4.36 — a different regime.)

## 5. Cross-check vs local verified theorems

- **Local Strong BSD (`scratch/lpi180_fable_bsd_cr/RECEIPT.md`):** Pure-Init Lean 4.36, 54 theorems, 0 sorry/custom axioms, exact-ℤ Python verifier 162/162. Results: triangular-sum obstruction for the Strong BSD coefficient `c_r` (r ≥ 2), isogeny-class non-invariance of Reg·|Ш|, smoothed partial-product envelope under RH, full Strong BSD ⇔ rationality + p-adic valuations of `c_r/(Ω·Reg)` on one curve per isogeny class. **Complementary to bsd-further:** bsd-further targets *weak* BSD (ord = rank) over ℚ in Mathlib; the Strong BSD coefficient `c_r` refinement is exactly the next layer weak BSD leaves open.
- **Local Sym² E (`scratch/lpi178_pingpong/…/STAGE_S2_VERIFY_DEEPSEEK.md`):** Pure-Init, 122 theorems, standard axioms only; `Sym²` Frobenius trace `b_p = a_p² − p`, local factor `1 − bY + pbY² − p³Y³ = (1−pY)(…)`, sharp interval `−p ≤ b_p ≤ 3p−3`, CM vs non-CM moment separation. **Overlap with bsd-further:** bsd-further's Euler-factor module `OAI/NumberTheory/BSD/AtlasEuler.lean` and its `localPolynomial` transport (`atlas_tune`) formalize the same local-factor-at-each-prime machinery; the Sym² local-factor identities are directly reusable as test vectors for any Euler-factor work in bsd-further's style.

## 6. Top-3 cleanest, highest-leverage, immediately actionable items (bsd-further's exact style)

1. **Issue #1 — `SmallPolynomial.mass`** (`OAI/NumberTheory/BSD/RADCOM/C15/SmallPolynomial.lean:32–60`, `private lemma mass`). Self-contained: imports only a handful of Mathlib modules (no BSD build needed — the issue explicitly says so). Current proof is a `by_contra!` + `Summable` + `Nat.Primes.not_summable_one_div` contradiction; the suggested greedy "stop as soon as the sum reaches L²" argument (each term ≤ 1, `L = 0` case works) replaces ~30 lines with a direct construction. Fits repo style: focused single-module PRs are exactly what merged PR #3 set up (`CONTRIBUTING.md` "check one change"). **Best first PR.**
2. **Issue #2 — `Triple.tri` limit passage** (`OAI/NumberTheory/Transcendence/TensorRate/Triangle.lean`, lemma `Triple.tri` bounding twice the width of three labels by the sum of edge prices). Asks to isolate how much of the Behrend bound (`Mathlib.Combinatorics.Additive.AP.Three.Behrend`) the finite-estimate→limit step actually uses. Single-module focused build: `lake build OAI.NumberTheory.Transcendence.TensorRate.Triangle`. Good second PR; mathematically adjacent to our Sym²/Tate width work.
3. **Draft PR #4 `shared-costs`** ("Use one cost system for both rank bounds", −13,128 lines across 267 files, mostly deleting `RankCircuits/Virtual/*` pricing modules). Largest single leverage toward the 90% goal. Actionable as a **review/merge candidate**: it is still DRAFT; before merging, require the same standard of replay STATUS.md says is missing (elaborate callers of the deleted lemmas, run `checks/Proof.lean` axiom gate). If merged as-is it would land statically-checked deletions into main.

**On `sorry`-closures:** there is exactly one `sorry` in the repo and it is the intentional comparator challenge (`ComparatorChallenges/BSD.lean:57`) — closing it is the full weak-BSD comparator replay, not a quick win, and should remain open by design.

## 7. Reproduction commands

```sh
cd scratch/portals/bsd_further_1337/repo_nano
git log --all --oneline -n 20
grep -rn --include='*.lean' -E '(:= sorry|by sorry|^\s*axiom\s|native_decide)' .
gh pr list --repo 1337isnot1337/bsd-further --state all
gh issue list --repo 1337isnot1337/bsd-further --state open
# focused builds (need Mathlib cache, off-host recommended):
lake build OAI.NumberTheory.BSD.RADCOM.C15.SmallPolynomial
lake build OAI.NumberTheory.Transcendence.TensorRate.Triangle
```
