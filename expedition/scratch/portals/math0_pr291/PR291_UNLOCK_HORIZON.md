# PR291 UNLOCK HORIZON — full details (SOP-22 scout, read-only)

Date: 2026-12-20. All upstream checks via read-only `gh api`; raw Lean files cached in
`scratch/portals/math0_pr291/scout_fc/` (`HasseWeil.lean`, `ModularityConjecture.lean`,
`SatoTateConjecture.lean`, `EllipticCurveRank.lean`, `BSD.lean`, `Fermat.lean`,
`EllipticDivisibilitySequence.lean`, `SerreUniformity.lean`, `K_18_61.lean`, `K_19_34.lean`,
`tree.txt`, `atlas_issues.txt`, `atlas_prs.txt`, `atlas_prs_rest.txt`, `atlas_tree.txt`).

## 1. formal-conjectures inventory (google-deepmind/formal-conjectures, main)

Keyword sweep (code search + full-tree grep, 3,030 paths): EC/modularity/L-function material lives in
exactly these files. `Wikipedia/Fermat.lean` is about Fermat *numbers* (composite Fermat numbers),
not FLT. Kourovka `18_61`/`19_34` matched "LSeries" only in unrelated group-theory text.

### `FormalConjectures/Wikipedia/HasseWeil.lean` (117 lines, 3 sorries) — read in full
Defs (proved API):
- `HasMeromorphicContinuation (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop := Meromorphic L ∧ ∀ s, 3/2 < s.re → L s = E.LSeries s`
- `HasAnalyticContinuation ... := (∀ z, AnalyticAt ℂ L z) ∧ ∀ s, 3/2 < s.re → L s = E.LSeries s`
- `HasAnalyticContinuation.hasMeromorphicContinuation`, `HasMeromorphicContinuation.unique` (proved).

Sorry theorems:
- `exists_hasMeromorphicContinuation (E : WeierstrassCurve K) [E.IsElliptic] : ∃ L, HasMeromorphicContinuation E L` — `research open`
- `exists_hasAnalyticContinuation (E : WeierstrassCurve K) [E.IsElliptic] : ∃ L, HasAnalyticContinuation E L` — `research open`
- `exists_hasAnalyticContinuation_rat (E : WeierstrassCurve ℚ) [E.IsElliptic] : ∃ L, HasAnalyticContinuation E L` — tagged `research solved` **but still `sorry`** (flag: tag/proof mismatch).

**No functional equation theorem and no analytic-rank / order-of-vanishing theorem anywhere in this file.**
The order-of-vanishing statements live in `Millennium/BSD.lean`.

### `FormalConjectures/Millennium/BSD.lean` (191 lines, 4 sorries)
- Defs: `finitePlaceEulerDenominator`, `WeakBSD := ∃ L, HasMeromorphicContinuation E L ∧ meromorphicOrderAt L 1 = Module.finrank ℤ E.Point`, `bsdQuotient`, `StrongBSD` (adds `Finite E.tateShafarevich` + trailing coeff = `bsdQuotient`).
- Proved API: `order_eq_of_finite_euler_correction`, `weakBSD_iff_tendsto`, `WeakBSD.tendsto`, `StrongBSD.weakBSD`.
- Sorry (`research open`): `NumberField.weakBSD`, `NumberField.strongBSD`, `Rat.weakBSD`, `Rat.strongBSD`.

### `FormalConjectures/Wikipedia/ModularityConjecture.lean` (96 lines, 1 sorry)
- Own definitions: `modularFormAn`, `ratRed`, `setOfPointsModN`, `WeierstrassCurve.ap E p := (p : ℤ) - #(setOfPointsModN E p)` (affine count, **no point at infinity**), `IsNormalisedEigenform` (q-expansion recursion incl. p | N branch), `modularityConjecture E := ∃ (N : ℕ+) (f : CuspForm (Gamma0 N) 2), IsNormalisedEigenform f ∧ ∀ p prime, (N : ZMod p) ≠ 0 → a_[p]f = E.ap p`.
- `modularity_conjecture` — tagged `research solved`, still `sorry`.

### `FormalConjectures/Wikipedia/SatoTateConjecture.lean` (180 lines, 1 sorry)
- `cmJInvariants` (13 rational CM j-invariants), `HasCM`, `normalisedAp`, `satoTateCDF/Measure/Integral`, proved sanity lemma `satoTateMeasure_eq_satoTateIntegral`.
- `satoTate_conjecture` (equidistribution of `a_p/(2√p)` for non-CM E/ℚ) — solved tag, sorry.

### `FormalConjectures/Wikipedia/EllipticCurveRank.lean` (441 lines, 23 sorries)
- `mordell_weil : Module.Finite ℤ E.Point` — solved tag, sorry.
- Density theorems (`card_heightLE…`, `avg_rank_lt_0885`, `half_rank_zero_and_half_rank_one`, `_08375…`, `_02062…`) — sorry.
- `goldfeld_conjecture` (r ∈ {0,1}, open), `.variants.two_le` (solved tag, sorry), `.variants.squarefree` (open); `unbounded_rank_conjecture` (open); rank-record theorems `exists_rank_ge_thirtyone/thirtytwo`, `thirtyone_le_rank_claudeAlpogeHowell31`, `rank_claudeAlpogeHowell31`, `…ranksunbounded30`, `…elkiesKlagsbrun29`, `…elkies28` — all sorry.

### Others
- `Paper/SerreUniformity.lean`: `serre_uniformity`, `.variants.bound_37` — sorry.
- `Wikipedia/EllipticDivisibilitySequence.lean`: `silverman_eds_primitive_prime_divisors` etc. — sorry.
- `FormalConjecturesForMathlib/AlgebraicGeometry/EllipticCurve/{Tamagawa,Regulator,TateShafarevich,MinimalDiscriminant,LocalEulerDenominator,GlobalPeriod}.lean` — mathlib gap files (not fetched in detail; they target mathlib placements, likely NEAR_BRIDGE since the core already uses `WeierstrassCurve.LSeries`/`localEulerDenominator` mathlib API).
- No Hecke-, Artin-L-, or ModularForm-named files beyond `ModularityConjecture.lean`.

## 2. atlas-lean (facebookresearch/atlas-lean)

Card/graph knowledge repo (markdown pages + roadmap graph), **no Lean sources** for EC topics
(tree grep over 67k paths: only autoform tooling matches). Recon via issues/PRs API (500 PRs scanned):

| PR | Title | Relevance |
|---|---|---|
| #61066 | [numbertheory] Add the incomplete elliptic-curve L-series and the BSD rank-zero case | States "central nonvanishing ⇒ MW rank zero"; weak BSD page `not_ready` for analytic rank ≥ 2 |
| #61107 | Add Mathlib cards on Dirichlet series and L-functions | LSeries/*.lean placements |
| #60861 | Expand Tate's local functional equation and zeta integrals | local FE background |
| #61182 | AlgebraicGeometry: Mathlib cards for elliptic curves | Weierstrass equation cards |
| #61179 | Add Mathlib cards on Hecke double cosets and modular forms | HeckeRing/ModularForms placements |
| #61192 | Add Mathlib cards on growth bounds and Serre derivatives of modular forms | ModularForms/Bounds, Derivative |

No open atlas-lean issue/PR asks for a Lean proof of modularity, Hasse–Weil continuation, or BSD
beyond the documentation status in #61066.

## 3. Core signatures (bsd_further_1337 @ `portals/bsd_further_1337/repo`, read-only)

```lean
-- OAI/NumberTheory/RankCircuits/XL/Modularity.lean:20
def XL.Modularity : Prop :=
  ∀ (E : WeierstrassCurve ℚ), E.IsElliptic →
    ∃ A : Atlas, A.Strong ∧ ∀ q : Nat.Primes,
      (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q

-- OAI/NumberTheory/RankCircuits/LT/Coda.lean:9
theorem LT.modularity : XL.Modularity := XL.Assembly.modularity_of_might might

-- OAI/NumberTheory/RankCircuits/XL/Classic/Cadence.lean:67
theorem Cadence.fe {N : ℕ} [NeZero N] {f : CuspForm (Gamma0 N) 2} {w : ℂ}
    (_hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ)) :
    Differentiable ℂ (completed f) ∧ ∀ s, completed f (2 - s) = w * completed f s

-- OAI/NumberTheory/RankCircuits/Arithmetic.lean:37
def HW.IsLFunction (E) (L : ℂ → ℂ) : Prop := Differentiable ℂ L ∧ Euler E L
-- OAI/NumberTheory/BSD/RADCOM/C09/Energy/Analytic.lean:196
public theorem continuation {A : Atlas} (ha : A.Strong) {E} (he : ∀ p, localPolynomial … = A.poly p) :
    ∃ L, IsLFunction E L ∧ (∀ s, 3/2 < s.re → L s = LSeries A.tune s) ∧ …

-- OAI/NumberTheory/BSD/WeakBSD.lean:118  (FULL PROOF, 0 sorries)
theorem Rat.weakBSD : NumberField.WeakBSD E := …
  -- uses Join.arithmetic : RankCircuits.Arithmetic  (RADCOM/Join/Part24.lean:1408)
  -- and   Join.LowerShort : LowerShort            (RADCOM/Join/Part24.lean:1888)
```

Note: `BSD/WeakBSD.lean` re-declares `HasseWeil.HasMeromorphicContinuation` and
`NumberField.WeakBSD` with **textually identical statements** to formal-conjectures'
`HasseWeil.lean`/`BSD.lean` — the port is nearly mechanical.

## 4. Classification

### DIRECT_BRIDGE
1. **FC `Rat.weakBSD`** (`Millennium/BSD.lean`) — already proved in the core as
   `OAI.NumberTheory.BSD.Rat.weakBSD` (`BSD/WeakBSD.lean:118`). Adapter: align `Affine ℚ` vs
   `WeierstrassCurve ℚ` and re-export. This closes a Clay Millennium statement upstream.
2. **FC `HasseWeil.exists_hasAnalyticContinuation_rat`** — from `Energy.Analytic.continuation`
   (`IsLFunction` gives `Differentiable ℂ L` hence `AnalyticAt ℂ L z` ∀z) plus
   `atlas_tune` (`E.LFunction = A.tune`) to convert `LSeries A.tune` agreement into
   `E.LSeries` agreement on Re s > 3/2. Small adapter only.
3. **atlas-lean #61066 "central nonvanishing ⇒ rank zero"** — immediate from
   `Join.arithmetic` (gives `analyticOrderAt L 1 = a`, `pointRank ≤ a`) + `BSD.rank_lower`
   (`a ≤ pointRank`): a = 0 forces rank 0.

### NEAR_BRIDGE
4. **Functional equation for `E.LSeries` itself** (not present in FC; horizon item):
   define completed `Λ(E,s) := scale N s * Γ(s) * L(s)` and transport `Cadence.fe` through
   `equals_L`/`plain_eq`. Missing lemma: extract sign `w ∈ {±1}` with
   `fricke N f = -w • f` (already done inside `continuation`) and state FE for `E.LSeries`
   rather than `plain f`.
5. **FC `ModularityConjecture.modularity_conjecture`** — extract `(N, f)` from `A.Strong`.
   Missing lemma: q-expansion coeff `a_[p]f = A.tune p` and `A.poly p` = local point-count
   polynomial give `a_[p]f = E.ap p + 1` at good primes (FC's `ap` omits the point at
   infinity); the `p^r` recursion branch handles p | N.
6. **atlas-lean #61066 incomplete L-series** (Wiles normalization, bad factors dropped) —
   adapter via `AtlasEuler.coeff_euler`.

### BLOCKED
7. FC number-field `exists_hasMeromorphicContinuation` / `exists_hasAnalyticContinuation`
   (general `K`) — core is ℚ-only; needs base-change + number-field L-function theory.
8. FC `strongBSD` / `Rat.strongBSD` — needs Sha finiteness and the leading-coefficient
   (BSD quotient) identity; core has rank/order only.
9. FC `satoTate_conjecture` — equidistribution theory genuinely missing.
10. FC `goldfeld_conjecture`, `unbounded_rank_conjecture`, `serre_uniformity`,
    EDS primitive prime divisors, rank records 28–32, `mordell_weil` — need Selmer/
    Galois-representation theory, explicit Mordell–Weil points, and finite generation
    (core takes `Module.Finite ℤ E.Point` as an instance argument).

## 5. Flags
- FC tags `research solved` on `exists_hasAnalyticContinuation_rat`, `modularity_conjecture`,
  `satoTate_conjecture`, `mordell_weil`, `goldfeld_conjecture.variants.two_le` while proofs are
  still `sorry` — tag/proof mismatches worth an upstream note.
- The core already proves weak BSD over ℚ for **all** ranks; atlas-lean's #61066
  "weak BSD page not_ready for analytic rank ≥ 2" is a documentation gap only.
