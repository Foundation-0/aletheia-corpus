# RECEIPT — SOP-22 PR291 Unlock Horizon Scout (read-only, 2026-12-20)

**Scope:** recon only. No pushes, PRs, or repo edits. `bsd_further_1337/repo` untouched (read-only greps).
Raw fetches cached in `scratch/portals/math0_pr291/scout_fc/`.

## Core signatures (verified in `portals/bsd_further_1337/repo`)
- `LT.Coda.modularity : XL.Modularity`, where `XL.Modularity := ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ A : Atlas, A.Strong ∧ ∀ q : Nat.Primes, (E.baseChange (Padic q.val)).localPolynomial (PadicInt q.val) = A.poly q` (`XL/Modularity.lean:20`).
- `Cadence.fe {N} [NeZero N] {f : CuspForm (Gamma0 N) 2} {w : ℂ} (_hw : w ≠ 0) (he : fricke N f = -w • (f : ℍ → ℂ)) : Differentiable ℂ (completed f) ∧ ∀ s, completed f (2 - s) = w * completed f s` (`XL/Classic/Cadence.lean:67`).
- `Energy/Analytic.lean:196 continuation`: `∃ L, IsLFunction E L ∧ (∀ s, 3/2 < s.re → L s = LSeries A.tune s) + …`, with `IsLFunction E L := Differentiable ℂ L ∧ Euler E L` (`Arithmetic.lean:37`).
- **`BSD/WeakBSD.lean:118 Rat.weakBSD : NumberField.WeakBSD E` is a FULL proof (0 sorries)**, using proved `Join.arithmetic : RankCircuits.Arithmetic` and `Join.LowerShort` (`RADCOM/Join/Part24.lean:1408,1888`). Weak BSD over ℚ (ord_{s=1} = MW rank) is ALREADY in the 1,405-module core.

## formal-conjectures (via `gh api`, main)
- `Wikipedia/HasseWeil.lean` (117 lines, 3 sorries): only continuation defs + proved uniqueness lemmas + 3 sorry theorems (`exists_hasMeromorphicContinuation`, `exists_hasAnalyticContinuation` over number fields, `exists_hasAnalyticContinuation_rat` tagged `research solved` yet still `sorry`). **No functional-equation theorem, no order-of-vanishing theorem in this file.**
- `Millennium/BSD.lean`: `WeakBSD`/`StrongBSD` defs + proved API lemmas; `weakBSD`/`strongBSD` (K and Rat) all sorry, `research open`.
- `Wikipedia/ModularityConjecture.lean`: `modularity_conjecture` (solved tag, sorry): ∃ N, f : CuspForm (Gamma0 N) 2, IsNormalisedEigenform f ∧ ∀ p∤N, a_[p]f = E.ap p (own `ap` = p − #affine points mod p).
- `Wikipedia/SatoTateConjecture.lean`: `satoTate_conjecture` (solved tag, sorry). `Wikipedia/EllipticCurveRank.lean`: 23 sorries incl. `mordell_weil` (solved tag, sorry), Goldfeld, unbounded rank, rank records 28–32. `Paper/SerreUniformity.lean`: sorry. `Wikipedia/Fermat.lean`: Fermat *numbers*, unrelated to FLT. Kourovka "LSeries" hits = group theory (false positives). No Hecke/Artin-L/ModularForm files beyond ModularityConjecture.

## atlas-lean (via `gh api`; card/graph repo, no Lean EC code)
Relevant open PRs: **#61066** incomplete EC L-series + "central nonvanishing ⇒ rank zero" (weak BSD page `not_ready` for analytic rank ≥ 2); #61107 Dirichlet series/L-functions cards; #60861 Tate local FE; #61182/#61179/#61192 EC/Hecke/modular-forms cards.

## Classification
- **DIRECT_BRIDGE:** FC `Rat.weakBSD` (already proved in core as `OAI.NumberTheory.BSD.Rat.weakBSD`; identical def shapes); FC `exists_hasAnalyticContinuation_rat` (from `continuation` + `atlas_tune`, small adapter); atlas #61066 rank-zero-from-central-nonvanishing (immediate from `Join.arithmetic` + `rank_lower`).
- **NEAR_BRIDGE:** FE for `E.LSeries` itself (define Λ = scale·Γ·L, transport `Cadence.fe` via `equals_L`/`plain_eq`; missing lemma: sign w∈{±1} extraction + `atlas_tune` coefficient ID); FC `modularity_conjecture` (extract (N,f) from `A.Strong`; missing lemma: a_[p]f = E.ap p + 1 at good primes — their `ap` omits the point at infinity — plus p^r branch at p | N); atlas #61066 incomplete L-series (drop bad Euler factors via `AtlasEuler.coeff_euler`).
- **BLOCKED:** FC number-field continuation theorems (core is ℚ-only); FC `strongBSD` (Sha finiteness + leading coefficient); FC `satoTate_conjecture`; Goldfeld/unbounded-rank/Serre-uniformity/EDS/rank-records/`mordell_weil` (finite generation not in core).

Full details: `PR291_UNLOCK_HORIZON.md`. Raw files: `scout_fc/`.
