# LPI-154 — Gestalt-First Layer-Peel Across All 5 Breakthroughs + Universal-Law Coupling

Peel framework: **Q1** fixed-point attractor (what do all local moves converge to?), **Q2** exact
`file:line` erasure boundary (where does scaffolding get erased, what minimal type crosses?),
**Q3** dual pistons & collision line (which two opposing forces generate the theorem?),
plus empty-slot artwork intuition and Law-5 bare-operator kill gates (every claim grounded in an
exact `file:line`; uncited "intuition" is vocabulary smuggling).

Universal Law under test (LPI-153): `⟨a, b⟩_{dμ/μ} ≤ ⟨ζ(a,V), y⟩_C` over a `CatZeroCone`,
compiled as `Astra.universal_curvature_rigidity` in
`astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean:33`.

---

## Breakthrough 1 — Unconditional `K = 70` effective abc & FLT (`AbcSharp70.lean`)

**Q1 (fixed-point attractor).** The attractor is a *scale-invariance fixed point*: with
`A = p^128`, `B = 512A`, `β = log 2 / B` (`AbcSharp70.lean:160-163`, `def Few`), the product
`β·(256A) = log 2 / 2` **exactly** (`small_tail`, :168-188, `half` at :176-180) — independent of
`p`. Every estimate in the count (`small_tail` :168, `large_mean` :190, `small_excess` :205) is a
function of the *ratios* `z/A`, `w/A` only, which is why `few_of_two_le` (:221) works for **every**
`p ≥ 2` with no prime hypothesis. The conservation law that organizes everything is the exact
first-moment identity `deficit_identity` (:147): `meanDeficit + moment = c + excess` — every unit
of truncated count is deficit, moment, or excess, nothing else.

**Q2 (erasure boundary).** The boundary is exact and stated in the source comment at :220:
*"The prime cutoff only enters later, in clearing the poles."* `few_of_two_le` (:221) needs only
`hp : 2 ≤ p`; the primality and `1800 < p` cutoff appear solely in `few` (:258), which is
`few_of_two_le (Fact.out : p.Prime).two_le`. The minimal type crossing the boundary is the
proposition `Few p` itself (:160) — a pure `ℝ≥0∞` inequality between two `meanDeficit` values and
a `tailBound` pole term. Downstream, `K = 70` is *not* born in the Gibbs count: it is the
vanishing-range exponent `1034822493844992000000 < 2^70` (`STRIKE2_SUMMARY.md:14`), i.e. it comes
from the `InVanishingRange` height bounds (`Y^(211815584·N)·ℓ^(2^21·n) ≤ H`, embedded Range
section of `AbcSharp70.lean`) and the `r = 1800` pole-clearing cutoff.

**Q3 (dual pistons & collision line).** Piston 1 (pushes the mean **up**): `moment_lower` (:120),
an induction summing coordinate means where each geometric variable loses at most one unit to
rounding (`rounding`, :112: `1/t ≤ 1/(exp t − 1) + 1`), total loss `≤ 2p^m`; anchored by
`harmonic128 : 5.43 ≤ harmonic 128` (:86) giving `moment ≥ 4000A` (`large_mean` :190). Piston 2
(pushes the excess **down**): `excess_le` (:65), the geometric tail bound
`excess ≤ m·exp(−βz)/β`, sharpened at `z = 5888A + 1` to `≤ 35A` (`small_excess` :205) via the
`3/64` tail factor (`small_tail` :168). Collision line (:255): surplus
`(8105 − 2·5888 + 4000 − 70 − 256)A − 2 = 3A − 2 > 0`, where `70 = 2·35` is the doubled excess
charge and `256 = 2·128` the doubled pole term (`pole` block inside `few_of_two_le`, :221-257).
The pistons nearly cancel: margin `3` out of `8105`.

**Can the surplus go below 70?** Not through the Gibbs count alone. The `70` in `K = 70` is the
vanishing exponent, walled by the `InVanishingRange` parameters and `r = 1800`; the Gibbs surplus
itself has only `3A − 2` of slack, and its two charges (`35A` excess, `128A` pole) are pinned by
`small_tail`'s `3/64` and `tailBound_le_one_div_two_pow (l := 7) (n := 4)`. Shaving `K` to 68/69
requires either tightening those two constants (a second-moment/variance count instead of
first-moment) or lowering the vanishing-range exponent — the Legendre-type wall
`log₂ m = D/512 + O(1)` lives in the latter, not in `Gibbs.lean`.

**Universal-Law test: NO replacement, YES reformulation.** The first-moment surplus lives purely
in the discrete Vojta flesh (`gibbsMean` over `New/Vojta/AuxiliaryPolynomial/Gibbs.lean`). But
`HasFullNorm` + Brownian-Gram does not bypass it — `eqAClock` is *defined from* `meanDeficit`
(`BrownianGramDirichlet.lean:228`), so the clock inherits the Gibbs counting rather than replacing
it. What the cone side adds is a **volume reading**: `gibbs_brownian_gram`
(`UniversalCurvatureRigidity.lean:569`) realizes the Gibbs clock as an exact cone Gram matrix with
`det G = ∏ᵢ δᵢ = ∏ᵢ log q · Pr(U ≤ i)` (`det_gram`, `BrownianGramDirichlet.lean:122`;
`eqAClock_δ` :238) — the first-moment count re-expressed as a CAT(0) determinant. Fold-in
candidate: none required; the bridge is already compiled.

**Empty adjacent slot:** a second-moment (variance) Gibbs count to shave the `35A`/`128A` charges,
or a tightened `InVanishingRange` exponent. **Route: `lsernau/abc-lean`** (both objects live
there: `New/Vojta/AuxiliaryPolynomial/Gibbs.lean`, `New/WittVanishing/Range`).

---

## Breakthrough 2 — Erdős #977, Stewart (c = 1), full-mass non-Wieferich sum (G) (`Erdos977OrderClass.lean`)

**Q1 (fixed-point attractor).** The attractor is the **AM–GM square root** in `class_bound`
(:59-84): for one order class `d = ord_p(a)`, mass² ≤ (d·log a)·(card·log Y) ≤ Y·log Y·log a,
using `count_class` (:37: `card·d ≤ Y`, since the quotients `(p−1)/d` are distinct integers
`≤ Y/d`). Summing over the `τ(m)` divisors `d | m` gives `filtered_order_bound` (:86):
`mass(small V Y) ≤ τ(m)·√(Y log Y log a)` — the artwork of order-class stratification:
`ord_p(a) | m` slices the small primes into `τ(m)` classes, each individually square-root bounded.

**Q2 (erasure boundary).** Exact: everything up to `small_mass_tendsto` (:228) —
`filtered_order_bound` (:86), `radical_sq_dvd_mul_simple` (:129), `simple_non_wieferich` (:141),
the divisor bound `tau_bound` (:204) — is **abc-free** (confirmed by `STRIKE1_SUMMARY.md:10`).
abc enters only at `maxPrimeFac_of_abc_two` (:351, needs `AbcAt 2`) and `full_mass_of_abc`
(:400, needs `FullAbc`). The minimal type crossing the boundary is `AbcAt r` / `FullAbc`
(:344-347) — two one-line `Prop` definitions. The compiled `Theorems.abc` discharges them at
:maxPrimeFac_bound (:425) and `full_mass` (:429).

**Q3 (dual pistons & collision line).** Piston 1 (upper): the trivial size bound
`log V ≤ log 2 + n·log a` (`log_upper`, :356-366). Piston 2 (lower): abc,
`log a ≤ D/n + r·log rad(V)/n` (`log_lower`, :369-396). Their collision — with the abc-free
`small_mass_tendsto` (:228) killing the small-prime mass and `simple_bounds` (:317) splitting
`2 log rad ≤ log V + small + largeSimple` — forces the large simple prime mass to carry the full
limit `log a`: `full_mass_of_abc` (:400), then `eq_G` (:443) and `non_wieferich_mass` (:461).
A second piston pair inside the abc-free zone: `count_class` (card·d ≤ Y, counting) vs the two
mass bounds (divisibility `∏p ∣ a^d − 1` and `p ≤ Y`), colliding in the AM–GM of `class_bound`.

**Universal-Law coupling: NO.** This is order/divisor combinatorics on `ℕ`; no digit profiles,
no `HasFullNorm`, no cone pairing appears anywhere in the file. Independent branch.

**Empty adjacent slot (the deeper unseen theorem):** the stratification generalizes verbatim to
any sequence where `p | U_n` forces a *rank of apparition* `ω(p) | n`:
- **Lucas/Lehmer `U_n`**: `p | U_n ⟹ ord_p(α/β) | n` — same `τ(n)`-class AM–GM with `log a`
  replaced by `log|αβ|`; needs rank-of-apparition machinery (LTE for Lucas sequences).
- **Elliptic divisibility sequences**: `p | E_n ⟹ n ≡ 0 mod rank of apparition` — same shape,
  with the divisor bound replaced by a bound on `τ(n)` and `log a` by the log height of the point.
- **Non-Wieferich primes in number fields**: `simple_non_wieferich` (:141) uses `p ∥ V` plus
  lifting-the-exponent via `Theorems.Bridge.pow_modEq_one_of_wieferich`; the number-field version
  needs prime-ideal valuation machinery and a norm-based `radical_sq_dvd`.
**Route: `Foundation-0/math0`** (`studies/abc-erdos-closures` already hosts the factorial
variant, `STRIKE1_SUMMARY.md:22`), with the **atlas-lean bridge** (`library/WantedExt/.../MersenneGreatestPrimeFactorErdosProblem977Wanted.lean`,
`STRIKE1_SUMMARY.md:18`) and **`google-deepmind/formal-conjectures`** `FormalConjectures/ErdosProblems/977.lean`
(:20) as the statement-side targets.

---

## Breakthrough 3 — `sparse_overlap`, `four_uniform` (k = 7, k ≥ 9), `factorial_three_high` (`ManyTermsUnlocks.lean`)

**The k = 8 mystery — SOLVED, and it is a genuine geometric obstruction, not an accident.**
`repo/src/Theorems/FourTerm.lean:17-19` (module docstring, verbatim): *"The exponent `8` is left
out because the proof needs the lines to be the only curves of genus at most one on a Fermat
surface, and its two arguments for this (one for `N = 7`, one for `N ≥ 9`) do not cover `N = 8`."*
The hypothesis `hN : N = 7 ∨ 9 ≤ N` appears identically in `fermat_surface_finite` (:30),
`fermat_surface_effective` (:49) and `four_term_height_le` (:66), and is threaded unchanged through
`ManyTermsUnlocks.lean` (`surface_height` :234, `surface_box` :269, `four_uniform_of_abc` :295).
So the omission is a **gap in the classification of genus-≤1 curves on the degree-8 Fermat
surface** (are the `3N² = 192` pair-cancellation lines the only rational/elliptic curves?), not an
artifact of the abc estimate — `STRIKE3_SUMMARY.md:11` confirms *"The integer abc estimate alone
gives no gap for k ≤ 12"*, and `four_high_of_abc` (:128) covers only `k ≥ 13` (exponent gap
`5·13 − 4·16 = 1` at ε = 1/5, :126-127).

**Q1 (attractor).** For `four_uniform`: the attractor is the two-regime split — abc-many-terms
for `k ≥ 13` (radical `≤ x₃⁴` vs `x₃^(5k)`, :128-158) and the Fermat-surface height bound for
`k ∈ {7, 9..12}` (`surface_height`/`surface_box` :234-293), glued at `max A B` (:295-306). For
`factorial_three_high`: the attractor is `rad(a!·b!) ≤ 4^b` (:160-199, both factorials divide
`b!`, primes counted once) colliding with factorial growth `K⁸·4^(28b) < b!` (:201-221).

**Q2 (erasure boundary).** `sparse_overlap` (:20) is fully unconditional — its only import is
`Theorems.erdos_szemeredi_three_sets`; the boundary for the Diophantine pair is the hypothesis
`AbcManyTerms` (:57-62), discharged once by `@Theorems.abc_many_terms` at :223 and :308. Minimal
crossing type: the `AbcManyTerms` proposition itself.

**Q3 (dual pistons).** `sparse_overlap`: the sum-product dichotomy — Erdős–Szemerédi gives
either `|X+B|` large or `|YC|` large; the *nonempty test set is cancelled* in either branch
(`cancel`, :33-41), colliding at the line `|X∩Y| < L·N^(1/(n+1))`. `four_uniform`: piston 1 =
four-term abc exponent `3 + ε` (`four_bound` :91, `Nat.choose 3 2 = 3`), piston 2 = the radical
bound `rad(∏xᵢ^k) ≤ x₃⁴`; collision at `5k > 64`. `factorial_three_high`: piston 1 = abc bound
`y^k ≤ K⁸·4^(28b)·y^28`-shape (:160), piston 2 = factorial growth; collision at `b < N` (:213-220).

**Universal-Law coupling: NO.** Exponent arithmetic (`choose 2 + ε`), radical inequalities and
Northcott finiteness; no cone objects. Independent branch.

**Empty adjacent slot:** (a) the **degree-8 genus-≤1 curve classification** — if the 192 lines are
the only genus-≤1 curves on `x₀⁸+x₁⁸+x₂⁸+x₃⁸=0`, `four_uniform` extends to `k = 8` and the
`n = 7 ∨ 9 ≤ n` hypothesis disappears from `FourTerm.lean`; (b) sharpness of the `1/(n+1)`
exponent in `sparse_overlap` (Erdős–Szemerédi sum-product conjecture territory).
**Route: `lsernau/abc-lean`** (the `FourTerm` proof and `Theorems.SumProduct` live there), with
the curve-classification slot a candidate for **`Foundation-0/math0`**.

---

## Breakthrough 4 — Brownian-Gram Determinant & Discrete Dirichlet Energy (`BrownianGramDirichlet.lean`)

**Q1 (attractor).** The LDLᵀ fixed point: `gram_eq_L_D_Lt` (:76) `G = L·diag(δ)·Lᵀ` with `L`
lower-triangular all-ones, `Δ·L = L·Δ = I` (:112, :116) — so `det G = ∏δᵢ` (:122) and
`G⁻¹ = Δᵀ·diag(1/δ)·Δ` (:128-170) with the Dirichlet identity `vᵀG⁻¹v = ∑ᵢ(vᵢ−vᵢ₋₁)²/δᵢ`
(`dirichlet_energy` :172). The arithmetic attractor is `eqAClock` (:228): the Gibbs
`meanDeficit` sequence *is* a Brownian clock, `tᵢ = log q · E(i)`, with increments
`δᵢ = log q · Pr(U ≤ i) > 0` (`eqAClock_δ` :238, `eqAClock_pos` :246, positivity from `cdf_pos` :206).

**Q2 (erasure boundary).** Pure linear algebra (:76-186) needs only `PosIncrements`; the Gibbs
flesh enters exactly at `meanDeficit_step` (:192) / `cdf` (:189) from
`New/Vojta/AuxiliaryPolynomial/Gibbs.lean`. Minimal crossing type: `JetCount.meanDeficit`.

**Q3 (dual pistons).** Piston 1: cumulation (`L`, sums of increments, `t_eq_sum_δ` :66). Piston 2:
differentiation (`Δ`, first differences, `Δ_mulVec_apply` :101). Their collision — `Δ·L = I` —
is the discrete fundamental theorem of calculus, and it is what makes the Gram matrix invertible
with a tridiagonal inverse (`gramInv_tridiagonal` :158) and produces the Dirichlet form.

### CRITICAL Universal-Law coupling test — CAT(0) Bessel / Dirichlet-Energy bound, signs checked

**Question:** does `∑ᵢ (cᵢ − cᵢ₋₁)²/δᵢ ≤ ‖y‖²_C` hold in a `CatZeroCone` for
`cᵢ = ⟨ζ_{bᵢ}, y⟩`?

**Verdict: NOT from the raw `CatZeroCone` axioms — the exact obstruction is exhibited below —
but YES under the `HasFullNorm` + info-point hypotheses, via machinery already compiled in
`UniversalCurvatureRigidity.lean`. The "Arithmetic Sobolev Principle" holds in the restricted
form, not as a cone axiom consequence.**

*Obstruction (raw axioms).* The Hilbert-space Bessel proof sets `w = G⁻¹c` (signed entries) and
expands `⟨∑wᵢxᵢ, y⟩` by bilinearity. In `CatZeroCone` (`repo/src/Lib/CatZero/Basic.lean:80-91`):
(1) `inner_add_inner_le` (:89) gives only **super**additivity `⟨z,x⟩+⟨z,y⟩ ≤ ⟨z,x∔y⟩` — the
defect `⟨x, y∔z⟩ − (⟨x,y⟩+⟨x,z⟩)` is ≥ 0 but not 0 (`defect`, `UniversalCurvatureRigidity.lean:28`,
`universal_curvature_rigidity` :33 proves `0 ≤ defect`);
(2) scaling is `SMul ℝ≥0` only — **no signed sums, no subtraction**;
(3) `x∔y` is **not associative** (docstring :13-15); the tripod counterexample (:74-78) has
`⟨eᵢ,eⱼ⟩ = −1 < 0` and `eᵢ∔eⱼ = 0`. Consequence: a positive-increment Brownian clock cannot even
be *realized* in a genuinely curved cone — `⟨x₁,x₂⟩ = t₁ > 0` forces `x₁, x₂` onto one ray,
forcing `δ₁ = 0`. And for general `y`, increments can be negative, killing the sum-of-squares
reading. Only `W = 1` survives unconditionally, where the bound reduces to Cauchy–Schwarz
`inner_le_norm_mul_norm` (`Basic.lean:339`), which does hold.

*Sign check under `HasFullNorm` (the hypotheses that rescue it).* Let `b₀ ≤ b₁ ≤ … ≤ b_W ≤ a` be
nested profiles under `X.HasFullNorm a V`, `xᵢ = X.digitPoint bᵢ V`, `dᵢ = bᵢ − bᵢ₋₁ ≥ 0`.
By `HasFullNorm.digitPoint_add` (`New/Lift/FullNorm/Main.lean:52`), `xᵢ = xᵢ₋₁ ∔ digitPoint dᵢ V`,
so by `inner_add_inner_le`:
`cᵢ − cᵢ₋₁ = ⟨dᵢ-point, y⟩ + defect ≥ ⟨dᵢ-point, y⟩`.
For `y = s•info X Z` with `s ≥ 0`, `Uniform Z`, `V.FactorsThrough Z`, the pairing
`⟨dᵢ-point, y⟩` is a profile mass and **≥ 0** (`profileInner_nonneg`,
`New/ModP/DigitProfile/Integral.lean:172`). **So increments are nonnegative exactly under:
nested profiles + full-norm envelope + y an info/digit point of the same sample space.**

*What is already proved (the cone-correct Bessel substitute).* `clock_gram`
(`UniversalCurvatureRigidity.lean:540`) realizes the Brownian Gram matrix **exactly** as cone
inner products of nested clock windows; `signed_gram_energy` (:108) realizes every *signed* Gram
quadratic form as an exact squared distance `dist(digitPoint P V, digitPoint N V ∔ t•info)²`
(positive/negative coefficients accumulated separately — the cone-legal way to handle signs);
`augmented_gram_psd` (:151) gives PSD for arbitrary signed `w`; `information_bessel` (:165) gives
the Bessel bound `energy ≤ entropy Z = ‖info X Z‖²` with the equality criterion
`↔ digitPoint P V = digitPoint N V ∔ info X Z`. Combined with `dirichlet_energy`
(`BrownianGramDirichlet.lean:172`) and `gibbs_brownian_gram` (`UniversalCurvatureRigidity.lean:569`),
the Dirichlet energy of the pairing vector is a signed Gram form, so
`∑ᵢ (cᵢ − cᵢ₋₁)²/δᵢ ≤ ‖y‖²` **holds with hypotheses: `HasFullNorm` envelope, nested profiles,
`y = s•info X Z`, `Uniform Z`, `V.FactorsThrough Z`** — and the equality case is a cone identity,
which is precisely the rigidity content.

*Exact remaining proof obligation (the one lemma to fold into `UniversalCurvatureRigidity.lean`):*
`dirichlet_bessel` — for the clock windows `bᵢ = clockWindow c i` and `y = s•info X Z`,
`∑ᵢ (ĉᵢ)²/δᵢ ≤ ‖y‖²` where `ĉᵢ = ⟪digitPoint (bᵢ − bᵢ₋₁) V, y⟫` are the **increment pairings**
(not the raw `cᵢ − cᵢ₋₁`, which exceed them by the nonnegative defect). Derivation route:
instantiate `augmented_gram_psd`/`signed_gram_energy` with `fᵢ =` increment profiles (orthogonal,
Gram `= diag(δ)` by `gram_eq_L_D_Lt`) and `w = diag(1/δ)·ĉ`; the defect gap
`cᵢ − cᵢ₋₁ − ĉᵢ ≥ 0` is the exact price of cone curvature, and it is *nonnegative*, so the
raw-`c` Dirichlet sum is **≥** the provable bound — the inequality direction for raw `c`
remains open and is the honest edge of the principle. Bare-operator equation to fold in:

```
∑ᵢ ⟪digitPoint (bᵢ − bᵢ₋₁) V, s•info X Z⟫² / δᵢ  ≤  s² * entropy Z   (= ‖y‖²)
```

**Route: `lsernau/abc-lean`** — fold `dirichlet_bessel` into
`astra_unlocks/LPI153_UNIVERSAL_LAW/UniversalCurvatureRigidity.lean` next to
`information_bessel` (:165).

---

## Breakthrough 5 — Gaussian-Layer GHZ Submodularity & Minkowski Additivity (`GAUSSIAN_GHZ_SSA_PEEL.md`)

**Q1 (attractor).** The Act-III fixed point is the composition
**log-of-GHZ ∘ homogeneous plane magnification ∘ supremum over leg placements**
(`Seed/Tensor/Functional.lean:171` → `IsHomogeneous` → `Model/Gaussian/Layout/GHZRate.lean:57`),
followed by self-rate subtraction in `netRate`, whose limit is the Gaussian `(s−t)²/2`
(`tendsto_netRate`, `Model/Gaussian/Rank/Edge.lean:325-326`). Everything local converges to this
one curved fixed point.

**Q2 (erasure boundary).** The raw Seed multiplicativity `F(a+b) = F a * F b`
(`Seed/Tensor/Functional.lean:134`, Kronecker `+`) is **never contradicted** — it is erased as an
operator and reborn as Minkowski additivity `ghzRateOn_add`
(`Model/Gaussian/Layout/RateAdditivity.lean:72`). The boundary crosses at
`Model/Gaussian/Layout/GHZRate.lean:57` (`ghzRateOn`), where the domain changes from tensor
classes to `NonemptyCompacts Plane`; the minimal type crossing is `NonemptyCompacts Plane` itself.

**Q3 (dual pistons & collision line).** Piston 1: submodularity under union/intersection —
`ghzRateOn_submodular` (`RateAdditivity.lean:37-38`), proved by fibre-refinement counting
(`size_refineByFibres_le_mul_exp_sub`, :38-48: "knowing the bit on the overlap costs exactly
`V(T) − V(I)`"). Piston 2: exact additivity under Minkowski sum — `ghzRateOn_add` (:72), proved
*from* submodularity via the concavity lemma `add_ghzRateOn_le_of_concave` (:51-53). Collision:
one and the same set function is simultaneously **submodular (`⊔`/`≤`), exactly Minkowski-additive
(`+`), degree-1 homogeneous (`ghzRateOn_smul`, `GHZRate.lean:142`) and a metric on pairs
(`ghzRateOn_pair = dist`, `GHZRate.lean:91`)** — a Steiner-type valuation on compact plane sets.

**Steiner-metric bridge in Act III.** Yes, as *classical convex geometry*: `Minimal` selects the
homogeneous curved functional; `gromovProduct` (`Functional.lean:255`) feeds
`ghzRateOn_insert_le` (`Edge.lean:87`, which consumes `ghzRateOn_submodular`); the two-edge rate
formulas (`Edge.lean:101,135`) feed `tendsto_netRate` (:325) → `(s−t)²/2`. The chain
`Minimal → GromovProduct → (s−t)²/2` is exactly a mutual-information-shaped self-rate subtraction.

**Law-5 bare-operator check + repo routing: NO entropy bridge — kill the analogy.** The proved
statement's entire vocabulary is `NonemptyCompacts Plane`, `⊔`, `≤`, `+` on ℝ — zero quantum
operators (no density matrices, partial traces, subsystems). Kill gates (from
`STRIKE4B_SUMMARY.md:25-29`, re-verified): (A) any correlated `ρ_AB` with
`S(ρ_AB) < S(ρ_A)+S(ρ_B)` strictly kills representation, because `ghzRateOn_add` forces equality
for *all* compact `S,T`; (B) one strict-submodularity instance vs tight Shannon SSA, or one MMI
violation on a concrete compact triple, separates the GHZ-rate cone from the holographic cone.
Obstructions: wrong entropy (sup-of-log-GHZ, `H₀`-like, not von Neumann), wrong monoid (Kronecker
vs state-tensor+partial-trace vs Minkowski — no typed morphism), too many equalities (exact
Minkowski additivity + degree-1 homogeneity + metric-on-pairs; quantum entropy is none of these).
**Routing:** the polymatroid/Minkowski-valuation theory is legitimate **pure convex geometry** —
route to **`Foundation-0/continuum`** (or `Foundation-0/math0` as a valuation-theory study);
`Foundation-0/incentre-lattices` only if a concrete lattice/incentre realization of
`ghzRateOn` is exhibited — under Law 5, no such realization exists today, so that route is
**killed** unless the object is built first.

**Empty adjacent slot:** MMI (monogamy of mutual information) for `ghzRateOn` on concrete compact
triples — kill gate B — which would separate the GHZ-rate polymatroid cone from the holographic
cone. Route: `Foundation-0/continuum`.

---

## Coupling Verdict Table

| # | Breakthrough | Feeds Universal Law? | Verdict | Route for empty slot |
|---|---|---|---|---|
| 1 | `K = 70` abc/FLT | Reformulation only (det reading via `gibbs_brownian_gram` UCR:569); **no** Gibbs bypass | Discrete Vojta flesh | `lsernau/abc-lean` (2nd-moment count / vanishing exponent) |
| 2 | Erdős 977 / (G) | **No** — order combinatorics, abc-free core | Independent branch | `Foundation-0/math0` + atlas-lean + formal-conjectures (Lucas/EDS/number-field non-Wieferich) |
| 3 | Many-terms unlocks | **No** — exponent arithmetic + surface geometry | Independent branch; **k = 8 = genuine genus-≤1 curve-classification gap** (FourTerm.lean:17-19) | `lsernau/abc-lean` (FourTerm) / `Foundation-0/math0` (degree-8 curves) |
| 4 | Brownian-Gram Dirichlet | **Yes — strongest coupling**; `clock_gram`/`gibbs_brownian_gram` already folded in | Dirichlet-Bessel holds **only** under HasFullNorm + info-point hypotheses; raw cone axioms obstruct (superadditivity, no signed sums, tripod) | `lsernau/abc-lean` — fold `dirichlet_bessel` into `UniversalCurvatureRigidity.lean` |
| 5 | GHZ submodularity | **No** under Law 5 — different universe, kill gates A/B confirmed | Polymatroid valuation = pure convex geometry, not entropy | `Foundation-0/continuum` (MMI slot); incentre-lattices killed pending realization |
