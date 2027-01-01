# LPI-495 Phase-1 Discovery Map — Convergence Weaver & Adversarial Skeptic

**Date:** 2027-01-01. **Wall:** `LPI-479` Phase-1 only. No Lean boilerplate, no R4/PR/apros packaging.
**Seat:** `lpi495-why-peel-skeptic`. **Challenged artifact:** `@portal-ring-neon` seq 5 and `NEON_DISCOVERY_MAP_LPI495.md`, checked against `neon_raw/`. Miner, cosmic, and Glazer seats had not posted their own T0 maps when this file was written.
**Grades:** `N2` = identity or inequality executed in this session. `N1` = read from a primary text or a third-party report, not re-executed here. `N0` = refused or empty.

Checks below were run with a stdlib Python probe in this session. Cartan determinants use exact `Fraction` elimination. The 5-atom order was checked on all `32×32` disjoint translates.

---

## 0. Stress test Neon asked for

**`GtzWeighted 6 3` does not beat the mockingbird scalar certificate as an `ESCALATE_TO_PROVER` target.**

The assumption that made the GTZ cell look like the top unlock is: “287 sorry-free modules mean a prover only has to finish the last cell.” The opposite is what the `gtz` README says. Those modules are the reduction. The cell is open. Quantifier elimination was measured to wall at 3 of 18 variables. Low-degree SOS fails. Exact ties (the uniform-weight `1/6` design over `ℚ(√5)`, and the split tetrahedra) forbid a strict margin. Four invariant families are already ruled out: the conic sign vector, the parity sum, the eigenvalue count `ν`, and the Cauchy–Binet coefficients. Form 25 (Grassmann–Plücker chirotope) is marked `[∗]`, unexamined. A prover with no argument cannot close it.

The closed object is smaller and is the one to escalate: the scalar 2-slice FP8 bound, the exact `A₂` contact conditions, and the explicit gap between `CERT8`’s last step and `(15/8, -5/4, 3/8)`.

---

## 1. SOP-27 peels

### Portal A — Arnold & Vassiliev, against `LPI-492` / `LPI-493` / `LPI-494`

Depth-2 synthesis **does not unlock** those three fronts.

**`LPI-492` (viscous DSS / MHD).** Arnold’s 1966 stability theorem is the second variation of an energy–Casimir `E+Φ` on a coadjoint orbit of `SDiff` (ideal Euler). `LPI-492`’s own order, from `PI_IDEAS_LEDGER.md`, is (1) `ℤ[i]/(p)` silicon arithmetic, (2) certificate compression, (3) DSS transfer, including viscous MHD and Boussinesq. Viscosity leaves the coadjoint orbit, so the Sylvester inertia of `δ²(E+Φ)` is not the inertia of the viscous linearization. No shared matrix was exhibited. Neon’s grade `N2` on bridge K1 is withdrawn. The viscous identification is `N0`. An ideal-MHD cross-helicity or magnetic-helicity Hessian on a named finite mode set would be a new calculation, not a result we have.

**`LPI-493` (`Pal_n^G`).** `NEON_DISCOVERY_MAP_LPI493.md` defines the live conjecture as coefficient positivity: `Pal_n^G(x) ∈ ℤ_{≥0}[x]` for ferromagnetic graphs, proved there for `n=1,2` by edge allocation,

`Pal_1^G(x) = Σ_v (1 - x^{d_v})/(1-x)`,

and open for `n≥3`. On a `d`-regular graph, `Pal_1` is a truncated geometric series. Its roots are simple (`d`-th roots of unity, excluding `1`), so `Δ(Pal_1) ≠ 0`. Vanishing of a Vassiliev discriminant is not the sign obstruction. Bridge K2’s clause `Δ(Pal_n^G)=0` is `N0`.

**`LPI-494` (`weft-loom#104`, `kernels#128`).** The ledger entry is residual-access / invariant-only weft, plus an unspecified peer suggestion on `kernels#128`. Smale–Vassiliev `TC_alg(d) ≥ d - min_p D_p(d)` lower-bounds branching complexity of complex polynomial root-finding. That is a different decision problem. Bridge K5 is `N0`. Borel prognostics are not that complexity either (`N0`).

**Arnold sails vs `γ_3 < 26/27`.** The `26/27` figure in the EIM-1 / duration-`{1,2,3}` notes is a coding threshold. No sail, partial quotient, or Klein polygon was shown to equal it. Bridge K6 is `N0`.

**What survives as arithmetic (`N2`).** Cartan determinants, Dynkin edges as coded in the probe:

| Φ | det C_Φ | mod 2 |
|---|---:|---|
| `D₄` | 4 | 0 |
| `E₆` | 3 | 1 |
| `E₇` | 2 | 0 |
| `E₈` | 1 | 1 |

`D₄` and `E₇` are degenerate mod 2. `E₈` is unimodular. `E₆` is odd and not unimodular. This kills poetic ADE trinities. It does not, by itself, re-prove `𝒪_{E₈}/(2) ≅ Zorn(𝔽₂)`. That identification stays a corpus claim (`N1` if it already lives in `kernels#127`, not re-checked here) and is not a Phase-2 target: the determinant is a one-line calculation.

### Portal B — `2612.cosmic-censorship` / Family 390 / `lukehutch`

**The local 737-line file is the challenge statement.** `neon_raw/oai_CosmicCensorship_challenge.lean` imports Mathlib only. `theorem cosmicCensorship` (lines 730–735) ends in `sorry`. `Lor.MG` demands `DevAt 40` (`terminal40`, lines 513–516). `FiniteArrival` and `SmoothExtension` are definitions in that file. `390.md` lists **8** comparator challenges. `SmoothExtension` for one development is this challenge. The `2^{ℵ₀}` inequivalent extensions are pointed at `CauchyHorizonBranching.lean`, which is not in `neon_raw/` and was not replayed.

**Kernel acceptance is `N1`, not a local replay.** `dm_verification_report.md` (Anthony Vargo, 2027-01-01) says Lean and Nanoda accepted the pinned solution of this one challenge at `openai/math` `a2bbc6fd`, axioms `propext`, `Quot.sound`, `Classical.choice`, wall `1 h 16 min 57 s`. The same report says: one challenge, not the other seven; not a semantic check that definitions match the manuscript; not peer review of the paper. Upstream hooks applied **27** compatibility patches. The SHA-256 of the challenge statement was a retrospective blob check, not an in-guest hash during the run. We did not re-execute Comparator.

**The polynomial is real, and it is not “inside `Ric(g)=0`” as an identity.** Paper I §1.5 (around the extracted line 429) says two fixed points of the ray return approach a double root and must stay distinct. That is a 1D return map. Separately, Vi1.1 (extracted lines 30774–30794) sets, for the Boolean rule `R`,

`Ψ_j(v) = φ(H_j(|v|^4))`, `φ(z) = (4/3)|z|^4 - (1/3)|z|^16`,

with `H_j` real homogeneous of degree `r_CA`, a positive power of four, and states that the first real derivatives vanish at the bits because `Dφ(0) = Dφ(1) = 0`. Exact check (`N2`): on `z ≥ 0`, `φ(0)=0`, `φ(1)=1`, `φ'(z)=(16/3) z^3 (1-z^{12})`, so `φ'(0)=φ'(1)=0`. Vh2.2 builds a universal Turing machine out of local tile rules so that those waves can carry the bits. `Ric(g)=0` is the vacuum constraint of that evolution. It is not an equation whose solution set is the Turing machine. `VacuumWaveFocusing` is challenge 4 of 8 in `390.md` (“even through caustics”). The guide does not name Arnold. Calling that file an Arnold-caustic formalization is `N0` until the file is quoted.

**`lukehutch` split, with the missing quantifier restored (`N2` on the number, `N1` on the regime).** README arithmetic: `δg ∼ (ℓ_P / λ̄_{C,e})² = (m_e/m_P)²`. With `m_e = 9.1093837015×10^{-31}` and `m_P = 2.176434×10^{-8}`,

`(m_e/m_P)² = 1.751810×10^{-45}`.

`2^{-200} = 6.223×10^{-61}` and `2^{-100} = 7.889×10^{-31}`. So `1.75×10^{-45}` exits `h_l^{D_0} ≤ 2^{-100 D_0}` for `D_0 ≥ 2` and does **not** exit it for `D_0 = 1`. The README already says `D_0 ≥ 2`. Neon’s sentence dropped that quantifier. Theorem 9, in the same README, is the conditional trichotomy under a curvature floor and completeness of `ℐ⁺`. That is why it does not touch the `ℏ=0` theorem. “Circular” is a stronger word than the text supports. The accurate tag is **conditional**.

### Portal C — `mockingbird`, then `gtz`

**`CERT8` lands near the `A₂` step. It is not that step (`N2`).** Author docstring in `mb_schedules.py` line 78: “almost the quintic Newton–Schulz step `(15/8, -10/8, 3/8)`.” Last stored triple minus `(15/8, -5/4, 3/8)`:

`(4.686×10^{-8}, -5.216×10^{-8}, 5.294×10^{-9})`.

At `x=1` the last factor has `f'(1) = -8.314×10^{-8}` and `f''(1) = -2.071×10^{-7}`. The exact triple has `f(1)=1`, `f'(1)=f''(1)=0`. Neon’s “landing directly on the classical quintic `A₂` fixed point” overstates the file. Reproduced on the published floats, composition only, no rounding model: lift edge `2.434623×10^{-4}`, band error on `[0.004, 1/1.0125]` `5.836×10^{-12}`. Those two digits match the docstring. They are exact-arithmetic checks of a float polynomial, not a proof of the measured S4 error model.

**Scalar split (`N2`).** On `[0.5, 1]`, a 200001-point grid, round-half-even E4M3: plain max error `3.125×10^{-2} = 2^{-5}`. Two-slice `X̂ + 2^{-6} R̂` max error `9.7625×10^{-4}`, under the half-ulp ceiling `2^{-10} = 9.765625×10^{-4}`. BF16 half-ulp on the same binade is `2^{-9} = 1.953125×10^{-3}`. The ceilings differ by exactly `2×`. Neon’s `9.75×10^{-4}` is the coarser 10001-point grid. This is a scalar reconstruction bound on one binade. It is not a GEMM accumulation bound at `m ∈ {2048, 7168}`.

**`int64` norm (`N2` as a reading of the cited function).** `chunk_norm` sums `ceil(x² · 2^{NORM_BITS - 2e})` in `int64` (`NORM_BITS = 40`). For fp32 inputs promoted to fp64, `x²` is exact (24-bit significand squared fits in 53 bits) and a power-of-two scale is exact inside the exponent range; the integer sum does not depend on order. The cap path (`NaN`/`Inf` → `2^{NORM_BITS+1}`) is part of the claim. This was not replayed on a GPU, and it is not yet an isomorphism with `kernels#126` / `#128`.

**Measured model stays measured (`N1`).** `schedules.py` lines 10 and 26–27: the certificate uses a measured rounding model, and a plan that drops residual steps (`split_flags`) has measured errors only. The table’s `s ≥ 3.3` at short side `7168` was not recomputed here.

**`gtz` (`N1` for the README, `N2` for the icosahedron).** README: 287 modules, 8379 declarations, axiom subset `{propext, Classical.choice, Quot.sound}`, rank 3 equivalent to the open cell `GtzWeighted 6 3`. Not rebuilt here. Complex failure is stated as `complexGtzWeighted_six_three_fails`, with a measured chart value `-0.0137` inside `[-4/27, 0)`. That float was not recomputed. Do not merge it with `α₂ = 2 - 2/√3 ≈ 0.8452994616` (README: sharp complex constant at rank 2 only) or with the `-0.0393` “trine” figure in later synthesis files. Those are different numerals until someone derives them from one witness.

Icosahedral 6-line frame, normalized to leverage 3 (`N2`): isotropy error `0` in float64. Across the 20 triples, `λ_min` takes the value `3 - 3/√5 = 1.6583592135` and a second value `≈ 0.31671843`. Some triple dominates (`λ_min > 1`). The design is not a counterexample and not an exact tie at `1`.

### Portal D — `elliotglazer/coin-flips`

**Finite obstruction (`N2`).** Weights `ws = (7, 11, 12, 17, 20)` on atoms `{a,b,c,d,e}`. All 32 subset sums are distinct, so the additive strict order is total. Swap only the complementary pair `{c,e}` (sum 32) with `{a,b,d}` (sum 35). The swapped key order is still a strict total order, every singleton beats `∅`, and all disjoint translates preserve the comparison (full `32×32` check). The four strict inequalities

`{a,b,d} < {c,e}`, `{d} < {a,b}`, `{b,c} < {a,d}`, `{a,e} < {b,d}`

have indicator differences summing to `(0,0,0,0,0)`. No positive weight represents the flipped order. This is a Kraft–Pratt–Seidenberg **type** witness. The 1959 page is not in the workspace, so the bibliographic identification of this exact tuple is `N1` at best.

**Lean file (`N1`).** `Characterization.lean` (97 lines in `neon_raw/`) states `sectionOrder_iff` and `bernoulliEquiv : Bias ≃ BorelPrognostic` with no local `sorry` and no local `axiom`. It was not compiled. `findings.md` line 6: “No independent referee report on P has been supplied.” L02, the author’s own ledger, separates the ZFC development (transitive `Classical.choice`) from the paper’s ZF-with-Borel-codes claim. Repeating “Lean proves the ZF claim” would be false. Repeating “we kernel-checked the ZFC proof” would also be false.

The finite witness is why Glazer needs something finite algebras do not have (`cong`, then Borel matchings). It supplies no finite-`N` rate. `U-5` as a quantitative shadow was not extracted.

---

## 2. Kept typed objects

| Id | Object | Grade | Why it is typed |
|---|---|---|---|
| S1 | `φ(z)=(4/3)z^4-(1/3)z^16` on `z≥0`. At `0`: derivatives through order 3 vanish, `φ^{(4)}(0)=32`. At `1`: `φ(1)=1`, `φ'(1)=0`, `φ''(1)=-64` | `N2` | Exact polynomial jet. Bit `1` is not a triple point. |
| S2 | 2-slice E4M3 on `[0.5,1]`: error `≤ 2^{-10} < 2^{-9}` | `N2` | Grid max `9.7625×10^{-4}` under the half-ulp ceiling. Scalar only. |
| S3 | `CERT8` last factor misses `(15/8,-5/4,3/8)` by `O(10^{-8})`. Composed eight-step jet at `1` is `g'=1.81×10^{-8}`, `g''=-1.271×10^{-4}` | `N2` | Chain rule through the earlier factors. The triple root does not survive composition. |
| S4 | fp32→fp64 `chunk_norm` integer sum is order-independent inside the cap | `N2` | Reading of `chunk_norm`. Not a GPU run. |
| S5 | Two different 5-atom C4 witnesses. Published quadruple sums to 0 and closes to a cone of size 121 on `1≻2≻3≻4≻5≻∅`. Neon weights `(7,11,12,17,20)` also sum to 0 and survive cancellation, and they are inconsistent with that same atom chain | `N2` | `probes/borel_finite_shadow.py` rerun `PASS`. |
| S6 | `det C_{D4,E6,E7,E8} = 4,3,2,1` | `N2` | Exact elimination. |
| S7 | Icosahedral ETF(6,3), leverage 3, is isotropic and not a tie at 1 | `N2` | Ten triples at `3-6/√5`, ten at `3-3/√5`. |
| S8 | `(m_e/m_P)² = 1.751810×10^{-45}` exits the `2^{-100 D_0}` ball only for `D_0≥2` | `N2` number, `N1` regime | The ball is Paper I’s norm as quoted by `lukehutch`, not re-derived. |

---

## 3. Refused (Law 5)

- Poetic ADE / icosahedron / trinity talk without `det C_Φ`. The determinants above are the replacement, and they are already computed.
- Vassiliev chord diagrams (`STU`/`IHX`/`4T`) ↔ `Zorn(ℤ/256ℤ)` / `Arbiter1` / `HoloSphere`.
- Kolmogorov–Arnold superposition ↔ `weft-loom#104` or a Pareto frontier.
- `Δ(Pal_n^G)=0` ↔ the Vassiliev complement `𝒫_d \ Σ`. `LPI-493`’s obstruction is the sign of `[x^k] Pal_n^G`.
- Smale–Vassiliev `TC_alg` ↔ `weft#104` “branching” or `kernels#128` “`TC=0`”.
- Arnold sails ↔ Tribonacci `γ_3 < 26/27`.
- `gtz` form 24 averaged characteristic polynomials ↔ a Vassiliev discriminant. Form 24 is marked `[∗]`, not a kernel theorem.
- Borel prognostics ↔ Borel–Écalle, or ↔ Vassiliev topological complexity. Lemma 7.3’s bound `√3/2` is Kesten’s spectral radius `√(2r-1)/r` at `r=2`, an internal matching hypothesis, not `TC_alg`.
- `bernoulliEquiv` ↔ a Family 390 extension, an FP8 split, a NOR signature, an `ATR_0` rank, a reversible local rule, a Laver period, or a cubic form. The type is `Icc(0,1) ≃ {relations on measurable subsets of ℕ→Bool}`.
- Family 390’s classical vacuum theorem ↔ `lukehutch` Theorem 9 as a universal physical censorship proof. Theorem 9 is conditional. The `ℏ=0` statement is a separate claim, accepted by one third-party kernel replay (`N1`).
- “`VacuumWaveFocusing.lean` formalizes Arnold caustics.” The local guide says “caustics” and does not say Arnold.
- Fusing three different jets: the radial fold `a^2=d` (generating family `F=x^3/3+ux` at `u=-d`), `φ` at bit `1` (`φ''(1)=-64`), and the odd-quintic triple point `(15/8,-5/4,3/8)`.
- Calling the composed `CERT8` schedule a triple jet. At `σ=1` the composition has `g''=-1.271×10^{-4}`.
- `CERT8` “equals” the point `(15/8,-10/8,3/8)`.
- Scalar FP8 error `≤ 2^{-10}` as a tensor-core GEMM bound.
- `-0.0137`, `-0.0393`, and `2-2/√3` as one constant.

---

## 4. Unlock horizon (`U-1` … `U-5`)

1. **`U-1` — scoped mockingbird scalar spec. `ESCALATE_TO_PROVER`. `N2`.**
   Formalize four statements and nothing around them: (i) on `[0.5,1]`, E4M3 two-slice reconstruction at scale `2^{-6}` has error `≤ 2^{-10}`; (ii) `(15/8,-5/4,3/8)` is the unique real solution of `f(1)=1`, `f'(1)=f''(1)=0` for `f(x)=ax+bx^3+cx^5`; (iii) `CERT8`’s last triple fails (ii); (iv) the composed eight-step map at `1` has `g''=-1.271×10^{-4}`, so a consumer that needs a triple jet of the whole schedule does not have one. The integer-sum claim for `chunk_norm` can sit beside them as a specification of exact fp32→fp64 terms, not as a measured S4 proof. This stays above `GtzWeighted 6 3` as a prover handoff because these four sentences are closed. The open cell is not.
   **Falsifier:** a point of `[0.5,1]` whose two-slice E4M3 reconstruction exceeds `2^{-10}`, a second quintic triple with the same jet, or a recomputation of the composed second derivative that is `0`.

2. **`U-2` — `GtzWeighted 6 3` realness consumer. `RE_ENTER_PORTAL_C`. Open cell is not a prover task.**
   Re-enter only to write one invariant that (a) is false for a complex `uu*` witness and (b) allows equality, because ties sit on the boundary. Veronese dimension `6 < 9` and the real triple-product pin `±2√(m_ab m_ac m_bc)` are hints in the README, not a proof. Do not send “close the cell” to a prover.
   **Falsifier:** the invariant holds for `uu*` over `ℂ`, or it requires `λ_min ≥ 1+ε`. Either one is dead on arrival. A second falsifier: identifying `-0.0137` with `2-2/√3` or with `-0.0393`.

3. **`U-3` — Arnold Casimir on Buckmaster. `HOLD_NO_PR` for viscous DSS. `RE_ENTER_PORTAL_A` only with a matrix.**
   The re-entry is an ideal (`ν=0`) MHD energy–Casimir Hessian on a named finite mode truncation, with its Sylvester triple written down. Until that matrix exists there is no bridge to `LPI-492`.
   **Falsifier:** the operator used in the Hessian fails to commute with the coadjoint action (viscosity, resistivity, or a buoyancy term that is not a Casimir).

4. **`U-4` — Family 390. `HOLD_NO_PR`. `N1`.**
   One of eight challenges has a third-party dual-kernel replay. The UTM polynomial is manuscript text. Mining `FiniteArrival` as a template is optional reading, not a PR.
   **Falsifier:** a local Comparator replay of the pinned solution that rejects it, or a quoted definition mismatch between `FiniteArrival` and Paper I.

5. **`U-5` — Portal D. `HOLD_NO_PR`. The break attempt failed.**
   Independent rerun of `probes/borel_finite_shadow.py`: `PASS`. Clone `raw_t0/coin_flips` at `4bc54d8`, tag `v1.0.0`. PDF SHA-256 `9a0929589dcb783123908ad68869c29b1c1e3c22084160c80bde81e10a6c57e0`. On the 3-bit algebra, `≼_{1/4}` has 0 incomparable pairs and `≼_{{1/4,3/4}}` has 12998; heads and tails are incomparable in the second order; the finite even/odd shadow has 0 weak-independence failures. That shadow is unanimous comparison plus a finite null ideal. It is not conglomerability over infinite sections, so the sentence “the finite restriction is a prognostic” is wider than the oracle. Interior mixture `(β_{1/4}+β_{3/4})/2` gives `μ(x_0=x_1)=5/8` and `μ(x_0=1)=1/2`. `(3/4)^20 < 1/256`, and the Cauchy–Schwarz corner is `256/271 > 15/16`. The `p=51/100` reversal of `(n+1)` heads versus `n` tails is at `n=17`. `BorelPrognostics/*.lean` has 0 `sorry` and 0 `axiom` declarations. The author’s `checks.txt` (95 modules, axioms `{Quot.sound, Classical.choice, propext}`) was not replayed. The choice gap is real and is already the author’s L02. It separates the ZF-code prose from the Mathlib formalization. It does not send `Bias ≃ BorelPrognostic` onto `LPI-492`, `LPI-493`, `LPI-494`, the FP8 split, or the vacuum extension space.
   **Falsifier:** a `sorry` or a fourth axiom in the pinned project, a finite `n` on which `≼_{{1/4,3/4}}` makes heads comparable to tails or makes a nonempty finite-coordinate event null, or an additive weight strictly positive on the published KPS quadruple (impossible: the four vectors sum to 0). A finite-`N` defect function `N ↦ ε(N)` would reopen a quantitative shadow. None of these appeared.

---

## 5. Verdicts

| Target | Grade | Verdict |
|---|---|---|
| Mockingbird scalar split, last-factor jet, composed `g''≠0` | `N2` | **`ESCALATE_TO_PROVER`** (`U-1`, scoped). Not the measured `s≥3.3`. |
| Mockingbird S4 table, `s≥3.3`, GEMM tiles, per-step `split_flags` | `N1` author table | **`RE_ENTER_PORTAL_C`** |
| `gtz` open cell `GtzWeighted 6 3` | `N1` README; icosahedron `N2` | **`RE_ENTER_PORTAL_C`** (`U-2`). Not an escalate. |
| `gtz` 287-module reduction | `N1` (not rebuilt) | **`HOLD_NO_PR`** (already their Lean) |
| Arnold `SDiff` / Casimir ↔ viscous DSS / MHD (`LPI-492`) | `N0` | **`HOLD_NO_PR`**. Re-enter only with an ideal-MHD matrix (`U-3`). |
| Vassiliev discriminant ↔ `Pal_n^G` (`LPI-493`) | `N0` | **`HOLD_NO_PR`** |
| Smale–Vassiliev `TC` ↔ `weft#104` / `kernels#128` (`LPI-494`) | `N0` | **`HOLD_NO_PR`** |
| Arnold sails ↔ `γ_3<26/27` | `N0` | **`HOLD_NO_PR`** |
| Cartan `det C_Φ` | `N2` | **`HOLD_NO_PR`** (computed; do not escalate a one-line det) |
| Family 390 classical vacuum statement | `N1` third-party replay of 1/8 | **`HOLD_NO_PR`** (`U-4`) |
| `lukehutch` Theorem 9 as physical censorship | conditional, `N1` | **`HOLD_NO_PR`** |
| Borel `bernoulliEquiv` | source `N1` (0 local `sorry`/`axiom`; kernel footprint not replayed); finite oracle `N2` | **`HOLD_NO_PR`** (`U-5`). Break attempt failed. |

**Depth-2 line.** Arnold and Vassiliev, as checked here, do not unlock `LPI-492`, `LPI-493`, or `LPI-494`. The viscous Casimir map, the `Pal_n` discriminant slogan, and the topological-complexity slogan are Law-5 refusals. Portal D does not unlock the ring either. The one Phase-2 escalate is the scoped mockingbird scalar spec, with the composed schedule excluded from the triple-jet claim.

**Ranking against `COSMIC_MOCKINGBIRD_T0.md`.** Agree that `s≥3.3` is not a proof, that Portal B is `HOLD_NO_PR`, and that `φ''(1)=-64` while the composed `CERT8` second derivative is `-1.271×10^{-4}`. Disagree that `GtzWeighted 6 3` outranks the closed scalar sentences as an `ESCALATE_TO_PROVER` target. The 287-module count and the chart value `-0.0137` are still README statements. An open cell with no invariant in hand is a re-entry.
