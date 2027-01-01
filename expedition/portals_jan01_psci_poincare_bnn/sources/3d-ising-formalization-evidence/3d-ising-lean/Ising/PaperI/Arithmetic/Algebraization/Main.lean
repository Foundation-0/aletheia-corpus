import Ising.PaperI.Arithmetic.Algebraization.Jets
import Ising.PaperI.Isotropic.Series.Involution
import Ising.PaperI.Isotropic.Series.Jacobi
import Ising.PaperI.Arithmetic.Algebraization.IgusaGen
import Ising.PaperI.Arithmetic.LocalFields.Local
import Ising.Shared.Isotropic.Partition.Weierstrass
import Ising.PaperI.ComplexAnalysis.GreenFunctions.Boundary
import Ising.PaperI.ComplexAnalysis.GreenFunctions.Fiber
import Ising.PaperI.ComplexAnalysis.GreenFunctions.Exist
import Ising.PaperI.ComplexAnalysis.GreenFunctions.Symmetry
import Ising.PaperI.Arithmetic.Algebraization.CoveringSurface

/-!
# Audit 3, part QX: the arithmetic-algebraisation proofs and Appendices C, D (leaf module)

One final statement per audit entry of
`IsingNonDFinite_data/evidence/combined_2026_11_30/AUDIT3_not_F_2026_12_01.txt` assigned to this
part (`manuscript/ising_obstructions_combined.tex`, l.2361-2545 and l.2912-3215), and the
manuscript's own derivation of Proposition `prop:arith` from Lemmas `lem:cover` and `lem:green`.
Everything is proved; the last column names the files with the main ingredients.

| entry | final statement | main ingredients |
|---|---|---|
| INp1 (l.2361-2368) | `combQX_INp1` | - |
| INp4 (l.2379-2383) | `combQX_INp4` | - |
| GNp1 (l.2440-2445) | `combQX_GNp1` | `combQX_sublevel_boundary_chart` (`CombQXGreenBdry`) |
| GNp2 (l.2447-2459) | `combQX_GNp2` | `CombQXGreenFiber`, `CombQXGreenExist`, `CombQXGreenSym` |
| `prop:arith` (l.2488-2562) | `combQX_prop_arith` | `combQX_surface_schwarz` (`CombQXArithSurf`) |
| EP1 (l.2912-2921) | `combQX_EP1` | - |
| EP3 (l.2928-2945) | `combQX_EP3` | - |
| IG1 (l.3146-3149) | `combQX_IG1_rescale`, `combQX_IG1_igusa` | `CombQXIgusaGen` |
| LOp1 (l.3178-3195) | `combQX_LOp1`, `combQX_LOp1_weierstrass` | `CombQXLocDiff`, `CombQXLocWeier`|
| LOp2 (l.3196-3206) | `combQX_LOp2` | - |
| LOp3 (l.3207-3215) | `combQX_LOp3` | - |

The valuation-algebra forms of LOp2 and LOp3 (`combQX_inverse_bound`,
`combQX_subst_inverse_bound`, `CombQXLocInv.lean`) are fully proved.
-/

set_option autoImplicit false

open Filter Topology Metric PowerSeries
open scoped Manifold ContDiff Polynomial

namespace Ising3D

noncomputable section

/-! ## The proof of `thm:indep` -/

/-- **Audit INp1** (tex l.2361-2368): `𝒰' = -J(3 - 2zH + (1 - z²)H')`, the inversion
`H = (-𝒰/J - 3z)/(1 - z²)`, `H' = (-𝒰'/J - 3 + 2zH)/(1 - z²)`, and `K(𝒰, 𝒰') = K(H, H')` in
`ℂ((z))` over `K = ℂ(z)`, for `J ≠ 0`. -/
theorem combQX_INp1 (J : ℂ) (hJ : J ≠ 0) :
    PowerSeries.derivative (artIndepEnergy J) =
        -(C J * (3 - 2 * X * artIndepH + (1 - X ^ 2) * PowerSeries.derivative artIndepH)) ∧
      artIndepH = (-(C J⁻¹ * artIndepEnergy J) - 3 * X) * (1 - X ^ 2 : ℂ⟦X⟧)⁻¹ ∧
      PowerSeries.derivative artIndepH =
        (-(C J⁻¹ * PowerSeries.derivative (artIndepEnergy J)) - 3 + 2 * X * artIndepH) *
          (1 - X ^ 2 : ℂ⟦X⟧)⁻¹ ∧
      IntermediateField.adjoin (RatFunc ℂ)
          {((artIndepEnergy J : ℂ⟦X⟧) : LaurentSeries ℂ),
            ((PowerSeries.derivative (artIndepEnergy J) : ℂ⟦X⟧) : LaurentSeries ℂ)} =
        IntermediateField.adjoin (RatFunc ℂ)
          {((artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ),
            ((PowerSeries.derivative artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ)} :=
  ⟨combQX_energy_derivative J, combQX_energy_inv_H J hJ, combQX_energy_inv_H_deriv J hJ,
    combQX_energy_field_eq J hJ⟩

/-- **Audit INp4** (tex l.2379-2383): `P' = H + 3z/(1 - z²)`,
`P'' = H' + 3(1 + z²)/(1 - z²)²`, and `K(P', P'') = K(H, H')` in `ℂ((z))` over `K = ℂ(z)`. -/
theorem combQX_INp4 :
    PowerSeries.derivative artIndepP = artIndepH + 3 * X * (1 - X ^ 2 : ℂ⟦X⟧)⁻¹ ∧
      PowerSeries.derivative (PowerSeries.derivative artIndepP) =
        PowerSeries.derivative artIndepH + 3 * (1 + X ^ 2) * ((1 - X ^ 2 : ℂ⟦X⟧) ^ 2)⁻¹ ∧
      IntermediateField.adjoin (RatFunc ℂ)
          {((PowerSeries.derivative artIndepP : ℂ⟦X⟧) : LaurentSeries ℂ),
            ((PowerSeries.derivative (PowerSeries.derivative artIndepP) : ℂ⟦X⟧) :
              LaurentSeries ℂ)} =
        IntermediateField.adjoin (RatFunc ℂ)
          {((artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ),
            ((PowerSeries.derivative artIndepH : ℂ⟦X⟧) : LaurentSeries ℂ)} :=
  ⟨combQX_pressure_derivative, combQX_pressure_derivative_two, combQX_pressure_field_eq⟩

/-! ## The proof of `lem:green` -/

section Green

variable {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {π : S → ℂ} {p : S}

/-- **Audit GNp1** (tex l.2440-2445): `S_R` is connected for all large `R`; arbitrarily large
regular radii exist; and for a regular radius `R > 0`, `closure S_R` is compact with smooth
boundary: at every frontier point there is a holomorphic chart `ψ` in which `S_R`, its
frontier and its closure are `{Im ψ > 0}`, `{Im ψ = 0}`, `{Im ψ ≥ 0}`. -/
theorem combQX_GNp1 (hπ : combRS_CoverData π p) :
    (∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → IsConnected (combRS_sublevel π R)) ∧
      (∀ R₀ : ℝ, ∃ R : ℝ, R₀ ≤ R ∧ combQX_RegularRadius π R) ∧
      ∀ R : ℝ, 0 < R → combQX_RegularRadius π R →
        IsCompact (closure (combRS_sublevel π R)) ∧
        ∀ q₀ ∈ frontier (combRS_sublevel π R),
          ∃ (N : Set S) (ψ : S → ℂ), IsOpen N ∧ q₀ ∈ N ∧ ψ q₀ = 0 ∧
            MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) ψ N ∧ Set.InjOn ψ N ∧ IsOpen (ψ '' N) ∧
            (∀ q ∈ N, mfderiv 𝓘(ℂ) 𝓘(ℂ) ψ q ≠ 0) ∧
            ∀ q ∈ N, (q ∈ combRS_sublevel π R ↔ 0 < (ψ q).im) ∧
              (q ∈ frontier (combRS_sublevel π R) ↔ (ψ q).im = 0) ∧
              (q ∈ closure (combRS_sublevel π R) ↔ 0 ≤ (ψ q).im) :=
  ⟨combQX_sublevel_connected hπ, combQX_exists_regularRadius hπ, fun R hR hreg ↦
    ⟨combRS_isCompact_closure_sublevel hπ R, fun q₀ hq₀ ↦
      combQX_sublevel_boundary_chart hπ hR hreg q₀ hq₀⟩⟩

/-- **Audit GNp2** (tex l.2447-2459, eq. `eq:greenfiber`). For every large `R` there are Green
functions `G q₀ = g_R(·, q₀)` of `S_R` with poles at all points `q₀` of the fibre `π⁻¹(0)`
(regular part `r = r_R` at `p` in the coordinate `π`), and for them
* `B_R(q) = log (R/|π(q)|) - Σ_{q₀ ∈ π⁻¹(0)} e_{q₀} g_R(q, q₀) = 0` on `S_R` off the fibre;
* `log R = r_R + Σ_{i ≥ 1} e_i g_R(p, p_i)` (eq. `eq:greenfiber`);
* `log R = r_R + Σ_{i ≥ 1} e_i g_R(p_i, p)` (the form used after the symmetry of the Green
  function, obtained here from the fibre-sum identity). -/
theorem combQX_GNp2 (hπ : combRS_CoverData π p) :
    ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R → ∃ (G : S → S → ℝ) (r : ℝ),
      combRS_IsGreenFn π p R (G p) r ∧
      (∀ q₀, π q₀ = 0 → q₀ ≠ p → combQX_IsGreenAt π R q₀ (G q₀)) ∧
      (∀ q ∈ combRS_sublevel π R, π q ≠ 0 →
        Real.log R - Real.log ‖π q‖ -
          ∑ᶠ q₀ ∈ π ⁻¹' {0}, (combQX_ramIdx π q₀ : ℝ) * G q₀ q = 0) ∧
      Real.log R = r + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * G q₀ p ∧
      Real.log R = r + ∑ᶠ q₀ ∈ π ⁻¹' {0} \ {p}, (combQX_ramIdx π q₀ : ℝ) * G p q₀ := by
  classical
  obtain ⟨R₁, h1⟩ := combRS_green_exists hπ
  obtain ⟨R₂, h2⟩ := combQX_green_exists_at hπ
  refine ⟨max (max R₁ R₂) 1, fun R hR ↦ ?_⟩
  have hR1 : R₁ ≤ R := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hR
  have hR2 : R₂ ≤ R := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hR
  have hRpos : 0 < R := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hR)
  obtain ⟨r, hgp⟩ := h1 R hR1
  choose! g hg using h2 R hR2
  obtain ⟨G, hGdef⟩ : ∃ G : S → S → ℝ,
      G = fun q₀ ↦ if q₀ = p then combRS_greenPerron π p R else g q₀ := ⟨_, rfl⟩
  have hGp : G p = combRS_greenPerron π p R := by simp [hGdef]
  have hGne : ∀ q₀, q₀ ≠ p → G q₀ = g q₀ := fun q₀ h ↦ by simp [hGdef, h]
  have hGp' : combRS_IsGreenFn π p R (G p) r := by
    rw [hGp]
    exact hgp
  have hG : ∀ q₀, π q₀ = 0 → q₀ ≠ p → combQX_IsGreenAt π R q₀ (G q₀) := fun q₀ h0 hne ↦ by
    rw [hGne q₀ hne]
    exact hg q₀ h0
  exact ⟨G, r, hGp', hG, combQX_green_BR_eq_zero hπ hRpos G r hGp' hG,
    combQX_greenfiber hπ hRpos G r hGp' hG, combQX_greenfiber_sym hπ hRpos hGp'⟩

end Green

/-! ## Proposition `prop:arith` from `lem:cover` and `lem:green` -/

/-- **Proposition `prop:arith` (arithmetic algebraisation), by the manuscript's proof** (tex
l.2488-2562): a convergent `f ∈ ℚ⟦z⟧` whose coefficients through degree `N` have a common
denominator `d_N ≤ D^{N+1}` and which is algebraic over `Mer(ℂ)` is algebraic over `ℚ(z)`.
Derived from Lemma `lem:cover` (`combRS_lem_cover`) and Lemma `lem:green` (`combRS_lem_green`,
inside `combQX_surface_schwarz`) through the arithmetic core `combQX_arith_core`; the library's
other proof is `combR_algebraization_rat` (plane route). -/
theorem combQX_prop_arith (f : ℚ⟦X⟧) (D : ℕ) (hD : 1 ≤ D)
    (hden : ∀ N : ℕ, ∃ d : ℕ, 0 < d ∧ d ≤ D ^ (N + 1) ∧
      ∀ n ≤ N, ∃ a : ℤ, (d : ℚ) * PowerSeries.coeff n f = a)
    (ρ : ℝ) (hρ : 0 < ρ) (hconv : Summable fun n ↦ |((PowerSeries.coeff n f : ℚ) : ℝ)| * ρ ^ n)
    (halg : ¬ artMerTranscendental (PowerSeries.map (algebraMap ℚ ℂ) f)) :
    IsAlgebraic ℚ[X] f := by
  have hconv' : ∃ ρ : ℝ, 0 < ρ ∧
      Summable fun k ↦ ‖PowerSeries.coeff k (PowerSeries.map (algebraMap ℚ ℂ) f)‖ * ρ ^ k := by
    refine ⟨ρ, hρ, ?_⟩
    convert hconv using 2 with n
    rw [PowerSeries.coeff_map, eq_ratCast, Complex.norm_ratCast]
  obtain ⟨S, i₁, i₂, i₃, i₄, i₅, π, υ, p, d, hholo, hprop, hfin, hmer, hp0, hpd, -, hexp⟩ :=
    combRS_lem_cover _ hconv' halg
  have hπ : combRS_CoverData π p := ⟨hholo, hprop, ⟨d, hfin⟩, hp0, hpd⟩
  have hS := combQX_surface_schwarz hπ hmer (combRS_analyticAt_sum _ hconv') hexp
  exact combR_isAlgebraic_rat_of_complex f (combQX_arith_core f D hD hden ρ hρ hconv hS)

/-! ## Appendix C: the eta identity -/

/-- **Audit EP1** (tex l.2912-2921). The Jacobi triple product in the form of DLMF (17.8.1)
over `ℤ[Z, Z⁻¹]`: for `N < M` the coefficient of `q^N` in
`∏_{n=1}^{M} (1 - qⁿ)(1 - Z q^{n-1})(1 - Z⁻¹ qⁿ)` is `Σ (-1)^k Z^k` over the integers `k` with
`k(k-1)/2 = N`; and Jacobi's identity `E(q)³ = Σ_{j ≥ 0} (-1)^j (2j + 1) q^{j(j+1)/2}` over
`ℤ`. -/
theorem combQX_EP1 :
    (∀ N M : ℕ, N < M →
      coeff N (∏ n ∈ Finset.range M, ((1 - (X : (LaurentPolynomial ℤ)⟦X⟧) ^ (n + 1)) *
          (1 - C (LaurentPolynomial.T 1) * X ^ n) *
          (1 - C (LaurentPolynomial.T (-1)) * X ^ (n + 1)))) =
        ∑ k ∈ (Finset.Icc (-(N : ℤ)) ((N : ℤ) + 1)).filter
            (fun k : ℤ ↦ k * (k - 1) = 2 * (N : ℤ)),
          (-1) ^ k.natAbs * (LaurentPolynomial.T k : LaurentPolynomial ℤ)) ∧
      modTwoEtaInt ^ 3 = PowerSeries.mk fun N : ℕ ↦
        ∑ j ∈ (Finset.range (N + 1)).filter (fun j : ℕ ↦ j * (j + 1) = 2 * N),
          (-1 : ℤ) ^ j * (2 * (j : ℤ) + 1) :=
  ⟨combQX_jtp_laurent, combQX_jacobi_cube⟩

/-- **Audit EP3** (tex l.2928-2945). The map
`(r, t) ↦ (|r - 3t|/2, (r + t)/2)` (`r ≡ t mod 4`), `((r + 3t)/2, |r - t|/2)` (otherwise)
sends pairs of positive odd integers to such pairs, is an involution on them, preserves
`r² + 3t²`, and its fixed points are exactly the pairs with `r = t` or `r = 3t`. -/
theorem combQX_EP3 {x : ℤ × ℤ} (hx : x ∈ combQX_oddPairs) :
    combQX_invol x ∈ combQX_oddPairs ∧ combQX_invol (combQX_invol x) = x ∧
      (combQX_invol x).1 ^ 2 + 3 * (combQX_invol x).2 ^ 2 = x.1 ^ 2 + 3 * x.2 ^ 2 ∧
      (combQX_invol x = x ↔ x.1 = x.2 ∨ x.1 = 3 * x.2) :=
  ⟨combQX_invol_mem hx, combQX_invol_invol hx, combQX_invol_form hx,
    combQX_invol_fixed_iff (r := x.1) (t := x.2) hx⟩

/-! ## Appendix D.3: Igusa -/

/-- **Audit IG1, the rescaling** (tex l.3146-3149): for `j ≠ 0` in a field of characteristic
two, multiplying both affine coordinates by `x = j⁻¹` carries Igusa's curve
`Y² + XY = j⁻¹X³ + j` onto `E : Y² + XY = X³ + x`, and `j(E) = x⁻¹ = j`. -/
theorem combQX_IG1_rescale {F : Type*} [Field F] [CharP F 2] {j : F} (hj : j ≠ 0)
    [(combI_igusaCurve j⁻¹).IsElliptic] (X Y : F) :
    (Y ^ 2 + X * Y = j⁻¹ * X ^ 3 + j ↔
      (j⁻¹ * Y) ^ 2 + (j⁻¹ * X) * (j⁻¹ * Y) = (j⁻¹ * X) ^ 3 + j⁻¹) ∧
      (combI_igusaCurve j⁻¹).j = j :=
  combQX_igusa_rescale_j hj X Y

local notation "Ω" => LaurentSeries (ZMod 2)
local notation "𝔽" => RatFunc (ZMod 2)
local notation "Ω̄" => AlgebraicClosure (LaurentSeries (ZMod 2))

open Classical in
/-- **Audit IG1, Igusa's theorem as cited** (tex l.3146; Igusa, pp. 103-105), for every
compatible chain. Let `P_m` (`P k = P_{k+2}`) be points of exact order `2^m` on
`E : Y² + XY = X³ + x` over an algebraic closure of `F₂((x))` with `[2]P_{m+1} = P_m`, and
`P_m = (u, v)`. Then the Kummer-coordinate extension `F₂(x)(u)/F₂(x)` has separable degree
`2^{m-2}`; its separable part `F₂(x)(T_m)`, `T_m = u^{2^m}`, has degree `2^{m-2}` over
`F₂(x)`, is Galois, and its Galois group is cyclic of order `2^{m-2}`. -/
theorem combQX_IG1_igusa
    (P : ℕ → (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Point)
    (hstep : ∀ k, 2 • P (k + 1) = P k) (hord : ∀ k, addOrderOf (P k) = 2 ^ (k + 2))
    (k : ℕ) (u v : Ω̄)
    (h : (combI_igusaCurve (algebraMap Ω Ω̄ combI2_x)).toAffine.Nonsingular u v)
    (hP : P k = .some u v h) :
    Field.finSepDegree 𝔽 ↥(IntermediateField.adjoin 𝔽 {u}) = 2 ^ k ∧
      Module.finrank 𝔽 ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)}) = 2 ^ k ∧
      IsGalois 𝔽 ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)}) ∧
      IsCyclic (↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)}) ≃ₐ[𝔽]
        ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)})) ∧
      Nat.card (↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)}) ≃ₐ[𝔽]
        ↥(IntermediateField.adjoin 𝔽 {u ^ 2 ^ (k + 2)})) = 2 ^ k := by
  have hf := combQX_igusa_general_field P hstep hord k u v h hP
  obtain ⟨h1, h2, h3, h4⟩ := combQX_igusa_kummer_field_props k _ hf
  refine ⟨?_, h1, h2, h3, h4⟩
  rw [combQX_igusa_finSepDegree u (k + 2) h2.to_isSeparable, h1]

/-! ## Appendix D.4: the proof of `lem:local` -/

section Local

local notation "𝕃" => LaurentSeries (ZMod 2)
local notation "𝕆" => PowerSeries (ZMod 2)

open IsDedekindDomain

variable (E : Type*) [Field E] [Algebra 𝕃 E] [Algebra 𝕆 E] [IsScalarTower 𝕆 𝕃 E]
  [FiniteDimensional 𝕃 E] [Algebra.IsSeparable 𝕃 E]

/-- **Audit LOp1** (tex l.3178-3195), for a uniformiser `t` of the place `P` of `E` and the
Taylor homomorphism `ρ` at `t`: `w = t^e ε` with `ε` a unit; the coefficients of
`B(T) = w(t(1 + T))/w(t) - 1 = Σ_{i ≥ 1} b_i T^i` satisfy `v(b_i) ≥ 0`;
`b_1 = (t/w) dw/dt`; `δ = v(dw/dt)`; `δ ≥ e - 1` (`η ≥ 0`); and `v(b_1) = 1 - e + δ = η`. -/
theorem combQX_LOp1 (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) :
    (∃ ε : E, algebraMap 𝕃 E combRD_ww = t ^ combRD_locE E P * ε ∧ P.valuation E ε = 1) ∧
      constantCoeff (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)) = 0 ∧
      (∀ i, P.valuation E (coeff i (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww))) ≤ 1) ∧
      coeff 1 (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)) =
        t / algebraMap 𝕃 E combRD_ww * coeff 1 (ρ (algebraMap 𝕃 E combRD_ww)) ∧
      P.valuation E (coeff 1 (ρ (algebraMap 𝕃 E combRD_ww))) =
        WithZero.exp (-(combRD_locDelta E P : ℤ)) ∧
      0 ≤ combRD_locEta E P ∧
      P.valuation E (coeff 1 (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww))) =
        WithZero.exp (-combRD_locEta E P) :=
  ⟨combQX_loc_w_eq E P ht, combQX_locB_constantCoeff ρ hρ (combQX_loc_w_ne_zero E),
    combQX_locB_val_le E P ht ρ hρ, combQX_locB_coeff_one ρ t _,
    combQX_loc_dw_dt_val E P ht ρ hρ, combRD_loc_eta_nonneg E P,
    combQX_locB_coeff_one_val E P ht ρ hρ⟩

/-- **Audit LOp1, the Weierstrass division** (tex l.3182-3190), in the model `k⟦w⟧ ⊆ k⟦t⟧`,
`w = W(t)`, `W` of order `e ≥ 1`: for the monic polynomial `Q ∈ k⟦w⟧[T]` of degree `e` with
`Q(t) = 0`, `Q` is Eisenstein, `W(T) - w = A(T) Q(T)` with `A ≡ ε (mod w)`, and
`W'(t) = A(t) Q_T(t)`. -/
theorem combQX_LOp1_weierstrass {k : Type*} [Field k] (W : k⟦X⟧) (e : ℕ) (he : 1 ≤ e)
    (hW : W.order = e) (Q : Polynomial k⟦X⟧) (hQm : Q.Monic) (hQd : Q.natDegree = e)
    (hQt : combQX_weierEval W Q = 0) :
    (∀ i < e, constantCoeff (Q.coeff i) = 0) ∧ coeff 1 (Q.coeff 0) ≠ 0 ∧
      ∃ A : PowerSeries k⟦X⟧,
        PowerSeries.map (C (R := k)) W - C (X : k⟦X⟧) = A * (Q : PowerSeries k⟦X⟧) ∧
        (∀ n, constantCoeff (coeff n A) = coeff (n + e) W) ∧
        PowerSeries.derivative W =
          combQX_weierEvalSeries W A * combQX_weierEval W (Polynomial.derivative Q) :=
  combQX_weierstrass_division W e he hW Q hQm hQd hQt

/-- **Audit LOp2** (tex l.3196-3206): if `C(S) = Σ_{n ≥ 1} c_n S^n` is the compositional
inverse of `B` (`B(C(S)) = S`), then `c_1 = b_1⁻¹`, the coefficients satisfy the recursion
`b_1 c_n = -Σ_{i=2}^n b_i [Sⁿ] C^i`, and `v(c_n) ≥ -(2n - 1)η` for all `n ≥ 1`. -/
theorem combQX_LOp2 (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) (Cs : PowerSeries E) (hC0 : constantCoeff Cs = 0)
    (hBC : (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)).subst Cs = X) :
    coeff 1 (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)) * coeff 1 Cs = 1 ∧
      (∀ m : ℕ, coeff 1 (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)) * coeff (m + 2) Cs =
        -∑ d ∈ Finset.range (m + 1),
          coeff (d + 2) (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)) *
            coeff (m + 2) (Cs ^ (d + 2))) ∧
      ∀ n : ℕ, 1 ≤ n →
        P.valuation E (coeff n Cs) ≤ WithZero.exp ((2 * n - 1) * combRD_locEta E P) :=
  ⟨combQX_inverse_coeff_one _ Cs hC0 hBC, combQX_inverse_coeff_rec _ Cs hC0 hBC,
    combQX_loc_inverse_bound E P ht ρ hρ Cs hC0 hBC⟩

/-- **Audit LOp3** (tex l.3207-3215), for a uniformiser `t`, Taylor homomorphisms `ρ` at `t`
and `σ` at `w`, and the compositional inverse `C` of `B`: `v(h_i) ≥ 0` for
`h(t(1 + T))/h(t) = Σ h_i T^i`; the substitution identity
`Σ_j w^j D_w^{[j]} h S^j = Σ_i t^i D_t^{[i]} h C(S)^i`; and
`v(w^j D_w^{[j]} h / h) ≥ -(2j - 1)η` for `j ≥ 1`. -/
theorem combQX_LOp3 (P : HeightOneSpectrum ↥(combRD_OE E)) {t : E}
    (ht : P.valuation E t = WithZero.exp (-1)) (ρ : E →+* PowerSeries E)
    (hρ : combQX_IsTaylorAt E t ρ) (σ : E →+* PowerSeries E)
    (hσ : combQX_IsTaylorAt E (algebraMap 𝕃 E combRD_ww) σ) (Cs : PowerSeries E)
    (hC0 : constantCoeff Cs = 0)
    (hBC : (combQX_locB ρ t (algebraMap 𝕃 E combRD_ww)).subst Cs = X) (h : E) :
    (∀ i, P.valuation E (coeff i (ρ h)) ≤ P.valuation E h * WithZero.exp (i : ℤ)) ∧
      combQX_normTaylor σ (algebraMap 𝕃 E combRD_ww) h =
        (combQX_normTaylor ρ t h).subst Cs ∧
      ∀ j : ℕ, 1 ≤ j →
        P.valuation E (algebraMap 𝕃 E combRD_ww ^ j * coeff j (σ h)) ≤
          P.valuation E h * WithZero.exp ((2 * j - 1) * combRD_locEta E P) :=
  ⟨combQX_taylorAt_val_le E P ht ρ hρ h, combQX_loc_subst_identity E ρ hρ σ hσ Cs hC0 hBC h,
    fun j hj ↦ combQX_loc_hasse_w_bound E P σ hσ h j hj⟩

end Local

end

end Ising3D
