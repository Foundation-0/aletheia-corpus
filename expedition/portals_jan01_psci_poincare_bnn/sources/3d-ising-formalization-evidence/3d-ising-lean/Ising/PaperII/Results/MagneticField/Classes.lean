import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.DifferentialAlgebra.Closure.Classes
import Ising.PaperII.DifferentialAlgebra.Closure.Physical

set_option autoImplicit false

/-!
# Paper II challenge: C29 to C31

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

universe u

/-! ## The challenge classes as the library classes -/

section Conversions

variable {E : Type u} [Field E]

/-- A field of germs of the challenge as a field of germs of the library. -/
def chC_aux_germ (𝒦 : GermField E) : Ising3D.p2R_GermField E where
  K := 𝒦.K
  d := 𝒦.d
  x := 𝒦.x
  d_x := 𝒦.d_x

/-- A torus convention of the challenge as one of the library. -/
def chC_aux_torus {𝒦 : GermField E} {m : ℕ} (S : TorusIntegral 𝒦 m) :
    Ising3D.p2R_TorusInt (chC_aux_germ 𝒦) m where
  H := S.H
  v := S.v
  D := S.D
  D_v := S.D_v
  D_comm := S.D_comm
  isUnit_z := S.isUnit_z
  res := S.res
  res_xi := S.res_xi
  res_dxi := S.res_dxi
  res_dz := S.res_dz

/-- The periods of the challenge are periods of the library. -/
theorem chC_aux_periods (𝒦 : GermField E) {I : 𝒦.K} (h : I ∈ torusPeriods 𝒦) :
    I ∈ Ising3D.p2R_periods (chC_aux_germ 𝒦) := by
  obtain ⟨m, S, Φ, hΦ, rfl⟩ := h
  exact ⟨m, chC_aux_torus S, Φ, hΦ, rfl⟩

/-- The class `𝒪` of the challenge lies in the class `𝒪` of the library. -/
theorem chC_aux_classO (𝒦 : GermField E) {g : 𝒦.K} (h : g ∈ classO 𝒦) :
    g ∈ Ising3D.p2R_classO (chC_aux_germ 𝒦) := by
  obtain ⟨A, N, c, m, S, P, Λ, hA, hlog, rfl⟩ := h
  exact ⟨A, N, c, m, fun l ↦ chC_aux_torus (S l), P, Λ, hA, hlog, rfl⟩

/-- A composition of germs of the challenge as one of the library. -/
def chC_aux_comp {𝒦₁ 𝒦₂ : GermField E} (φ : GermComp 𝒦₁ 𝒦₂) :
    Ising3D.p2R_Comp (chC_aux_germ 𝒦₁) (chC_aux_germ 𝒦₂) where
  dom := φ.dom
  x_mem := φ.x_mem
  d_mem := φ.d_mem
  map := φ.map
  chain := φ.chain

/-- The class `𝒢_DA` of the challenge lies in the class `𝒢_DA` of the library. -/
theorem chC_aux_GDA {𝒦 : GermField E} {g : 𝒦.K} (h : ClassGDA 𝒦 g) :
    Ising3D.p2R_GDA (chC_aux_germ 𝒦) g := by
  induction h with
  | period h => exact .period (chC_aux_periods _ h)
  | rat h => exact .rat h
  | add _ _ hf hg => exact .add hf hg
  | mul _ _ hf hg => exact .mul hf hg
  | inv h0 _ hf => exact .inv h0 hf
  | alg p h0 _ hf hp => exact .alg p h0 hp hf
  | deriv _ hf => exact .deriv hf
  | prim _ hf => exact .prim hf
  | comp φ a _ _ ha hb => exact .comp (chC_aux_comp φ) a ha hb

/-- `𝒢_H ⊆ 𝒢_DA` in the challenge. -/
theorem chC_aux_classGH (𝒦 : GermField E) {g : 𝒦.K} (h : g ∈ classGH 𝒦) : ClassGDA 𝒦 g := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => exact .period hx
  | algebraMap r => exact .rat r.2
  | add x y _ _ hx hy => exact .add hx hy
  | mul x y _ _ hx hy => exact .mul hx hy

/-- An expansion at `0` of the challenge is an expansion of the library. -/
def chC_aux_expansion0 {𝒦 : GermField E} (ι : SeriesExpansion 𝒦 0) :
    Ising3D.p2R_Expansion (chC_aux_germ 𝒦) where
  map := ι.map
  map_X := by
    have h := ι.map_X
    rw [map_zero, sub_zero] at h
    exact h
  map_d := ι.map_d

/-- The field of germs with the shifted coordinate `ξ - c`. -/
def chC_aux_shift (𝒦 : GermField E) (c : E) : Ising3D.p2R_GermField E where
  K := 𝒦.K
  d := 𝒦.d
  x := 𝒦.x - algebraMap E 𝒦.K c
  d_x := by rw [map_sub, 𝒦.d_x, Derivation.map_algebraMap, sub_zero]

/-- An expansion at `c` of the challenge is an expansion of the library for the shifted
coordinate. -/
def chC_aux_expansion {𝒦 : GermField E} {c : E} (ι : SeriesExpansion 𝒦 c) :
    Ising3D.p2R_Expansion (chC_aux_shift 𝒦 c) where
  map := ι.map
  map_X := ι.map_X
  map_d := ι.map_d

end Conversions

/-! ## The generating functions -/

/-- `𝓕(ξ, y₀)` in both files. -/
theorem chC_aux_calF {E : Type u} [Field E] [Algebra ℚ E] (y₀ : E) :
    calF.map (specAt y₀) = Ising3D.p2Q_calF E y₀ := by
  ext n
  rw [PowerSeries.coeff_map, calF, Ising3D.p2Q_calF, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [specAt, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, Algebra.smul_def,
      ch_Bpoly_eq n hn, ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

/-- `𝓑(ξ, y₀)` in both files. -/
theorem chC_aux_calB {E : Type u} [Field E] [Algebra ℚ E] (y₀ : E) :
    calB.map (specAt y₀) = Ising3D.p2Q_calB E y₀ := by
  ext n
  rw [PowerSeries.coeff_map, calB, Ising3D.p2Q_calB, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ite_eq_left rfl, map_zero, Ising3D.p2Q_B_zero, map_zero]
  · rw [ite_eq_right hn.ne', specAt, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ch_Bpoly_eq n hn,
      ← algebraMap_int_eq, Polynomial.aeval_map_algebraMap]

/-! ## Germs at a point of the physical interval -/

/-- If the expansion at `c` of the Taylor series of `f` is differentially algebraic in some field
of germs, then so is the germ of `f` in `ℂ((ξ - c))`. -/
theorem chC_aux_DAx_germAt {𝒦 : GermField ℂ} {c : ℂ} (ι : SeriesExpansion 𝒦 c) (f : ℂ → ℂ)
    (h : Ising3D.p2R_DAx (chC_aux_germ 𝒦) (ι.map (Ising3D.p2R_taylor c f))) :
    Ising3D.p2R_DAx (Ising3D.p2R_laurent ℂ c) (Ising3D.p2R_germAt c f) := by
  obtain ⟨Q, hQ0, hQ⟩ := (Ising3D.p2R_DAx_iff _).mp h
  refine (Ising3D.p2R_DAx_iff _).mpr ⟨Q, hQ0, ?_⟩
  have h0 : MvPolynomial.aeval
      (fun n ↦ Ising3D.spread_iterDeriv n (Ising3D.p2R_taylor c f)) Q = 0 := by
    apply Ising3D.p2R_expansion_injective (chC_aux_expansion ι)
    rw [map_zero, MvPolynomial.comp_aeval_apply]
    refine Eq.trans ?_ hQ
    congr 2
    funext n
    exact (Ising3D.p2R_expansion_iterate (chC_aux_expansion ι) _ n).symm
  rw [funext (Ising3D.p2R_germAt_iterate c f), ← MvPolynomial.comp_aeval_apply, h0, map_zero]

/-! ## Germs with a Taylor map -/

/-- The derivative of a formal power series, read in the Laurent series. -/
theorem chC_aux_deriv_ofPowerSeries {E : Type u} [Field E] (G : E⟦X⟧) :
    LaurentSeries.derivative E (HahnSeries.ofPowerSeries ℤ E G) =
      HahnSeries.ofPowerSeries ℤ E (PowerSeries.derivative G) := by
  rw [← Ising3D.p2R_lsD_ofPowerSeries (E := E)]
  ext n
  rw [Ising3D.p2R_lsD_coeff, LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp

/-- A germ that is differentially algebraic and has a power series `G` as Taylor expansion gives
a nonzero relation with constant coefficients between `G, G', G'', …`. -/
theorem chC_aux_relation_of_taylor {E : Type u} [Field E] [CharZero E] {𝒦 : GermField E} {c : E}
    (τ : GermTaylor 𝒦 c) {g : 𝒦.K} {G : E⟦X⟧} (hg : τ.map g = HahnSeries.ofPowerSeries ℤ E G)
    (h : Ising3D.p2R_DAx (chC_aux_germ 𝒦) g) :
    ∃ Q : MvPolynomial ℕ E, Q ≠ 0 ∧
      MvPolynomial.aeval (fun n ↦ Ising3D.spread_iterDeriv n G) Q = 0 := by
  obtain ⟨Q, hQ0, hQ⟩ := (Ising3D.p2R_DAx_iff _).mp h
  refine ⟨Q, hQ0, ?_⟩
  have hit : ∀ n : ℕ, τ.map ((⇑𝒦.d)^[n] g) =
      HahnSeries.ofPowerSeries ℤ E (Ising3D.spread_iterDeriv n G) := by
    intro n
    induction n with
    | zero => exact hg
    | succ n ih =>
      rw [Function.iterate_succ_apply', τ.map_d, ih, chC_aux_deriv_ofPowerSeries,
        Ising3D.spread_iterDeriv_succ]
  have halg : (HahnSeries.ofPowerSeries ℤ E).comp (algebraMap E E⟦X⟧) =
      algebraMap E (LaurentSeries E) := by
    refine RingHom.ext fun a ↦ ?_
    rw [RingHom.comp_apply, HahnSeries.algebraMap_apply']
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := E)
  rw [map_zero, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left, halg]
  have hQ' : MvPolynomial.aeval (fun n ↦ (⇑𝒦.d)^[n] g) Q = 0 := hQ
  have h2 := congrArg τ.map hQ'
  rw [MvPolynomial.comp_aeval_apply, MvPolynomial.aeval_def] at h2
  refine Eq.trans ?_ (h2.trans (map_zero τ.map))
  congr 1
  funext n
  exact (hit n).symm

/-- A relation with constant coefficients between the derivatives of the Taylor series of `f` at
`c` makes the germ of `f` in `ℂ((ξ - c))` differentially algebraic. -/
theorem chC_aux_DAx_germAt_of_relation {c : ℂ} (f : ℂ → ℂ) {Q : MvPolynomial ℕ ℂ} (hQ0 : Q ≠ 0)
    (h0 : MvPolynomial.aeval
      (fun n ↦ Ising3D.spread_iterDeriv n (Ising3D.p2R_taylor c f)) Q = 0) :
    Ising3D.p2R_DAx (Ising3D.p2R_laurent ℂ c) (Ising3D.p2R_germAt c f) := by
  refine (Ising3D.p2R_DAx_iff _).mpr ⟨Q, hQ0, ?_⟩
  rw [funext (Ising3D.p2R_germAt_iterate c f), ← MvPolynomial.comp_aeval_apply, h0, map_zero]

/-- A germ that is not differentially algebraic belongs to none of the classes. -/
theorem chC_aux_not_classes {E : Type u} [Field E] [CharZero E] (𝒦 : GermField E) {g : 𝒦.K}
    (h : ¬ Ising3D.p2R_DAx (chC_aux_germ 𝒦) g) :
    g ∉ classO 𝒦 ∧ g ∉ classGH 𝒦 ∧ ¬ ClassGDA 𝒦 g :=
  ⟨fun h0 ↦ h (Ising3D.p2R_DA_of_DFin (Ising3D.p2R_classO_dfinite _ (chC_aux_classO 𝒦 h0))),
    fun h0 ↦ h (Ising3D.p2R_GDA_da (chC_aux_GDA (chC_aux_classGH 𝒦 h0))),
    fun h0 ↦ h (Ising3D.p2R_GDA_da (chC_aux_GDA h0))⟩

/-- **C29 (Theorem A `thm:A`, classical Onsager exclusion).** Let `y` be indeterminate or fixed and
transcendental over `ℚ`: `E` is the field of constants (a field `E' ⊇ ℂ(y)`, or `ℂ`) and `y₀ ∈ E`,
transcendental over `ℚ`, is `y` or its fixed value. In every field of germs `𝒦` over `E` and for
every expansion of `E⟦ξ⟧` in `𝒦` at `ξ = 0`, neither `𝓕(ξ, y₀)` nor `𝓑(ξ, y₀)` belongs to the
class `𝒪`. This is the formal convention; C33 gives the analytic one. -/
theorem onsager_exclusion_classical (E : Type u) [Field E] [Algebra ℚ E] (y₀ : E)
    (hy : Transcendental ℚ y₀) (𝒦 : GermField E) (ι : SeriesExpansion 𝒦 0) :
    ι.map (calF.map (specAt y₀)) ∉ classO 𝒦 ∧ ι.map (calB.map (specAt y₀)) ∉ classO 𝒦 := by
  have h := Ising3D.p2R_thmA y₀ hy (chC_aux_germ 𝒦) (chC_aux_expansion0 ι)
  rw [chC_aux_calF, chC_aux_calB]
  exact ⟨fun h0 ↦ h.1 (chC_aux_classO 𝒦 h0), fun h0 ↦ h.2 (chC_aux_classO 𝒦 h0)⟩

/-- **C30 (Theorem B `thm:B`, generalized Onsager exclusion).** In the situation of C29, neither
`𝓕(ξ, y₀)` nor `𝓑(ξ, y₀)` belongs to `𝒢_H`, and neither belongs to `𝒢_DA` (formal convention; C33
gives the analytic one). -/
theorem onsager_exclusion_generalized (E : Type u) [Field E] [Algebra ℚ E] (y₀ : E)
    (hy : Transcendental ℚ y₀) (𝒦 : GermField E) (ι : SeriesExpansion 𝒦 0) :
    (ι.map (calF.map (specAt y₀)) ∉ classGH 𝒦 ∧ ¬ ClassGDA 𝒦 (ι.map (calF.map (specAt y₀)))) ∧
      (ι.map (calB.map (specAt y₀)) ∉ classGH 𝒦 ∧
        ¬ ClassGDA 𝒦 (ι.map (calB.map (specAt y₀)))) := by
  have h := Ising3D.p2R_thmB y₀ hy (chC_aux_germ 𝒦) (chC_aux_expansion0 ι)
  rw [chC_aux_calF, chC_aux_calB]
  exact ⟨⟨fun h0 ↦ h.1.2 (chC_aux_GDA (chC_aux_classGH 𝒦 h0)), fun h0 ↦ h.1.2 (chC_aux_GDA h0)⟩,
    ⟨fun h0 ↦ h.2.2 (chC_aux_GDA (chC_aux_classGH 𝒦 h0)), fun h0 ↦ h.2.2 (chC_aux_GDA h0)⟩⟩

/-- **C31 (Corollary `cor:physicalexclusion` of `5e01aa5`, a remark after `thm:magnetic-onsager`
now; restrictions on the physical interval).** Fix `0 < y₀ < 1` transcendental over `ℚ`, `ξ₀ = (1 -
y₀)/4`, an open set `J ⊆ (0, ξ₀)` (for instance a nonempty open interval) and `c ∈ J`. Let `R` be a
function analytic at `c` that agrees on `J` with `𝓕(·, y₀)` or with `𝓑(·, y₀)`. Then, in every field
of germs `𝒦` over `ℂ` and for every expansion at `c`, the image of the Taylor series of `R` at `c`
belongs to none of the classes `𝒪`, `𝒢_H`, `𝒢_DA`. This is the formal convention; C34 gives the
analytic one. -/
theorem physical_exclusion {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1) (hy : Transcendental ℚ y₀)
    {J : Set ℝ} (hJ : IsOpen J) (hJs : J ⊆ Set.Ioo 0 ((1 - y₀) / 4)) {c : ℝ} (hc : c ∈ J)
    (G : ℂ⟦X⟧) (hG : G = calF.map (specAt (y₀ : ℂ)) ∨ G = calB.map (specAt (y₀ : ℂ)))
    {R : ℂ → ℂ} (hR : AnalyticAt ℂ R c) (hRG : ∀ ξ ∈ J, R ξ = powerSeriesSum G ξ)
    (𝒦 : GermField ℂ) (ι : SeriesExpansion 𝒦 (c : ℂ)) :
    ι.map (taylorAt c R) ∉ classO 𝒦 ∧ ι.map (taylorAt c R) ∉ classGH 𝒦 ∧
      ¬ ClassGDA 𝒦 (ι.map (taylorAt c R)) := by
  have hG' : G ∈ ({Ising3D.p2Q_calF ℂ (y₀ : ℂ), Ising3D.p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧) := by
    rw [← chC_aux_calF, ← chC_aux_calB]
    exact hG
  have hT : taylorAt c R = Ising3D.p2R_taylor c R := by
    ext m
    rw [taylorAt, Ising3D.p2R_taylor, PowerSeries.coeff_mk, PowerSeries.coeff_mk, div_eq_inv_mul]
  have hcb := Ising3D.p2R_ofReal_mem_ball (hJs hc)
  obtain ⟨hana, -, -⟩ := Ising3D.p2R_physical_holomorphic h0 h1 G hG'
  have hEq : Ising3D.p2R_germAt c R = Ising3D.p2R_germAt c (Ising3D.p2R_sum G) :=
    congrArg (Ising3D.p2R_ofPS ℂ c) (Ising3D.p2R_taylor_congr
      (Ising3D.p2R_eventually_eq_of_real hJ hc hR (hana _ hcb) hRG))
  have hno := Ising3D.p2R_physical_germ_transcendental h0 h1 hy G hG' c hcb
  rw [← hEq] at hno
  have hDA : ¬ Ising3D.p2R_DAx (chC_aux_germ 𝒦) (ι.map (taylorAt c R)) := fun h ↦
    hno (chC_aux_DAx_germAt ι R (hT ▸ h))
  exact ⟨fun h ↦ hDA (Ising3D.p2R_DA_of_DFin
      (Ising3D.p2R_classO_dfinite _ (chC_aux_classO 𝒦 h))),
    fun h ↦ hDA (Ising3D.p2R_GDA_da (chC_aux_GDA (chC_aux_classGH 𝒦 h))),
    fun h ↦ hDA (Ising3D.p2R_GDA_da (chC_aux_GDA h))⟩

/-- **C33 (Theorems A and B `thm:A`, `thm:B`, analytic convention).** In the situation of C29, let
the field of germs `𝒦` have a Taylor map at `0` (for instance the germs meromorphic at `0`, with
their Laurent expansion). A germ whose expansion is `𝓕(ξ, y₀)` or `𝓑(ξ, y₀)` belongs to none of the
classes `𝒪`, `𝒢_H`, `𝒢_DA`. -/
theorem onsager_exclusion_analytic (E : Type u) [Field E] [Algebra ℚ E] (y₀ : E)
    (hy : Transcendental ℚ y₀) (𝒦 : GermField E) (τ : GermTaylor 𝒦 0) (g : 𝒦.K)
    (hg : τ.map g = HahnSeries.ofPowerSeries ℤ E (calF.map (specAt y₀)) ∨
      τ.map g = HahnSeries.ofPowerSeries ℤ E (calB.map (specAt y₀))) :
    g ∉ classO 𝒦 ∧ g ∉ classGH 𝒦 ∧ ¬ ClassGDA 𝒦 g := by
  have hE : CharZero E := algebraRat.charZero E
  refine chC_aux_not_classes 𝒦 fun h ↦ ?_
  have hk := Ising3D.p2Q_kernels_transcendental hy
  rw [chC_aux_calF, chC_aux_calB] at hg
  have hD : ∀ G : E⟦X⟧, τ.map g = HahnSeries.ofPowerSeries ℤ E G → Ising3D.p2Q_DAlg G := by
    intro G hG
    obtain ⟨Q, hQ0, hQ⟩ := chC_aux_relation_of_taylor τ hG h
    refine ⟨MvPolynomial.map (algebraMap E E[X]) Q, fun h3 ↦ hQ0 ?_, ?_⟩
    · exact MvPolynomial.map_injective _ (algebraMap E E[X]).injective (by rw [h3, map_zero])
    · rw [MvPolynomial.aeval_map_algebraMap]
      exact hQ
  rcases hg with hg | hg
  · exact hk.1 (hD _ hg)
  · exact hk.2 (hD _ hg)

/-- **C34 (Corollary `cor:physicalexclusion` of `5e01aa5`, a remark after `thm:magnetic-onsager`
now; analytic convention).** In the situation of C31, let the field of germs `𝒦` over `ℂ` have a
Taylor map at `c` (for instance the germs meromorphic at `c`). A germ `g` whose expansion is the
Taylor series of `R` at `c` belongs to none of the classes `𝒪`, `𝒢_H`, `𝒢_DA`: no representation of
these classes that satisfies the analytic hypotheses at `c` agrees with either generating function
on `J`. -/
theorem physical_exclusion_analytic {y₀ : ℝ} (h0 : 0 < y₀) (h1 : y₀ < 1)
    (hy : Transcendental ℚ y₀) {J : Set ℝ} (hJ : IsOpen J) (hJs : J ⊆ Set.Ioo 0 ((1 - y₀) / 4))
    {c : ℝ} (hc : c ∈ J) (G : ℂ⟦X⟧)
    (hG : G = calF.map (specAt (y₀ : ℂ)) ∨ G = calB.map (specAt (y₀ : ℂ)))
    {R : ℂ → ℂ} (hR : AnalyticAt ℂ R c) (hRG : ∀ ξ ∈ J, R ξ = powerSeriesSum G ξ)
    (𝒦 : GermField ℂ) (τ : GermTaylor 𝒦 (c : ℂ)) (g : 𝒦.K)
    (hg : τ.map g = HahnSeries.ofPowerSeries ℤ ℂ (taylorAt c R)) :
    g ∉ classO 𝒦 ∧ g ∉ classGH 𝒦 ∧ ¬ ClassGDA 𝒦 g := by
  refine chC_aux_not_classes 𝒦 fun h ↦ ?_
  have hG' : G ∈ ({Ising3D.p2Q_calF ℂ (y₀ : ℂ), Ising3D.p2Q_calB ℂ (y₀ : ℂ)} : Set ℂ⟦X⟧) := by
    rw [← chC_aux_calF, ← chC_aux_calB]
    exact hG
  have hT : taylorAt c R = Ising3D.p2R_taylor c R := by
    ext m
    rw [taylorAt, Ising3D.p2R_taylor, PowerSeries.coeff_mk, PowerSeries.coeff_mk, div_eq_inv_mul]
  have hcb := Ising3D.p2R_ofReal_mem_ball (hJs hc)
  obtain ⟨hana, -, -⟩ := Ising3D.p2R_physical_holomorphic h0 h1 G hG'
  have hEq : Ising3D.p2R_germAt c R = Ising3D.p2R_germAt c (Ising3D.p2R_sum G) :=
    congrArg (Ising3D.p2R_ofPS ℂ c) (Ising3D.p2R_taylor_congr
      (Ising3D.p2R_eventually_eq_of_real hJ hc hR (hana _ hcb) hRG))
  have hno := Ising3D.p2R_physical_germ_transcendental h0 h1 hy G hG' c hcb
  rw [← hEq] at hno
  rw [hT] at hg
  obtain ⟨Q, hQ0, hQ⟩ := chC_aux_relation_of_taylor τ hg h
  exact hno (chC_aux_DAx_germAt_of_relation R hQ0 hQ)

end IsingGalois
