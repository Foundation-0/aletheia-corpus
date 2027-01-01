import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Results.Arithmetic.Fold
import Ising.PaperII.DifferentialAlgebra.Closure.Log

set_option autoImplicit false

/-!
# Paper II challenge: C32

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`IsingGaloisPressure/compare.py`). The proofs use the library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

noncomputable section

namespace IsingGalois

universe u

section chLTransport

open Ising3D IntermediateField

/-- The `ℚ(y)`-algebra structure (library form `RatFunc ℚ`) of a field `E' ⊇ E`. -/
@[instance_reducible]
def chL_aux_alg (E' : Type*) [Field E'] [Algebra Ey E'] : Algebra (RatFunc ℚ) E' :=
  ((algebraMap Ey E').comp (chF_aux_iota.symm : RatFunc ℚ →+* Ey)).toAlgebra

/-- The challenge's `∂_ξ` is the library's derivation `p2R_lsD`. -/
theorem chL_aux_deriv_eq (E' : Type*) [Field E'] (f : LaurentSeries E') :
    laurentDeriv E' f = p2R_lsD E' E' f := by
  ext n
  rw [p2R_lsD_coeff, laurentDeriv, LaurentSeries.derivative_apply,
    LaurentSeries.hasseDeriv_coeff]
  simp

/-- The constants of `LaurentSeries E'` (for the challenge's algebra structure) are the constant
series. -/
theorem chL_aux_algebraMap (E' : Type*) [Field E'] (c : E') :
    algebraMap E' (LaurentSeries E') c = HahnSeries.C c := by
  rw [HahnSeries.algebraMap_apply', ← PowerSeries.C_eq_algebraMap, HahnSeries.ofPowerSeries_C]

/-- The challenge's `E'(ξ)` and the library's have the same elements. -/
theorem chL_aux_rat_toSubfield (E' : Type*) [Field E'] :
    (laurentRat E').toSubfield = (p2R_rat (p2R_laurent E' 0)).toSubfield := by
  rw [laurentRat, p2R_rat, adjoin_toSubfield, adjoin_toSubfield]
  congr 2
  · ext x
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨c, (chL_aux_algebraMap E' c).symm⟩
    · rintro ⟨c, rfl⟩
      exact ⟨c, chL_aux_algebraMap E' c⟩
  · change _ = {p2R_lsX E' (0 : E')}
    rw [p2R_lsX, map_zero, zero_add]
    rfl

/-- Membership in the challenge's `E'(ξ)`. -/
theorem chL_aux_mem_rat (E' : Type*) [Field E'] (a : LaurentSeries E') :
    a ∈ laurentRat E' ↔ a ∈ p2R_rat (p2R_laurent E' 0) := by
  have h := chL_aux_rat_toSubfield E'
  constructor
  · intro ha
    have ha' : a ∈ (laurentRat E').toSubfield := ha
    rw [h] at ha'
    exact ha'
  · intro ha
    have ha' : a ∈ (p2R_rat (p2R_laurent E' 0)).toSubfield := ha
    rw [← h] at ha'
    exact ha'

/-- A derivation from an additive map satisfying the Leibniz rule and killing the constants. -/
def chL_aux_derOfAdd {k K : Type*} [Field k] [Field K] [Algebra k K] (D : K →+ K)
    (hD : ∀ a b : K, D (a * b) = a * D b + b * D a) (hc : ∀ c : k, D (algebraMap k K c) = 0) :
    Derivation k K K :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, hD, hc, mul_zero, add_zero] }
    fun a b ↦ by
      rw [smul_eq_mul, smul_eq_mul]
      exact hD a b

attribute [-instance] HahnSeries.powerSeriesAlgebra in
/-- The Leibniz rule for `p2R_lsD`. -/
theorem chL_aux_lsD_mul (E' : Type*) [Field E'] (a b : HahnSeries ℤ E') :
    p2R_lsD E' E' (a * b) = a * p2R_lsD E' E' b + b * p2R_lsD E' E' a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

/-- `∂_ξ` as a derivation for the challenge's `E'`-algebra structure on `LaurentSeries E'`. -/
def chL_aux_der (E' : Type*) [Field E'] :
    @Derivation E' (LaurentSeries E') (LaurentSeries E') _ _ _ _ _ Algebra.toModule :=
  chL_aux_derOfAdd
    (AddMonoidHom.mk' (fun f ↦ p2R_lsD E' E' f) fun f g ↦ map_add (p2R_lsD E' E') f g)
    (fun a b ↦ by
      change p2R_lsD E' E' (a * b) = a * p2R_lsD E' E' b + b * p2R_lsD E' E' a
      exact chL_aux_lsD_mul E' a b)
    fun c ↦ by
      change p2R_lsD E' E' (algebraMap E' (LaurentSeries E') c) = 0
      rw [chL_aux_algebraMap]
      ext n
      rw [p2R_lsD_coeff, HahnSeries.coeff_zero, HahnSeries.C_apply]
      by_cases hn : n + 1 = 0
      · rw [hn, zero_smul]
      · rw [HahnSeries.coeff_single_of_ne hn, smul_zero]

/-- The derivation `chL_aux_der` is `p2R_lsD`. -/
theorem chL_aux_der_apply (E' : Type*) [Field E'] (f : LaurentSeries E') :
    chL_aux_der E' f = p2R_lsD E' E' f :=
  rfl

/-- The challenge's `𝓕_V` over `E'` is the library's. -/
theorem chL_aux_calFVin (L : ℕ) [NeZero L] (hL : 3 ≤ L) (E' : Type*) [Field E'] [Algebra Ey E'] :
    calFVin L E' = @p2R_ser E' _ (@p2R_FVser L _ E' _ (chL_aux_alg E')) := by
  let _ : Algebra (RatFunc ℚ) E' := chL_aux_alg E'
  rw [p2R_FVser, ← chF_aux_calFV L hL]
  change HahnSeries.ofPowerSeries ℤ E' _ = HahnSeries.ofPowerSeries ℤ E' _
  congr 1
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  simp [RingHom.algebraMap_toAlgebra]

/-- Transcendence over the challenge's `E'(ξ)` is transcendence over the library's. -/
theorem chL_aux_transcendental_iff (E' : Type*) [Field E'] (f : LaurentSeries E') :
    Transcendental (laurentRat E') f ↔
      Transcendental (p2R_rat (p2R_laurent E' 0)) (p2R_toGerm 0 f) := by
  let e : p2R_rat (p2R_laurent E' 0) ≃+* laurentRat E' :=
    { toFun := fun a ↦ ⟨a.1, (chL_aux_mem_rat E' a.1).mpr a.2⟩
      invFun := fun b ↦ ⟨b.1, (chL_aux_mem_rat E' b.1).mp b.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl
      map_add' := fun _ _ ↦ rfl }
  let g : (p2R_laurent E' 0).K →+* LaurentSeries E' := RingHom.id (p2R_laurent E' 0).K
  exact transcendental_ringHom_iff_of_comp_eq (R := p2R_rat (p2R_laurent E' 0))
    (S := laurentRat E') (A := (p2R_laurent E' 0).K) (B := LaurentSeries E') e g
    Function.injective_id (RingHom.ext fun _ ↦ rfl) (a := p2R_toGerm 0 f)

/-- The differential automorphisms of `F(f)/F`, for a transcendental primitive `f`, are the
translations `f ↦ f + c` by constants, one for each constant. -/
theorem chL_aux_galois {k K : Type*} [Field k] [Field K] [Algebra k K] {δ : Derivation k K K}
    {F : IntermediateField k K} {f : K} (hF : p2R_Stable δ F) (hδ : δ f ∈ F)
    (hconst : ∀ x : K, δ x = 0 → ∃ c : k, x = algebraMap k K c) (htr : Transcendental F f) :
    (∀ σ : adjoin F {f} ≃ₐ[F] adjoin F {f},
        (∀ a b : adjoin F {f}, (b : K) = δ a → (σ b : K) = δ (σ a)) →
        ∃ c : k, (σ (AdjoinSimple.gen F f) : K) = f + algebraMap k K c) ∧
      ∀ c : k, ∃! σ : adjoin F {f} ≃ₐ[F] adjoin F {f},
        (∀ a b : adjoin F {f}, (b : K) = δ a → (σ b : K) = δ (σ a)) ∧
        (σ (AdjoinSimple.gen F f) : K) = f + algebraMap k K c := by
  refine ⟨fun σ hσ ↦ ?_, fun c ↦ ?_⟩
  · have h1 := hσ (AdjoinSimple.gen F f) (algebraMap F (adjoin F {f}) ⟨δ f, hδ⟩) rfl
    rw [σ.commutes] at h1
    obtain ⟨c, hc⟩ := hconst ((σ (AdjoinSimple.gen F f) : K) - f)
      (by rw [map_sub, ← h1]; exact sub_self _)
    exact ⟨c, by rw [← hc, add_sub_cancel]⟩
  · refine ⟨p2R_shift htr c, ⟨fun a b hab ↦ ?_, p2R_shift_gen htr c⟩,
      fun τ hτ ↦ p2R_aut_ext (Subtype.ext (hτ.2.trans (p2R_shift_gen htr c).symm))⟩
    have hb : b = p2R_restrict δ (adjoin F {f}) (p2R_adjoin_stable hF hδ) a := Subtype.ext hab
    rw [hb, p2R_aut_commutes hF hδ _ ?_ a]
    · rfl
    · rw [p2R_shift_gen, map_add, δ.map_algebraMap, add_zero]

/-- The constants of `LaurentSeries E'` for `∂_ξ`. -/
theorem chL_aux_const (E' : Type*) [Field E'] [CharZero E'] (x : LaurentSeries E')
    (hx : chL_aux_der E' x = 0) : ∃ c : E', x = algebraMap E' (LaurentSeries E') c := by
  rw [chL_aux_der_apply] at hx
  have h := p2R_lsD_eq_zero E' x hx
  rw [HahnSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at h
  exact ⟨x.coeff 0, by rw [chL_aux_algebraMap]; exact h.symm⟩

end chLTransport

/-- **C32 (appendix G, the logarithm at finite volume).** On the periodic cube of side `L ≥ 3` and
for every field `E' ⊇ E = ℚ(y)` of constants, inside `E'((ξ))` with `∂_ξ`: the derivative of `𝓕_V`
lies in `E'(ξ)`; `𝓕_V` is transcendental over `E'(ξ)`; the field `M = E'(ξ)(𝓕_V)` has no constants
beyond `E'`, so that it is a Picard–Vessiot extension of `E'(ξ)` (for the system with fundamental
matrix `((1, 𝓕_V), (0, 1))`); and its differential Galois group is the additive group `𝔾_a`: every
`E'(ξ)`-automorphism of `M` commuting with `∂_ξ` is `𝓕_V ↦ 𝓕_V + c` with `c ∈ E'`, and for every
`c ∈ E'` exactly one such automorphism sends `𝓕_V` to `𝓕_V + c`. -/
theorem finite_volume_logarithm (L : ℕ) [NeZero L] (hL : 3 ≤ L) (E' : Type) [Field E']
    [Algebra Ey E'] :
    laurentDeriv E' (calFVin L E') ∈ laurentRat E' ∧
      Transcendental (laurentRat E') (calFVin L E') ∧
      (∀ a : logField L E', laurentDeriv E' a = 0 →
        ∃ c : E', (a : LaurentSeries E') = algebraMap E' (LaurentSeries E') c) ∧
      (∀ σ : logField L E' ≃ₐ[laurentRat E'] logField L E', CommutesWithDeriv σ →
        ∃ c : E', (σ (IntermediateField.AdjoinSimple.gen _ _) : LaurentSeries E') =
          calFVin L E' + algebraMap E' (LaurentSeries E') c) ∧
      ∀ c : E', ∃! σ : logField L E' ≃ₐ[laurentRat E'] logField L E', CommutesWithDeriv σ ∧
        (σ (IntermediateField.AdjoinSimple.gen _ _) : LaurentSeries E') =
          calFVin L E' + algebraMap E' (LaurentSeries E') c := by
  let _ : Algebra (RatFunc ℚ) E' := chL_aux_alg E'
  have _ : CharZero E' := Ising3D.p2R_charZero E'
  have hF := chL_aux_calFVin L hL E'
  have hD := chL_aux_deriv_eq E'
  have hmem : chL_aux_der E' (calFVin L E') ∈ laurentRat E' := by
    rw [chL_aux_mem_rat, chL_aux_der_apply, hF]
    exact Ising3D.p2R_FV_deriv_mem L E'
  have htr : Transcendental (laurentRat E') (calFVin L E') := by
    rw [chL_aux_transcendental_iff, hF]
    exact Ising3D.p2R_FV_transcendental L E' (by omega)
  have hstab : Ising3D.p2R_Stable (chL_aux_der E') (laurentRat E') := fun a ha ↦ by
    rw [chL_aux_mem_rat] at ha ⊢
    exact Ising3D.p2R_rat_stable (Ising3D.p2R_laurent E' 0) a ha
  have hcomm : ∀ σ : logField L E' ≃ₐ[laurentRat E'] logField L E', CommutesWithDeriv σ ↔
      ∀ a b : logField L E', (b : LaurentSeries E') = chL_aux_der E' a →
        (σ b : LaurentSeries E') = chL_aux_der E' (σ a) := fun σ ↦ by
    simp only [CommutesWithDeriv, hD, chL_aux_der_apply]
  obtain ⟨h4, h5⟩ := chL_aux_galois hstab hmem (chL_aux_const E') htr
  refine ⟨?_, htr, fun a ha ↦ chL_aux_const E' a ?_, fun σ hσ ↦ h4 σ ((hcomm σ).mp hσ),
    fun c ↦ ?_⟩
  · rw [hD, ← chL_aux_der_apply]
    exact hmem
  · rw [chL_aux_der_apply, ← hD]
    exact ha
  · obtain ⟨σ, hσ, huniq⟩ := h5 c
    exact ⟨σ, ⟨(hcomm σ).mpr hσ.1, hσ.2⟩,
      fun τ hτ ↦ huniq τ ⟨(hcomm τ).mp hτ.1, hτ.2⟩⟩

end IsingGalois
