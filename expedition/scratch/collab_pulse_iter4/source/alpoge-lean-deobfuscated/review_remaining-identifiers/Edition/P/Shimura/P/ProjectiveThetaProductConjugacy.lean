/- Reading edition
Shows that proportionality and coordinate ratio conditions behave well under products and
homogeneous monomials, then combines conjugacy data for theta coordinates.
-/

import P.Shimura.M.MixedShimuraInputPackages
import P.MixedShimura.U.UltralimitRealizationOfModelPoints

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.ThetaConjugacy
open PureShimura2 MixedDatum Matrix MvPolynomial
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (AlgNumbers GaloisRelated idealDefinedOver)

section
variable {κ κ' ι : Type} {x y z : κ → ℂ} {x' y' : κ' → ℂ} {α : ι → κ →₀ ℕ} {N : ℕ}
theorem ratio_eq_of_proportional (h : NonzeroScalarProportional x y) (c₀ c : κ) : y c / y c₀ = x c / x c₀ := by
  obtain ⟨s, s0, rfl⟩ := h
  exact mul_div_mul_left _ _ s0
theorem projectively_equivalent_symm (h : NonzeroScalarProportional x y) : NonzeroScalarProportional y x :=
  let ⟨s, s0, e⟩ := h
  ⟨s⁻¹, inv_ne_zero s0, by rw [e, inv_smul_smul₀ s0]⟩
theorem projectively_equivalent_trans (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional y z) : NonzeroScalarProportional x z :=
  let ⟨s, s0, e⟩ := h
  let ⟨t, t0, e'⟩ := h'
  ⟨t * s, mul_ne_zero t0 s0, by rw [e', e, smul_smul]⟩
theorem proportional_comp (f : κ' → κ) (h : NonzeroScalarProportional x y) : NonzeroScalarProportional (fun i => x (f i)) fun i => y (f i) := by
  obtain ⟨s, s0, rfl⟩ := h
  exact ⟨s, s0, rfl⟩
theorem proportional_div_coord {c : κ} (h : x c ≠ 0) : NonzeroScalarProportional (fun k => x k / x c) x := ⟨x c, h, funext fun _ => (mul_div_cancel₀ _ h).symm⟩
def commutatorPreimage_eq (x : κ → ℂ) (x' : κ' → ℂ) (i : κ × κ') : ℂ := x i.1 * x' i.2
theorem tensor_product_ne_zero (n : x ≠ 0) (n' : x' ≠ 0) : commutatorPreimage_eq x x' ≠ 0 :=
  let ⟨c, h⟩ := Function.ne_iff.1 n
  let ⟨c', h'⟩ := Function.ne_iff.1 n'
  Function.ne_iff.2 ⟨(c, c'), mul_ne_zero h h'⟩
theorem product_coordinate_ratio (i j : κ × κ') : commutatorPreimage_eq x x' i / commutatorPreimage_eq x x' j = x i.1 / x j.1 * (x' i.2 / x' j.2) := mul_div_mul_comm _ _ _ _
theorem proportional_product (h : NonzeroScalarProportional x y) (h' : NonzeroScalarProportional x' y') : NonzeroScalarProportional (commutatorPreimage_eq x x') (commutatorPreimage_eq y y') := by
  obtain ⟨s, s0, rfl⟩ := h
  obtain ⟨t, t0, rfl⟩ := h'
  exact ⟨s * t, mul_ne_zero s0 t0, funext fun i => mul_mul_mul_comm _ _ _ _⟩
theorem proportional_factors_of_product (n : y ≠ 0) (n' : y' ≠ 0) (h : NonzeroScalarProportional (commutatorPreimage_eq x x') (commutatorPreimage_eq y y')) : NonzeroScalarProportional x y ∧ NonzeroScalarProportional x' y' := by
  obtain ⟨s, s0, e⟩ := h
  obtain ⟨c, hc⟩ := Function.ne_iff.1 n
  obtain ⟨c', hc'⟩ := Function.ne_iff.1 n'
  replace hc : y c ≠ 0 := hc
  replace hc' : y' c' ≠ 0 := hc'
  replace e : ∀ i j, y i * y' j = s * (x i * x' j) := fun i j => congrFun e (i, j)
  have n0 := right_ne_zero_of_mul ((e c c').symm.trans_ne (mul_ne_zero hc hc'))
  refine ⟨⟨s * x' c' / y' c', div_ne_zero (mul_ne_zero s0 (right_ne_zero_of_mul n0)) hc', funext fun i => ?_⟩,
    s * x c / y c, div_ne_zero (mul_ne_zero s0 (left_ne_zero_of_mul n0)) hc, funext fun j => ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc', e]; ring
  · rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hc, mul_comm, e]; ring
theorem monomial_coordinate_eq_eval (α : ι → κ →₀ ℕ) (x : κ → ℂ) (i : ι) : MixedShimura2.monomialMap α x i = eval x (monomial (α i) 1) := by
  rw [eval_monomial, one_mul]; rfl
theorem proportional_homogeneous_monomials (h : ∀ i, (α i).degree = N) (p : NonzeroScalarProportional x y) : NonzeroScalarProportional (MixedShimura2.monomialMap α x) (MixedShimura2.monomialMap α y) := by
  obtain ⟨s, s0, rfl⟩ := p
  exact ⟨s ^ N, pow_ne_zero _ s0, funext fun i => by
    rw [Pi.smul_apply, monomial_coordinate_eq_eval, monomial_coordinate_eq_eval, MixedShimura2.toFiltration_smul2 (isHomogeneous_monomial _ (h i))]; rfl⟩
theorem homogeneous_monomial_ratio_mem (h : ∀ i, (α i).degree = N) {K : Subfield ℂ} (x0 : x ≠ 0) (m : ∀ c₀ c, x c / x c₀ ∈ K) (i₀ i : ι) :
    MixedShimura2.monomialMap α x i / MixedShimura2.monomialMap α x i₀ ∈ K := by
  obtain ⟨c, hc⟩ := Function.ne_iff.1 x0
  rw [ratio_eq_of_proportional (proportional_homogeneous_monomials h (proportional_div_coord hc))]
  exact div_mem (prod_mem fun k _ => pow_mem (m c k) _) (prod_mem fun k _ => pow_mem (m c k) _)
end

theorem algebraic_theta_of_dense_ratios (hLower8 : Siegel2.F.ProductExpansionNormBounds) {A κ : Type} [Fintype κ] [TopologicalSpace A] {θ : A → κ → ℂ} {W : Set A}
    (hc : ∀ i, ContinuousOn (fun T => θ T i) W) (ne : ∀ T ∈ W, θ T ≠ 0)
    (d : ∀ T ∈ W, T ∈ closure {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ AlgNumbers}) : idealDefinedOver θ AlgNumbers W :=
  (hLower8 _ _ W θ).2 AlgNumbers W {x ∈ W | ∀ c₀ c, θ x c / θ x c₀ ∈ AlgNumbers} (fun _ h => h.1) (fun x h => ⟨ne x h.1, h.2⟩) (by
    rintro _ ⟨k, P, -, -, rfl⟩ h T hT
    exact closure_minimal (t := {0}) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx) isClosed_singleton
      ((((MvPolynomial.continuous_eval P).comp_continuousOn (continuousOn_pi.2 hc) T hT).mono
        fun _ h => h.1).mem_closure_image (d T hT)))

theorem exists_algebraic_fixing_pair {a b : ℂ} (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) :
    ∃ c, IsAlgebraic ℚ c ∧ ∀ σ : ℂ ≃+* ℂ, σ c = c → σ a = a ∧ σ b = b := by
  have := IntermediateField.finiteDimensional_adjoin_pair ha.isIntegral hb.isIntegral
  obtain ⟨c, hc⟩ := Field.exists_primitive_element ℚ (IntermediateField.adjoin ℚ {a, b})
  refine ⟨c, (IsAlgebraic.of_finite ℚ c).algebraMap, fun σ s => ?_⟩
  have f : ∀ t ∈ IntermediateField.adjoin ℚ {c}, σ t = t := fun t h => by
    induction h using IntermediateField.adjoin_induction with
    | mem t h => exact h ▸ s
    | algebraMap q => simp
    | add _ _ _ _ u v => simp [u, v]
    | inv _ _ u => simp [u]
    | mul _ _ _ _ u v => simp [u, v]
  exact ⟨f ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial),
    f ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩ (hc.ge trivial)⟩

variable {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} {B : MixedDatum g} {σ : ℂ ≃+* ℂ}
theorem exists_common_monomial_degree (D : MixedShimura2.AsympMonotone g r M 𝔲) : ∃ N, ∀ i, (D.α i).degree = N := by
  rcases isEmpty_or_nonempty (Fin D.n) with _ | ⟨⟨i⟩⟩
  exacts [⟨0, isEmptyElim⟩, ⟨_, fun j => (D.hom j i).1⟩]
theorem product_theta_conjugacy (D : MixedShimura2.AsympMonotone g r M 𝔲) {κ : Type} {θ : Vec2 B.D.n ℝ → κ → ℂ} {p p' : B.P r}
    (h : GaloisRelated (MixedShimura2.siegelBlockMatrices g r) (MixedShimura2.co M) σ p.1 p'.1) (h' : GaloisRelated B.D.X θ σ p.2 p'.2) : GaloisRelated (B.X r) (stateAt D.θ θ) σ p p' := by
  obtain ⟨N, hN⟩ := exists_common_monomial_degree D
  refine ⟨⟨h.1, h'.1⟩, ⟨h.2.1, h'.2.1⟩, ?_⟩
  rw [show (fun i => σ (stateAt D.θ θ p i)) = commutatorPreimage_eq (MixedShimura2.monomialMap D.α fun i => σ (MixedShimura2.co M p.1 i)) fun i => σ (θ p.2 i) from
    funext fun i => by simp only [stateAt, commutatorPreimage_eq, MixedShimura2.AsympMonotone.θ, MixedShimura2.monomialMap, map_mul, map_finsuppProd, map_pow]]
  exact proportional_product (proportional_homogeneous_monomials hN h.2.2) h'.2.2
theorem paired_point_mem_domain {p : B.P r} (h : p ∈ B.X r) : B.flipFirstBlock p ∈ B.E.X := (B.levelPowerOperator_prod.2.1 _ _).2 ⟨B.sum_single_mul_eq.2.2.2.2.1.1 h.1.2, h.2⟩

theorem isAlgebraic_of_galois_equivariant (a : OptimalSubvarietyInputs) (x : LieAndAnalyticInputs) (y : AuxiliaryConstructionInputs) : SpecialThetaRatiosAlgebraic := fun D C M p m0 hM0 h i j => by
  refine MixedShimura2.mem_alg_closed_of_is_algebraic ((a.G.f.hFieldTower AlgNumbers inferInstance).2.1 _ (((x.hFiniteRank D).1.image fun z => C.θ M z i / C.θ M z j).mono ?_))
  rintro _ ⟨σ, s, rfl⟩
  have e := C.ex M σ m0 hM0 (s _ (MixedShimura2.mem_algebraic_numbers_iff.2 (C.base M m0 hM0).2))
  obtain ⟨p', u, m, c⟩ := e.1 p h.1
  exact ⟨p', (y.hConjDiv D C σ p p' u m h).1, (ratio_eq_of_proportional (e.2 p p' u m c).2.2 j i).trans (map_div₀ σ _ _).symm⟩
end MixedShimura3.ThetaConjugacy
