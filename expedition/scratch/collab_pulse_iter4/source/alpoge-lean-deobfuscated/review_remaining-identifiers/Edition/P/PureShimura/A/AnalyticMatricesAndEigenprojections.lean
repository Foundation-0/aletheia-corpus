/- Reading edition
Proves closure of entrywise ring-valued matrices under algebra operations, builds
eigenprojections for matrices satisfying A³ = −A, and relates them to the Killing form,
automorphisms and transport between period points.
-/

import P.PureShimura.P.PeriodDomainChartSpecifications
import P.SpecialSubvarieties.L.LieRepresentationAndKillingFormIdentities
import P.SpecialSubvarieties.A.AnalyticityFromSlicesAndDomainCharts

set_option autoImplicit false
noncomputable section
namespace PureShimura2.N.ComplexStructureProjections
open Matrix Complex Filter Topology PureShimura2.Datum2 HermitianTransfer.B

section
variable {X κ ι : Type} (𝓡 : Subalgebra ℂ (X → ℂ))
def BoundedEntries (A : X → Matrix κ κ ℂ) : Prop := ∀ i j, (fun x => A x i j) ∈ 𝓡
def HasPolynomialCoordinates (v : X → κ → ℂ) : Prop := ∀ i, (fun x => v x i) ∈ 𝓡
variable {𝓡} {A B : X → Matrix κ κ ℂ} {v w : X → κ → ℂ}
theorem BoundedEntries.const (C : Matrix κ κ ℂ) : BoundedEntries 𝓡 fun _ => C := fun i j => 𝓡.algebraMap_mem (C i j)
theorem HasPolynomialCoordinates.const (C : κ → ℂ) : HasPolynomialCoordinates 𝓡 fun _ => C := fun i => 𝓡.algebraMap_mem (C i)
theorem BoundedEntries.add (h : BoundedEntries 𝓡 A) (k : BoundedEntries 𝓡 B) : BoundedEntries 𝓡 fun x => A x + B x := fun i j => add_mem (h i j) (k i j)
theorem BoundedEntries.smul {c : X → ℂ} (k : c ∈ 𝓡) (h : BoundedEntries 𝓡 A) : BoundedEntries 𝓡 fun x => c x • A x := fun i j => mul_mem k (h i j)
theorem HasPolynomialCoordinates.smul (c : ℂ) (h : HasPolynomialCoordinates 𝓡 v) : HasPolynomialCoordinates 𝓡 fun x => c • v x := fun i => 𝓡.smul_mem (h i) c
theorem HasPolynomialCoordinates.neg2 (h : HasPolynomialCoordinates 𝓡 v) : HasPolynomialCoordinates 𝓡 fun x => -v x := fun i => neg_mem (h i)
theorem BoundedEntries.translateWitt (h : BoundedEntries 𝓡 A) : BoundedEntries 𝓡 fun x => (A x)ᵀ := fun i j => h j i
theorem left_auxiliary_condition_proof [Fintype ι] {f g : ι → X → ℂ} (h : ∀ i, f i ∈ 𝓡) (k : ∀ i, g i ∈ 𝓡) : (fun x => ∑ i, f i x * g i x) ∈ 𝓡 := by
  have := sum_mem (S := 𝓡) (t := Finset.univ) fun i _ => mul_mem (h i) (k i)
  convert this using 1
  ext
  simp
theorem BoundedEntries.mul [Fintype κ] (h : BoundedEntries 𝓡 A) (k : BoundedEntries 𝓡 B) : BoundedEntries 𝓡 fun x => A x * B x := fun i j => left_auxiliary_condition_proof (h i) fun l => k l j
theorem BoundedEntries.modularAction [Fintype κ] (h : BoundedEntries 𝓡 A) (k : HasPolynomialCoordinates 𝓡 v) : HasPolynomialCoordinates 𝓡 fun x => A x *ᵥ v x := fun i => left_auxiliary_condition_proof (h i) k
theorem HasPolynomialCoordinates.padded_tensor_map_iff [Fintype ι] {c : X → ι → ℂ} (h : HasPolynomialCoordinates 𝓡 c) (ξ : ι → κ → ℂ) : HasPolynomialCoordinates 𝓡 fun x => ∑ j, c x j • ξ j := fun i => by
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact left_auxiliary_condition_proof h fun j => 𝓡.algebraMap_mem (ξ j i)
theorem HasPolynomialCoordinates.ad {D : Datum2} {v : X → Vec2 D.n ℂ} (h : HasPolynomialCoordinates 𝓡 v) : BoundedEntries 𝓡 fun x => ad D.L ℂ (v x) := fun i j => by
  simp only [PureShimura2.ad, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  exact left_auxiliary_condition_proof h fun k => 𝓡.algebraMap_mem ((D.L.c k).map (Int.cast : ℤ → ℂ) i j)
theorem HasPolynomialCoordinates.e2 {D : Datum2} {v : X → Vec2 D.n ℂ} (h : HasPolynomialCoordinates 𝓡 v) : BoundedEntries 𝓡 fun x => D.e2 (v x) := by
  simp only [Datum2.e2, pow_two]
  exact ((BoundedEntries.const 1).add h.ad).add (BoundedEntries.smul (𝓡.algebraMap_mem (2 : ℂ)⁻¹) (h.ad.mul h.ad))
end

section
variable {E F κ : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] [Fintype κ]
def analyticAtSubalgebra (x : E) : Subalgebra ℂ (E → ℂ) where
  carrier := {f | AnalyticAt ℂ f x}
  mul_mem' a b := AnalyticAt.mul a b
  add_mem' a b := AnalyticAt.add a b
  algebraMap_mem' _ := analyticAt_const
theorem vector_mem_analyticAt_iff {x : E} {v : E → κ → ℂ} : HasPolynomialCoordinates (analyticAtSubalgebra x) v ↔ AnalyticAt ℂ v x := (analyticAt_pi_iff (f := fun i w => v w i)).symm
theorem BoundedEntries.hAnalytic2 {x : E} {A : E → κ → κ → ℂ} (h : BoundedEntries (analyticAtSubalgebra x) A) : AnalyticAt ℂ A x :=
  (analyticAt_pi_iff (f := fun i w => A w i)).2 fun i => vector_mem_analyticAt_iff.1 (h i)
theorem coordinateTransformDerivatives {Φ : E → F} {ψ : ℂ → F} {x V : E} {c : F} (a : DifferentiableAt ℂ Φ x) (b : DifferentiableAt ℂ ψ 0)
    (e : ∀ t : ℂ, Φ (x + t • V) = c + t • ψ t) : fderiv ℂ Φ x V = ψ 0 := by
  have hl : HasDerivAt (fun t : ℂ => x + t • V) V 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const V).const_add x
  have h2 : HasDerivAt (fun t : ℂ => c + t • ψ t) (ψ 0) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℂ)).fun_smul b.hasDerivAt).const_add c
  rw [← funext e] at h2
  exact (a.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).unique h2
end

section
variable {κ : Type} [Fintype κ] [DecidableEq κ] {A E X : Matrix κ κ ℂ} {c : ℂ} {v : κ → ℂ}
def negIEigenproj (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := (2 : ℂ)⁻¹ • (I • A - A ^ 2)
def cartan_form_lie_y (A : Matrix κ κ ℂ) : Matrix κ κ ℂ := -((2 : ℂ)⁻¹ • (I • A + A ^ 2))
theorem mul_projections_of_mul_eq_neg_I (h : X * A = -I • X) : X * negIEigenproj A = X ∧ X * cartan_form_lie_y A = 0 := by
  have := I_mul_I
  simp only [negIEigenproj, cartan_form_lie_y, mul_neg, mul_smul_comm, mul_sub, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  constructor <;> match_scalars <;> grind
theorem mul_plusProj_of_mul_eq_I (h : X * A = I • X) : X * cartan_form_lie_y A = X := by
  have := I_mul_I
  simp only [cartan_form_lie_y, mul_neg, mul_smul_comm, mul_add, pow_two, ← mul_assoc, h, smul_mul_assoc]
  match_scalars
  grind
theorem plusProj_mulVec_of_eigen_I (h : A *ᵥ v = I • v) : cartan_form_lie_y A *ᵥ v = v := by
  have := I_mul_I
  simp only [cartan_form_lie_y, neg_mulVec, smul_mulVec, add_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_smul]
  match_scalars
  grind
theorem minusProj_mulVec_of_mulVec_zero (h : A *ᵥ v = 0) : negIEigenproj A *ᵥ v = 0 := by
  simp only [negIEigenproj, smul_mulVec, sub_mulVec, pow_two, ← mulVec_mulVec, h, mulVec_zero, smul_zero, sub_self]
theorem minusProj_intertwine (h : A * X = X * E) : negIEigenproj A * X = X * negIEigenproj E := by
  simp only [negIEigenproj, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, pow_two, mul_assoc, h]
  rw [← mul_assoc A, h, mul_assoc]
theorem norm_sub_le3 (A : Matrix κ κ ℂ) : I • (cartan_form_lie_y A - negIEigenproj A) = A := by
  have := I_mul_I
  rw [cartan_form_lie_y, negIEigenproj]
  match_scalars <;> grind
variable (h : A ^ 3 = -A)
include h
theorem ratEmbed_mul : negIEigenproj A * A = -I • negIEigenproj A := by
  have := I_mul_I
  rw [negIEigenproj, smul_mul_assoc, sub_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem padic_cast_mul : cartan_form_lie_y A * A = I • cartan_form_lie_y A := by
  have := I_mul_I
  rw [cartan_form_lie_y, neg_mul, smul_mul_assoc, add_mul, smul_mul_assoc, ← pow_succ, h, ← pow_two]
  match_scalars <;> grind
theorem minusProj_idempotent : negIEigenproj A * negIEigenproj A = negIEigenproj A := (mul_projections_of_mul_eq_neg_I (ratEmbed_mul h)).1
theorem map_filter_compl (e : X * A = c • X) (hc : c * c = -4) : X = 0 := by
  have := congrArg (X * ·) h
  simp only [pow_three', ← mul_assoc, e, smul_mul_assoc, smul_smul, mul_neg] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem eq_zero_of_eigen_sq_neg_four (e : A *ᵥ v = c • v) (hc : c * c = -4) : v = 0 := by
  have := congrArg (· *ᵥ v) h
  simp only [pow_three', ← mulVec_mulVec, e, mulVec_smul, smul_smul, neg_mulVec] at this
  exact (smul_eq_zero.1 ((add_smul _ _ _).trans (add_eq_zero_iff_eq_neg.2 this))).resolve_left (by grind)
theorem mulVec_eq_neg_I_of_minusProj_fixed (e : negIEigenproj A *ᵥ v = v) : A *ᵥ v = -I • v := by
  rw [← e, mulVec_mulVec, ← minusProj_intertwine rfl, ratEmbed_mul h, smul_mulVec]
omit h
theorem commutator_eq_two_mul {rightProj leftProj HasLocalFactorNetwork IsApproxIntertwined C : Matrix κ κ ℂ} (h1 : leftProj * IsApproxIntertwined = leftProj) (h2 : IsApproxIntertwined * leftProj = IsApproxIntertwined) (h3 : HasLocalFactorNetwork * rightProj = rightProj) (h4 : rightProj * HasLocalFactorNetwork = HasLocalFactorNetwork)
    (a : IsApproxIntertwined * HasLocalFactorNetwork = 0) (b : HasLocalFactorNetwork * HasLocalFactorNetwork = HasLocalFactorNetwork) (c : IsApproxIntertwined * IsApproxIntertwined = IsApproxIntertwined)
    (e : C = (HasLocalFactorNetwork - IsApproxIntertwined) * (rightProj - leftProj) - (rightProj - leftProj) * (HasLocalFactorNetwork - IsApproxIntertwined) - (rightProj - leftProj) + (HasLocalFactorNetwork - IsApproxIntertwined)) :
    (HasLocalFactorNetwork - IsApproxIntertwined) * C - C * (HasLocalFactorNetwork - IsApproxIntertwined) = C + C := by
  have e1 : IsApproxIntertwined * rightProj = 0 := by rw [← h3, ← mul_assoc, a, zero_mul]
  have e2 : leftProj * HasLocalFactorNetwork = 0 := by rw [← h1, mul_assoc, a, mul_zero]
  obtain rfl : C = rightProj * IsApproxIntertwined - HasLocalFactorNetwork * leftProj := by
    simp only [e, mul_sub, sub_mul, h1, h2, h3, h4, e1, e2]
    abel
  linear_combination (norm := noncomm_ring) h3 * IsApproxIntertwined - b * leftProj - e1 * IsApproxIntertwined + a * leftProj - rightProj * a + HasLocalFactorNetwork * e2 + rightProj * c - HasLocalFactorNetwork * h1
theorem cancel_left_of_det_ne_zero (u : A.det ≠ 0) (e : A * X = A * E) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_left_cancel e
theorem cancel_right_of_det_ne_zero (u : A.det ≠ 0) (e : X * A = E * A) : X = E := ((isUnit_iff_isUnit_det A).2 u.isUnit).mul_right_cancel e
end

variable {D : Datum2} {a b : Vec2 D.n ℂ}
theorem two_I_sq : 2 * I * (2 * I) = -4 ∧ -2 * I * (-2 * I) = -4 := by have := I_mul_I; grind
theorem ad_injective {R : Type} [Field R] [CharZero R] : Function.Injective (ad D.L R) :=
  (injective_iff_map_eq_zero (adLinear D.L R)).2 fun _ => eq_zero_of_ad_eq_zero D.mem
theorem ad_mulVec_self {R : Type} [Field R] [CharZero R] (x : Vec2 D.n R) : ad D.L R x *ᵥ x = 0 :=
  eq_zero_of_ad_eq_zero D.mem (by rw [ad_bracket_eq_commutator, sub_self])
theorem transpose_minusProj_mul_killing (a : Vec2 D.n ℂ) : (negIEigenproj (ad D.L ℂ a))ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * cartan_form_lie_y (ad D.L ℂ a) := by
  have t : (ad D.L ℂ a)ᵀ * killingMatrix2 D.L ℂ = killingMatrix2 D.L ℂ * -ad D.L ℂ a := by rw [mul_neg]; exact eq_neg_of_add_eq_zero_left (ad_skew_killing a)
  rw [show (negIEigenproj (ad D.L ℂ a))ᵀ = negIEigenproj (ad D.L ℂ a)ᵀ by simp only [negIEigenproj, transpose_smul, transpose_sub, transpose_pow], minusProj_intertwine t,
    negIEigenproj, cartan_form_lie_y, neg_sq]
  congr 1
  module

theorem projection_relation (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h1 : negIEigenproj (ad D.L ℂ a) * negIEigenproj (ad D.L ℂ b) = negIEigenproj (ad D.L ℂ a))
    (h2 : negIEigenproj (ad D.L ℂ b) * negIEigenproj (ad D.L ℂ a) = negIEigenproj (ad D.L ℂ b)) : ad D.L ℂ b *ᵥ (b - a) = I • (b - a) := by
  have t : ∀ {a b}, negIEigenproj (ad D.L ℂ a) * negIEigenproj (ad D.L ℂ b) = negIEigenproj (ad D.L ℂ a) → cartan_form_lie_y (ad D.L ℂ b) * cartan_form_lie_y (ad D.L ℂ a) = cartan_form_lie_y (ad D.L ℂ a) :=
    fun h => cancel_left_of_det_ne_zero (killing_det_ne_zero D.mem) (by rw [← mul_assoc, ← transpose_minusProj_mul_killing, mul_assoc, ← transpose_minusProj_mul_killing, ← mul_assoc, ← transpose_mul, h])
  have := I_mul_I
  refine sub_eq_zero.1 (eq_zero_of_eigen_sq_neg_four hb (ad_injective ?_) two_I_sq.1)
  have e := commutator_eq_two_mul h1 h2 (t h1) (t h2) (mul_projections_of_mul_eq_neg_I (ratEmbed_mul hb)).2 (mul_plusProj_of_mul_eq_I (padic_cast_mul hb)) (minusProj_idempotent hb)
    (C := ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a))) (by
      rw [ad_eq_ad_linear (_ - _), map_sub, map_smul, ← ad_eq_ad_linear (_ *ᵥ _), ad_bracket_eq_commutator, ad_eq_ad_linear (_ - _), map_sub, ← ad_eq_ad_linear, ← ad_eq_ad_linear]
      have hSubaddA := norm_sub_le3 (ad D.L ℂ a)
      have hSubaddB := norm_sub_le3 (ad D.L ℂ b)
      generalize cartan_form_lie_y (ad D.L ℂ a) - negIEigenproj (ad D.L ℂ a) = S at *
      generalize cartan_form_lie_y (ad D.L ℂ b) - negIEigenproj (ad D.L ℂ b) = T at *
      rw [← hSubaddA, ← hSubaddB]
      simp only [smul_mul_assoc, mul_smul_comm, mul_sub, sub_mul]
      match_scalars <;> grind)
  rw [ad_bracket_eq_commutator, ad_eq_ad_linear (_ • _), map_smul, ← ad_eq_ad_linear]
  generalize ad D.L ℂ (ad D.L ℂ b *ᵥ (b - a) - I • (b - a)) = C at *
  rw [← norm_sub_le3 (ad D.L ℂ b), smul_mul_assoc, mul_smul_comm, ← smul_sub, e]
  module

theorem proj_ad_proj_of_proj_annihilates (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : negIEigenproj (ad D.L ℂ b) *ᵥ a = 0) :
    negIEigenproj (ad D.L ℂ b) * ad D.L ℂ a * negIEigenproj (ad D.L ℂ b) = negIEigenproj (ad D.L ℂ b) * ad D.L ℂ a := by
  rw [negIEigenproj, smul_mulVec, smul_eq_zero_iff_right (inv_ne_zero two_ne_zero), sub_mulVec, sub_eq_zero, smul_mulVec, pow_two,
    ← mulVec_mulVec] at h
  have e := congrArg (adLinear D.L ℂ) h
  rw [map_smul, ← ad_eq_ad_linear, ← ad_eq_ad_linear, ad_bracket_eq_commutator b (_ *ᵥ _)] at e
  have k := map_filter_compl hb (X := negIEigenproj (ad D.L ℂ b) * ad D.L ℂ (ad D.L ℂ b *ᵥ a)) (by
    rw [mul_assoc, eq_sub_of_add_eq' (add_eq_of_eq_sub e), mul_sub, ← mul_assoc, ratEmbed_mul hb, smul_mul_assoc, mul_smul_comm]
    module) two_I_sq.2
  rw [ad_bracket_eq_commutator, mul_sub, sub_eq_zero, ← mul_assoc, ← mul_assoc, ratEmbed_mul hb, smul_mul_assoc] at k
  exact (mul_projections_of_mul_eq_neg_I k.symm).1

theorem ad_mul_minusProj_eq_zero (hb : ad D.L ℂ b ^ 3 = -ad D.L ℂ b) (h : negIEigenproj (ad D.L ℂ b) *ᵥ a = a) : ad D.L ℂ a * negIEigenproj (ad D.L ℂ b) = 0 := by
  have e := congrArg (adLinear D.L ℂ) (mulVec_eq_neg_I_of_minusProj_fixed hb h)
  rw [map_smul, ← ad_eq_ad_linear, ← ad_eq_ad_linear, ad_bracket_eq_commutator] at e
  refine matrix_ext_of_dot_mul_vec fun _ v => congrArg _ ((eq_zero_of_eigen_sq_neg_four hb ?_ two_I_sq.2).trans (zero_mulVec v).symm)
  rw [mulVec_mulVec, ← mul_assoc, sub_eq_iff_eq_add.1 e, add_mul, mul_assoc, ← minusProj_intertwine rfl, ratEmbed_mul hb, smul_mul_assoc,
    mul_smul_comm, add_mulVec, smul_mulVec]
  module

theorem ad_ofReal_eq_map (y : Vec2 D.n ℝ) : D.complexAdjoint y = (ad D.L ℝ y).map ofReal := by
  ext p q
  simp only [complexAdjoint, permutationTags, ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, ofReal_sum, ofReal_mul, ofReal_intCast]
theorem mem_periodPoints_iff {y : Vec2 D.n ℝ} (h : y ∈ D.X) : y ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ h
theorem ResidueVector {y : Vec2 D.n ℝ} (h : y ∈ D.X) : ad D.L ℂ (permutationTags y) ^ 3 = -ad D.L ℂ (permutationTags y) := by
  have := congrArg ofRealHom.mapMatrix (mem_periodPoints_iff h).1
  rw [map_pow, map_neg] at this
  exact (congrArg (fun A => A ^ 3 = -A) (ad_ofReal_eq_map y)).mpr this

section
variable {R : Type} [CommRing R] {g g' : SquareMatrix D.n R}
theorem one_mem8 : isAutomorphismMatrix D (1 : SquareMatrix D.n R) := ⟨by simp, fun x => by simp⟩
theorem mul_mem12 (h : isAutomorphismMatrix D g) (k : isAutomorphismMatrix D g') : isAutomorphismMatrix D (g * g') := ⟨by rw [det_mul]; exact h.1.mul k.1, fun x => by
  rw [mul_assoc, k.2, ← mul_assoc, h.2, mulVec_mulVec, mul_assoc]⟩
theorem isAutomorphismMatrix_inv (h : isAutomorphismMatrix D g) (i : g * g' = 1) : isAutomorphismMatrix D g' := ⟨isUnit_det_of_left_inverse i, fun x => by
  have := h.2 (g' *ᵥ x)
  rw [mulVec_mulVec, i, one_mulVec] at this
  rw [← mul_one (g' * _), ← i, ← mul_assoc, mul_assoc g', ← this, ← mul_assoc, mul_eq_one_comm.1 i, one_mul]⟩
theorem killing_invariant_of_automorphism (h : isAutomorphismMatrix D g) : gᵀ * killingMatrix2 D.L R * g = killingMatrix2 D.L R := matrix_ext_of_dot_mul_vec fun u v => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec u, vecMul_transpose, killing_eq_trace_ad_mul, killing_eq_trace_ad_mul, ← mul_one (_ * ad _ _ (g *ᵥ v)),
    ← mul_nonsing_inv g h.1, ← mul_assoc, mul_assoc _ _ g, ← h.2, ← mul_assoc, ← h.2, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, nonsing_inv_mul g h.1, one_mul]
end

theorem movesTo_one_self {x : Vec2 D.n ℝ} (h : x ∈ D.X) : movesTo D 1 x x := ⟨h, by simp⟩

theorem transport6 {y₀ y₁ : Vec2 D.n ℝ} (h₀ : y₀ ∈ D.X) (h₁ : y₁ ∈ D.X) {k : SquareMatrix D.n ℂ} (u : isAutomorphismMatrix D k)
    (d : (D.pm y₁ * k * D.pm y₀ + (1 - D.pm y₁) * (1 - D.pm y₀)).det ≠ 0) (e : D.pm y₁ *ᵥ k *ᵥ permutationTags y₀ = 0) :
    movesTo D k y₀ y₁ := by
  have f : D.pm y₁ * _ * D.pm y₁ = D.pm y₁ * _ := proj_ad_proj_of_proj_annihilates (ResidueVector h₁) e
  have q : _ = k * D.pm y₀ := minusProj_intertwine (u.2 (permutationTags y₀)).symm
  have s₀ : D.pm y₀ * D.pm y₀ = D.pm y₀ := minusProj_idempotent (ResidueVector h₀)
  have s₁ : D.pm y₁ * D.pm y₁ = D.pm y₁ := minusProj_idempotent (ResidueVector h₁)
  have g1 : D.pm y₁ * negIEigenproj (ad D.L ℂ (k *ᵥ permutationTags y₀)) * D.pm y₁ = D.pm y₁ * negIEigenproj (ad D.L ℂ (k *ᵥ permutationTags y₀)) := by
    generalize ad D.L ℂ (k *ᵥ permutationTags y₀) = A at *
    have : D.pm y₁ * (A * A) * D.pm y₁ = D.pm y₁ * (A * A) := by
      linear_combination (norm := noncomm_ring) D.pm y₁ * A * f + f * A - f * A * D.pm y₁
    simp only [negIEigenproj, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, pow_two, f, this]
  have i := mul_nonsing_inv k u.1
  suffices negIEigenproj (ad D.L ℂ (k *ᵥ permutationTags y₀)) * D.pm y₁ = negIEigenproj (ad D.L ℂ (k *ᵥ permutationTags y₀)) ∧
      D.pm y₁ * negIEigenproj (ad D.L ℂ (k *ᵥ permutationTags y₀)) = D.pm y₁ from ⟨h₁, plusProj_mulVec_of_eigen_I (projection_relation (ResidueVector h₁) this.1 this.2)⟩
  generalize negIEigenproj (ad D.L ℂ (k *ᵥ permutationTags y₀)) = Q at *
  generalize D.pm y₀ = P₀ at *
  generalize D.pm y₁ = P₁ at *
  generalize k⁻¹ = k' at *
  have q' : Q = k * P₀ * k' := by rw [← q, mul_assoc, i, mul_one]
  have r : P₀ * k' * P₁ = P₀ * k' := cancel_left_of_det_ne_zero d (by
    linear_combination (norm := noncomm_ring) g1 - P₁ * q' * (P₁ - 1) + (P₁ * k - (1 - P₁)) * s₀ * k' * (P₁ - 1))
  have r' : Q * P₁ = Q := by rw [q', mul_assoc k, mul_assoc k, r]
  refine ⟨r', cancel_right_of_det_ne_zero d ?_⟩
  linear_combination (norm := noncomm_ring) P₁ * r' * (k * P₀ - (1 - P₀)) + P₁ * q * P₀ + P₁ * k * s₀
    - s₁ * (k * P₀ - (1 - P₀))

end PureShimura2.N.ComplexStructureProjections
