/- Reading edition
Works out the explicit Lie algebra 𝔰𝔩2 with a base point of complex dimension one. Integer
unipotent matrices preserve its period points and domain, giving an infinite group of
automorphisms.
-/

import P.SpecialSubvarieties.L.LieRepresentationAndKillingFormIdentities

set_option autoImplicit false
noncomputable section
namespace HermitianTransfer.ExponentVector
open Matrix Complex HermitianTransfer.B
open Siegel2 (MatrixFamily siegelProof isComplexStructureAt)
open PureShimura2 (LieLattice2 ad killingMatrix2 periodPoints2 hermitianDomain2 complexDimension2 IsAut2 IsArithmeticSubgroup)

section
variable {n : ℕ} (L : LieLattice2 n) (J₀ : Fin n → ℝ)

lemma arithmeticAction_mul_apply (γ δ : GL (Fin n) ℤ) : PureShimura2.act2 (γ * δ) = PureShimura2.act2 γ ∘ PureShimura2.act2 δ :=
  funext fun x => (congrArg (· *ᵥ x) (cast_integral_matrix_mul γ δ)).trans (mulVec_mulVec _ _ _).symm
lemma arithmeticAction_one_apply : PureShimura2.act2 (1 : GL (Fin n) ℤ) = id := funext fun x => (congrArg (· *ᵥ x) cast_integral_matrix_one).trans (one_mulVec x)

def automorphismSubgroup : Subgroup (GL (Fin n) ℤ) where
  carrier := {γ | IsAut2 L J₀ γ}
  one_mem' := ⟨fun x => by simp, by rw [arithmeticAction_one_apply, Set.image_id]⟩
  mul_mem' := fun {γ δ} a b => ⟨fun x => by
    rw [Units.val_mul, mul_assoc, b.1, ← mul_assoc, a.1, mulVec_mulVec, mul_assoc],
    by rw [arithmeticAction_mul_apply, Set.image_comp, b.2, a.2]⟩
  inv_mem' := fun {γ} a => ⟨fun x => by
    have := a.1 (γ⁻¹.1 *ᵥ x)
    rw [mulVec_mulVec, Units.mul_inv, one_mulVec] at this
    rw [Units.inv_mul_eq_iff_eq_mul, ← mul_assoc, this, Units.mul_inv_cancel_right], by
    conv_lhs => rw [← a.2, ← Set.image_comp, ← arithmeticAction_mul_apply, inv_mul_cancel, arithmeticAction_one_apply, Set.image_id]⟩

theorem interval_power_estimate : IsArithmeticSubgroup L J₀ (automorphismSubgroup L J₀) :=
  ⟨fun _ h => h, {1}, Set.finite_singleton _, fun γ h => ⟨1, rfl, by rwa [inv_one, one_mul]⟩⟩
end

def sl2LieLattice : LieLattice2 3 where
  c := ![!![0, -2, 0; 0, 0, 1; 0, 0, 0], !![2, 0, 0; 0, 0, 0; 0, 0, -2], !![0, 0, 0; -1, 0, 0; 0, 2, 0]]
  alt := by decide
  jac := by decide

def J₀ : Fin 3 → ℝ := ![-1 / 2, 0, 1 / 2]

lemma ad_mulVec_eq_conj {R : Type} [CommRing R] (x : Fin 3 → R) :
    ad sl2LieLattice R x = !![2 * x 1, -2 * x 0, 0; -x 2, 0, x 0; 0, 2 * x 2, -2 * x 1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ad, sl2LieLattice, Fin.sum_univ_three, mul_comm]

lemma killing_matrix_sl_two : killingMatrix2 sl2LieLattice ℝ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by
  have : killingMatrix2 sl2LieLattice ℤ = !![0, 0, 4; 0, 8, 0; 4, 0, 0] := by decide
  rw [show killingMatrix2 sl2LieLattice ℝ = (killingMatrix2 sl2LieLattice ℤ).map (Int.cast : ℤ → ℝ) from rfl, this]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma ad_base_point_sl_two : ad sl2LieLattice ℝ J₀ = !![0, 1, 0; -1 / 2, 0, -1 / 2; 0, 1, 0] := by
  rw [ad_mulVec_eq_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [J₀] <;> norm_num

theorem mem_hom_iff_intertwines : J₀ ∈ periodPoints2 sl2LieLattice := by
  refine ⟨?_, ?_⟩
  · rw [ad_base_point_sl_two, pow_three]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num
  · rw [show -(killingMatrix2 sl2LieLattice ℝ * (1 + (2 : ℝ) • ad sl2LieLattice ℝ J₀ ^ 2)) = diagonal ![4, 8, 4] by
      rw [ad_base_point_sl_two, killing_matrix_sl_two, pow_two, one_fin_three]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three] <;> norm_num]
    exact posDef_diagonal_iff.2 fun i => by fin_cases i <;> simp

theorem complex_dimension_sl_two : complexDimension2 sl2LieLattice J₀ = 1 := by
  have a := rank_le_width (ad sl2LieLattice ℝ J₀)
  have e : (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) * ad sl2LieLattice ℝ J₀ *
      (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ) = 1 := by
    rw [ad_base_point_sl_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_three]
  have b := (rank_mul_le_left _ (!![0, -2; 1, 0; 0, 0] : Matrix (Fin 3) (Fin 2) ℝ)).trans
    (rank_mul_le_right (!![1, 0, 0; 0, 1, 0] : Matrix (Fin 2) (Fin 3) ℝ) (ad sl2LieLattice ℝ J₀))
  rw [e, rank_one, Fintype.card_fin] at b
  rw [complexDimension2]
  omega

def standardTriple : Fin 3 → MatrixFamily 1 ℤ := ![fromBlocks 0 1 0 0, fromBlocks 1 0 0 (-1), fromBlocks 0 0 1 0]

def embedInterval : PeriodRepresentation sl2LieLattice J₀ 1 0 where
  ρ i := (Int.castRingHom ℚ).mapMatrix (standardTriple i)
  z := Fin.elim0
  t := Fin.elim0
  τ₀ := diagonal fun _ => I
  ind := Fintype.linearIndependent_iff.2 fun x h i => by
    have a := congrFun (congrFun h (.inl 0)) (.inr 0)
    have b := congrFun (congrFun h (.inl 0)) (.inl 0)
    have c := congrFun (congrFun h (.inr 0)) (.inl 0)
    simp [Fin.sum_univ_three, standardTriple] at a b c
    fin_cases i
    exacts [a, b, c]
  lie i j := by
    have : ∀ i j, standardTriple i * standardTriple j - standardTriple j * standardTriple i = ∑ k, sl2LieLattice.c i k j • standardTriple k := by decide
    rw [← map_mul, ← map_mul, ← map_sub, this, map_sum]
    exact Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm
  hRhoSymp i := by
    ext (p | p) (q | q) <;> fin_cases i <;> fin_cases p <;> fin_cases q <;> simp [standardTriple, J, mul_apply]
  le_span_of_integral_closure k := k.elim0
  lieCenter k := k.elim0
  mem := ⟨isSymm_diagonal _, by
    rw [diagonal_map zero_im]
    exact posDef_diagonal_iff.2 fun _ => by simp⟩
  hcLe2 := by
    ext (p | p) q <;> fin_cases p <;> fin_cases q <;>
      simp [standardTriple, J₀, mul_apply, Fin.sum_univ_three, Matrix.sum_apply] <;> norm_num

def U {R : Type} [CommRing R] (t : R) : Matrix (Fin 3) (Fin 3) R := !![1, -2 * t, -t ^ 2; 0, 1, t; 0, 0, 1]

section
variable {R : Type} [CommRing R]
lemma goodLocus_add (s t : R) : U s * U t = U (s + t) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
lemma U_zero2 : U (0 : R) = 1 := by rw [one_fin_three]; simp [U]
lemma unipotent_conj_ad (t : R) (x : Fin 3 → R) : U t * ad sl2LieLattice R x = ad sl2LieLattice R (U t *ᵥ x) * U t := by
  rw [ad_mulVec_eq_conj, ad_mulVec_eq_conj]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [U, mul_apply, mulVec, dotProduct, Fin.sum_univ_three] <;> ring
end

lemma unipotent_preserves_period_points (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ periodPoints2 sl2LieLattice) : U t *ᵥ x ∈ periodPoints2 sl2LieLattice := by
  have a : U t * U (-t) = 1 := by rw [goodLocus_add, add_neg_cancel, U_zero2]
  have u : IsUnit (U t) := isUnit_iff_exists.2 ⟨_, a, by rw [goodLocus_add, neg_add_cancel, U_zero2]⟩
  have s : ∀ k : ℕ, U t * ad sl2LieLattice ℝ x ^ k = ad sl2LieLattice ℝ (U t *ᵥ x) ^ k * U t := fun k =>
    SemiconjBy.pow_right (unipotent_conj_ad t x) k
  have k : star (U t) * killingMatrix2 sl2LieLattice ℝ * U t = killingMatrix2 sl2LieLattice ℝ := by
    rw [killing_matrix_sl_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [U, mul_apply, Fin.sum_univ_three] <;> ring
  refine ⟨u.mul_right_cancel (by rw [← s, h.1, mul_neg, neg_mul, unipotent_conj_ad]),
    (Matrix.IsUnit.posDef_star_left_conjugate_iff u).1 ?_⟩
  rw [mul_neg, neg_mul, ← mul_assoc, mul_assoc _ _ (U t), add_mul, Matrix.smul_mul, ← s, one_mul, mul_add,
    Matrix.mul_smul, ← mul_assoc, k]
  have := h.2
  rwa [mul_add, mul_one, Matrix.mul_smul] at this

lemma unipotent_preserves_domain (t : ℝ) {x : Fin 3 → ℝ} (h : x ∈ hermitianDomain2 sl2LieLattice J₀) : U t *ᵥ x ∈ hermitianDomain2 sl2LieLattice J₀ := by
  have c : Continuous fun t : ℝ => U t *ᵥ x := Continuous.matrix_mulVec (continuous_matrix fun i j => by
    fin_cases i <;> fin_cases j <;> simp [U] <;> fun_prop) continuous_const
  rw [hermitianDomain2, connectedComponentIn_eq h]
  exact (isPreconnected_range c).subset_connectedComponentIn ⟨0, by beta_reduce; rw [U_zero2, one_mulVec]⟩
    (by rintro _ ⟨s, rfl⟩; exact unipotent_preserves_period_points s (connectedComponentIn_subset _ _ h)) ⟨t, rfl⟩

def V (k : ℤ) : GL (Fin 3) ℤ :=
  ⟨U k, U (-k), by rw [goodLocus_add, add_neg_cancel, U_zero2], by rw [goodLocus_add, neg_add_cancel, U_zero2]⟩

lemma unipotent_is_aut (k : ℤ) : IsAut2 sl2LieLattice J₀ (V k) := by
  have e : ∀ x, PureShimura2.act2 (V k) x = U (k : ℝ) *ᵥ x := fun x => congrArg (· *ᵥ x) (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, U])
  refine ⟨unipotent_conj_ad k, Set.Subset.antisymm ?_ fun x h => ⟨_, unipotent_preserves_domain (-k) h, ?_⟩⟩
  · rintro _ ⟨x, h, rfl⟩
    rw [e]
    exact unipotent_preserves_domain _ h
  · rw [e, mulVec_mulVec, goodLocus_add, add_neg_cancel, U_zero2, one_mulVec]

theorem ex : ∃ (L : LieLattice2 3) (J₀ : Fin 3 → ℝ) (Γ : Subgroup (GL (Fin 3) ℤ)), J₀ ∈ periodPoints2 L ∧
    (∃ g m, Nonempty (PeriodRepresentation L J₀ g m)) ∧ IsArithmeticSubgroup L J₀ Γ ∧ complexDimension2 L J₀ = 1 ∧ (Γ : Set (GL (Fin 3) ℤ)).Infinite :=
  ⟨sl2LieLattice, J₀, automorphismSubgroup _ _, mem_hom_iff_intertwines, ⟨1, 0, ⟨embedInterval⟩⟩, interval_power_estimate _ _, complex_dimension_sl_two, Set.infinite_of_injective_forall_mem (f := V)
    (fun _ _ h => congrArg (fun γ : GL (Fin 3) ℤ => γ.1 1 2) h) unipotent_is_aut⟩

end HermitianTransfer.ExponentVector
