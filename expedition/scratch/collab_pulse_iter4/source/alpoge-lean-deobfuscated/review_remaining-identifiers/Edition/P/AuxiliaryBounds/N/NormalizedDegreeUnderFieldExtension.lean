/- Reading edition
Relates regular representations to coordinate projections and inclusions, then bounds
normalized degrees under images, inverse images, joins, and intersections with local
defect corrections.
-/

module
public import P.AuxiliaryBounds.F.FrobeniusFamilyScoreInvariance
public import P.ZeroEstimates.R.RegularRepresentationAlgebra
public import P.Auxiliary.M.MatrixGraphSubobjectDegree
public import P.Auxiliary.R.RationalVolumeOfMatrices
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.G.GeneratedSubobjectsAndReduction
public import P.Auxiliary.M.MatrixActionMembershipCalculus
public import P.AuxiliaryBounds.S.SigmaTensorScoreAdditivity
public import P.AuxiliaryBounds.L.LocalGlobalJoinDefects

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace ZeroEstimates.Field
open AuxiliaryTheory

section Cut
variable {R O : Type} [CommRing R] [CommRing O] [Module R O] {D : Type} [Fintype D] [DecidableEq D]
  (b : Module.Basis D R O) (κ κ' : Type) [Fintype κ] [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem reg_proj_left_eq_submatrix : reg2 b ((projLeft κ κ').map (Int.castRingHom O)) =
    ((projLeft (κ × D) (κ' × D)).map (Int.castRingHom R)).submatrix id (Equiv.sumProdDistrib κ κ' D) := by
  ext ⟨k, a⟩ ⟨j, c⟩
  rcases j with j | j
  · by_cases hk : j = k <;> by_cases hc : c = a <;> simp [reg2, projLeft, hk, hc, Finsupp.single_apply]
  · simp [reg2, projLeft]

theorem reg_proj_left_eq_mul_equiv : reg2 b ((projLeft κ κ').map (Int.castRingHom O)) =
    (projLeft (κ × D) (κ' × D)).map (Int.castRingHom R) * equivMatrix R (Equiv.sumProdDistrib κ κ' D) := by
  rw [reg_proj_left_eq_submatrix]
  ext x y
  simp [Matrix.mul_apply, equivMatrix]

theorem reg_incl_right_eq_equiv_mul : reg2 b ((inclRight κ κ').map (Int.castRingHom O)) =
    equivMatrix R (Equiv.sumProdDistrib κ κ' D).symm * (inclRight (κ × D) (κ' × D)).map (Int.castRingHom R) := by
  ext ⟨j, a⟩ ⟨k, c⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single (Sum.inr (k, c))]
  · rcases j with j | j
    · simp [reg2, inclRight, equivMatrix]
    · by_cases hk : j = k <;> by_cases hc : c = a <;>
        simp [reg2, inclRight, equivMatrix, hk, hc, Finsupp.single_apply, @eq_comm _ k]
  · intro m _ hm
    simp [inclRight, hm]
  · simp

end Cut

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {κ κ' : Type} [Fintype κ]
  [Fintype κ'] [DecidableEq κ] [DecidableEq κ']

theorem basis_card_pos : (0 : ℝ) < Fintype.card h.D := by
  haveI : Nonempty h.D := h.b.index_nonempty
  exact_mod_cast Fintype.card_pos

theorem size_log_cost_mul_basis_card (n : ℕ) :
    sizeLogCost (n * Fintype.card h.D) = Fintype.card h.D * (sizeLogCost n + n * Real.log (Fintype.card h.D)) := by
  have hd := h.basis_card_pos
  unfold sizeLogCost
  push_cast
  rcases Nat.eq_zero_or_pos n with hn | hn
  · simp [hn]
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show (2 : ℝ) * (n * Fintype.card h.D) = (2 * n) * Fintype.card h.D by ring,
      Real.log_mul (by positivity) hd.ne']
    ring

theorem reg_to_field_eq_cast_reg {m n : Type} (t : Matrix m n (𝓞 L)) : reg2 h.b (toF t) = intMatrixCast ℚ (reg2 h.ω t) :=
  reg_toF_eq_map_intCast h.ω h.b h.b_eq t

theorem score_ext_eq_degree (U : h.A.M.Sub κ) (hU : h.A.Generated U) : h.normalizedDegreeScore (h.ext κ U) = h.deg.deg U := by
  have hd := h.basis_card_pos
  unfold normalizedDegreeScore
  rw [h.cellMap, h.deg.deg_stack (fun _ => hU), Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem score_top : h.normalizedDegreeScore (⊤ : h.W.M.Sub κ) = 0 := by
  unfold normalizedDegreeScore
  rw [map_top, h.deg.deg_top, zero_div]

theorem score_bot : h.normalizedDegreeScore (⊥ : h.W.M.Sub κ) = 0 := by
  unfold normalizedDegreeScore
  rw [map_bot, h.deg.deg_bot, zero_div]

theorem score_sigmaTensor_eq_sum (U : κ → h.W.M.Sub Unit) (hU : ∀ j, h.W.Generated (U j)) :
    h.normalizedDegreeScore (LocalModels.productSub U) = ∑ j, h.normalizedDegreeScore (U j) :=
  SigmaTensorScore.score_sigmaTensor_eq_sum h U hU

theorem score_projection_inclusion_bound (S : h.W.M.Sub (κ ⊕ κ')) (hS : h.W.Generated S) :
    h.normalizedDegreeScore S + h.A.tau2 (reg2 h.ω (toCoordPolynomial (projLeft κ κ'))) (h.e (κ ⊕ κ') S) / Fintype.card h.D -
        Fintype.card (κ ⊕ κ') * Real.log 2 ≤
      h.normalizedDegreeScore (S.comap2 ((inclRight κ κ').map (Int.castRingHom L))) +
        h.normalizedDegreeScore (S.map ((projLeft κ κ').map (Int.castRingHom L))) := by
  have hd := h.basis_card_pos
  have hw := h.generated_e S hS
  have hpq : ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] (f : α ≃ β),
      equivMatrix ℚ f * equivMatrix ℚ f.symm = 1 := by
    intro α β _ _ _ _ f
    ext k k'
    simp only [Matrix.mul_apply, equivMatrix, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single (f.symm k')]
    · simp [eq_comm]
    · intro i _ hi
      have : f.symm k' ≠ i := fun e => hi e.symm
      simp [Equiv.symm_apply_eq, this, show ¬ k' = f i from fun e => hi (by rw [e]; simp)]
    · simp
  set σ := Equiv.sumProdDistrib κ κ' h.D
  set T : h.A.M.Sub (κ × h.D ⊕ κ' × h.D) := ArithmeticModel.perm_matrix σ (h.e (κ ⊕ κ') S) with hTDef
  have hT : h.A.Generated T := ArithmeticModel.generated_map _ hw
  have key := h.deg.cut T hT
  have e1 : h.deg.deg T = h.deg.deg (h.e (κ ⊕ κ') S) := h.deg.reindex σ _ hw
  have hTEqComap : T = (h.e (κ ⊕ κ') S).comap2 (equivMatrix ℚ σ.symm) :=
    SubmoduleModel.Sub.map_eq_comap_of_inverse (hpq σ) (by simpa using hpq σ.symm) _
  have e2 : h.A.tau2 (projLeft (κ × h.D) (κ' × h.D)) T = h.A.tau2 (reg2 h.ω (toCoordPolynomial (projLeft κ κ'))) (h.e (κ ⊕ κ') S) := by
    rw [reg_proj_left_eq_submatrix h.ω κ κ', ← GeneratedSubmoduleCone.tau_reindex σ (Equiv.refl _)]
    congr 1
    ext x y
    simp [Matrix.submatrix_apply, σ]
  have hComapEqFlat : h.e κ' (S.comap2 ((inclRight κ κ').map (Int.castRingHom L))) = ArithmeticModel.flat T := by
    rw [h.baseCompat2, reg_incl_right_eq_equiv_mul h.b κ κ', hTEqComap]
    show _ = SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (inclRight (κ × h.D) (κ' × h.D))) (SubmoduleModel.Sub.comap2 (equivMatrix ℚ σ.symm) _)
    rw [SubmoduleModel.Sub.comap_comap2]
    rfl
  have hMapEqComponent : h.e κ (S.map ((projLeft κ κ').map (Int.castRingHom L))) = ArithmeticModel.sharp_inequalities_and_all_degrees T := by
    rw [h.e_map, reg_proj_left_eq_mul_equiv h.b κ κ', hTDef]
    show _ = SubmoduleModel.Sub.map (intMatrixCast ℚ (projLeft (κ × h.D) (κ' × h.D))) (SubmoduleModel.Sub.map (equivMatrix ℚ σ) _)
    rw [SubmoduleModel.Sub.map_map2]
    rfl
  rw [e1, e2] at key
  simp only [Fintype.card_sum, Fintype.card_prod] at key ⊢
  unfold normalizedDegreeScore
  rw [hComapEqFlat, hMapEqComponent]
  rw [show ((Fintype.card κ + Fintype.card κ' : ℕ) : ℝ) * Real.log 2 =
    ((Fintype.card κ * Fintype.card h.D + Fintype.card κ' * Fintype.card h.D : ℕ) : ℝ) * Real.log 2 /
      Fintype.card h.D by push_cast; field_simp]
  rw [← add_div, ← sub_div, ← add_div, div_le_div_iff_of_pos_right hd]
  exact key

theorem score_kernel_image_bound (S : h.W.M.Sub κ) (hS : h.W.Generated S) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 0 < N)
    (ht : entriesBoundedBy (reg2 h.b (toF t)) N) :
    h.normalizedDegreeScore S - h.normalizedDegreeScore (S ⊓ (⊥ : h.W.M.Sub κ').comap2 (toF t)) - h.normalizedDegreeScore (S.map (toF t)) +
        h.A.tau2 (reg2 h.ω t) (h.e κ S) / Fintype.card h.D ≤
      FiniteRankModel.size2 (S.map (toF t)) * Real.log N + 2 * sizeLogCost (Fintype.card κ + Fintype.card κ') +
        2 * (Fintype.card κ + Fintype.card κ') * Real.log (Fintype.card h.D) := by
  have hd := h.basis_card_pos
  have hw := h.generated_e S hS
  have e1 : h.e κ (S ⊓ (⊥ : h.W.M.Sub κ').comap2 (toF t)) =
      h.e κ S ⊓ SubmoduleModel.Sub.comap2 (intMatrixCast ℚ (reg2 h.ω t)) ⊥ := by
    rw [map_inf, h.baseCompat2, map_bot, h.reg_to_field_eq_cast_reg]
  have e2 : h.e κ' (S.map (toF t)) = SubmoduleModel.Sub.map (intMatrixCast ℚ (reg2 h.ω t)) (h.e κ S) := by
    rw [h.e_map, h.reg_to_field_eq_cast_reg]
  have key := h.deg.rationalVolume_le_of_entriesBoundedBy hw hN ht
  rw [h.reg_to_field_eq_cast_reg t, h.deg.rationalVolume_intMatrixCast hw] at key
  unfold DegreeTheory.volume3 at key
  simp only [ArithmeticModel.mapIntMatrix, ArithmeticModel.infKer] at key
  rw [← e1, ← e2, h.eqMap, Fintype.card_prod, Fintype.card_prod, ← add_mul, h.size_log_cost_mul_basis_card] at key
  unfold normalizedDegreeScore
  rw [div_sub_div_same, div_sub_div_same, ← add_div, div_le_iff₀ hd]
  refine key.trans (le_of_eq (by push_cast; ring))

theorem score_join_meet_prime_defect (S S' : h.W.M.Sub κ) (hS : h.W.Generated S) (hS' : h.W.Generated S') :
    h.normalizedDegreeScore S + h.normalizedDegreeScore S' +
        (∑' ℓ : Nat.Primes, Real.log ℓ * h.A.localJoinDefect ℓ (h.e κ S) (h.e κ S')) / Fintype.card h.D -
        4 * Fintype.card κ ≤
      h.normalizedDegreeScore (S ⊔ S') + h.normalizedDegreeScore (S ⊓ S') := by
  have hd := h.basis_card_pos
  have key := h.deg.sup_left (h.generated_e S hS) (h.generated_e S' hS')
  rw [← map_sup, ← map_inf, Fintype.card_prod] at key
  push_cast at key
  unfold normalizedDegreeScore
  have hKeyDivLe := div_le_div_of_nonneg_right key hd.le
  calc _ = (h.deg.deg (h.e κ S) + h.deg.deg (h.e κ S') +
        ∑' ℓ : Nat.Primes, Real.log ℓ * h.A.localJoinDefect ℓ (h.e κ S) (h.e κ S') -
          4 * (Fintype.card κ * Fintype.card h.D)) / Fintype.card h.D := by
        rw [eq_div_iff hd.ne']
        simp only [sub_mul, add_mul, div_mul_cancel₀ _ hd.ne']
        ring
    _ ≤ _ := hKeyDivLe
    _ = _ := by rw [add_div]

theorem score_comap_lower_bound (subSystem : h.W.M.Sub κ') (hGenerated9 : h.W.Generated subSystem) (t : Matrix κ' κ (𝓞 L)) {N : ℝ} (hN : 1 ≤ N)
    (ht : entriesBoundedBy (reg2 h.b (toF t)) N) :
    h.normalizedDegreeScore subSystem - (Fintype.card κ' * Real.log N + 3 * sizeLogCost (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) ≤
      h.normalizedDegreeScore (subSystem.comap2 (toF t)) := by
  have hd := h.basis_card_pos
  have hw := h.generated_e subSystem hGenerated9
  have ht' : entriesBoundedBy (intMatrixCast ℚ (reg2 h.ω t)) N := by rw [← h.reg_to_field_eq_cast_reg]; exact ht
  have hc : h.e κ (subSystem.comap2 (toF t)) = (h.e κ' subSystem).comap2 (intMatrixCast ℚ (reg2 h.ω t)) := by
    rw [h.baseCompat2, h.reg_to_field_eq_cast_reg]
  have hCommutantTop := h.deg.nonpos _ (ArithmeticModel.generated_map (intMatrixCast ℚ (SupportReduction.binomialRowFactor (reg2 h.ω t)))
    (ArithmeticModel.generated_direct_sum (ArithmeticModel.generated_top (A := h.A) (ι := κ × h.D)) hw))
  have hm : sizeLogCost (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (sizeLogCost (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.size_log_cost_mul_basis_card]
  have key := SupportReduction.adjustedDegree_comap_ge (t := reg2 h.ω t) (d := h.deg) (ν := ArithmeticModel.LocalPointData.triv h.A) hw hN ht' ∅
    (Finset.disjoint_empty_left _)
  simp only [h.deg.adjustedDegree_triv, SupportReduction.comapLogCost, Finset.sum_empty, ArithmeticModel.mapIntMatrix, ArithmeticModel.blockSum2,
    Fintype.card_prod] at key hCommutantTop
  rw [hm] at key
  push_cast at key
  unfold normalizedDegreeScore
  rw [hc, le_div_iff₀ hd, sub_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, hCommutantTop]

theorem weighted_prime_defect_sum_le (subSystem : h.W.M.Sub κ') (hGenerated9 : h.W.Generated subSystem) (t : Matrix κ' κ (𝓞 L)) {N : ℝ}
    (hN : 1 ≤ N) (ht : entriesBoundedBy (reg2 h.b (toF t)) N) (s : Finset Nat.Primes) :
    (∑ ℓ ∈ s, Real.log ℓ * h.A.localDefect ℓ (SupportReduction.binomialRowFactor (reg2 h.ω t)) (SubmoduleModel.Sub.blockSum ⊤ (h.e κ' subSystem))) /
        Fintype.card h.D ≤
      -h.normalizedDegreeScore subSystem + (Fintype.card κ' * Real.log N + 3 * sizeLogCost (Fintype.card κ + 2 * Fintype.card κ') +
        3 * (Fintype.card κ + 2 * Fintype.card κ') * Real.log (Fintype.card h.D)) := by
  have hd := h.basis_card_pos
  have hw := h.generated_e subSystem hGenerated9
  have ht' : entriesBoundedBy (intMatrixCast ℚ (reg2 h.ω t)) N := by rw [← h.reg_to_field_eq_cast_reg]; exact ht
  have hc : h.e κ (subSystem.comap2 (toF t)) = (h.e κ' subSystem).comap2 (intMatrixCast ℚ (reg2 h.ω t)) := by
    rw [h.baseCompat2, h.reg_to_field_eq_cast_reg]
  have hCommutantTop := h.deg.nonpos _ (ArithmeticModel.generated_map (intMatrixCast ℚ (SupportReduction.binomialRowFactor (reg2 h.ω t)))
    (ArithmeticModel.generated_direct_sum (ArithmeticModel.generated_top (A := h.A) (ι := κ × h.D)) hw))
  have hm : sizeLogCost (Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D)) =
      Fintype.card h.D * (sizeLogCost (Fintype.card κ + 2 * Fintype.card κ') +
        (Fintype.card κ + 2 * Fintype.card κ' : ℕ) * Real.log (Fintype.card h.D)) := by
    rw [show Fintype.card κ * Fintype.card h.D + 2 * (Fintype.card κ' * Fintype.card h.D) =
      (Fintype.card κ + 2 * Fintype.card κ') * Fintype.card h.D by ring, h.size_log_cost_mul_basis_card]
  have hDegreeNonpos := h.deg.nonpos _ (ArithmeticModel.generated_comap (intMatrixCast ℚ (reg2 h.ω t)) hw)
  have key := SupportReduction.adjustedDegree_comap_ge (t := reg2 h.ω t) (d := h.deg) (ν := ArithmeticModel.LocalPointData.triv h.A) hw hN ht' s
    (Finset.disjoint_empty_right _)
  simp only [h.deg.adjustedDegree_triv, SupportReduction.comapLogCost, ArithmeticModel.mapIntMatrix, ArithmeticModel.blockSum2, Fintype.card_prod] at key hCommutantTop
  rw [hm] at key
  push_cast at key
  unfold normalizedDegreeScore
  rw [div_le_iff₀ hd, add_mul, neg_mul, div_mul_cancel₀ _ hd.ne']
  nlinarith [key, hCommutantTop, hDegreeNonpos]

end Ext

namespace LocalExpansionData
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : LocalExpansionData L) {κ : Type} [Fintype κ]
  [DecidableEq κ]

theorem score_join_meet_local_defect (S S' : h.W.M.Sub κ) (hS : h.W.Generated S) (hS' : h.W.Generated S') (s : Finset (Place2 L)) :
    h.normalizedDegreeScore S + h.normalizedDegreeScore S' + ∑ p ∈ s, h.logPrimeWeight p * ((h.matrixBlock p).localJoinDefect S S').toReal - 4 * Fintype.card κ ≤
      h.normalizedDegreeScore (S ⊔ S') + h.normalizedDegreeScore (S ⊓ S') := by
  have hExtensionBound := h.toExt.score_join_meet_prime_defect S S' hS hS'
  have hDegreeAux := JoinDefectComparison.sum_localJoinDefect_le_global h S S' hS hS' s
  linarith

end LocalExpansionData

end ZeroEstimates.Field
