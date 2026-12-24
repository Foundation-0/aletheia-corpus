/- Reading edition
Embeds the projective line over a prime field into one over a general field, then shows
centered line indicators in the doubled space form a projective triple extension
independent of the doubling image.
-/

module
public import P.PrimeCoordinates.J.JoinedRaysInDoubledSpace
import P.Auxiliary.D.DimensionPreservingHomTransfer

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinaryValuation
open MetricCone LocalModels SubmoduleModel FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

omit [CharP K p] [IsAlgClosed K] in
theorem prime_field_projective_embedding_coe (a : ZMod p) : embed2 (K := K) p (a : OnePoint (ZMod p)) = (algebraMap (ZMod p) K a : K) := rfl
omit [CharP K p] [IsAlgClosed K] in
theorem projective_embedding_zero : embed2 (K := K) p ((0 : ZMod p) : OnePoint (ZMod p)) = (0 : K) := by
  rw [prime_field_projective_embedding_coe, map_zero]
omit [CharP K p] [IsAlgClosed K] in
theorem primeFieldProjectiveEmbedding_one : embed2 (K := K) p ((1 : ZMod p) : OnePoint (ZMod p)) = (1 : K) := by
  rw [prime_field_projective_embedding_coe, map_one]
omit [CharP K p] [IsAlgClosed K] in
theorem projective_embedding_infty : embed2 (K := K) p OnePoint.infty = OnePoint.infty := rfl

open Classical in
abbrev threeBranchMatrices (K : Type) [Field K] : Finset (OnePoint K) := {((0 : K) : OnePoint K), ((1 : K) : OnePoint K), .infty}

omit [CharP K p] [IsAlgClosed K] in
theorem standardTriple_eq_map : threeBranchMatrices K = (threeBranchMatrices (ZMod p)).map (embed2 p) := by
  classical
  ext v
  simp [threeBranchMatrices, projective_embedding_zero, primeFieldProjectiveEmbedding_one, projective_embedding_infty]

theorem card_prime_projective_line (K : Type) [Field K] : (threeBranchMatrices K).card = 3 := by
  classical
  exact Finset.card_eq_three.2 ⟨_, _, _, by simp, by simp, by simp, rfl⟩

theorem is_projective_triple_extension_smul_inv_pow {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (i : ℕ) :
    IsProjectiveTripleExtension p fun s => ((p : ℝ≥0) ^ i)⁻¹ • L s := by
  have hp : ((p : ℝ≥0) ^ i) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨fun s s' h => (hL.of_equiv2 s s' h).smul _, fun s => ?_⟩
  have h := supportFiberLimit_prime_smul p (fun v => ((p : ℝ≥0) ^ i)⁻¹ • L v) (embed2 p s) (threeBranchMatrices (ZMod p)) i
  simp only [smul_smul, mul_inv_cancel₀ hp, one_smul, (frobenius_fixes_prime_points p i s).1, ← standardTriple_eq_map] at h
  rw [← hL.hPreservesExtremal2 s, h, smul_smul, inv_mul_cancel₀ hp, one_smul]

omit [Algebra (ZMod p) K] in
theorem triple_indicator_step_one_eq_top {Λ : OnePoint K → M.Sub Unit} (h : Λ (0 : K) ⊔ Λ .infty = ⊤) (s : OnePoint K) :
    (supportFiberLimit p (threeBranchMatrices K) (fun v => Filtration2.indicator2 (Λ v)) s).step 1 = ⊤ := by
  classical
  let Λ' v := if v = ((1 : K) : OnePoint K) then ⊥ else Λ v
  have h0 : ((0 : K) : OnePoint K) ≠ ((1 : K) : OnePoint K) := by simp
  have h1 : ((1 : K) : OnePoint K) ≠ .infty := by simp
  have hEndpointsEq : Λ' (0 : K) = Λ (0 : K) ∧ Λ' .infty = Λ .infty :=
      ⟨by simp [Λ', h0], by simp [Λ', h1.symm]⟩
  have hle := supportFiberLimit_step_mono p (threeBranchMatrices K) (fun v => Filtration2.indicator2 (Λ' v)) (fun v => Filtration2.indicator2 (Λ v)) s
      (fun v _ a => by
    by_cases hWitness : v = ((1 : K) : OnePoint K) <;> simp only [Λ', hWitness, ↓reduceIte, Filtration2.step_indicator] <;>
      split_ifs <;> simp) 1
  rw [supportFiberLimit_subset_zero p _ s (N := {((0 : K) : OnePoint K), .infty})
      (by simp [threeBranchMatrices, Finset.insert_subset_iff])
    (fun v hWitness hv' =>
        by simp_all [threeBranchMatrices, Λ', Filtration2.indicator_bot]), supportFiberLimit_pair p _ s (by simp), Filtration2.box_step_eq_iSup_int] at hle
  refine eq_top_iff.2 (le_trans (le_iInf₂ fun c hc => ?_) hle)
  rw [← h, ← hEndpointsEq.1, ← hEndpointsEq.2]
  have hc1 : c ≤ 1 := le_of_lt hc
  refine sup_le (le_trans ?_ (le_iSup _ 1)) (le_trans ?_ (le_iSup _ (c - 1)))
  · norm_num [Filtration2.step_indicator, hc1]
  · norm_num [Filtration2.step_indicator, hc1]

variable (hM : M.mass2 = 1)
include hM

omit [Algebra (ZMod p) K] in
theorem lineFamily_triple_eq_translate (s : OnePoint K) :
    supportFiberLimit p (threeBranchMatrices K) (fun v => Filtration2.indicator2 (joinedRays M v)) s = (Filtration2.indicator2 (joinedRays M s)).translate2 1 := by
  have h0 : ((0 : K) : OnePoint K) ≠ .infty := by simp
  have top : joinedRays M (0 : K) ⊔ joinedRays M .infty = ⊤ := CompleteValuedLattice.eq_top_of_total_le (le_of_eq (by
    have := ValuedLattice.val_sup_add_val_inf2 (joinedRays M (0 : K)) (joinedRays M .infty)
    rw [lineFamily_inf_eq_bot h0, CompleteValuedLattice.val_bot, add_zero] at this
    rw [this]
    change (doubledModel M).mass2 = size2 (joinedRays M _) + size2 (joinedRays M _)
    rw [mass_doubled hM, dim_lineFamily hM, dim_lineFamily hM]
    norm_num))
  refine (Filtration2.eq_of_step_le_of_firstMoment_ge (fun a => ?_) (le_of_eq ?_)).symm
  · rw [Filtration2.step_translate, Filtration2.step_indicator]
    split_ifs with h1 h2
    · rw [← triple_indicator_step_one_eq_top p top s]
      exact (supportFiberLimit p _ _ s).anti (by linarith : a ≤ 1)
    · have := eval_le_supportFiberLimit_step p (threeBranchMatrices K) (joinedRays M) (X := diagonalPlane M) (fun v _ => le_rfl) s
      rw [card_prime_projective_line] at this
      exact le_trans this ((supportFiberLimit p _ _ s).anti (by norm_num; linarith))
    · exact bot_le
  · rw [firstMoment_supportFiberLimit, Filtration2.degree_translate, Filtration2.degree_indicator, Finset.sum_congr rfl fun v _ => Filtration2.degree_indicator _]
    change ∑ v ∈ threeBranchMatrices K, size2 (joinedRays M v) = size2 (joinedRays M s) + 1 * (doubledModel M).mass2
    simp [dim_lineFamily hM, mass_doubled hM]
    norm_num

omit hM in
def shiftOverlap (M : FiniteRankModel.{0} K) (s : OnePoint K) : TriBits (doubledModel M) := cellsFromWires (joinedRays M s)

omit [IsAlgClosed K] in
theorem opposite_centered_lines {s s' : OnePoint K} (h : s ≠ s') : Filtration2.IsOpposite (shiftOverlap M s) (shiftOverlap M s') :=
  opposite_centeredIndicators (L := UnitSubobject (doubledModel M)) (mass_doubled hM) (dim_lineFamily hM s) (dim_lineFamily hM s') (lineFamily_inf_eq_bot h)

theorem is_projective_triple_extension_base : IsProjectiveTripleExtension p (shiftOverlap M) := by
  refine ⟨fun s s' h => opposite_centered_lines hM ((embed2 p).injective.ne h), fun s => ?_⟩
  change supportFiberLimit p (threeBranchMatrices K) (fun v => (Filtration2.indicator2 (joinedRays M v)).translate2 (-(1 / 2))) _ = _
  rw [supportFiberLimit_translate, lineFamily_triple_eq_translate p hM, Filtration2.translate2_translate2, Finset.sum_const, card_prime_projective_line]
  simp only [shiftOverlap, cellsFromWires]
  norm_num

omit [IsAlgClosed K] in
theorem indep_map_centered_line_steps : Indep (Set.range ((doublingHom M).app Unit)) {U | ∃ s a, U = (shiftOverlap M s).step a} := by
  refine indep_doublingHom_of_invariant hM fun f U hU => ?_
  obtain ⟨s, a, rfl⟩ := hU
  rw [shiftOverlap, step_centeredIndicator]
  split_ifs
  · exact fun x _ => by simp
  · exact lineFamily_invariant_compLeft f s
  · exact fun x hx => by simp_all; exact funext fun _ => map_zero _

omit [IsAlgClosed K] in
theorem centered_lines_cancel_map (s s' : OnePoint K) (x : TriBits M) :
    Filtration2.CancelsOnSteps (shiftOverlap M s) (shiftOverlap M s') (mapFiltration (doublingHom M) dim_doublingHom x) := fun a => by
  have h t : val ((doublingHom M).app Unit (x.step a) ⊓ joinedRays M t) =
      val ((doublingHom M).app Unit (x.step a)) / 2 := by
    have := dim_inf_eq_mul_of_indep (S := (doublingHom M).app Unit (x.step a)) (T := joinedRays M t) (indep_map_centered_line_steps hM)
      ⟨_, rfl⟩ ⟨t, 1 / 2, by rw [shiftOverlap, step_centeredIndicator]; norm_num⟩
    rw [dim_lineFamily hM] at this
    change size2 _ = size2 _ / 2
    rw [this]
    ring
  exact cellSplit_of_half_intersections (h s) (h s')
end AuxiliaryTheory.PrimeCoordinates.BinaryValuation
