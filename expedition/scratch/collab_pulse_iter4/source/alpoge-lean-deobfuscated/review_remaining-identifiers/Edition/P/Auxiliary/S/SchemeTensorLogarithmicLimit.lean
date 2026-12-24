/- Reading edition
The limit rank is invariant under local renaming on positively adapted data. For positively
homogeneous F, locally standard schemes with nonempty rows, and L > 0, weighted value minus L
times the log balanced-word count tends along the hyperfilter to L log(schemeValue r s (1/L)).
-/

module

public import P.Auxiliary.P.PartitionPathApproximationsAndRankLimits
public import P.Auxiliary.S.SchemeTensorsAndDimensionLimits
import P.Auxiliary.Q.QuantilePairingsForPartitionPathSums
import P.Auxiliary.B.BreakpointSetsAndCanonicalConfigs
import P.Auxiliary.P.PartitionPathMoveInvariance
import P.Auxiliary.S.SchemeAndMatrixTensorComparison

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation

private theorem eventually_adapted_family {ι : Type} [Finite ι] {x : ι → PartitionPath BinaryIndex} (hx : ∀ i, (x i).IsPosAdapted) :
    ∀ᶠ I in atTop, ∀ i, IsAdmissible I (x i) :=
  eventually_all.2 fun i => let ⟨J, hAdaptedJ⟩ := (hx i).1
    (eventually_ge_atTop J).mono fun _ hI => IsAdmissible.mono ⟨hx i, hAdaptedJ⟩ hI

variable {F : Flat} {r : TaggedMatrixRank (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} (h : IsLimitRelation F r)
include h

theorem IsLimitRelation.move {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag (PartitionPath BinaryIndex)) (a : ι →
    Tag (PartitionPath BinaryIndex))
    (m : Matrix κ ι ℚ) (g : Equiv.Perm (Config BinaryIndex)) (hb : ∀ k, (b k).c.IsPosAdapted) (ha : ∀ i, (a i).c.IsPosAdapted)
    (hg : IsLocalRenaming g) :
    r.N (Tag.map (PartitionPath.move g) ∘ b) (Tag.map (PartitionPath.move g) ∘ a) m = r.N b a m := by
  obtain ⟨J, hRenamingJ⟩ := hg
  obtain ⟨I, hI, hb, ha⟩ := ((eventually_ge_atTop J).and ((eventually_adapted_family hb).and (eventually_adapted_family ha))).exists
  have hg := renaming_mono hRenamingJ hI
  refine NNReal.coe_injective (tendsto_nhds_unique (h I _ _ m (fun k => (hb k).move hg) fun i => (ha i).move hg)
    ((h I b a m hb ha).congr fun j => ?_))
  obtain ⟨e, he⟩ := exists_word_equiv_of_renaming hg j
  refine Eq.trans ?_ (ex_matrix_pair_comap_equiv F e ..)
  exact le_antisymm
    ((matrix_pair_mono (fun _ => (SchemeMatrixComparison.comap_move_eqv he _).2.up le_rfl) (fun _ =>
        (SchemeMatrixComparison.comap_move_eqv he _).2.up le_rfl) m).ex_le F
      one_pos)
    ((matrix_pair_mono (fun _ => (SchemeMatrixComparison.comap_move_eqv he _).1.up le_rfl) (fun _ =>
        (SchemeMatrixComparison.comap_move_eqv he _).1.up le_rfl) m).ex_le F
      one_pos)

private theorem IsLimitRelation.one_top_scaled_path_pos {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex}
    (hx : IsAdmissible I x) (y : ℝ≥0) (β : ℝ) :
    0 < r.one2 ⟨PartitionPath.zeroPath, 0⟩ ⟨scaleOrTop x y, β⟩ := by
  obtain ⟨q, ξ, r', hr', -, hN⟩ := h.gaussianRealizable_quantileInner_of_comparable I (fun _ => x) (fun _ => hx.1) hx.comparable_self
  have h₁ := hN (fun _ : Unit => (true, 0, 0)) (fun _ : Unit => (true, y, β)) 1
  have h₂ := hr'.tagHomogeneous.col (fun _ : Unit => ⟨((0 : ℝ≥0) : ℝ) • ξ true, 0⟩) (fun _ : Unit => ⟨(y : ℝ) • ξ true, 0⟩) 1 β
  have h₃ := hr'.pair ((y : ℝ) • ξ true) (((0 : ℝ≥0) : ℝ) • ξ true)
  have h₀ : scaleOrTop x ((0 : ℝ≥0) : ℝ) = PartitionPath.zeroPath := ite_eq_left le_rfl
  simp only [Function.comp_def, Tag.up, zero_add] at h₂
  rw [OrderedMatrixRank.one2, ← h₀, h₁, h₂]
  exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_eq h₃.symm)

private theorem IsLimitRelation.scheme_evaluation_pos {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    {s : PathScheme BinaryIndex ρ κ} {I : Finset BinaryIndex} (hs : s.IsStandard (IsAdmissible I)) {a : ℝ} (ha :
        0 ≤ a) : 0 < schemeValue r s a := by
  classical
  obtain ⟨k⟩ := ‹Nonempty ρ›
  obtain ⟨i, hi⟩ := hs.2 k
  let p : Matrix Unit ρ ℚ := .of fun _ k' => if k' = k then 1 else 0
  let q : Matrix κ Unit ℚ := .of fun i' _ => if i' = i then 1 else 0
  let v : Matrix ρ κ ℚ := s.v.map (↑)
  have e : (1 : Matrix Unit Unit ℚ) = (p * v : Matrix Unit κ ℚ) * q := by
    ext
    simp [p, q, v, Matrix.mul_apply, hi]
  refine (h.one_top_scaled_path_pos (hs.1 i) ⟨a, ha⟩ (a * s.β i)).trans_le ?_
  rw [OrderedMatrixRank.one2, e]
  refine NNReal.coe_le_coe.2 ((r.col _ (fun i => ⟨scaleOrTop (s.x i) a, a * s.β i⟩) _ _ q fun i' _ hq => ?_).trans
    (r.row _ _ _ _ p fun _ _ _ => le_rfl))
  obtain rfl : i' = i := (ite_ne_right_iff.1 hq).1
  exact le_rfl

theorem IsLimitRelation.schemeTensor (hF : F.PositivelyHomogeneous) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Nonempty ρ] [Fintype κ]
    (s : PathScheme BinaryIndex ρ κ) (I : Finset BinaryIndex) (E : Finset ℝ) (hs : s.IsStandard (Local2 I E)) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun j => (ofFlat F.toTensorValuation (schemeLabels E j L)).weightedValue (schemeTensor s I E j)
        (schemeWeights s I E j) - L * logBalancedWordCount I j) hyperUltrafilter
      (𝓝 (L * Real.log (schemeValue r s (1 / L)))) := by
  have hon (i) : IsAdmissible I (s.x i) := ⟨(hs.1 i).1, (hs.1 i).2.1⟩
  have hpos := h.scheme_evaluation_pos ⟨hon, hs.2⟩ (one_div_pos.2 hL).le
  have hE : ∀ e ∈ E, 0 < e := (hs.1 (hs.2 (Classical.arbitrary ρ)).choose).2.2.1
  have hP : Tendsto (fun j => (SchemeMatrixComparison.matrixExpression s I j L fun i =>
      minimalBreakpoints (s.x i)).ex F L) hyperUltrafilter (𝓝 (schemeValue r s (1 / L))) :=
    (h I (fun _ : ρ => ⟨PartitionPath.zeroPath, 0⟩) (fun i => ⟨scaleOrTop (s.x i) (1 / L), 1 / L * s.β i⟩) _ (fun _ =>
        admissible_zeroPath I)
      fun i => (hon i).scaleOrTop _).congr fun j => (SchemeMatrixComparison.matrix_ex_eq_unit_scale I j F hL hF fun i => (hon i).1.1).symm
  have hR : Tendsto (fun j => (∑ e ∈ E, e) * dyadicScale j) hyperUltrafilter (𝓝 0) := by
    simpa using (Transfer2.tendsto_dyadicScale_zero.const_mul (∑ e ∈ E, e)).mono_left Nat.hyperfilter_le_atTop
  have hProd := hP.mul ((hR.mul_const (7 * (Real.log (Fintype.card κ) + Real.log (Fintype.card ρ)) +
    Real.pi * Real.log (Fintype.card κ))).div_const L).rexp
  rw [zero_mul, zero_div, Real.exp_zero, mul_one] at hProd
  have hW : Tendsto (fun j => (SchemeMatrixComparison.schemeExpression s I E j L).ex F L) hyperUltrafilter (𝓝
      (schemeValue r s (1 / L))) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hP hProd (fun j =>
        SchemeMatrixComparison.matrix_ex_le_scheme_ex I j F hL fun i => (hs.1 i).2.2)
      fun j => SchemeMatrixComparison.scheme_ex_le_matrix_ex_mul_exp I j F hL (fun i => (hon i).1.1) hE
        (mul_nonneg (sum_nonneg fun e he => (hE e he).le) (Transfer2.dyadicScale_pos j).le) fun e he =>
        mul_le_mul_of_nonneg_right (single_le_sum (fun e he => (hE e he).le) he) (Transfer2.dyadicScale_pos j).le
  refine ((hW.log hpos.ne').const_mul L).congr' ?_
  filter_upwards [hW.eventually_const_lt hpos] with j hj
  rw [WeightedTensor.ex_eq_exp_of_ne_zero F L fun h0 => hj.ne' (WeightedTensor.ex_eq_zero_of_eq_zero F L h0),
      Real.log_exp, mul_div_cancel₀ _ hL.ne']
  rfl

end AuxiliaryTheory.PlanarValuation
