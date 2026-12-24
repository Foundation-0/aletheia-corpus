/- Reading edition
Defines when subspaces of two interval dimension models correspond through matching
realizations, proving closure under lattice operations and matrix maps and that
corresponding subspaces have equal relative dimension.
-/

module

public import P.Auxiliary.R.RankRealizationQuotientDimensionsPart2

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Congruence2
open SubmoduleModel.Sub RankRealization

variable {C R : Type} {r r' : TaggedMatrixRank C R} {ρ : RankRealization r} {ρ' : RankRealization r'} {k₀ : Tag R}
  {A B : ρ.Sub Unit} {A' B' : ρ'.Sub Unit} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def MutuallyComparable (k₀ : Tag R) (W : IntervalDimensionModel ρ.M A B) (W' : IntervalDimensionModel ρ'.M A' B') (ι : Type) [Fintype ι]
    (S : W.N.Sub ι) (S' : W'.N.Sub ι) : Prop :=
  ∃ X X', CorrespondingSubmodules ρ ρ' (fun _ : Unit => k₀) ι X X' ∧ (pow ι B ≤ X ∧ X ≤ pow ι A ∧ W.read ι X = S) ∧
    (pow ι B' ≤ X' ∧ X' ≤ pow ι A' ∧ W'.read ι X' = S')

theorem low_unit_eq2 (ρ : RankRealization r) (k₀ : Tag R) : ρ.low (fun _ : Unit => k₀) = ρ.K k₀ := by
  simp [RankRealization.low]

private theorem eq_pow_top_of_read_eq_top {M : StrictMeasuredSystem.{0} ℚ} {A B : M.toSubmoduleModel.Sub Unit} (W : IntervalDimensionModel M A B) (hBA : B ≤ A)
    {Z : M.toSubmoduleModel.Sub ι} (hB : pow ι B ≤ Z) (hA : Z ≤ pow ι A) (h : W.read ι Z = ⊤) : Z = pow ι A :=
  le_antisymm hA <| M.strict <| by
    rw [← W.rel_read_eq ι _ _ (SubmoduleModel.Sub.pow_mono hBA) le_rfl hB hA, W.read_upper_eq_top, h]
    exact W.N.rel_eq_zero_of_le le_rfl

variable {W : IntervalDimensionModel ρ.M A B} {W' : IntervalDimensionModel ρ'.M A' B'}

namespace MutuallyComparable

theorem mass_eq (hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C)
      (m : Matrix κ ι ℚ), r'.N b a m = r.N b a m) {S S' T T'} (h : MutuallyComparable k₀ W W' ι S S')
    (h₀ : MutuallyComparable k₀ W W' ι T T') : W'.N.rel S' T' = W.N.rel S T := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  rw [W.rel_read_eq _ _ _ hB hA hC hD, W'.rel_read_eq _ _ _ hB' hA' hC' hD',
    hX.rel_eq_of_mem_graphClosure (c := 1) (fun b a m => by rw [hN, one_mul]) hY, ENNReal.coe_one, one_mul]

theorem sup2 {S S' T T'} (h : MutuallyComparable k₀ W W' ι S S') (h₀ : MutuallyComparable k₀ W W' ι T T') :
    MutuallyComparable k₀ W W' ι (S ⊔ T) (S' ⊔ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.sup hY, ⟨le_sup_of_le_left hB, sup_le hA hD, W.read_binary_op _ _ _ hB hA hC hD⟩,
    le_sup_of_le_left hB', sup_le hA' hD', W'.read_binary_op _ _ _ hB' hA' hC' hD'⟩

theorem inf2 {S S' T T'} (h : MutuallyComparable k₀ W W' ι S S') (h₀ : MutuallyComparable k₀ W W' ι T T') :
    MutuallyComparable k₀ W W' ι (S ⊓ T) (S' ⊓ T') := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  obtain ⟨Y, Y', hY, ⟨hC, hD, rfl⟩, hC', hD', rfl⟩ := h₀
  exact ⟨_, _, hX.inf hY, ⟨le_inf hB hC, inf_le_of_left_le hA, W.read_inf_eq _ _ _ hB hA hC hD⟩,
    le_inf hB' hC', inf_le_of_left_le hA', W'.read_inf_eq _ _ _ hB' hA' hC' hD'⟩
end MutuallyComparable

structure SharedIntervalData (c₀ : Tag C) (k₀ : Tag R) (A B : ρ.Sub Unit) (A' B' : ρ'.Sub Unit) : Prop where
  hA : A = ρ.U c₀ ⊔ ρ.K k₀
  hB : B = ρ.K k₀
  hA' : A' = ρ'.U c₀ ⊔ ρ'.K k₀
  hB' : B' = ρ'.K k₀
  hN : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (b : κ → Tag R) (a : ι → Tag C) (m : Matrix κ ι ℚ),
    r'.N b a m = r.N b a m

namespace SharedIntervalData
variable {c₀ : Tag C} (L : SharedIntervalData c₀ k₀ A B A' B')
include L

theorem le : B ≤ A := by rw [L.hA, L.hB]; exact le_sup_right
theorem le' : B' ≤ A' := by rw [L.hA', L.hB']; exact le_sup_right

theorem map (t : Matrix κ ι ℚ) {S S'} (h : MutuallyComparable k₀ W W' ι S S') :
    MutuallyComparable k₀ W W' κ (S.map t) (S'.map t) := by
  obtain ⟨X, X', hX, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  have e := hX.map t
  rw [low_unit_eq2, low_unit_eq2, ← L.hB, ← L.hB'] at e
  exact ⟨_, _, e, ⟨le_sup_right, sup_le ((map_mono2 t hA).trans (map_pow_le t A))
    (SubmoduleModel.Sub.pow_mono L.le), W.read_map t X hB hA⟩, le_sup_right,
    sup_le ((map_mono2 t hA').trans (map_pow_le t A')) (SubmoduleModel.Sub.pow_mono L.le'),
    W'.read_map t X' hB' hA'⟩

theorem top_unit : MutuallyComparable k₀ W W' Unit ⊤ ⊤ := by
  have e := CorrespondingSubmodules.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => c₀)
    (Empty.elim : Empty → Tag R) (1 : Matrix Unit Unit ℚ) 0
    (1 : Matrix Unit Unit ℚ)
  simp only [cutOut_of_isEmpty, inf_top_eq, span_one, Function.comp_def, one_eq_pow, pow_unit,
    SubmoduleModel.Sub.map_one2, low_unit_eq2] at e
  rw [← L.hA, ← L.hA'] at e
  have h := W.read_upper_eq_top Unit
  have h' := W'.read_upper_eq_top Unit
  refine ⟨_, _, e, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> simp_all only [pow_unit, L.le, L.le', le_rfl]

theorem map_const_bot (ι : Type) [Fintype ι] : MutuallyComparable k₀ W W' ι ⊥ ⊥ := by
  simpa only [map_zero2] using L.map (0 : Matrix ι Unit ℚ) L.top_unit

theorem finset_sup3 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, MutuallyComparable k₀ W W' ι (S j) (S' j)) : MutuallyComparable k₀ W W' ι (s.sup S) (s.sup S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.map_const_bot ι
  | insert j s _ ih => rw [Finset.sup_insert, Finset.sup_insert]; exact (h j).sup2 ih

theorem span2 (q : Matrix μ ι ℚ) {U : ι → W.N.Sub Unit} {U' : ι → W'.N.Sub Unit}
    (h : ∀ i, MutuallyComparable k₀ W W' Unit (U i) (U' i)) : MutuallyComparable k₀ W W' μ (span2 q U) (span2 q U') :=
  L.finset_sup3 _ fun i => L.map _ (h i)

theorem top (ι : Type) [Fintype ι] : MutuallyComparable k₀ W W' ι ⊤ ⊤ := by
  classical
  simpa only [span_one, one_eq_pow, pow_top] using L.span2 (1 : Matrix ι ι ℚ) fun _ => L.top_unit

theorem comap2 (t : Matrix κ ι ℚ) {T T'} (h : MutuallyComparable k₀ W W' κ T T') :
    MutuallyComparable k₀ W W' ι (T.comap2 t) (T'.comap2 t) := by
  obtain ⟨Z, Z', hTopPairCondition, ⟨hTopFirstCondition, hTopSecondCondition, hFirst⟩, hTopBound, hTopEstimate, hTopConclusion⟩ := L.top ι
  obtain rfl := eq_pow_top_of_read_eq_top W L.le hTopFirstCondition hTopSecondCondition hFirst
  obtain rfl := eq_pow_top_of_read_eq_top W' L.le' hTopBound hTopEstimate hTopConclusion
  obtain ⟨Y, Y', hY, ⟨hB, hA, rfl⟩, hB', hA', rfl⟩ := h
  exact ⟨_, _, hTopPairCondition.comap t hY, ⟨le_inf hTopFirstCondition (map_le_iff_le_comap3.1 ((map_pow_le t B).trans hB)),
    inf_le_left, W.read_comap t Y hB hA⟩, le_inf hTopBound (map_le_iff_le_comap3.1
    ((map_pow_le t B').trans hB')), inf_le_left, W'.read_comap t Y' hB' hA'⟩

theorem finset_inf2 {J : Type} (s : Finset J) {S : J → W.N.Sub ι} {S' : J → W'.N.Sub ι}
    (h : ∀ j, MutuallyComparable k₀ W W' ι (S j) (S' j)) : MutuallyComparable k₀ W W' ι (s.inf S) (s.inf S') := by
  classical
  induction s using Finset.induction_on with
  | empty => exact L.top ι
  | insert j s _ ih => rw [Finset.inf_insert, Finset.inf_insert]; exact (h j).inf2 ih

theorem mutuallyComparable_matrixComapInf (p : Matrix κ μ ℚ) {K : κ → W.N.Sub Unit} {K' : κ → W'.N.Sub Unit}
    (h : ∀ k, MutuallyComparable k₀ W W' Unit (K k) (K' k)) : MutuallyComparable k₀ W W' μ (matrixComapInf p K) (matrixComapInf p K') :=
  L.finset_inf2 _ fun k => L.comap2 _ (h k)

theorem vectorTimesRow {S S' T T'} (hS : MutuallyComparable k₀ W W' ι S S') (hT : MutuallyComparable k₀ W W' κ T T') :
    MutuallyComparable k₀ W W' (ι × κ) (S.vectorTimesRow T) (S'.vectorTimesRow T') := by
  rw [product_eq_left_inf_right, product_eq_left_inf_right]
  exact (L.finset_inf2 _ fun _ => L.comap2 _ hS).inf2 (L.finset_inf2 _ fun _ => L.comap2 _ hT)

theorem mass_eq {S S'} (h : MutuallyComparable k₀ W W' ι S S') : FiniteRankModel.size2 S = FiniteRankModel.size2 S' := by
  rw [FiniteRankModel.size2, FiniteRankModel.size2, MutuallyComparable.mass_eq L.hN h (L.map_const_bot ι)]

theorem exists_generated_comparable {𝒰 : Set (W.N.Sub Unit)} {Q : W'.N.Sub Unit → Prop} (ht : Q ⊤) (hb : Q ⊥)
    (h𝒰 : ∀ U ∈ 𝒰, ∃ U', MutuallyComparable k₀ W W' Unit U U' ∧ Q U') {S : W.N.Sub ι} (hS : BasicGenerated 𝒰 ι S) :
    ∃ S', MutuallyComparable k₀ W W' ι S S' ∧ ∃ (κ : Type) (_ : Fintype κ) (U' : κ → W'.N.Sub Unit),
      (∀ k, Q (U' k)) ∧ ((∃ q, S' = PlanarValuation.span2 q U') ∨ ∃ p, S' = PlanarValuation.matrixComapInf p U') := by
  obtain ⟨κ, _, U, hU, hS⟩ := basic_generated_sum_or_preimage hS
  have hExistsRelatedU : ∀ k, ∃ U', MutuallyComparable k₀ W W' Unit (U k) U' ∧ Q U' := fun k => by
    rcases hU k with h | h | h
    exacts [h𝒰 _ h, ⟨⊤, by rw [h]; exact L.top_unit, ht⟩, ⟨⊥, by rw [h]; exact L.map_const_bot Unit, hb⟩]
  choose U' hU' hQ using hExistsRelatedU
  rcases hS with ⟨q, rfl⟩ | ⟨p, rfl⟩
  exacts [⟨_, L.span2 q hU', κ, _, U', hQ, .inl ⟨q, rfl⟩⟩,
    ⟨_, L.mutuallyComparable_matrixComapInf p hU', κ, _, U', hQ, .inr ⟨p, rfl⟩⟩]
end SharedIntervalData

theorem K_le_cut_out_le_sup (ρ : RankRealization r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ) :
    ρ.K k₀ ≤ ρ.cut2 k₀ γ c b ∧ ρ.cut2 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  have h := isGLB_ray_cut ρ k₀ γ c b
  refine ⟨h.2 ?_, h.1 ⟨0, le_rfl, by simp⟩⟩
  rintro _ ⟨y, -, rfl⟩
  exact le_sup_right

theorem SharedIntervalData.cut2 {γ : ℝ → C} {c : ℝ} (L : SharedIntervalData ⟨γ 0, c⟩ k₀ A B A' B') (b : ℝ) :
    MutuallyComparable k₀ W W' Unit (W.read Unit (ρ.cut2 k₀ γ c b)) (W'.read Unit (ρ'.cut2 k₀ γ c b)) := by
  have h := K_le_cut_out_le_sup ρ k₀ γ c b
  have h' := K_le_cut_out_le_sup ρ' k₀ γ c b
  refine ⟨_, _, ray_cuts_correspond ρ ρ' k₀ γ c b, ⟨?_, ?_, rfl⟩, ?_, ?_, rfl⟩ <;>
    simp only [pow_unit, L.hA, L.hB, L.hA', L.hB', h.1, h.2, h'.1, h'.2]

end AuxiliaryTheory.PlanarValuation.Congruence2
