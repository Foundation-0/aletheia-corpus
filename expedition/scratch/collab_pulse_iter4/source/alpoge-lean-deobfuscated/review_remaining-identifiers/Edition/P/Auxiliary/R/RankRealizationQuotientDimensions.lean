/- Reading edition
Relates a rank realization to dimensions of quotient subspaces, proving lattice inclusions
and identities so that dimensions of read-off column and row subspaces recover prescribed
rank values.
-/

module

public import P.Auxiliary.C.ColumnSumRowPreimageLatticeAlgebra
public import P.Auxiliary.T.TaggedMatrixRankRealizations

@[expose] public section

open Finset (univ mem_univ)
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.Congruence2
open SubmoduleModel.Sub

variable {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype κ] in
private theorem mem_of_mem_pow {M : SubmoduleModel.{0} ℚ} {X : M.Sub Unit} {x : μ → M.W} (hx : x ∈ (pow μ X).1)
    (p : Matrix κ μ ℚ) (k : κ) : (fun _ => act2 _ p x k) ∈ X.1 :=
  le_iff_pointwise.1 ((map_pow_le (Matrix.of fun (_ : Unit) m => p k m) X).trans (pow_unit X).le)
    (mem_map2.2 ⟨x, hx, funext fun _ => by simp [arithmeticAction_apply]⟩)

private theorem pow_le_cut_sup_right {M : SubmoduleModel.{0} ℚ} (p : Matrix κ μ ℚ) (K : κ → M.Sub Unit)
    (X : M.Sub Unit) : pow μ X ≤ matrixComapInf p fun k => K k ⊔ X :=
  le_iff_pointwise.2 fun _ hx => mem_product_iff.2 fun k => le_iff_pointwise.1 le_sup_right (mem_of_mem_pow hx p k)

section IntervalModel3
variable {M : StrictMeasuredSystem.{0} ℚ} {A B : M.toSubmoduleModel.Sub Unit} (W : IntervalDimensionModel M A B) (hBA : B ≤ A)
include hBA

theorem dim_read_eq_rel {S : M.toSubmoduleModel.Sub μ} (hB : pow μ B ≤ S) (hA : S ≤ pow μ A) :
    FiniteRankModel.size2 (W.read μ S) = (M.rel S (pow μ B)).toReal := by
  rw [FiniteRankModel.size2, ← W.read_lower_eq_bot μ, W.rel_read_eq μ _ _ hB hA le_rfl (SubmoduleModel.Sub.pow_mono hBA)]

theorem read_sigma_sup (q : Matrix μ ι ℚ) {U : ι → M.toSubmoduleModel.Sub Unit} (hU : ∀ i, U i ≤ A) :
    W.read μ (span2 q U ⊔ pow μ B) = span2 q fun i => W.read Unit (U i ⊔ B) := by
  classical
  have hV i : U i ⊔ B ≤ A := sup_le (hU i) hBA
  have hc (i : ι) : mapVector (fun m => q m i) (U i ⊔ B) ⊔ pow μ B ≤ pow μ A :=
    sup_le ((mapVector_le_pow _ _).trans (SubmoduleModel.Sub.pow_mono (hV i))) (SubmoduleModel.Sub.pow_mono hBA)
  have key (s : Finset ι) :
      W.read μ ((s.sup fun i => mapVector (fun m => q m i) (U i ⊔ B)) ⊔ pow μ B) =
      s.sup fun i => mapVector (fun m => q m i) (W.read Unit (U i ⊔ B)) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sup_empty, bot_sup_eq]; exact W.read_lower_eq_bot μ
    | insert j s _ ih =>
      rw [Finset.sup_insert, Finset.sup_insert, sup_sup_distrib_right, W.read_binary_op μ _ _ le_sup_right
        (hc j) le_sup_right (sup_le (Finset.sup_le fun i _ => le_sup_left.trans (hc i))
        (SubmoduleModel.Sub.pow_mono hBA)), ih]
      exact congrArg (· ⊔ _) (W.read_map _ (U j ⊔ B) ((pow_unit B).trans_le le_sup_right)
        ((hV j).trans_eq (pow_unit A).symm))
  refine Eq.trans (congrArg _ (le_antisymm (sup_le_sup_right (column_sum_le fun i => ?_) _)
    (sup_le (column_sum_le fun i => ?_) le_sup_right))) (key univ)
  · exact (vectorImage_mono _ le_sup_left).trans (mapVector_le_sigma q (fun i => U i ⊔ B) i)
  · rw [mapVector_sup]
    exact sup_le ((mapVector_le_sigma q U i).trans le_sup_left) ((mapVector_le_pow _ _).trans le_sup_right)

theorem read_inf_jump (p : Matrix κ μ ℚ) {K : κ → M.toSubmoduleModel.Sub Unit} (hB : ∀ k, B ≤ K k)
    (hA : ∀ k, K k ≤ A) : W.read μ (pow μ A ⊓ matrixComapInf p K) = matrixComapInf p fun k => W.read Unit (K k) := by
  classical
  have hSubPow := SubmoduleModel.Sub.pow_mono (ι := μ) hBA
  have hr k : pow μ B ≤ (K k).comap2 fun _ m => p k m :=
    map_le_iff_le_comap3.1 ((map_pow_le _ B).trans ((pow_unit B).trans_le (hB k)))
  suffices ∀ s : Finset κ, W.read μ (pow μ A ⊓ s.inf fun k => (K k).comap2 fun _ m => p k m) =
      s.inf fun k => (W.read Unit (K k)).comap2 fun _ m => p k m from this univ
  intro s
  induction s using Finset.induction_on with
  | empty => rw [Finset.inf_empty, inf_top_eq]; exact W.read_upper_eq_top μ
  | insert j s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, inf_inf_distrib_left, W.read_inf_eq μ _ _
      (le_inf hSubPow (hr j)) inf_le_left (le_inf hSubPow (Finset.le_inf fun k _ => hr k)) inf_le_left,
      ih, W.read_comap (fun _ m => p j m) (K j) ((pow_unit B).trans_le (hB j))
        ((hA j).trans_eq (pow_unit A).symm)]
end IntervalModel3

def level2 {C ι : Type} (h : ℝ) (a : ι → C) : ι → Tag C := fun i => ⟨a i, h⟩

section RelationData
variable {C R : Type} {r : TaggedMatrixRank C R} (ρ : RankRealization r) {c₀ : C} {r₀ : R}

theorem col_dominated_refl (u : C) : r.ColumnDominatedBy u u := fun _ _ _ _ => le_rfl
theorem row_dominated_refl (τ : R) : r.RowDominatedBy τ τ := fun _ _ _ _ => le_rfl

theorem rel_column_span_pow_eq_rank [DecidableEq μ] (a : ι → Tag C) (k₀ : Tag R) (q : Matrix μ ι ℚ) :
    ρ.M.rel (span2 q (ρ.U ∘ a)) (pow μ (ρ.K k₀)) = r.N (fun _ => k₀) a q := by
  have h := ρ.rel_eq a (fun _ : μ => k₀) 1 q
  rw [Matrix.one_mul] at h
  rw [← one_eq_pow]
  exact h

theorem coordinate_le_high (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)

theorem low_le (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem U_le_base_sup_K_of_col_dominated {u : C} (h : r.ColumnDominatedBy u c₀) (c : ℝ) (k₀ : Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨c₀, c⟩ ⊔ ρ.K k₀ :=
  (ρ.U_le_sup_low_of_col_relation h c fun _ : Unit => k₀).trans (sup_le_sup_left (low_le ρ _ ()) _)

theorem arith_action_mem_high (a : ι → Tag C) (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ) (k : κ) {x}
    (hx : x ∈ (span2 q (ρ.U ∘ a)).1) : (fun _ => act2 _ p x k) ∈ (ρ.high a).1 :=
  mem_of_mem_pow (le_iff_pointwise.1 (sigma_le_pow q (coordinate_le_high ρ a)) hx) p k

variable {a : ι → C} {b : κ → R} (ha : ∀ i, r.ColumnDominatedBy (a i) c₀) (hb : ∀ k, r.RowDominatedBy (b k) r₀)
  (q : Matrix μ ι ℚ) (p : Matrix κ μ ℚ)

include hb in
theorem sigma_inf_le_jump :
    span2 q (ρ.U ∘ level2 0 a) ⊓ pow μ (ρ.K ⟨r₀, 0⟩) ≤ matrixComapInf p (ρ.K ∘ level2 0 b) :=
  le_iff_pointwise.2 fun _ hx => mem_product_iff.2 fun k => le_iff_pointwise.1 (ρ.K_inf_high_le_of_row_relation (hb k) 0 (level2 0 a))
    ⟨mem_of_mem_pow hx.2 p k, arith_action_mem_high ρ _ q p k hx.1⟩

include hb in
theorem rank_mul_add_rel_eq [DecidableEq μ] :
    r.N (level2 0 b) (level2 0 a) (p * q) +
      ρ.M.rel (span2 q (ρ.U ∘ level2 0 a) ⊓ matrixComapInf p (ρ.K ∘ level2 0 b)) (pow μ (ρ.K ⟨r₀, 0⟩)) =
      r.N (level2 0 fun _ => r₀) (level2 0 a) q := by
  have h := ρ.M.rel_add (le_inf inf_le_left (sigma_inf_le_jump ρ (a := a) hb q p)) inf_le_left
  rw [ρ.M.rel_refl, ρ.M.rel_refl, rel_column_span_pow_eq_rank ρ, ρ.rel_eq,
    ρ.M.rel_eq_of_inf_eq (B' := pow μ (ρ.K ⟨r₀, 0⟩)) (inf_congr_left
    (inf_le_inf_right _ inf_le_left) (inf_le_right.trans inf_le_right))] at h
  exact h.symm

include ha hb in
theorem sigma_sup_inf_jump_eq :
    (span2 q (ρ.U ∘ level2 0 a) ⊔ pow μ (ρ.K ⟨r₀, 0⟩)) ⊓
        matrixComapInf p (fun k => ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) =
      span2 q (ρ.U ∘ level2 0 a) ⊓ matrixComapInf p (ρ.K ∘ level2 0 b) ⊔ pow μ (ρ.K ⟨r₀, 0⟩) := by
  rw [sup_comm, sup_inf_assoc_of_le _ (pow_le_cut_sup_right p _ _), sup_comm]
  congr 1
  refine le_antisymm (le_inf inf_le_left (le_iff_pointwise.2 fun x hx => mem_product_iff.2 fun k => ?_))
    (le_inf inf_le_left (le_iff_pointwise.2 fun x hx => mem_product_iff.2 fun k => ?_))
  · let a' : Option ι → Tag C := fun o => o.elim ⟨c₀, 0⟩ (level2 0 a)
    have hk := mem_product_iff.1 hx.2 k
    rw [val_sup] at hk
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hk
    have hz' : z ∈ (ρ.high a').1 := by
      rw [← add_sub_cancel_left u z, e]
      exact sub_mem (le_iff_pointwise.1 (Finset.sup_le fun i _ => coordinate_le_high ρ a' (some i) :
        ρ.high (level2 0 a) ≤ _) (arith_action_mem_high ρ _ q p k hx.1)) (le_iff_pointwise.1 (coordinate_le_high ρ a' none) hu.1)
    rw [← e]
    exact add_mem hu.2 (le_iff_pointwise.1 (ρ.K_inf_high_le_of_row_relation (hb k) 0 a') ⟨hz, hz'⟩)
  · let b' : Bool → Tag R := fun t => cond t ⟨b k, 0⟩ ⟨r₀, 0⟩
    have hy := le_iff_pointwise.1 (Finset.sup_le fun i _ => ρ.U_le_sup_low_of_col_relation (ha i) 0 b' :
      ρ.high (level2 0 a) ≤ _) (arith_action_mem_high ρ _ q p k hx.1)
    rw [val_sup] at hy
    obtain ⟨u, hu, z, hz, e⟩ := Submodule.mem_sup.1 hy
    rw [val_sup, ← e]
    refine Submodule.add_mem_sup ⟨hu, ?_⟩ (le_iff_pointwise.1 (low_le ρ b' false) hz)
    rw [← add_sub_cancel_right u z, e]
    exact sub_mem (mem_product_iff.1 hx.2 k) (le_iff_pointwise.1 (low_le ρ b' true) hz)

abbrev UnitIntervalModel (c₀ : C) (r₀ : R) := IntervalDimensionModel ρ.M (ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (ρ.K ⟨r₀, 0⟩)

variable {ρ} (W : UnitIntervalModel ρ c₀ r₀)

def columnRead (u : C) : W.N.Sub Unit := W.read Unit (ρ.U ⟨u, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)
def rowRead (τ : R) : W.N.Sub Unit := W.read Unit (ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨τ, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩)

theorem col_read_base_eq_top : columnRead W c₀ = ⊤ := by rw [columnRead, ← W.read_upper_eq_top Unit, pow_unit]

theorem row_read_base_eq_bot : rowRead W r₀ = ⊥ := by
  rw [rowRead, sup_eq_right.2 (inf_le_right (a := ρ.U ⟨c₀, 0⟩)), ← W.read_lower_eq_bot Unit, pow_unit]

include ha hb in
theorem dim_sigma_inf_jump_eq_rank :
    FiniteRankModel.size2 (M := W.N) (span2 q (fun i => columnRead W (a i)) ⊓ matrixComapInf p fun k => rowRead W (b k)) =
      r.N (level2 0 fun _ => r₀) (level2 0 a) q - r.N (level2 0 b) (level2 0 a) (p * q) := by
  classical
  have hU i : (ρ.U ∘ level2 0 a) i ≤ ρ.U ⟨c₀, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩ := U_le_base_sup_K_of_col_dominated ρ (ha i) 0 _
  have hP := SubmoduleModel.Sub.pow_mono (ι := μ) (le_sup_right : ρ.K ⟨r₀, 0⟩ ≤ ρ.U ⟨c₀, 0⟩ ⊔ _)
  have hC := sup_le (sigma_le_pow q hU) hP
  have e := rank_mul_add_rel_eq ρ (a := a) hb q p
  have hSummandNeTop := ne_top_of_le_ne_top ENNReal.coe_ne_top (le_add_self.trans_eq e)
  rw [show (span2 q fun i => columnRead W (a i)) = _ from (read_sigma_sup W le_sup_right q hU).symm,
    show (matrixComapInf p fun k => rowRead W (b k)) = _ from (read_inf_jump W le_sup_right p (K := fun k =>
      ρ.U ⟨c₀, 0⟩ ⊓ ρ.K ⟨b k, 0⟩ ⊔ ρ.K ⟨r₀, 0⟩) (fun _ => le_sup_right)
      fun _ => sup_le_sup_right inf_le_left _).symm,
    ← W.read_inf_eq μ _ _ le_sup_right hC (le_inf hP (pow_le_cut_sup_right p _ _)) inf_le_left, ← inf_assoc,
    inf_eq_left.2 hC, sigma_sup_inf_jump_eq ρ ha hb q p,
    dim_read_eq_rel W le_sup_right le_sup_right (sup_le (inf_le_left.trans (sigma_le_pow q hU)) hP),
    ρ.M.rel_sup_left]
  have h := congrArg ENNReal.toReal e
  rw [ENNReal.toReal_add ENNReal.coe_ne_top hSummandNeTop, ENNReal.coe_toReal, ENNReal.coe_toReal] at h
  linarith

include ha in
theorem dim_sigma_col_read_eq_rank :
    FiniteRankModel.size2 (M := W.N) (span2 q fun i => columnRead W (a i)) = r.N (level2 0 fun _ => r₀) (level2 0 a) q := by
  have h := dim_sigma_inf_jump_eq_rank (b := Empty.elim) (hb := fun k => k.elim) (p := 0) (W := W) ha q
  rwa [cutOut_of_isEmpty, inf_top_eq, Matrix.zero_mul, r.zero, NNReal.coe_zero, sub_zero] at h

include hb in
theorem dim_jump_row_read_eq_rank [DecidableEq μ] : FiniteRankModel.size2 (M := W.N) (matrixComapInf p fun k => rowRead W (b k)) =
    r.N (level2 0 fun _ => r₀) (level2 0 fun _ => c₀) (1 : Matrix μ μ ℚ) -
      r.N (level2 0 b) (level2 0 fun _ => c₀) p := by
  have h := dim_sigma_inf_jump_eq_rank (a := fun _ : μ => c₀) (ha := fun _ => col_dominated_refl c₀) (hb := hb)
    (q := 1) (p := p) (W := W)
  rwa [col_read_base_eq_top, span_one, one_eq_pow, Congruence2.pow_top, top_inf_eq, Matrix.mul_one] at h
end RelationData

end AuxiliaryTheory.PlanarValuation.Congruence2
