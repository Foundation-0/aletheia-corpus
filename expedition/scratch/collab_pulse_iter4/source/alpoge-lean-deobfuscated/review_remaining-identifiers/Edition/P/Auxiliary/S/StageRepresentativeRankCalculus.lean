/- Reading edition
Defines stage representatives as ultrafilter families of generated subspaces with
polynomially bounded size and exponentially bounded matrices, orders them by bounded
comparisons, and combines shift and rank-functional estimates into a rank calculus
structure.
-/

module

public import P.Auxiliary.R.RationalVolumeComparisonEstimates
public import P.Auxiliary.S.ShiftDataRealizationExists
public import P.Auxiliary.U.UltrafilterScaleAndExponentialBounds
import P.Auxiliary.A.AugmentedMatrixFamilyReductions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem scaleFactor_pos (u ϑ : ℝ) : 0 < rationalExp u ϑ :=
  ConeMatrices.rational_exp_pos u ϑ
theorem abs_log_scaleFactor_sub_le {u : ℝ} (hu : 0 ≤ u) (ϑ : ℝ) : |Real.log (rationalExp u ϑ) - ϑ * u| ≤ Real.log 2 :=
  ConeMatrices.abs_log_rational_exp_sub_le hu ϑ
structure StageRepresentative (A : ArithmeticModel) (σ : UltrafilterScale) where
  m : ℕ → ℕ
  S : ∀ J, A.M.Sub (Fin (m J))
  t : ∀ J, Matrix Unit (Fin (m J)) ℚ
  word : ∀ J, A.Generated (S J)
  rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J
  norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (t J) (Real.exp (c * σ.u J))

namespace StageRepresentative
open ArithmeticModel ConeMatrices
variable {A : ArithmeticModel} {σ : UltrafilterScale}

def Le (l' l : StageRepresentative A σ) : Prop := ∃ g : ∀ J, Matrix (Fin (l.m J)) (Fin (l'.m J)) ℚ,
  (∀ ε > 0, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (g J) (Real.exp (ε * σ.u J))) ∧
  ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l'.S J).map (g J) : A.M.Sub _) ≤ l.S J ∧
    l'.S J ≤ SubmoduleModel.Sub.comap2 (l'.t J - l.t J * g J) ⊥

private theorem rank_bound_fin (l : StageRepresentative A σ) : ConeMatrices.UniformlyBounded σ fun J => Fintype.card (Fin (l.m J)) := by
  simpa [ConeMatrices.UniformlyBounded] using l.rank
private abbrev toFamily2 (l : StageRepresentative A σ) : SubFamily A σ := ⟨fun J => Fin (l.m J), l.S, l.word, l.rank_bound_fin⟩
private theorem le_iff_zero_cost_comparison {l' l : StageRepresentative A σ} : Le l' l ↔ reducesTo 0 l'.toFamily2 l'.t l.toFamily2 l.t := by
  refine exists_congr fun g => and_congr (by simp [MatrixExpBound]) (eventually_congr (.of_forall
      fun J => ?_))
  rw [SubmoduleModel.Sub.map_le_iff_le_comap3]
  exact ⟨fun h x hx => ⟨h.1 hx,
    sub_eq_zero.1 (by simpa [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2, arithmeticAction_sub_apply, arithmeticAction_mul_apply] using h.2 hx)⟩,
    fun h => ⟨fun x hx => (h x hx).1, fun x hx => by
      simp [SubmoduleModel.Sub.mem_comap2, SubmoduleModel.Sub.mem_bot2, arithmeticAction_sub_apply, arithmeticAction_mul_apply, (h x hx).2]⟩⟩
private theorem exists_growth_bound (l : StageRepresentative A σ) : ∃ c, MatrixExpBound σ c l.t :=
  let ⟨c, h⟩ := l.norm; ⟨c, matrix_exp_bound_of_eventually_le h⟩
theorem Le.refl2 (l : StageRepresentative A σ) : Le l l :=
  le_iff_zero_cost_comparison.2 (.refl2 _ _)
theorem Le.trans {l₁ l₂ l₃ : StageRepresentative A σ} (h : Le l₁ l₂) (h' : Le l₂ l₃) : Le l₁ l₃ :=
  le_iff_zero_cost_comparison.2 ((le_iff_zero_cost_comparison.1 h).trans (le_iff_zero_cost_comparison.1 h'))
instance : Preorder (StageRepresentative A σ) where
  le := Le
  le_refl := Le.refl2
  le_trans _ _ _ := Le.trans

theorem norm_bound_reindex_fin {ι : ℕ → Type} [∀ J, Fintype (ι J)] {t : ∀ J, Matrix Unit (ι J) ℚ}
    (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (t J) (Real.exp (c * σ.u J))) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
      entriesBoundedBy ((t J).submatrix id (Fintype.equivFin (ι J)).symm) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := h; ⟨c, h.mono fun _ hIndexJ _ _ => hIndexJ _ _⟩
def of_dist_le2 {ι : ℕ → Type} [∀ J, Fintype (ι J)] (S : ∀ J, A.M.Sub (ι J)) (t : ∀ J, Matrix Unit (ι J) ℚ)
    (word : ∀ J, A.Generated (S J))
    (rank : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card (ι J) : ℝ) ^ 3 ≤ c * σ.u J)
    (norm : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), entriesBoundedBy (t J) (Real.exp (c * σ.u J))) : StageRepresentative A σ :=
  ⟨fun J => Fintype.card (ι J), fun J => perm_matrix (Fintype.equivFin (ι J)) (S J),
    fun J => (t J).submatrix id (Fintype.equivFin (ι J)).symm, fun J => generated_map _ (word J), rank,
        norm_bound_reindex_fin norm⟩

theorem unit_rank_bound (σ : UltrafilterScale) :
    ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (Fintype.card Unit : ℝ) ^ 3 ≤ c * σ.u J :=
  ⟨1, eventually_const_le_mul_scale σ _ one_pos⟩
theorem unit_identity_norm_bound (σ : UltrafilterScale) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    entriesBoundedBy (1 : Matrix Unit Unit ℚ) (Real.exp (c * σ.u J)) :=
  ⟨0, .of_forall fun _ ⟨⟩ ⟨⟩ => by simp⟩
def sub2 (S : ℕ → A.M.Sub Unit) (h : ∀ J, A.Generated (S J)) : StageRepresentative A σ :=
  of_dist_le2 (ι := fun _ => Unit) S (fun _ => 1) h (unit_rank_bound σ) (unit_identity_norm_bound σ)
def o : StageRepresentative A σ := sub2 (fun _ => ⊤) fun _ => generated_top

theorem shift_norm_bound (ϑ : ℝ) (l : StageRepresentative A σ) : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ),
    entriesBoundedBy (rationalExp (σ.u J) ϑ • l.t J) (Real.exp (c * σ.u J)) :=
  let ⟨c, h⟩ := l.norm; ⟨ϑ + c + 1, MatrixExpBound.smul (scalar_exp_bound_rational_exp σ ϑ) (matrix_exp_bound_of_eventually_le h) 1 one_pos⟩
def shift2 (ϑ : ℝ) (l : StageRepresentative A σ) : StageRepresentative A σ :=
  ⟨l.m, l.S, fun J => rationalExp (σ.u J) ϑ • l.t J, l.word, l.rank, shift_norm_bound ϑ l⟩
def modularAction (g : ℕ → finiteRenamingGroup CoordSlot) (l : StageRepresentative A σ) : StageRepresentative A σ :=
  ⟨l.m, fun J => (A.act.hom (g J)).app _ (l.S J), l.t, fun J => generated_action _ (l.word J),
      l.rank, l.norm⟩
def BoundedBelowByShift (l : StageRepresentative A σ) : Prop := ∃ φ, shift2 (-φ) o ≤ l

private theorem shift_origin_compare_top (φ : ℝ) :
    reducesTo 0 (shift2 (-φ) (o : StageRepresentative A σ)).toFamily2 (shift2 (-φ) o).t (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ) :=
  .of_reindex (fun _ => Fintype.equivFin Unit) fun J x _ => ⟨SubmoduleModel.Sub.mem_top2 _, by
    simp only [shift2, o, sub2, of_dist_le2]; erw [arithmeticAction_smul_apply, arithmeticAction_submatrix, arithmeticAction_one_apply, action_scalarMatrix]; rfl⟩
private theorem top_compare_shift_origin (φ : ℝ) :
    reducesTo 0 (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ) (shift2 (-φ) (o : StageRepresentative A σ)).toFamily2 (shift2 (-φ) o).t :=
  .of_reindex (fun _ => (Fintype.equivFin Unit).symm) fun J x _ =>
    ⟨⟨x, SubmoduleModel.Sub.mem_top2 _, arithmeticAction_of_selection_entries _ (equivMatrix ℚ (Fintype.equivFin Unit)) (fun _ => if_pos
        (Equiv.apply_symm_apply _ _))
      (fun _ _ h => if_neg fun h' => h ((Equiv.eq_symm_apply _).2 h')) x⟩, by
      simp only [shift2, o, sub2, of_dist_le2]; erw [action_scalarMatrix, arithmeticAction_smul_apply, arithmeticAction_submatrix, arithmeticAction_one_apply]; simp
          [Function.comp_def]⟩
section Family
variable {ρ κ : Type} [Fintype ρ] [Fintype κ]
open Classical in
def augmentedSubobject (ρ : Type) [Fintype ρ] (l : κ → StageRepresentative A σ) (J : ℕ) : A.M.Sub ((Σ i, Fin ((l i).m
    J)) ⊕ ρ) :=
  blockSum2 (⨅ i, ((l i).S J).comap2 fun (a : Fin ((l i).m J)) (p : Σ i, Fin ((l i).m J)) =>
    if p = ⟨i, a⟩ then (1 : ℚ) else 0) ⊤
open Classical in
def augmentedMatrix (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) (J : ℕ) :
    Matrix ρ ((Σ i, Fin ((l i).m J)) ⊕ ρ) ℚ :=
  Matrix.fromCols (fun j p => v j p.1 * (l p.1).t J () p.2) (rationalExp (σ.u J) (-φ) • 1)
variable (d : DegreeTheory A)
def r (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) : ℝ :=
  Fintype.card ρ * φ + exists_ultrafilter_limit σ.𝒰 fun J => d.rationalVolume (augmentedSubobject ρ l J) (augmentedMatrix φ v l J) / σ.u J
theorem augmentedSubobject_word (l : κ → StageRepresentative A σ) (J : ℕ) : A.Generated (augmentedSubobject ρ l J) :=
  generated_direct_sum (generated_iInf fun i => generated_comap _ ((l i).word J)) generated_top
private abbrev rankNumerator (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) : ℕ → ℝ :=
  volume3 d (augmentedSystem ρ fun i => (l i).toFamily2) (joinShiftedUnit φ v fun i => (l i).t)
private theorem augmented_value_eq_rankNumerator (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) (J : ℕ) :
    d.rationalVolume (augmentedSubobject ρ l J) (augmentedMatrix φ v l J) = rankNumerator d φ v l J := by
  unfold rankNumerator volume3 augmentedSubobject augmentedMatrix joinShiftedUnit weightedColumnBlocks sigmaMatrices vectorTimesRow
  congr!
  congr 1; ext a p; simp [selectionMatrix]
private theorem tendsto_rankNumerator_div (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) :
    Tendsto (fun J => rankNumerator d φ v l J / σ.u J) σ.𝒰 (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun i => (exists_growth_bound (l i)).choose
  unfold r; rw [add_sub_cancel_left]; simp only [augmented_value_eq_rankNumerator]
  exact tendsto_volume_of_two_comparisons d (compare_top_augmented φ v) (compare_augmented_top_of_exp_bound v (fun i => (exists_growth_bound (l i)).choose_spec.mono
    ((hC i).trans (le_max_left _ (-φ)))) (neg_le.2 (le_max_right _ _)))
private theorem rank_le_of_comparison {κ' : Type} [Fintype κ'] {a φ φ' : ℝ} {v : Matrix ρ κ ℤ} {l : κ → StageRepresentative A σ}
    {v' : Matrix ρ κ' ℤ} {l' : κ' → StageRepresentative A σ} (h : reducesTo a (augmentedSystem ρ fun i => (l' i).toFamily2) (joinShiftedUnit φ' v' fun
        i => (l' i).t)
      (augmentedSystem ρ fun i => (l i).toFamily2) (joinShiftedUnit φ v fun i => (l i).t)) :
    r d φ' v' l' ≤ r d φ v l + Fintype.card ρ * (φ' - φ + a) := by
  have := h.normalized_volume_limit_le d (full_augmented φ' v') (tendsto_rankNumerator_div d φ' v' l') (tendsto_rankNumerator_div d φ v l)
  linarith
theorem tendsto_augmented_value_div (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) :
    Tendsto (fun J => d.rationalVolume (augmentedSubobject ρ l J) (augmentedMatrix φ v l J) / σ.u J) σ.𝒰
      (𝓝 (r d φ v l - Fintype.card ρ * φ)) := by
  simpa only [augmented_value_eq_rankNumerator] using tendsto_rankNumerator_div d φ v l
theorem rank_action_invariant (g : ℕ → finiteRenamingGroup CoordSlot) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) :
    r d φ v (fun i => modularAction g (l i)) = r d φ v l := by
  unfold r; congr 2; funext J; congr 1
  rw [← d.rationalVolume_renaming (g J) (augmentedSubobject_word l J)]
  congr 1
  simp only [augmentedSubobject, modularAction, blockSum2, SubmoduleModel.Hom.app_prod, SubmoduleModel.Hom.app_top]
  rw [← Finset.inf_univ_eq_iInf, SubmoduleModel.Hom.app_finset_inf]
  simp only [Function.comp_def, Finset.inf_univ_eq_iInf]
  exact congrArg (SubmoduleModel.Sub.blockSum · ⊤) (iInf_congr fun i => ((A.act.hom (g J)).comapComm _ _).symm)
end Family

theorem tendsto_rank_error_div_zero {m : ℕ → ℕ} (h : ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J) :
    Tendsto (fun J => m J * sizeLogCost (m J) / σ.u J) σ.𝒰 (𝓝 0) :=
  tendsto_div_of_mutual_bounds (f := fun _ => 0) (fun ε hε => (eventually_scale_pos σ).mono fun J hIndexJ =>
    add_nonneg (mul_nonneg (Nat.cast_nonneg _) (sizeLogCost_nonneg _)) (mul_pos hε hIndexJ).le) (UniformlyBounded.mul_error_asymptotic_le_zero
        h) (by simp)
private theorem compare_shift_self (ϑ : ℝ) (l : StageRepresentative A σ) : reducesTo ϑ (shift2 ϑ l).toFamily2 (shift2 ϑ l).t l.toFamily2 l.t :=
  .of_scalar (scalar_exp_bound_rational_exp σ ϑ) fun _ => rfl
private theorem compare_self_shift (ϑ : ℝ) (l : StageRepresentative A σ) : reducesTo (-ϑ) l.toFamily2 l.t (shift2 ϑ l).toFamily2 (shift2 ϑ l).t :=
  .of_scalar (scalar_exp_bound_inv_rational_exp σ ϑ) fun _ => (inv_smul_smul₀ (rational_exp_pos _ _).ne' _).symm
variable (d : DegreeTheory A)
theorem shift_monotone (ϑ : ℝ) : Monotone (shift2 ϑ : StageRepresentative A σ → StageRepresentative A σ) :=
  fun _ _ h => le_iff_zero_cost_comparison.2 ((le_iff_zero_cost_comparison.1 h).smul fun J => rationalExp (σ.u J) ϑ)
theorem shift_shift_equiv_shift_add (ϑ outerShift : ℝ) (l : StageRepresentative A σ) : shift2 outerShift (shift2 ϑ l) ≤ shift2 (ϑ + outerShift) l ∧ shift2 (ϑ + outerShift) l ≤ shift2 outerShift
    (shift2 ϑ l) :=
  ⟨le_iff_zero_cost_comparison.2 ((((compare_shift_self outerShift _).trans' (compare_shift_self ϑ l)).trans' (compare_self_shift _ l)).mono (by linarith)),
    le_iff_zero_cost_comparison.2 ((((compare_shift_self _ l).trans' (compare_self_shift ϑ l)).trans' (compare_self_shift outerShift _)).mono (by linarith))⟩
theorem shift_zero_le (l : StageRepresentative A σ) : shift2 0 l ≤ l :=
  le_iff_zero_cost_comparison.2 (compare_shift_self 0 l)
theorem le_shift_of_nonneg (ϑ : ℝ) (h : 0 ≤ ϑ) (l : StageRepresentative A σ) : l ≤ shift2 ϑ l :=
  le_iff_zero_cost_comparison.2 ((compare_self_shift ϑ l).mono (by linarith))
private theorem rank_eq_zero_of_growth_bound {φ : ℝ} {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) {l : κ
    → StageRepresentative A σ}
    (h : ∀ i, MatrixExpBound σ (-φ) (l i).t) : r d φ v l = 0 := by
  have h1 := (compare_top_augmented φ v).normalized_volume_limit_le d (full_scaled_identity φ) (tendsto_scaled_identity_volume d φ)
      (tendsto_rankNumerator_div d φ v l)
  have h2 := (compare_augmented_top_of_exp_bound v h (neg_neg φ).le).normalized_volume_limit_le d (full_augmented φ v) (tendsto_rankNumerator_div d φ v l)
    (tendsto_scaled_identity_volume d _)
  linarith
theorem rank_empty_columns (φ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] [IsEmpty κ] (v : Matrix ρ κ ℤ) (l : κ →
    StageRepresentative A σ) :
    r d φ v l = 0 :=
  rank_eq_zero_of_growth_bound d v isEmptyElim
theorem rank_append_shifted_identity (φ φ' : ℝ) (h : φ ≤ φ') {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (v :
    Matrix ρ κ ℤ)
    (l : κ → StageRepresentative A σ) : r d φ' (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) (Sum.elim l fun _ =>
        shift2 (-φ) o) =
      r d φ v l + Fintype.card ρ * (φ' - φ) := by
  obtain ⟨h1, h2⟩ := compare_augmented_append_identity (X := fun i => (Sum.elim l (fun _ => shift2 (-φ) o) i).toFamily2)
    (t := fun i => (Sum.elim l (fun _ => shift2 (-φ) o) i).t) h v (fun _ => shift_origin_compare_top φ) fun _ =>
        top_compare_shift_origin φ
  linarith [rank_le_of_comparison d (l := l) h1, rank_le_of_comparison d (l' := l) h2]
theorem rank_sub_shift (φ ϑ : ℝ) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (l : κ →
    StageRepresentative A σ) :
    r d (φ - ϑ) v (fun i => shift2 ϑ (l i)) = r d φ v l := by
  linarith [rank_le_of_comparison d (l := l)
    (lowSup_le_pow (fun i => ((compare_shift_self ϑ (l i)).vectorTimesRow (v · i)).trans
      (compare_column_augmented (X := fun i => (l i).toFamily2) (t := fun i => (l i).t) φ v i))
      (((compare_scaled_identities φ (φ - ϑ)).mono (by linarith)).trans (compare_top_augmented φ v))),
    rank_le_of_comparison d (l' := l)
    (lowSup_le_pow (fun i => ((compare_self_shift ϑ (l i)).vectorTimesRow (v · i)).trans
      (compare_column_augmented (X := fun i => (shift2 ϑ (l i)).toFamily2) (t := fun i => (shift2 ϑ (l i)).t) (φ - ϑ) v i))
      (((compare_scaled_identities (φ - ϑ) φ).mono (by linarith)).trans (compare_top_augmented (φ - ϑ) v)))]
theorem rank_blockDiagonal (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → StageRepresentative A σ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → StageRepresentative A σ) :
    r d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') = r d φ v l + r d φ v' l' := by
  have z : ∀ (Y : κ' → SubFamily A σ) s J, Matrix.fromCols (weightedColumnBlocks (X := Y) (0 : Matrix ρ κ' ℤ) s J) (0 :
      Matrix ρ ρ' ℚ) = 0 := fun _ _ _ => by
    ext _ (_ | _) <;> simp [weightedColumnBlocks, sigmaMatrices, vectorTimesRow]
  have e : ∀ J, rankNumerator d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l') J =
      rankNumerator d φ v l J + rankNumerator d φ v' l' J := fun J => by
    unfold rankNumerator; rw [volume_augmented_block_triangular]; simp only [z]
    exact d.rationalVolume_blockDiagonal (SubFamily.word _ J) (SubFamily.word _ J) _ _
  have := tendsto_nhds_unique (tendsto_rankNumerator_div d φ (Matrix.fromBlocks v 0 0 v') (Sum.elim l l'))
    (((tendsto_rankNumerator_div d φ v l).add (tendsto_rankNumerator_div d φ v' l')).congr fun J => by rw [e, add_div])
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
theorem rank_mul_right_le (φ : ℝ) {ρ κ κ' : Type} [Fintype ρ] [Fintype κ] [Fintype κ'] (v : Matrix ρ κ ℤ)
    (l : κ → StageRepresentative A σ)
    (q : Matrix κ κ' ℤ) (l' : κ' → StageRepresentative A σ) (h : ∀ i i', q i i' ≠ 0 → l' i' ≤ l i) :
    r d φ (v * q) l' ≤ r d φ v l := by
  simpa using rank_le_of_comparison d (compare_augmented_right_mul v q (fun i i' hq => le_iff_zero_cost_comparison.1 (h i i' hq)) (sub_self φ).le)
theorem add_rank_le_blockTriangular (φ : ℝ) {ρ κ ρ' κ' : Type} [Fintype ρ] [Fintype κ] [Fintype ρ'] [Fintype κ'] (v
    : Matrix ρ κ ℤ)
    (l : κ → StageRepresentative A σ) (w : Matrix ρ κ' ℤ) (v' : Matrix ρ' κ' ℤ) (l' : κ' → StageRepresentative A σ) :
    r d φ v l + r d φ v' l' ≤ r d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l') := by
  have := (volume_add_le_upper_block_volume d (X := augmentedSystem ρ fun i => (l i).toFamily2) (X' := augmentedSystem ρ' fun i => (l' i).toFamily2)
    (fun J => Matrix.fromCols (weightedColumnBlocks w (fun i => (l' i).t) J) 0) (full_augmented φ v) (full_augmented φ
        v')).normalized_volume_limit_le
    (((tendsto_rankNumerator_div d φ v l).add (tendsto_rankNumerator_div d φ v' l')).congr fun J => by rw [add_div])
    ((tendsto_rankNumerator_div d φ (Matrix.fromBlocks v w 0 v') (Sum.elim l l')).congr fun J => by
      unfold rankNumerator; rw [volume_augmented_block_triangular]; rfl)
  simp only [Fintype.card_sum, Nat.cast_add] at this; linarith
private theorem rank_mul_left_unimodular_le {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {p p' : Matrix ρ ρ ℤ}
    (hp : p * p' = 1) (det : p.det = 1) (φ : ℝ) (v : Matrix ρ κ ℤ) (l : κ → StageRepresentative A σ) :
    r d φ (p * v) l ≤ r d φ v l := by
  have := (volume_le_of_det_one_left_mul d φ hp det v).normalized_volume_limit_le (tendsto_rankNumerator_div d φ (p * v) l)
      (tendsto_rankNumerator_div d φ v l)
  linarith
theorem rank_mul_left_le (φ : ℝ) {ρ ρ' κ : Type} [Fintype ρ] [Fintype ρ'] [Fintype κ] (p : Matrix ρ' ρ ℤ)
    (v : Matrix ρ κ ℤ)
    (l : κ → StageRepresentative A σ) : r d φ (p * v) l ≤ r d φ v l := by
  classical
  have t := add_rank_le_blockTriangular d φ (0 : Matrix ρ Empty ℤ) Empty.elim v (p * v) l
  have m := rank_mul_right_le d φ (Matrix.fromBlocks v 0 (p * v) (0 : Matrix ρ' Empty ℤ)) (Sum.elim l
      Empty.elim)
    (Matrix.fromBlocks 0 1 0 0) (Sum.elim Empty.elim l) (by rintro (a | a) (b | b) h <;> simp_all
        [Matrix.one_apply])
  have e := rank_mul_left_unimodular_le d (p := Matrix.fromBlocks 1 0 p 1) (p' := Matrix.fromBlocks 1 0 (-p) 1)
    (by simp [Matrix.fromBlocks_multiply]) (by simp [Matrix.det_fromBlocks_zero₁₂]) φ
    (Matrix.fromBlocks v 0 0 (0 : Matrix ρ' Empty ℤ)) (Sum.elim l Empty.elim)
  simp [Matrix.fromBlocks_multiply, rank_blockDiagonal, rank_empty_columns] at t m e
  linarith
theorem tendsto_unit_rank_atBot (l : StageRepresentative A σ) :
    Tendsto (fun φ => r d φ (fun _ _ : Unit => (1 : ℤ)) fun _ => l) atBot (𝓝 0) :=
  let ⟨c, hc⟩ := exists_growth_bound l
  tendsto_const_nhds.congr' ((eventually_le_atBot (-c)).mono fun φ h =>
    (rank_eq_zero_of_growth_bound d _ fun _ => hc.mono (by linarith)).symm)
def rankStructure (σ : UltrafilterScale) : ShiftData (StageRepresentative A σ) where
  o := o
  sh := shift2
  shift_monotone := shift_monotone
  shift_shift_equiv_shift_add := shift_shift_equiv_shift_add
  shift_zero_le := shift_zero_le
  le_shift_of_nonneg := le_shift_of_nonneg
  r φ := fun v l => r d φ v l
  rank_empty_columns := rank_empty_columns d
  rank_append_shifted_identity := rank_append_shifted_identity d
  rank_sub_shift := rank_sub_shift d
  rank_blockDiagonal := rank_blockDiagonal d
  rank_mul_right_le := rank_mul_right_le d
  rank_mul_left_le := rank_mul_left_le d
  add_rank_le_blockTriangular := add_rank_le_blockTriangular d
  tendsto_unit_rank_atBot := tendsto_unit_rank_atBot d

variable {d} (R : (rankStructure d σ).Real)
theorem exists_lifted_group_action : ∃ a : R.C.GroupAction2 (ℕ → finiteRenamingGroup CoordSlot), ∀ g l, a.app g (R.U l) = R.U (modularAction g l) := by
  exact R.exists_lifted_group_action modularAction (fun l => .of_eq (by cases l; simp [modularAction, A.act.one]))
    (fun g h l => .of_eq (by cases l; simp [modularAction, A.act.mul] <;> rfl)) (fun g => .of_eq (by
      simp only [modularAction, o, sub2, of_dist_le2]; congr 1; funext J
      exact ((A.act.hom (g J)).mapComm _ _).trans (congrArg _ (A.act.hom (g J)).app_top)))
    (fun _ _ _ => .rfl) fun g φ _ _ _ _ => rank_action_invariant d g φ
private theorem BoundedBelowByShift.exists_shift_and_top_comparison {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) :
    ∃ φ, shift2 (-φ) o ≤ l ∧ reducesTo 0 (SubFamily.top A σ Unit) (scalarMatrix σ Unit φ) l.toFamily2 l.t :=
  let ⟨φ, hφ⟩ := h; ⟨φ, hφ, (top_compare_shift_origin φ).trans (le_iff_zero_cost_comparison.1 hφ)⟩
theorem BoundedBelowByShift.eventually_map_eq_top {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) :
    ∀ᶠ J in (σ.𝒰 : Filter ℕ), ((l.S J).map (l.t J) : A.M.Sub Unit) = ⊤ :=
  let ⟨_, _, h⟩ := h.exists_shift_and_top_comparison; h.full2 (full_scaled_identity _)
theorem BoundedBelowByShift.U {l : StageRepresentative A σ} (h : l.BoundedBelowByShift) : R.U l ∈ R.C.L Unit ∧
    (∃ φ, R.C.scale2 φ R.C.o ≤ R.U l ∧ R.U l ≤ R.C.scale2 (-φ) R.C.o) ∧
    Tendsto (fun J => d.rationalVolume (l.S J) (l.t J) / σ.u J) σ.𝒰 (𝓝 (R.C.toMeasuredLattice.volume3 (R.U l))) := by
  obtain ⟨φ, hφ, hb⟩ := h.exists_shift_and_top_comparison
  obtain ⟨c, hc⟩ := exists_growth_bound l
  have hUEquivariant : ∀ ϑ l, R.U (shift2 ϑ l) = R.C.scale2 (-ϑ) (R.U l) := R.shift4
  have uo : R.U o = R.C.o := R.origin2
  have om : R.C.o ∈ R.C.L Unit := SubmoduleModel.Sub.pow_unit R.C.o ▸ R.C.base_mem_closed Unit
  have lo : R.C.scale2 φ R.C.o ≤ R.U l := by simpa [hUEquivariant, uo] using R.mono hφ
  have hi : R.U l ≤ R.C.scale2 (-c) R.C.o := by
    simpa [hUEquivariant, uo] using R.mono (le_iff_zero_cost_comparison.2 ((MatrixExpBound.compare_scaled_identity_of_bound (X := l.toFamily2) hc).trans
        (top_compare_shift_origin (-c))))
  have sp : SubmoduleModel.Sub.columnImageSpan (fun _ _ : Unit => (1 : ℤ)) (fun _ => R.U l) = R.U l := by
    simp [SubmoduleModel.Sub.columnImageSpan, SubmoduleModel.Sub.mapVector]
    convert SubmoduleModel.Sub.map_one2 (R.U l); ext ⟨⟩ ⟨⟩; simp
  have hValueEqSub : _ = r d φ _ (fun _ => l) - _ := R.value φ (fun _ _ : Unit => (1 : ℤ)) _
  simp only [sp] at hValueEqSub
  rw [show R.C.joinShiftedUnit φ (R.U l) = R.U l from sup_eq_left.2 (by rwa [SubmoduleModel.Sub.pow_unit])] at hValueEqSub
  refine ⟨(Closed2.mem_lattice_iff_rel_ne_top (R.mem l)).2 (ne_top_of_le_ne_top
    (R.C.fin _ (Closed2.shift_mem_lattice φ om)).2 (R.C.toMeasuredSystem.rel_anti_right _ lo)),
    ⟨max φ c, (Closed2.shift_antitone (le_max_left _ _) (R.C.closure3 _ om)).trans lo,
    hi.trans (Closed2.shift_antitone (neg_le_neg (le_max_right _ _)) (R.C.closure3 _ om))⟩, ?_⟩
  rw [hValueEqSub]
  exact tendsto_div_of_mutual_bounds ((lowSup_le_pow (fun _ => reducesTo.of_eq2 fun J => by ext ⟨⟩; simp [vectorTimesRow])
      hb).volume_le_of_zero_error d
    (full_augmented φ (fun _ _ : Unit => (1 : ℤ)))) (((reducesTo.of_eq2 fun J => by ext ⟨⟩; simp [vectorTimesRow]).trans
      (compare_column_augmented (X := fun _ : Unit => l.toFamily2) (t := fun _ => l.t) φ (fun _ _ => 1) ())).volume_le_of_zero_error d
        (hb.full2 (full_scaled_identity φ))) (tendsto_rankNumerator_div d φ _ fun _ => l)
end StageRepresentative
end AuxiliaryTheory
