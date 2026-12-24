/- Reading edition
Defines relative height above a base submodule, proves modular identities, and expresses
the height of spans of bounded elements and their Kronecker products through matrix rank
norms.
-/

module

public import P.Auxiliary.O.OrderedRankRealizationExistsPart2
public import P.Auxiliary.T.TaggedMatrixRankRealizations
public import P.Auxiliary.S.SigmaMatrixSubmoduleIdentities
public import P.Auxiliary.R.RelativeRankModularIdentity
public import P.Auxiliary.P.PowersOfSubspacesRelativeDimension

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.HeightBounds9
open SubmoduleModel SubmoduleModel.Sub

section lattice
variable (M : MeasuredSystem.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toSubmoduleModel.Sub σ)

def relHeight (X : M.toSubmoduleModel.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toSubmoduleModel.Sub σ}

theorem relHeight_mono (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : relHeight M K X ≤ relHeight M K Y :=
  ENNReal.toReal_mono hY (M.rel_mono_left h K)

theorem relHeight_inf_modular (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    relHeight M K (X ⊓ Y) = relHeight M K X + relHeight M K Y - relHeight M K (X ⊔ Y) := by
  have hf : ∀ {Z}, Z ≤ T → M.rel Z K ≠ ∞ := fun h => ne_top_of_le_ne_top hT (M.rel_mono_left h K)
  have e := congrArg ENNReal.toReal (M.rel_add_rel_eq_rel_sup_add_rel_inf hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (hf hX') (hf hY'),
    ENNReal.toReal_add (hf (sup_le hX' hY')) (hf (inf_le_left.trans hX'))] at e
  unfold relHeight; linarith

theorem relHeight_four_point {a b c d : M.toSubmoduleModel.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    relHeight M K (a ⊓ c) + relHeight M K (b ⊓ d) - relHeight M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤
      relHeight M K (a ⊓ d) := by
  have hf : ∀ {Z}, Z ≤ (a ⊔ b) ⊔ (c ⊔ d) → M.rel Z K ≠ ∞ :=
    fun h => ne_top_of_le_ne_top hT (M.rel_mono_left h K)
  have h1 := relHeight_mono (inf_le_inf inf_le_left inf_le_right : (a ⊓ c) ⊓ (b ⊓ d) ≤ a ⊓ d)
    (hf (inf_le_left.trans (le_sup_left.trans le_sup_left)))
  have h2 := relHeight_mono (sup_le (inf_le_inf le_sup_left le_sup_left)
    (inf_le_inf le_sup_right le_sup_right) : (a ⊓ c) ⊔ (b ⊓ d) ≤ (a ⊔ b) ⊓ (c ⊔ d))
    (hf (inf_le_left.trans le_sup_left))
  rw [relHeight_inf_modular (hf (sup_le (inf_le_left.trans (le_sup_left.trans le_sup_left))
    (inf_le_right.trans (le_sup_right.trans le_sup_right)))) (le_inf ha hc) (le_inf hb hd)
    le_sup_left le_sup_right] at h1
  linarith
end lattice

section span2
variable {M : SubmoduleModel.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem map_vector_le_pow (v : σ → ℚ) (U : M.Sub Unit) : mapVector v U ≤ pow σ U := by
  have := map_pow_le (M := M) (Matrix.of fun (i : σ) (_ : Unit) => v i) U
  rwa [pow_unit] at this

theorem cutOut_one [DecidableEq σ] (K : M.Sub Unit) :
    matrixComapInf (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [pow_eq_finset_inf_comap]; unfold matrixComapInf
  refine Finset.inf_congr rfl fun i _ => ?_
  congr 1; ext _ m; simp [selectionMatrix, Matrix.one_apply, eq_comm]

end span2

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : OrderedMatrixRank C R} (ρ : RankRealization r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def columnSpanWithBase (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := span2 v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem pow_le_column_span_with_base (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ columnSpanWithBase ρ k a v := le_sup_right

theorem map_vector_le_column_span_with_base (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) :
    mapVector (fun m => v m i) (ρ.U (a i)) ≤ columnSpanWithBase ρ k a v :=
  le_sup_of_le_left (le_sup (f := fun i => mapVector (fun m => v m i) ((ρ.U ∘ a) i)) (mem_univ i))

theorem column_span_with_base_le {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, mapVector (fun m => v m i) (ρ.U (a i)) ≤ T) : columnSpanWithBase ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem rel_columnSpan_eq_norm (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (columnSpanWithBase ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at this
  rw [columnSpanWithBase, ρ.M.rel_sup_left, ← cutOut_one]; exact this

theorem rel_columnSpan_ne_top (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (columnSpanWithBase ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [rel_columnSpan_eq_norm]; exact ENNReal.coe_ne_top

theorem relHeight_columnSpan (a : ι → C) (v : Matrix σ ι ℚ) :
    relHeight ρ.M.toMeasuredSystem (pow σ (ρ.K k)) (columnSpanWithBase ρ k a v) = r.N (fun _ : σ => k) a v := by
  rw [relHeight, rel_columnSpan_eq_norm, ENNReal.coe_toReal]

theorem column_span_with_base_from_cols (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    columnSpanWithBase ρ k (Sum.elim a a') (Matrix.fromCols v v') = columnSpanWithBase ρ k a v ⊔ columnSpanWithBase ρ k a' v' := by
  rw [columnSpanWithBase, columnSpanWithBase, columnSpanWithBase, Sum.comp_elim, OrderedRankRealization.span_fromCols, sup_sup_distrib_right]

theorem relHeight_columnSpan_inf (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    relHeight ρ.M.toMeasuredSystem (pow σ (ρ.K k)) (columnSpanWithBase ρ k a v ⊓ columnSpanWithBase ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := column_span_with_base_from_cols ρ k a a' v v'
  rw [relHeight_inf_modular (rel_columnSpan_ne_top ρ k _ _) (pow_le_column_span_with_base ρ k a v) (pow_le_column_span_with_base ρ k a' v')
    (hT ▸ le_sup_left) (hT ▸ le_sup_right), ← hT, relHeight_columnSpan, relHeight_columnSpan, relHeight_columnSpan]

theorem column_span_with_base_one [DecidableEq σ] (c : C) :
    columnSpanWithBase ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  show span2 1 (fun _ => ρ.U c) ⊔ _ = _
  rw [OrderedRankRealization.span_one, cutOut_one, pow_sup]
end span

theorem norm_const_one_eq_card_mul {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R) (k : R) (c : C)
    (σ : Type) [Fintype σ] [DecidableEq σ] :
    (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.one2 k c := by
  obtain ⟨ρ⟩ := r.nonempty_associated_structure
  have e : ∀ (τ : Type) [Fintype τ] [DecidableEq τ], (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    intro τ _ _
    rw [← ENNReal.coe_toReal, ← rel_columnSpan_eq_norm ρ k, column_span_with_base_one, ρ.M.rel_pow_eq_card_mul, ENNReal.toReal_mul,
      ENNReal.toReal_natCast]
  rw [e σ, OrderedMatrixRank.one2, e Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section kroneckerIdentity
variable {C C' R : Type} {r : TaggedMatrixRank (C × C') R} (ρ : RankRealization r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ]
  [Fintype σ']

def kroneckerIdentity (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    ρ.Sub (σ × σ') :=
  columnSpanWithBase ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem pow_le_kronecker (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ kroneckerIdentity ρ k a v a' v' := pow_le_column_span_with_base ρ k _ _

theorem column_le_kronecker (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ)
    (i : ι) (j : ι') :
    mapVector (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ kroneckerIdentity ρ k a v a' v' :=
  map_vector_le_column_span_with_base ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem kronecker_sup_left (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ)
    (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    kroneckerIdentity ρ k a v a' v' ⊔ kroneckerIdentity ρ k b w a' v' =
      kroneckerIdentity ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  apply le_antisymm (sup_le ?_ ?_) (column_span_with_base_le ρ k ((pow_le_kronecker ρ k a v a' v').trans le_sup_left) ?_)
  · exact column_span_with_base_le ρ k (pow_le_kronecker ρ k _ (Matrix.fromCols v w) a' v') fun i =>
      column_le_kronecker ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact column_span_with_base_le ρ k (pow_le_kronecker ρ k _ (Matrix.fromCols v w) a' v') fun i =>
      column_le_kronecker ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  rintro ⟨i | i, j⟩
  · exact le_sup_of_le_left (column_le_kronecker ρ k a v a' v' i j)
  · exact le_sup_of_le_right (column_le_kronecker ρ k b w a' v' i j)

theorem kronecker_sup_right (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C')
    (v' : Matrix σ' ι' ℚ) (w' : Matrix σ' κ' ℚ) :
    kroneckerIdentity ρ k a v a' v' ⊔ kroneckerIdentity ρ k a v b' w' =
      kroneckerIdentity ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  apply le_antisymm (sup_le ?_ ?_) (column_span_with_base_le ρ k ((pow_le_kronecker ρ k a v a' v').trans le_sup_left) ?_)
  · exact column_span_with_base_le ρ k (pow_le_kronecker ρ k a v _ (Matrix.fromCols v' w')) fun i =>
      column_le_kronecker ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact column_span_with_base_le ρ k (pow_le_kronecker ρ k a v _ (Matrix.fromCols v' w')) fun i =>
      column_le_kronecker ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  rintro ⟨i, j | j⟩
  · exact le_sup_of_le_left (column_le_kronecker ρ k a v a' v' i j)
  · exact le_sup_of_le_right (column_le_kronecker ρ k a v b' w' i j)
end kroneckerIdentity

theorem norm_fromCols_height_bound {C R : Type} (r : TaggedMatrixRank C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.ColumnDominatedBy c c₀)
    {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ}
    (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩)
        (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v +
        r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.nonempty_associated_structure
  have hl : ρ.low (fun _ : Unit => k) = ρ.K k := by simp [RankRealization.low]
  have hX : columnSpanWithBase ρ k (fun i => (⟨a i, 0⟩ : Tag C)) v ≤ columnSpanWithBase ρ k (fun i => ⟨a i, c⟩) v :=
    column_span_with_base_le ρ k (pow_le_column_span_with_base ρ k _ _) fun i =>
      (vectorImage_mono _ (ρ.monoLeft (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (map_vector_le_column_span_with_base ρ k (fun i => ⟨a i, c⟩) v i)
  have hY : columnSpanWithBase ρ k (fun i => (⟨a i, 0⟩ : Tag C)) v ≤ columnSpanWithBase ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine column_span_with_base_le ρ k (pow_le_column_span_with_base ρ k _ _) fun i => ?_
    rw [column_span_with_base_one]
    exact (map_vector_le_pow _ _).trans (pow_mono (hl ▸ ρ.U_le_sup_low_of_col_relation (hc (a i)) 0 (fun _ : Unit => k)))
  have h := relHeight_mono (le_inf hX hY) (ne_top_of_le_ne_top (rel_columnSpan_ne_top ρ k _ v)
    (ρ.M.rel_mono_left inf_le_left _))
  rw [relHeight_columnSpan, relHeight_columnSpan_inf] at h
  linarith

end AuxiliaryTheory.PlanarValuation.HeightBounds9
