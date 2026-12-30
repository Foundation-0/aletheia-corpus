module

public import AbcConjecture.Foundations.Tiling.Realization
public import AbcConjecture.Foundations.Tiling.IntrinsicCalculus
public import AbcConjecture.Foundations.Tiling.RankRealization.ColumnSums
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthModular
public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.RelativeLengthPower

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.ScaleFree
open PP PP.Sub

section lattice
variable (M : PreLen.{0} ℚ) {σ : Type} [Fintype σ] (K : M.toPP.Sub σ)

def lenMod (X : M.toPP.Sub σ) : ℝ := (M.rel X K).toReal

variable {M K} {T X Y : M.toPP.Sub σ}

theorem lenMod_mono (h : X ≤ Y) (hY : M.rel Y K ≠ ∞) : lenMod M K X ≤ lenMod M K Y :=
  ENNReal.toReal_mono hY (M.rel_mono_left h K)

theorem lenMod_inf (hT : M.rel T K ≠ ∞) (hX : K ≤ X) (hY : K ≤ Y) (hX' : X ≤ T) (hY' : Y ≤ T) :
    lenMod M K (X ⊓ Y) = lenMod M K X + lenMod M K Y - lenMod M K (X ⊔ Y) := by
  have fin {Z : M.toPP.Sub σ} (h : Z ≤ T) : M.rel Z K ≠ ∞ := ne_top_of_le_ne_top hT (M.rel_mono_left h K)
  have h := congrArg ENNReal.toReal (M.rel_modular hX hY)
  rw [sup_idem, inf_idem, ENNReal.toReal_add (fin hX') (fin hY'),
    ENNReal.toReal_add (fin (sup_le hX' hY')) (fin (inf_le_left.trans hX'))] at h
  simp only [lenMod]
  linarith

theorem lenMod_four {a b c d : M.toPP.Sub σ} (ha : K ≤ a) (hb : K ≤ b) (hc : K ≤ c) (hd : K ≤ d)
    (hT : M.rel ((a ⊔ b) ⊔ (c ⊔ d)) K ≠ ∞) :
    lenMod M K (a ⊓ c) + lenMod M K (b ⊓ d) - lenMod M K ((a ⊔ b) ⊓ (c ⊔ d)) ≤ lenMod M K (a ⊓ d) := by
  have fin {Z : M.toPP.Sub σ} (h : Z ≤ a ⊔ b) : M.rel Z K ≠ ∞ :=
    ne_top_of_le_ne_top hT (M.rel_mono_left (h.trans le_sup_left) K)
  have modular := lenMod_inf (fin le_rfl) (le_inf ha hc) (le_inf hb hd) (inf_le_left.trans le_sup_left)
    (inf_le_left.trans le_sup_right)
  have meet : lenMod M K ((a ⊓ c) ⊓ (b ⊓ d)) ≤ lenMod M K (a ⊓ d) :=
    lenMod_mono (inf_le_inf inf_le_left inf_le_right) (fin (inf_le_left.trans le_sup_left))
  have join : lenMod M K ((a ⊓ c) ⊔ (b ⊓ d)) ≤ lenMod M K ((a ⊔ b) ⊓ (c ⊔ d)) :=
    lenMod_mono (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))
      (fin inf_le_left)
  linarith
end lattice

section cols
variable {M : PP.{0} ℚ} {ι σ : Type} [Fintype ι] [Fintype σ]

theorem col_le_cols (q : Matrix σ ι ℚ) (U : ι → M.Sub Unit) (i : ι) : col (fun m => q m i) (U i) ≤ cols q U :=
  le_sup (f := fun i => col (fun m => q m i) (U i)) (mem_univ i)

theorem col_le_pow (v : σ → ℚ) (U : M.Sub Unit) : col v U ≤ pow σ U := by
  simpa only [pow_unit, col] using map_pow_le (Matrix.of fun i (_ : Unit) => v i) U

theorem rows_one [DecidableEq σ] (K : M.Sub Unit) : rows (1 : Matrix σ σ ℚ) (fun _ => K) = pow σ K := by
  rw [pow_eq, rows]
  congr 1
  funext k
  congr 1
  funext _ m
  simp [sel, Matrix.one_apply, eq_comm]

theorem cols_one [DecidableEq σ] (U : M.Sub Unit) : cols (1 : Matrix σ σ ℚ) (fun _ => U) = pow σ U :=
  (RankRealization.cols_one _).trans (rows_one U)
end cols

section span
variable {C R : Type} [Preorder C] [Preorder R] {r : TwoSided C R} (ρ : LengthRealization r) (k : R)
  {ι ι' σ : Type} [Fintype ι] [Fintype ι'] [Fintype σ]

def span (a : ι → C) (v : Matrix σ ι ℚ) : ρ.Sub σ := cols v (ρ.U ∘ a) ⊔ pow σ (ρ.K k)

theorem le_span (a : ι → C) (v : Matrix σ ι ℚ) : pow σ (ρ.K k) ≤ span ρ k a v := le_sup_right

theorem col_le_span (a : ι → C) (v : Matrix σ ι ℚ) (i : ι) : col (fun m => v m i) (ρ.U (a i)) ≤ span ρ k a v :=
  (col_le_cols v (ρ.U ∘ a) i).trans le_sup_left

theorem span_le {a : ι → C} {v : Matrix σ ι ℚ} {T : ρ.Sub σ} (hK : pow σ (ρ.K k) ≤ T)
    (h : ∀ i, col (fun m => v m i) (ρ.U (a i)) ≤ T) : span ρ k a v ≤ T :=
  sup_le (Finset.sup_le fun i _ => h i) hK

theorem rel_span (a : ι → C) (v : Matrix σ ι ℚ) :
    ρ.M.rel (span ρ k a v) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a v := by
  classical
  have h := ρ.rel_eq a (fun _ : σ => k) 1 v
  rw [Matrix.one_mul] at h
  rw [span, ρ.M.rel_sup_left, ← rows_one]
  exact h

theorem rel_span_ne_top (a : ι → C) (v : Matrix σ ι ℚ) : ρ.M.rel (span ρ k a v) (pow σ (ρ.K k)) ≠ ∞ := by
  rw [rel_span]
  exact ENNReal.coe_ne_top

theorem lenMod_span (a : ι → C) (v : Matrix σ ι ℚ) :
    lenMod ρ.M.toPreLen (pow σ (ρ.K k)) (span ρ k a v) = r.N (fun _ : σ => k) a v :=
  congrArg ENNReal.toReal (rel_span ρ k a v)

theorem span_fromCols (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    span ρ k (Sum.elim a a') (Matrix.fromCols v v') = span ρ k a v ⊔ span ρ k a' v' := by
  rw [span, Sum.comp_elim, RankRealization.cols_fromCols, sup_sup_distrib_right]
  rfl

theorem lenMod_span_inf (a : ι → C) (a' : ι' → C) (v : Matrix σ ι ℚ) (v' : Matrix σ ι' ℚ) :
    lenMod ρ.M.toPreLen (pow σ (ρ.K k)) (span ρ k a v ⊓ span ρ k a' v') =
      r.N (fun _ : σ => k) a v + r.N (fun _ : σ => k) a' v' -
        r.N (fun _ : σ => k) (Sum.elim a a') (Matrix.fromCols v v') := by
  have hT := rel_span_ne_top ρ k (Sum.elim a a') (Matrix.fromCols v v')
  rw [span_fromCols] at hT
  rw [lenMod_inf hT (le_span ..) (le_span ..) le_sup_left le_sup_right, ← span_fromCols, lenMod_span, lenMod_span,
    lenMod_span]

theorem span_one [DecidableEq σ] (c : C) : span ρ k (fun _ : σ => c) 1 = pow σ (ρ.U c ⊔ ρ.K k) := by
  rw [pow_sup, ← cols_one (ρ.U c)]
  rfl
end span

theorem N_one {C R : Type} [Preorder C] [Preorder R] (r : TwoSided C R) (k : R) (c : C) (σ : Type) [Fintype σ]
    [DecidableEq σ] : (r.N (fun _ : σ => k) (fun _ : σ => c) 1 : ℝ) = Fintype.card σ * r.one k c := by
  obtain ⟨ρ⟩ := r.exists_windowRealization
  have h (τ : Type) [Fintype τ] [DecidableEq τ] : (r.N (fun _ : τ => k) (fun _ : τ => c) 1 : ℝ) =
      Fintype.card τ * (ρ.M.rel (ρ.U c ⊔ ρ.K k) (ρ.K k)).toReal := by
    rw [← lenMod_span ρ, span_one, lenMod, ρ.M.rel_pow_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [TwoSided.one, h σ, h Unit, Fintype.card_unit, Nat.cast_one, one_mul]

section kron
variable {C C' R : Type} {r : HeightedRankFunction (C × C') R} (ρ : LengthRealization r) (k : Tag R)
  {ι κ ι' κ' σ σ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype σ] [Fintype σ']

def kron (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) : ρ.Sub (σ × σ') :=
  span ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v')

theorem le_kron (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) :
    pow (σ × σ') (ρ.K k) ≤ kron ρ k a v a' v' := le_sup_right

theorem col_le_kron (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (v' : Matrix σ' ι' ℚ) (i : ι) (j : ι') :
    col (fun m : σ × σ' => v m.1 i * v' m.2 j) (ρ.U ((a i).mul (a' j))) ≤ kron ρ k a v a' v' :=
  col_le_span ρ k (fun i : ι × ι' => (a i.1).mul (a' i.2)) (Matrix.kroneckerMap (· * ·) v v') (i, j)

theorem kron_left (a : ι → Tag C) (b : κ → Tag C) (v : Matrix σ ι ℚ) (w : Matrix σ κ ℚ) (a' : ι' → Tag C')
    (v' : Matrix σ' ι' ℚ) :
    kron ρ k a v a' v' ⊔ kron ρ k b w a' v' = kron ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' := by
  refine le_antisymm (sup_le (span_le ρ k (le_span ..) fun i => ?_) (span_le ρ k (le_span ..) fun i => ?_))
    (span_le ρ k (le_sup_of_le_left (le_span ..)) ?_)
  · exact col_le_kron ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inl i.1) i.2
  · exact col_le_kron ρ k (Sum.elim a b) (Matrix.fromCols v w) a' v' (.inr i.1) i.2
  · rintro ⟨i | i, j⟩
    · exact le_sup_of_le_left (col_le_kron ρ k a v a' v' i j)
    · exact le_sup_of_le_right (col_le_kron ρ k b w a' v' i j)

theorem kron_right (a : ι → Tag C) (v : Matrix σ ι ℚ) (a' : ι' → Tag C') (b' : κ' → Tag C') (v' : Matrix σ' ι' ℚ)
    (w' : Matrix σ' κ' ℚ) :
    kron ρ k a v a' v' ⊔ kron ρ k a v b' w' = kron ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') := by
  refine le_antisymm (sup_le (span_le ρ k (le_span ..) fun i => ?_) (span_le ρ k (le_span ..) fun i => ?_))
    (span_le ρ k (le_sup_of_le_left (le_span ..)) ?_)
  · exact col_le_kron ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inl i.2)
  · exact col_le_kron ρ k a v (Sum.elim a' b') (Matrix.fromCols v' w') i.1 (.inr i.2)
  · rintro ⟨i, j | j⟩
    · exact le_sup_of_le_left (col_le_kron ρ k a v a' v' i j)
    · exact le_sup_of_le_right (col_le_kron ρ k a v b' w' i j)
end kron

theorem N_fromCols_add_le {C R : Type} (r : HeightedRankFunction C R) (k : Tag R) {c₀ : C} (hc : ∀ c, r.BelowC c c₀) {ι σ : Type}
    [Fintype ι] [Fintype σ] [DecidableEq σ] (a : ι → C) (v : Matrix σ ι ℚ) {c : ℝ} (h0 : 0 ≤ c) :
    (r.N (fun _ : σ => k) (Sum.elim (fun i => ⟨a i, c⟩) fun _ : σ => ⟨c₀, 0⟩) (Matrix.fromCols v 1) : ℝ) +
        r.N (fun _ : σ => k) (fun i => ⟨a i, 0⟩) v ≤
      r.N (fun _ : σ => k) (fun i => ⟨a i, c⟩) v + r.N (fun _ : σ => k) (fun _ : σ => ⟨c₀, 0⟩) 1 := by
  obtain ⟨ρ⟩ := r.exists_windowRealization
  have high : span ρ k (fun i => ⟨a i, 0⟩) v ≤ span ρ k (fun i => ⟨a i, c⟩) v :=
    span_le ρ k (le_span ..) fun i =>
      (col_mono _ (ρ.monoU (show (⟨a i, 0⟩ : Tag C) ≤ ⟨a i, c⟩ from ⟨rfl, h0⟩))).trans
        (col_le_span ρ k (fun i => ⟨a i, c⟩) v i)
  have plain : span ρ k (fun i => ⟨a i, 0⟩) v ≤ span ρ k (fun _ : σ => ⟨c₀, 0⟩) 1 := by
    refine span_le ρ k (le_span ..) fun i => (col_le_pow ..).trans ?_
    rw [span_one]
    simpa [LengthRealization.low] using pow_mono (ι := σ) (ρ.le_of_belowC (hc (a i)) 0 fun _ : Unit => k)
  have meet := lenMod_mono (le_inf high plain)
    (ne_top_of_le_ne_top (rel_span_ne_top ρ k _ v) (ρ.M.rel_mono_left inf_le_left _))
  rw [lenMod_span_inf, lenMod_span] at meet
  linarith

end AbcFoundations.Tiling.ScaleFree
