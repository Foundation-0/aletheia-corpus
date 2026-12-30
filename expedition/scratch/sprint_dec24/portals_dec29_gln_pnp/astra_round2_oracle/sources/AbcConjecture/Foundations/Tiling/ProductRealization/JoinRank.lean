module

public import AbcConjecture.Foundations.Tiling.ProductRealization.Subquotient
public import AbcConjecture.Foundations.Tiling.Realization

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace AbcFoundations.Tiling.ProductColumnRowCalculus
open PP.Sub

theorem rel_submod (M : PreLen.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toPP.Sub μ} (hX : Z ≤ X ⊔ K)
    (hY : Z ≤ Y ⊔ K) : M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have h₁ : M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K) + M.rel Y K := by
    rw [← M.rel_sup_left Y K, ← M.rel_sup_left (X ⊔ K)]
    refine (M.rel_mono_left (sup_le_sup le_sup_left le_sup_left) K).trans (M.rel_triangle _ _ _)
  have h₂ : M.rel X K = M.rel (X ⊔ K) (Z ⊔ K) + M.rel Z K := by
    rw [← M.rel_sup_left X K, ← M.rel_sup_left Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.rel_anti_right _ (sup_le hY le_sup_right)) _)) _

theorem le_of_exp_mul {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) : x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x - y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x - y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]

variable {C R C' R' : Type}

def IsProd (r₁ : HeightedRankFunction C R) (r₂ : HeightedRankFunction C' R') (r : HeightedRankFunction (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']

def PureCol (r : HeightedRankFunction C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (r.N (lev 0 fun _ => r₀) (Sum.elim (lev c a) (lev 0 fun _ : μ => c₀)) (Matrix.fromCols v 1) : ℝ) =
    (Real.exp c - 1) * r.N (lev 0 fun _ => r₀) (lev 0 a) v + Fintype.card μ

def PureRow (r : HeightedRankFunction C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (lev (-c) b) (lev 0 fun _ : μ => r₀)) (lev 0 fun _ => c₀) (Matrix.fromRows v 1) : ℝ) =
    (Real.exp c - 1) * r.N (lev 0 b) (lev 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : HeightedRankFunction C R} {r₂ : HeightedRankFunction C' R'} {r : HeightedRankFunction (C × C') (R × R')}

theorem IsProd.lev (h : IsProd r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (b' : κ' → R') (a' : ι' → C')
    (m' : Matrix κ' ι' ℚ) :
    (r.N (lev 0 fun k : κ × κ' => (b k.1, b' k.2)) (lev 0 fun i : ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m') : ℝ) =
      r₁.N (lev 0 b) (lev 0 a) m * r₂.N (lev 0 b') (lev 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [ProductColumnRowCalculus.lev, Tag.mul, add_zero]
  rfl

theorem shift_lev {r : HeightedRankFunction C R} (hs : r.Shifts) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (lev c a) m : ℝ) = Real.exp c * r.N b (lev 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [lev, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {c₀' : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ) (v' : Matrix μ' ι' ℚ)
  (ρ : LengthRealization r)

omit [DecidableEq μ] in
theorem prod_le_left (hb' : ∀ u j, r.BelowC (u, a' j) (u, c₀')) (h : ℝ) (k₀ : Tag (R × R')) :
    cols (v ⊗ₖ v') (ρ.U ∘ lev h fun i => (a i.1, a' i.2)) ≤
      cols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ lev h fun i => (a i.1, c₀')) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine cols_le_cols_sup _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e : j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, lev, e] using le_sup_of_belowC ρ (hb' (a i.1) i.2) h k₀

omit [DecidableEq μ'] in
theorem prod_le_right (hb : ∀ i u', r.BelowC (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    cols (v ⊗ₖ v') (ρ.U ∘ lev h fun i => (a i.1, a' i.2)) ≤
      cols ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ lev h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine cols_le_cols_sup _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e : j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, lev, e] using le_sup_of_belowC ρ (hb i.1 (a' i.2)) h k₀

def joinTags (c₀ : C) (c₀' : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) : (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, c₀')) fun i => (c₀, a' i.2)

theorem cols_join (h : ℝ) :
    cols (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ lev h (joinTags c₀ c₀' a a' μ μ')) =
      cols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ lev h fun i => (a i.1, c₀')) ⊔
        cols ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ lev h fun i => (c₀, a' i.2)) := by
  rw [← cols_fromCols]
  congr 1
  funext i
  cases i <;> rfl

theorem cols_expand (h : ℝ) :
    cols (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (lev h a) (lev 0 fun _ : μ => c₀) i.1).mul (Sum.elim (lev h a') (lev 0 fun _ : μ' => c₀') i.2)) ≤
      (cols (v ⊗ₖ v') (ρ.U ∘ lev (h + h) fun i => (a i.1, a' i.2)) ⊔
        cols (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ lev h (joinTags c₀ c₀' a a' μ μ'))) ⊔
        cols ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ lev 0 fun _ => (c₀, c₀')) := by
  rw [cols_join]
  refine cols_le ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, lev, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (col_le_cols _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (col_le_cols _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (col_le_cols _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (col_le_cols _ _ (i, j)))
    exact le_rfl

variable {v v'}
theorem rank_join (hs : r.Shifts) (hm : IsProd r₁ r₂ r) (hp : PureCol r₁ c₀ r₀ a v) (hp' : PureCol r₂ c₀' r₀' a' v')
    (hu : (r₁.N (lev 0 fun _ => r₀) (lev 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (lev 0 fun _ => r₀') (lev 0 fun _ => c₀') (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ i u', r.BelowC (a i, u') (c₀, u')) (hb' : ∀ u j, r.BelowC (u, a' j) (u, c₀')) :
    (r.N (lev 0 fun _ => (r₀, r₀')) (lev 0 (joinTags c₀ c₀' a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (lev 0 fun _ => r₀) (lev 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (lev 0 fun _ => r₀') (lev 0 a') v' -
        r₁.N (lev 0 fun _ => r₀) (lev 0 a) v * r₂.N (lev 0 fun _ => r₀') (lev 0 a') v' := by
  obtain ⟨ρ⟩ := r.exists_windowRealization
  have hl : ∀ {ν : Type} [Fintype ν] (t : ν → Tag (C × C')) (q : Matrix (μ × μ') ν ℚ),
      ρ.M.rel (cols q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (lev 0 fun _ => (r₀, r₀')) t q :=
    fun t q => rel_cols ρ t _ q
  have hD := hm.lev (fun _ : μ => r₀) a v (fun _ : μ' => r₀') a' v'
  have hA := hm.lev (fun _ : μ => r₀) a v (fun _ : μ' => r₀') (fun _ : μ' => c₀') 1
  have hB := hm.lev (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') a' v'
  have hM := hm.lev (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') (fun _ : μ' => c₀') 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := rel_submod ρ.M.toPreLen (prod_le_left v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (prod_le_right v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← cols_join, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine le_of_exp_mul (c := Fintype.card μ * Fintype.card μ' -
      (Fintype.card μ - r₁.N (lev 0 fun _ => r₀) (lev 0 a) v) *
        (Fintype.card μ' - r₂.N (lev 0 fun _ => r₀') (lev 0 a') v')) fun c hc => ?_
    have h₁ : cols (v ⊗ₖ v') (ρ.U ∘ lev c fun i => (a i.1, a' i.2)) ≤
        cols (v ⊗ₖ v') (ρ.U ∘ lev (c + c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => map_mono _ (ρ.monoU ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (prod_le_left (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (cols_join (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := rel_submod ρ.M.toPreLen h₁ h₂
    have h₄ := (ρ.M.rel_mono_left (cols_expand (c₀ := c₀) (c₀' := c₀') (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (rel_submod ρ.M.toPreLen bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (lev 0 fun _ : μ => r₀) (Sum.elim (lev c a) (lev 0 fun _ : μ => c₀)) (Matrix.fromCols v 1)
      (lev 0 fun _ : μ' => r₀') (Sum.elim (lev c a') (lev 0 fun _ : μ' => c₀')) (Matrix.fromCols v' 1)
    have e : (fun k : μ × μ' => (lev 0 (fun _ => r₀) k.1).mul (lev 0 (fun _ => r₀') k.2)) =
        lev 0 fun _ => (r₀, r₀') := by funext k; simp [lev, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, shift_lev hs _ _ _ c, shift_lev hs _ _ _ (c + c), shift_lev hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join

omit [Fintype ι] in
theorem neg_lev (h : ℝ) (a : ι → C) : Tag.neg ∘ lev h a = lev (-h) a := rfl

theorem flip_lev (r : HeightedRankFunction C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.flip.N (lev 0 b) (lev 0 a) m = r.N (lev 0 a) (lev 0 b) m.transpose := by
  rw [r.flip_N, neg_lev, neg_lev, neg_zero]

theorem IsProd.flip (h : IsProd r₁ r₂ r) : IsProd r₁.flip r₂.flip r.flip := fun b a m b' a' m' => by
  rw [r.flip_N, r₁.flip_N, r₂.flip_N, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.neg, Tag.mul, add_comm]

theorem PureRow.flip {r : HeightedRankFunction C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ} (h : PureRow r c₀ r₀ b v) :
    PureCol r.flip r₀ c₀ b v.transpose := fun c hc => by
  rw [flip_lev, r.flip_N, Sum.comp_elim, neg_lev, neg_lev, neg_lev, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]

theorem belowR_flip {r : HeightedRankFunction C R} {τ t₀ : R} (h : r.BelowR τ t₀) : r.flip.BelowC τ t₀ := fun b a m c => by
  have e : ∀ τ : R, (Tag.neg ∘ fun o : Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.neg ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.flip_N, r.flip_N, e, e]
  exact h _ _ _ _

theorem rank_meet {c₀ : C} {r₀ : R} {c₀' : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'} {p : Matrix κ μ ℚ}
    {p' : Matrix κ' μ' ℚ} (hs : r.Shifts) (hm : IsProd r₁ r₂ r) (hp : PureRow r₁ c₀ r₀ b p)
    (hp' : PureRow r₂ c₀' r₀' b' p')
    (hu : (r₁.N (lev 0 fun _ => r₀) (lev 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (lev 0 fun _ => r₀') (lev 0 fun _ => c₀') (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ k τ', r.BelowR (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.BelowR (τ, b' k) (τ, r₀')) :
    (r.N (lev 0 (joinTags r₀ r₀' b b' μ μ')) (lev 0 fun _ => (c₀, c₀'))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (lev 0 b) (lev 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (lev 0 b') (lev 0 fun _ => c₀') p' -
        r₁.N (lev 0 b) (lev 0 fun _ => c₀) p * r₂.N (lev 0 b') (lev 0 fun _ => c₀') p' := by
  have h := rank_join hs.flip hm.flip hp.flip hp'.flip (by rw [flip_lev, Matrix.transpose_one, hu])
    (by rw [flip_lev, Matrix.transpose_one, hu']) (fun k τ' => belowR_flip (hb k τ')) fun τ k => belowR_flip (hb' τ k)
  simpa only [flip_lev, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

end AbcFoundations.Tiling.ProductColumnRowCalculus
