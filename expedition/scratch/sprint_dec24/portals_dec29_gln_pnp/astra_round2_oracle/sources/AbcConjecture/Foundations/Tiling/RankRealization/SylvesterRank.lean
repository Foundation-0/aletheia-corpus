module

public import AbcConjecture.Foundations.Tiling.RankRealization.Submodularity

@[expose] public section

open Matrix
open scoped NNReal
noncomputable section
namespace AbcFoundations.Tiling.RankRealization

structure Pres (C R : Type) where
  v : C → ℚ
  p : Matrix R C ℚ

variable {C R : Type} [Preorder C] [Preorder R] [Fintype C] [Fintype R]

structure Pres.Arrow (τ τ' : Pres C R) (f : Matrix C C ℚ) (g : Matrix R R ℚ) : Prop where
  col : ∀ c' c, f c' c ≠ 0 → c ≤ c'
  row : ∀ r' r, g r' r ≠ 0 → r ≤ r'
  out : τ'.v ᵥ* f = τ.v
  con : τ'.p * f = g * τ.p

theorem mul_respects {s t : Matrix C C ℚ} (hs : ∀ c' c, s c' c ≠ 0 → c ≤ c') (ht : ∀ c' c, t c' c ≠ 0 → c ≤ c')
    (c' c : C) (h : (s * t) c' c ≠ 0) : c ≤ c' := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (ht _ _ (right_ne_zero_of_mul hx)).trans (hs _ _ (left_ne_zero_of_mul hx))

omit [Fintype C] in
theorem one_respects [DecidableEq C] (c' c : C) (h : (1 : Matrix C C ℚ) c' c ≠ 0) : c ≤ c' := by
  obtain rfl : c' = c := by simpa [one_apply] using h
  exact le_rfl

theorem Pres.arrow_refl (τ : Pres C R) : ∃ f g, τ.Arrow τ f g := by
  classical
  exact ⟨1, 1, one_respects, one_respects, vecMul_one _, by simp⟩

theorem Pres.arrow_trans (τ τ' τ'' : Pres C R) (h : ∃ f g, τ.Arrow τ' f g) (h' : ∃ f g, τ'.Arrow τ'' f g) :
    ∃ f g, τ.Arrow τ'' f g := by
  obtain ⟨f, g, h⟩ := h
  obtain ⟨f', g', h'⟩ := h'
  refine ⟨f' * f, g' * g, mul_respects h'.col h.col, mul_respects h'.row h.row, ?_, ?_⟩
  · rw [← vecMul_vecMul, h'.out, h.out]
  · rw [← Matrix.mul_assoc, h'.con, Matrix.mul_assoc, h.con, Matrix.mul_assoc]

instance : Preorder (Pres C R) where
  le τ τ' := ∃ f g, τ.Arrow τ' f g
  le_refl := Pres.arrow_refl
  le_trans := Pres.arrow_trans

theorem Pres.arrow_top (τ : Pres C R) : ∃ f g, τ.Arrow ⟨fun _ => 1, 0⟩ f g := by
  classical
  refine ⟨diagonal τ.v, 0, fun c' c h => ?_, by simp, ?_, by simp⟩
  · exact (of_not_not fun e => h (diagonal_apply_ne _ e) : c' = c).ge
  · ext c
    simp [vecMul_diagonal]

instance : OrderTop (Pres C R) where
  top := ⟨fun _ => 1, 0⟩
  le_top := Pres.arrow_top

variable (r : TwoSided C R) {ι ι' κ κ' μ : Type} [Fintype ι] [Fintype ι'] [Fintype κ] [Fintype κ'] [Fintype μ]

open Classical in
def con (τ : ι → Pres C R) : Matrix (ι × R) (ι × C) ℚ :=
  of fun x y => if x.1 = y.1 then (τ x.1).p x.2 y.2 else 0
def out (τ : ι → Pres C R) (t : Matrix κ ι ℚ) : Matrix (κ × R) (ι × C) ℚ :=
  of fun x y => t x.1 y.1 * (τ y.1).v y.2
def base (τ : ι → Pres C R) : ℝ≥0 := r.N Prod.snd Prod.snd (con τ)
def full (τ : ι → Pres C R) (t : Matrix κ ι ℚ) : ℝ≥0 :=
  r.N (Sum.elim Prod.snd Prod.snd) Prod.snd (fromRows (con τ) (out τ t))

theorem base_le_full (τ : ι → Pres C R) (t : Matrix κ ι ℚ) : base r τ ≤ full r τ t := le_fromRows r _ _ _ _ _

theorem full_zero (τ : ι → Pres C R) : full r τ (0 : Matrix κ ι ℚ) ≤ base r τ := by
  classical
  refine mul_le r (fromRows 1 0) 1 ?_ ?_ ?_
  · rintro (k | k) l h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
    ext (k | k) l <;> simp [out]

theorem full_mul_left (τ : ι → Pres C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ) : full r τ (s * t) ≤ full r τ t := by
  classical
  refine mul_le r (fromBlocks 1 0 0 (of fun x y => if x.2 = y.2 then s x.1 y.1 else 0)) 1 ?_ ?_ ?_
  · rintro (k | k) (l | l) h
    · obtain rfl : k = l := by simpa [one_apply] using h
      exact le_rfl
    · simp at h
    · simp at h
    · exact (of_not_not fun e => h (by simp [e]) : k.2 = l.2).ge
  · intro i j h
    obtain rfl : i = j := by simpa [one_apply] using h
    exact le_rfl
  · rw [Matrix.mul_one, fromBlocks_mul_fromRows, Matrix.one_mul, Matrix.zero_mul, Matrix.zero_mul, add_zero,
      zero_add]
    congr 1
    ext k l
    simp [out, mul_apply, Fintype.sum_prod_type, Finset.sum_mul, mul_assoc]

theorem full_mul_right (σ : κ → Pres C R) (τ : ι → Pres C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : full r τ (s * t) + base r σ ≤ base r τ + full r σ s := by
  classical
  have h' : ∀ k i, ∃ f g, t k i ≠ 0 → (τ i).Arrow (σ k) f g := fun k i => by
    by_cases e : t k i = 0
    · exact ⟨0, 0, fun e' => absurd e e'⟩
    · obtain ⟨f, g, hfg⟩ := h k i e
      exact ⟨f, g, fun _ => hfg⟩
  choose f g hfg using h'
  have hout : out σ s * (of fun (x : κ × C) (y : ι × C) => t x.1 y.1 * f x.1 y.1 x.2 y.2) = out τ (s * t) := by
    ext ⟨m, b⟩ ⟨i, c⟩
    simp only [out, of_apply, mul_apply, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases e : t k i = 0
    · simp [e]
    · rw [← (hfg k i e).out, vecMul, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
  unfold full base
  rw [← hout]
  refine submod r _ _ _ (of fun x y => t x.1 y.1 * g x.1 y.1 x.2 y.2) ?_ ?_ ?_
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).col _ _ (right_ne_zero_of_mul e)
  · exact fun x y e => (hfg _ _ (left_ne_zero_of_mul e)).row _ _ (right_ne_zero_of_mul e)
  · ext ⟨k, b⟩ ⟨i, c⟩
    by_cases e : t k i = 0
    · simp [con, mul_apply, Fintype.sum_prod_type, e]
    · have := congrFun (congrFun (hfg k i e).con b) c
      simp only [mul_apply] at this
      simp [con, mul_apply, Fintype.sum_prod_type, mul_left_comm _ (t k i), mul_assoc,
        ← Finset.mul_sum, this]

omit [Preorder C] [Preorder R] [Fintype C] [Fintype R] [Fintype ι] [Fintype ι'] in
theorem con_sum (τ : ι → Pres C R) (τ' : ι' → Pres C R) (x : (ι ⊕ ι') × R) (y : (ι ⊕ ι') × C) :
    con (Sum.elim τ τ') x y =
      fromBlocks (con τ) 0 0 (con τ') (Equiv.sumProdDistrib _ _ _ x) (Equiv.sumProdDistrib _ _ _ y) := by
  obtain ⟨k | k, b⟩ := x <;> obtain ⟨i | i, c⟩ := y
  · by_cases h : k = i <;> simp [con, h]
  · simp [con]
  · simp [con]
  · by_cases h : k = i <;> simp [con, h]

theorem base_sum (τ : ι → Pres C R) (τ' : ι' → Pres C R) : base r (Sum.elim τ τ') = base r τ + base r τ' := by
  refine Eq.trans ?_ (r.block _ _ _ _ _ _ 0).1
  refine eq_of_equiv r (Equiv.sumProdDistrib _ _ _) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · exact con_sum τ τ'

theorem full_fromBlocks (τ : ι → Pres C R) (τ' : ι' → Pres C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : full r (Sum.elim τ τ') (fromBlocks t w 0 t') =
      r.N (Sum.elim (Sum.elim Prod.snd Prod.snd) (Sum.elim Prod.snd Prod.snd)) (Sum.elim Prod.snd Prod.snd)
        (fromBlocks (fromRows (con τ) (out τ t)) (fromRows 0 (out τ' w)) 0 (fromRows (con τ') (out τ' t'))) := by
  refine eq_of_equiv r (((Equiv.sumProdDistrib _ _ _).sumCongr (Equiv.sumProdDistrib _ _ _)).trans
    (Equiv.sumSumSumComm _ _ _ _)) (Equiv.sumProdDistrib _ _ _) ?_ ?_ ?_
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) <;> rfl
  · rintro ⟨k | k, b⟩ <;> rfl
  · rintro (⟨k | k, b⟩ | ⟨k | k, b⟩) ⟨i | i, c⟩ <;> simp [con_sum, out]

theorem full_block (τ : ι → Pres C R) (τ' : ι' → Pres C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : full r (Sum.elim τ τ') (fromBlocks t 0 0 t') = full r τ t + full r τ' t' ∧
      full r τ t + full r τ' t' ≤ full r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  have h0 : (fromRows 0 (out τ' (0 : Matrix κ ι' ℚ)) : Matrix (ι × R ⊕ κ × R) (ι' × C) ℚ) = 0 := by
    ext (k | k) l <;> simp [out]
  rw [full_fromBlocks, full_fromBlocks, h0]
  exact r.block _ _ _ _ _ _ _

def len (τ : ι → Pres C R) (t : Matrix κ ι ℚ) : ℝ≥0 := full r τ t - base r τ

theorem coe_len (τ : ι → Pres C R) (t : Matrix κ ι ℚ) : (len r τ t : ℝ) = full r τ t - base r τ :=
  NNReal.coe_sub (base_le_full r τ t)

theorem len_zero (τ : ι → Pres C R) : len r τ (0 : Matrix κ ι ℚ) = 0 := tsub_eq_zero_of_le (full_zero r τ)

theorem len_mul (σ : κ → Pres C R) (τ : ι → Pres C R) (s : Matrix μ κ ℚ) (t : Matrix κ ι ℚ)
    (h : ∀ k i, t k i ≠ 0 → τ i ≤ σ k) : len r τ (s * t) ≤ len r σ s ∧ len r τ (s * t) ≤ len r τ t := by
  refine ⟨?_, tsub_le_tsub_right (full_mul_left r τ s t) _⟩
  have := NNReal.coe_le_coe.2 (full_mul_right r σ τ s t h)
  rw [← NNReal.coe_le_coe, coe_len, coe_len]
  push_cast at this
  linarith

theorem len_block (τ : ι → Pres C R) (τ' : ι' → Pres C R) (t : Matrix κ ι ℚ) (t' : Matrix κ' ι' ℚ)
    (w : Matrix κ ι' ℚ) : len r (Sum.elim τ τ') (fromBlocks t 0 0 t') = len r τ t + len r τ' t' ∧
      len r τ t + len r τ' t' ≤ len r (Sum.elim τ τ') (fromBlocks t w 0 t') := by
  obtain ⟨h₁, h₂⟩ := full_block r τ τ' t t' w
  have h₃ := NNReal.coe_le_coe.2 h₂
  rw [← NNReal.coe_inj, ← NNReal.coe_le_coe]
  simp only [NNReal.coe_add, coe_len, base_sum, h₁] at h₃ ⊢
  constructor <;> linarith

def presentationSylvesterRank : Sylvester ℚ (Pres C R) where
  rk _ τ t := len r τ t
  rk_zero _ τ := len_zero r τ
  rk_mul _ σ τ s t _ h := len_mul r σ τ s t h
  rk_block _ _ τ τ' t t' w _ _ _ := len_block r τ τ' t t' w

end AbcFoundations.Tiling.RankRealization
