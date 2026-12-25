import Conjectures.RandomCayleyIndependence.Predict
import Conjectures.RandomCayleyIndependence.Thinning
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Every rectangle of a properly edge-coloured bipartite graph

The colours are retained independently with probability `p`.  The theorem gives a two-sided
estimate for the number of retained edges in every rectangle simultaneously.
-/

namespace RandomCayleyIndependence

open Finset Matrix

set_option linter.unusedSectionVars false

variable {α β γ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- A proper partial edge colouring of the bipartite graph between `α` and `β`.  The value `none`
means that there is no edge. -/
structure IsProper (col : α → β → Option γ) : Prop where
  left : ∀ x y y' c, col x y = some c → col x y' = some c → y = y'
  right : ∀ x x' y c, col x y = some c → col x' y = some c → x = x'

/-- The edges of colour `c` between `A` and `B`. -/
def classEdges (col : α → β → Option γ) (c : γ) (A : Finset α) (B : Finset β) : Finset (α × β) :=
  (A ×ˢ B).filter fun q => col q.1 q.2 = some c

/-- The number of edges between `A` and `B`. -/
def edgeCount (col : α → β → Option γ) (A : Finset α) (B : Finset β) : ℕ :=
  ((A ×ˢ B).filter fun q => (col q.1 q.2).isSome).card

/-- The number of edges between `A` and `B` whose colour is selected. -/
def selectedCount (col : α → β → Option γ) (ξ : γ → Bool) (A : Finset α) (B : Finset β) : ℕ :=
  ((A ×ˢ B).filter fun q => (col q.1 q.2).any ξ).card

variable {col : α → β → Option γ}

lemma classEdges_fst (h : IsProper col) (c : γ) (A : Finset α) (B : Finset β) :
    Set.InjOn Prod.fst (classEdges col c A B : Set (α × β)) := by
  rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' (e : x = x')
  simp only [classEdges, coe_filter, Set.mem_ofPred_eq] at hq hq'
  subst e
  rw [h.left x y y' c hq.2 hq'.2]

lemma classEdges_snd (h : IsProper col) (c : γ) (A : Finset α) (B : Finset β) :
    Set.InjOn Prod.snd (classEdges col c A B : Set (α × β)) := by
  rintro ⟨x, y⟩ hq ⟨x', y'⟩ hq' (e : y = y')
  simp only [classEdges, coe_filter, Set.mem_ofPred_eq] at hq hq'
  subst e
  rw [h.right x x' y c hq.2 hq'.2]

lemma card_classEdges_le (h : IsProper col) (c : γ) (A : Finset α) (B : Finset β) :
    (classEdges col c A B).card ≤ min A.card B.card := by
  refine le_min ?_ ?_
  · exact card_le_card_of_injOn Prod.fst
      (fun q hq => (mem_product.1 (mem_filter.1 hq).1).1) (classEdges_fst h c A B)
  · exact card_le_card_of_injOn Prod.snd
      (fun q hq => (mem_product.1 (mem_filter.1 hq).1).2) (classEdges_snd h c A B)

/-- The colours that occur. -/
abbrev Used (col : α → β → Option γ) := {c : γ // ∃ x y, col x y = some c}

instance (col : α → β → Option γ) : DecidablePred fun c : γ => ∃ x y, col x y = some c :=
  fun _ => inferInstance

lemma card_used_le : Fintype.card (Used col) ≤ Fintype.card α * Fintype.card β := by
  have : ∀ c : Used col, ∃ q : α × β, col q.1 q.2 = some c.1 := fun c => by
    obtain ⟨x, y, h⟩ := c.2; exact ⟨(x, y), h⟩
  choose f hf using this
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective f fun a b hab => Subtype.ext ?_
  have h1 := hf a
  rw [hab, hf b] at h1
  exact (Option.some.inj h1).symm

lemma sum_used {M : Type*} [AddCommMonoid M] (f : γ → M)
    (hf : ∀ c, (∀ x y, col x y ≠ some c) → f c = 0) :
    ∑ c : Used col, f c.1 = ∑ c, f c := by
  rw [← sum_subtype (univ.filter fun c => ∃ x y, col x y = some c) (by simp) f]
  refine sum_subset (filter_subset _ _) fun c _ hc => hf c fun x y h => hc ?_
  simpa using ⟨x, y, h⟩

lemma sum_class (A : Finset α) (B : Finset β) (w : γ → ℝ) :
    ∑ c : Used col, ((classEdges col c.1 A B).card : ℝ) * w c.1
      = ∑ q ∈ A ×ˢ B, (col q.1 q.2).elim 0 w := by
  have h1 : ∑ c : Used col, ((classEdges col c.1 A B).card : ℝ) * w c.1
      = ∑ c, ((classEdges col c A B).card : ℝ) * w c := by
    refine sum_used (fun c => ((classEdges col c A B).card : ℝ) * w c) fun c hc => ?_
    have : classEdges col c A B = ∅ := filter_eq_empty_iff.2 fun q _ => hc _ _
    simp [this]
  have h2 : ∀ c, ((classEdges col c A B).card : ℝ) * w c
      = ∑ q ∈ A ×ˢ B, if col q.1 q.2 = some c then w c else 0 := by
    intro c
    rw [classEdges, ← sum_filter, sum_const, nsmul_eq_mul]
  rw [h1]
  simp_rw [h2]
  rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  cases h : col q.1 q.2 with
  | none => simp
  | some d => simp

lemma sum_class_one (A : Finset α) (B : Finset β) :
    ∑ c : Used col, ((classEdges col c.1 A B).card : ℝ) = edgeCount col A B := by
  have := sum_class (col := col) A B (fun _ => 1)
  simp only [mul_one] at this
  rw [this, edgeCount, natCast_card_filter]
  refine sum_congr rfl fun q _ => ?_
  cases col q.1 q.2 <;> simp

lemma sum_class_bit (ξ : γ → Bool) (A : Finset α) (B : Finset β) :
    ∑ c : Used col, ((classEdges col c.1 A B).card : ℝ) * bit (ξ c.1)
      = selectedCount col ξ A B := by
  rw [sum_class A B (fun c => bit (ξ c)), selectedCount, natCast_card_filter]
  refine sum_congr rfl fun q _ => ?_
  cases h : col q.1 q.2 <;> simp [bit]

/-- The colour class as a symmetric partial permutation matrix. -/
def colourMatrix (col : α → β → Option γ) (c : γ) : Matrix (α ⊕ β) (α ⊕ β) ℝ :=
  fromBlocks 0 (of fun x y => if col x y = some c then 1 else 0)
    (of fun y x => if col x y = some c then 1 else 0) 0

lemma colourMatrix_symm (c : γ) : (colourMatrix col c)ᵀ = colourMatrix col c := by
  unfold colourMatrix
  rw [fromBlocks_transpose]
  rfl

lemma sq_sum_ite {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (hP : ∀ a b, P a → P b → a = b) (f : ι → ℝ) :
    (∑ a, if P a then f a else 0) ^ 2 = ∑ a, if P a then f a ^ 2 else 0 := by
  by_cases h : ∃ a, P a
  · obtain ⟨a, ha⟩ := h
    have : ∀ g : ι → ℝ, (∑ b, if P b then g b else 0) = g a := by
      intro g
      rw [Fintype.sum_eq_single a, ite_eq_left ha]
      intro b hb
      rw [ite_eq_right]
      exact fun hPb => hb (hP b a hPb ha)
    rw [this, this (fun a => f a ^ 2)]
  · push Not at h
    simp [h]

lemma sum_sum_ite_le {ι κ : Type*} [Fintype ι] [Fintype κ] (P : ι → κ → Prop)
    [∀ a b, Decidable (P a b)]
    (h1 : ∀ a b b', P a b → P a b' → b = b') (h2 : ∀ a a' b, P a b → P a' b → a = a')
    (f : κ → ℝ) :
    ∑ a, (∑ b, if P a b then f b else 0) ^ 2 ≤ ∑ b, f b ^ 2 := by
  have e : ∀ a, (∑ b, if P a b then f b else 0) ^ 2 = ∑ b, if P a b then f b ^ 2 else 0 :=
    fun a => sq_sum_ite _ (h1 a) f
  simp_rw [e]
  rw [sum_comm]
  refine sum_le_sum fun b _ => ?_
  have := sq_sum_ite (fun a => P a b) (fun a a' ha ha' => h2 a a' b ha ha') (fun _ => f b ^ 2)
  by_cases h : ∃ a, P a b
  · obtain ⟨a, ha⟩ := h
    refine le_of_eq ?_
    rw [Fintype.sum_eq_single a, ite_eq_left ha]
    intro a' ha'
    rw [ite_eq_right]
    exact fun hP => ha' (h2 a' a b hP ha)
  · push Not at h
    simp only [h, ite_false, sum_const_zero]
    positivity

lemma colourMatrix_sq_le (h : IsProper col) (c : γ) (z : α ⊕ β → ℝ) :
    qf (colourMatrix col c * colourMatrix col c) z ≤ 1 * (z ⬝ᵥ z) := by
  rw [qf_sq (colourMatrix_symm c), one_mul]
  unfold dotProduct
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have a : ∀ x : α, (colourMatrix col c *ᵥ z) (Sum.inl x)
      = ∑ y, if col x y = some c then z (Sum.inr y) else 0 := by
    intro x
    simp [mulVec, dotProduct, colourMatrix, Fintype.sum_sum_type]
  have b : ∀ y : β, (colourMatrix col c *ᵥ z) (Sum.inr y)
      = ∑ x, if col x y = some c then z (Sum.inl x) else 0 := by
    intro y
    simp [mulVec, dotProduct, colourMatrix, Fintype.sum_sum_type]
  simp_rw [a, b, ← sq]
  rw [add_comm (∑ x, z (Sum.inl x) ^ 2)]
  refine add_le_add ?_ ?_
  · exact sum_sum_ite_le (fun x y => col x y = some c)
      (fun x y y' h1 h2 => h.left x y y' c h1 h2) (fun x x' y h1 h2 => h.right x x' y c h1 h2)
      fun y => z (Sum.inr y)
  · exact sum_sum_ite_le (fun y x => col x y = some c)
      (fun y x x' h1 h2 => h.right x x' y c h1 h2) (fun y y' x h1 h2 => h.left x y y' c h1 h2)
      fun x => z (Sum.inl x)

/-- The normalised indicator of the rectangle. -/
noncomputable def rectVec (A : Finset α) (B : Finset β) : α ⊕ β → ℝ :=
  Sum.elim (fun x => if x ∈ A then (√(2 * A.card))⁻¹ else 0)
    (fun y => if y ∈ B then (√(2 * B.card))⁻¹ else 0)

lemma sum_half_indicator {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (hS : 0 < S.card) :
    ∑ x, (if x ∈ S then (√(2 * (S.card:ℝ)))⁻¹ else 0)
      * (if x ∈ S then (√(2 * (S.card:ℝ)))⁻¹ else 0) = 1 / 2 := by
  have h0 : (0:ℝ) < S.card := by exact_mod_cast hS
  have : (√(2 * (S.card:ℝ)))⁻¹ * (√(2 * (S.card:ℝ)))⁻¹ = (2 * (S.card:ℝ))⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  have e : ∀ x : ι, (if x ∈ S then (√(2 * (S.card:ℝ)))⁻¹ else 0)
      * (if x ∈ S then (√(2 * (S.card:ℝ)))⁻¹ else 0)
      = if x ∈ S then (2 * (S.card:ℝ))⁻¹ else 0 := by
    intro x; split
    · exact this
    · simp
  simp_rw [e]
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
  field_simp

lemma rectVec_norm {A : Finset α} {B : Finset β} (hA : 0 < A.card) (hB : 0 < B.card) :
    rectVec A B ⬝ᵥ rectVec A B = 1 := by
  unfold dotProduct rectVec
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr]
  rw [sum_half_indicator A hA, sum_half_indicator B hB]
  norm_num

lemma qf_rectVec (c : γ) (A : Finset α) (B : Finset β) :
    qf (colourMatrix col c) (rectVec A B)
      = (classEdges col c A B).card / √((A.card:ℝ) * B.card) := by
  set s := (√(2 * (A.card:ℝ)))⁻¹ with hs
  set t := (√(2 * (B.card:ℝ)))⁻¹ with ht
  have count : (∑ x, ∑ y, if (x ∈ A ∧ y ∈ B) ∧ col x y = some c then (1:ℝ) else 0)
      = (classEdges col c A B).card := by
    rw [← Fintype.sum_prod_type' (f := fun x y =>
      if (x ∈ A ∧ y ∈ B) ∧ col x y = some c then (1:ℝ) else 0), sum_boole]
    congr 2
    ext q
    simp [classEdges]
  have r1 : ∀ x, rectVec A B (Sum.inl x) = if x ∈ A then s else 0 := fun _ => rfl
  have r2 : ∀ y, rectVec A B (Sum.inr y) = if y ∈ B then t else 0 := fun _ => rfl
  have e1 : ∑ x, rectVec A B (Sum.inl x) * (colourMatrix col c *ᵥ rectVec A B) (Sum.inl x)
      = s * t * (classEdges col c A B).card := by
    rw [← count, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    have : (colourMatrix col c *ᵥ rectVec A B) (Sum.inl x)
        = ∑ y, if col x y = some c then (if y ∈ B then t else 0) else 0 := by
      change ∑ i, colourMatrix col c (Sum.inl x) i * rectVec A B i = _
      rw [Fintype.sum_sum_type]
      simp only [colourMatrix, fromBlocks_apply₁₁, fromBlocks_apply₁₂, of_apply, Matrix.zero_apply,
        zero_mul, sum_const_zero, zero_add, r2, ite_mul, one_mul]
    rw [this, mul_sum, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [r1]
    by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ B <;> by_cases h3 : col x y = some c <;>
      simp [h1, h2, h3]
  have e2 : ∑ y, rectVec A B (Sum.inr y) * (colourMatrix col c *ᵥ rectVec A B) (Sum.inr y)
      = s * t * (classEdges col c A B).card := by
    rw [← count, sum_comm, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    have : (colourMatrix col c *ᵥ rectVec A B) (Sum.inr y)
        = ∑ x, if col x y = some c then (if x ∈ A then s else 0) else 0 := by
      change ∑ i, colourMatrix col c (Sum.inr y) i * rectVec A B i = _
      rw [Fintype.sum_sum_type]
      simp only [colourMatrix, fromBlocks_apply₂₁, fromBlocks_apply₂₂, of_apply, Matrix.zero_apply,
        zero_mul, sum_const_zero, add_zero, r1, ite_mul, one_mul]
    rw [this, mul_sum, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [r2]
    by_cases h1 : x ∈ A <;> by_cases h2 : y ∈ B <;> by_cases h3 : col x y = some c <;>
      simp [h1, h2, h3, mul_comm]
  unfold qf dotProduct
  rw [Fintype.sum_sum_type, e1, e2]
  have h : s * t * 2 = 1 / √((A.card:ℝ) * B.card) := by
    have h2 : √(2 * (A.card:ℝ)) * √(2 * B.card) = 2 * √((A.card:ℝ) * B.card) := by
      rw [← Real.sqrt_mul (by positivity),
        show 2 * (A.card:ℝ) * (2 * B.card) = 2 ^ 2 * ((A.card:ℝ) * B.card) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
    rw [hs, ht, ← mul_inv, h2, mul_inv, one_div]
    ring
  rw [div_eq_mul_one_div, ← h]
  ring

/-! ### The description of large multiplicities -/

/-- All lists of length at most `n`. -/
def lists (Γ : Type*) [Fintype Γ] [DecidableEq Γ] (n : ℕ) : Finset (List Γ) :=
  (range (n + 1)).biUnion fun k => (univ : Finset (Fin k → Γ)).image List.ofFn

lemma mem_lists {Γ : Type*} [Fintype Γ] [DecidableEq Γ] {n : ℕ} {l : List Γ}
    (h : l.length ≤ n) : l ∈ lists Γ n :=
  mem_biUnion.2 ⟨l.length, mem_range.2 (by omega),
    mem_image.2 ⟨l.get, mem_univ _, List.ofFn_get l⟩⟩

lemma card_lists_le (Γ : Type*) [Fintype Γ] [DecidableEq Γ] (n : ℕ) :
    (lists Γ n).card ≤ (Fintype.card Γ + 1) ^ n := by
  refine card_biUnion_le.trans ?_
  have h1 : ∀ k ∈ range (n + 1), ((univ : Finset (Fin k → Γ)).image List.ofFn).card
      ≤ Fintype.card Γ ^ k := by
    intro k _
    exact card_image_le.trans_eq (by simp)
  refine (sum_le_sum h1).trans ?_
  rw [add_pow]
  refine sum_le_sum fun k hk => ?_
  have hk' : k ≤ n := Nat.lt_succ_iff.1 (mem_range.1 hk)
  simp only [one_pow, mul_one, Nat.cast_id]
  exact Nat.le_mul_of_pos_right _ (Nat.choose_pos hk')

section Main

variable (col) (p η : ℝ)

/-- `log (2N)` where `N` is the number of vertices. -/
noncomputable def logN (α β : Type*) [Fintype α] [Fintype β] : ℝ :=
  Real.log (2 * ((Fintype.card α : ℝ) + Fintype.card β))

/-- The precision used at level `i` in an `a` by `b` rectangle. -/
noncomputable def prec (τ : ℝ) (a b i : ℕ) : ℝ := τ * i / √((a:ℝ) * b)

/-- The family of descriptions at level `i`. -/
noncomputable def family (τ : ℝ) (a b i : ℕ) : Finset (List (Used col × Bool)) :=
  lists _ ⌊4 * Real.log ((Fintype.card α : ℝ) + Fintype.card β) / prec τ a b i ^ 2⌋₊

/-- The colours decoded from a description. -/
noncomputable def decoded (τ : ℝ) (a b i : ℕ) (l : List (Used col × Bool)) :
    Finset (Used col) :=
  univ.filter fun c => (1 - τ) * i ≤
    √((a:ℝ) * b) * pred (fun c : Used col => colourMatrix col c.1) (prec τ a b i) l c

/-- The first sampling event, over the decoded colour sets. -/
def Good1 (τ : ℝ) (ξ : γ → Bool) : Prop :=
  ∀ a b i : ℕ, a ≤ Fintype.card α → b ≤ Fintype.card β → 1 ≤ i → i ≤ a → i ≤ b →
    ∀ l ∈ family col τ a b i,
      |∑ c ∈ decoded col τ a b i l, (bit (ξ c.1) - p)|
        ≤ τ * p * (decoded col τ a b i l).card
          + 4 * (8 * logN α β ^ 2 * (a * b) / (τ ^ 2 * i ^ 2) + 20 * logN α β) / τ

/-- The second sampling event, over truncated multiplicities of all rectangles. -/
def Good2 (τ : ℝ) (ξ : γ → Bool) : Prop :=
  ∀ (U : Finset α) (W : Finset β),
    |∑ c : Used col, min 2 ((classEdges col c.1 U W).card : ℝ) * (bit (ξ c.1) - p)|
      ≤ τ * p * (∑ c : Used col, min 2 ((classEdges col c.1 U W).card : ℝ))
        + 80 * ((U.card : ℝ) + W.card) * logN α β / τ

variable {col p η}

lemma sum_image_weight (S : Finset (Used col)) (f : γ → ℝ) :
    ∑ c : γ, (if c ∈ S.image Subtype.val then (1:ℝ) else 0) * f c = ∑ c ∈ S, f c.1 := by
  simp only [ite_mul, one_mul, zero_mul]
  rw [sum_ite_mem, univ_inter, sum_image]
  exact fun a _ b _ h => Subtype.ext h

lemma sum_used_weight (w f : γ → ℝ) (hw : ∀ c, (∀ x y, col x y ≠ some c) → w c = 0) :
    ∑ c : γ, w c * f c = ∑ c : Used col, w c.1 * f c.1 :=
  (sum_used (fun c => w c * f c) fun c hc => by rw [hw c hc, zero_mul]).symm

lemma two_le_logN (h : 2 ≤ Fintype.card α + Fintype.card β) : 1 ≤ logN α β := by
  have h4 : (4:ℝ) ≤ 2 * ((Fintype.card α : ℝ) + Fintype.card β) := by
    have : (2:ℝ) ≤ (Fintype.card α : ℝ) + Fintype.card β := by exact_mod_cast h
    linarith
  unfold logN
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

lemma sum_pow_nonempty (x : ℝ) (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∑ U ∈ univ.filter (fun U : Finset ι => U.Nonempty), x ^ U.card
      = (x + 1) ^ Fintype.card ι - 1 := by
  have h := Finset.sum_pow_mul_eq_add_pow x 1 (univ : Finset ι)
  simp only [one_pow, mul_one, powerset_univ, card_univ] at h
  have e : (univ.filter fun U : Finset ι => U.Nonempty) = univ.erase ∅ := by
    ext U
    simp [nonempty_iff_ne_empty]
  rw [e, ← h, ← sum_erase_add univ _ (mem_univ (∅ : Finset ι)), card_empty, pow_zero,
    add_sub_cancel_right]

/-- Both sampling events hold except with probability at most `N⁻¹⁰`. -/
lemma Pr_bad (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hN : 2 ≤ Fintype.card α + Fintype.card β) :
    Pr p (fun ξ => ¬ (Good1 col p τ ξ ∧ Good2 col p τ ξ))
      ≤ (((Fintype.card α : ℝ) + Fintype.card β) ^ 10)⁻¹ := by
  set na := Fintype.card α with hna
  set nb := Fintype.card β with hnb
  set N : ℝ := (na:ℝ) + nb with hNdef
  set L := logN α β with hL
  have hN2 : (2:ℝ) ≤ N := by rw [hNdef]; exact_mod_cast hN
  have hL1 : 1 ≤ L := two_le_logN hN
  have hLlog : L = Real.log (2 * N) := rfl
  set x : ℝ := Real.exp (-(20 * L)) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hxval : x = ((2 * N) ^ 20)⁻¹ := by
    rw [hx, Real.exp_neg, hLlog, show (20:ℝ) = ((20:ℕ):ℝ) by norm_num, Real.exp_nat_mul,
      Real.exp_log (by linarith)]
  -- the first event
  let I : Finset (ℕ × ℕ × ℕ) := ((Icc 1 na) ×ˢ (Icc 1 nb) ×ˢ (Icc 1 (na + nb))).filter
    fun q => 1 ≤ q.2.2 ∧ q.2.2 ≤ q.1 ∧ q.2.2 ≤ q.2.1
  let E1 : ℕ × ℕ × ℕ → (γ → Bool) → Prop := fun q ξ =>
    ∃ l ∈ family col τ q.1 q.2.1 q.2.2,
      τ * p * (decoded col τ q.1 q.2.1 q.2.2 l).card
        + 4 * (8 * L ^ 2 * (q.1 * q.2.1) / (τ ^ 2 * (q.2.2:ℝ) ^ 2) + 20 * L) / τ
        < |∑ c ∈ decoded col τ q.1 q.2.1 q.2.2 l, (bit (ξ c.1) - p)|
  have bern : ∀ (S : Finset (Used col)) (t : ℝ),
      Pr p (fun ξ : γ → Bool => τ * p * S.card + 4 * t / τ < |∑ c ∈ S, (bit (ξ c.1) - p)|)
        ≤ 2 * Real.exp (-t) := by
    intro S t
    have := Pr_bernstein (ι := γ) hp0 hp1
      (fun c => if c ∈ S.image Subtype.val then 1 else 0)
      (fun c => by split <;> norm_num) (fun c => by split <;> norm_num)
      (t := t) hτ0 hτ1
    have e1 : ∑ c : γ, (if c ∈ S.image Subtype.val then (1:ℝ) else 0) = S.card := by
      have := sum_image_weight S (fun _ => 1)
      simpa using this
    have e2 : ∀ ξ : γ → Bool,
        ∑ c : γ, (if c ∈ S.image Subtype.val then (1:ℝ) else 0) * (bit (ξ c) - p)
          = ∑ c ∈ S, (bit (ξ c.1) - p) := fun ξ => sum_image_weight S (fun c => bit (ξ c) - p)
    simp only [e1, e2] at this
    exact this
  have one : ∀ q ∈ I, Pr p (E1 q) ≤ 2 * x := by
    rintro ⟨a, b, i⟩ hq
    simp only [I, mem_filter, mem_product, mem_Icc] at hq
    obtain ⟨⟨-, -, -⟩, hi1, hia, hib⟩ := hq
    set t := 8 * L ^ 2 * ((a:ℝ) * b) / (τ ^ 2 * (i:ℝ) ^ 2) + 20 * L with ht
    have hcard : ((family col τ a b i).card : ℝ)
        ≤ Real.exp (8 * L ^ 2 * ((a:ℝ) * b) / (τ ^ 2 * (i:ℝ) ^ 2)) := by
      have hi0 : (0:ℝ) < i := by exact_mod_cast hi1
      have ha0 : (0:ℝ) < a := by exact_mod_cast (lt_of_lt_of_le hi1 hia)
      have hb0 : (0:ℝ) < b := by exact_mod_cast (lt_of_lt_of_le hi1 hib)
      have hu2 : prec τ a b i ^ 2 = τ ^ 2 * i ^ 2 / (a * b) := by
        rw [prec, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
      set n := ⌊4 * Real.log N / prec τ a b i ^ 2⌋₊ with hn
      have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
      have hlogN' : Real.log N ≤ L := by
        rw [hLlog]; exact Real.log_le_log (by linarith) (by linarith)
      have hnle : (n:ℝ) ≤ 4 * L * (a * b) / (τ ^ 2 * i ^ 2) := by
        refine (Nat.floor_le (div_nonneg (by linarith) (sq_nonneg _))).trans ?_
        rw [hu2, div_div_eq_mul_div]
        gcongr
      have hcu : (2 * Fintype.card (Used col) + 1 : ℝ) ≤ (2 * N) ^ 2 := by
        have h1 : (Fintype.card (Used col) : ℝ) ≤ na * nb := by
          exact_mod_cast card_used_le (col := col)
        have h2 : (na:ℝ) * nb * 4 ≤ N ^ 2 := by
          rw [hNdef]; nlinarith [sq_nonneg ((na:ℝ) - nb)]
        nlinarith
      have hc : ((family col τ a b i).card : ℝ) ≤ (2 * Fintype.card (Used col) + 1 : ℝ) ^ n := by
        have := card_lists_le (Used col × Bool) n
        rw [Fintype.card_prod, Fintype.card_bool, mul_comm] at this
        have e : family col τ a b i = lists (Used col × Bool) n := by
          rw [family, hn, hNdef, hna, hnb]
        rw [e]
        exact_mod_cast this
      refine hc.trans ?_
      have hlog : Real.log (2 * Fintype.card (Used col) + 1) ≤ 2 * L := by
        refine (Real.log_le_log (by positivity) hcu).trans_eq ?_
        rw [Real.log_pow, hLlog]; norm_num
      rw [← Real.exp_log (show (0:ℝ) < (2 * Fintype.card (Used col) + 1 : ℝ) ^ n by positivity),
        Real.log_pow]
      apply Real.exp_le_exp.2
      refine (mul_le_mul hnle hlog (Real.log_nonneg (by
        have : (0:ℝ) ≤ Fintype.card (Used col) := Nat.cast_nonneg _
        linarith)) (by positivity)).trans_eq ?_
      ring
    refine (Pr_exists_le hp0 hp1 _ _).trans ?_
    refine (sum_le_sum fun l _ => bern (decoded col τ a b i l) t).trans ?_
    rw [sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hcard (by positivity)).trans_eq ?_
    rw [hx, ht, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  have hE1 : Pr p (fun ξ => ∃ q ∈ I, E1 q ξ) ≤ 2 * N ^ 3 * x := by
    refine (Pr_exists_le hp0 hp1 I E1).trans ((sum_le_sum one).trans ?_)
    rw [sum_const, nsmul_eq_mul]
    have hI : (I.card : ℝ) ≤ N ^ 3 := by
      have : I.card ≤ na * (nb * (na + nb)) := by
        refine (card_filter_le _ _).trans_eq ?_
        rw [card_product, card_product, Nat.card_Icc, Nat.card_Icc, Nat.card_Icc]
        simp only [Nat.add_sub_cancel]
      have h' : (I.card : ℝ) ≤ na * (nb * N) := by
        rw [hNdef]; exact_mod_cast this
      refine h'.trans ?_
      have h1 : (na:ℝ) ≤ N := by rw [hNdef]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      have h2 : (nb:ℝ) ≤ N := by rw [hNdef]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
      refine (mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (by linarith)) (by positivity)
        (by linarith)).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_right hI (by positivity : (0:ℝ) ≤ 2 * x)]
  -- the second event
  let J : Finset (Finset α × Finset β) :=
    (univ.filter fun U : Finset α => U.Nonempty) ×ˢ (univ.filter fun W : Finset β => W.Nonempty)
  let E2 : Finset α × Finset β → (γ → Bool) → Prop := fun q ξ =>
    τ * p * (∑ c : Used col, min 2 ((classEdges col c.1 q.1 q.2).card : ℝ))
        + 4 * (20 * ((q.1.card : ℝ) + q.2.card) * L) / τ
      < |∑ c : Used col, min 2 ((classEdges col c.1 q.1 q.2).card : ℝ) * (bit (ξ c.1) - p)|
  have two : ∀ q ∈ J, Pr p (E2 q) ≤ 2 * (x ^ q.1.card * x ^ q.2.card) := by
    rintro ⟨U, W⟩ _
    set w : γ → ℝ := fun c => min 2 ((classEdges col c U W).card : ℝ) with hw
    have hw0 : ∀ c, (∀ x y, col x y ≠ some c) → w c = 0 := by
      intro c hc
      have : classEdges col c U W = ∅ := filter_eq_empty_iff.2 fun q _ => hc _ _
      simp [hw, this]
    have := Pr_bernstein (ι := γ) hp0 hp1 w
      (fun c => le_min (by norm_num) (Nat.cast_nonneg _)) (fun c => min_le_left _ _)
      (t := 20 * ((U.card : ℝ) + W.card) * L) hτ0 hτ1
    have e1 : ∑ c : γ, w c = ∑ c : Used col, w c.1 := (sum_used w hw0).symm
    have e2 : ∀ ξ : γ → Bool, ∑ c : γ, w c * (bit (ξ c) - p)
        = ∑ c : Used col, w c.1 * (bit (ξ c.1) - p) :=
      fun ξ => sum_used_weight w (fun c => bit (ξ c) - p) hw0
    simp only [e1, e2] at this
    refine this.trans_eq ?_
    rw [← pow_add, hx, ← Real.exp_nat_mul]
    congr 2
    push_cast
    ring
  have small : ∀ n : ℕ, (n:ℝ) ≤ N → (x + 1) ^ n - 1 ≤ 2 * N * x := by
    intro n hn
    have h1 : (x + 1) ^ n ≤ Real.exp (n * x) := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) n
    have hNx : N * x ≤ 1 := by
      rw [hxval, ← div_eq_mul_inv, div_le_one (by positivity)]
      exact (by linarith : N ≤ 2 * N).trans (le_self_pow₀ (by linarith) (by norm_num))
    have hnx : (n:ℝ) * x ≤ 1 := (mul_le_mul_of_nonneg_right hn hx0.le).trans hNx
    have h0 : 0 ≤ (n:ℝ) * x := mul_nonneg (Nat.cast_nonneg _) hx0.le
    have h2 := (abs_le.1 (Real.abs_exp_sub_one_le (x := n * x)
      (by rwa [abs_of_nonneg h0]))).2
    rw [abs_of_nonneg h0] at h2
    nlinarith [mul_le_mul_of_nonneg_right hn hx0.le]
  have hE2 : Pr p (fun ξ => ∃ q ∈ J, E2 q ξ) ≤ 8 * N ^ 2 * x ^ 2 := by
    refine (Pr_exists_le hp0 hp1 J E2).trans ((sum_le_sum two).trans ?_)
    rw [← mul_sum]
    have e : ∑ q ∈ J, x ^ q.1.card * x ^ q.2.card
        = ((x + 1) ^ na - 1) * ((x + 1) ^ nb - 1) := by
      rw [sum_product, hna, hnb, ← sum_pow_nonempty x α, ← sum_pow_nonempty x β, sum_mul_sum]
    rw [e]
    have a1 := small na (by rw [hNdef]; exact le_add_of_nonneg_right (Nat.cast_nonneg _))
    have a2 := small nb (by rw [hNdef]; exact le_add_of_nonneg_left (Nat.cast_nonneg _))
    have a3 : 0 ≤ (x + 1) ^ nb - 1 := by
      have := one_le_pow₀ (M₀ := ℝ) (a := x + 1) (by linarith) (n := nb)
      linarith
    have := mul_le_mul a1 a2 a3 (by positivity)
    nlinarith
  have cover : Pr p (fun ξ => ¬ (Good1 col p τ ξ ∧ Good2 col p τ ξ))
      ≤ Pr p (fun ξ => (∃ q ∈ I, E1 q ξ) ∨ (∃ q ∈ J, E2 q ξ)) := by
    refine Pr_mono hp0 hp1 fun ξ h => ?_
    by_contra hc
    push Not at hc
    obtain ⟨c1, c2⟩ := hc
    refine h ⟨fun a b i ha hb hi hia hib l hl => ?_, fun U W => ?_⟩
    · have hq : (a, b, i) ∈ I := by
        simp only [I, mem_filter, mem_product, mem_Icc]
        exact ⟨⟨by omega, by omega, by omega⟩, hi, hia, hib⟩
      have := c1 (a, b, i) hq
      simp only [E1, not_exists, not_and, not_lt] at this
      exact this l hl
    · by_cases hU : U.Nonempty ∧ W.Nonempty
      · have hq : (U, W) ∈ J := by
          simp only [J, mem_product, mem_filter, mem_univ, true_and]
          exact hU
        have := c2 (U, W) hq
        simp only [E2, not_lt] at this
        refine this.trans_eq ?_
        rw [← hL]
        ring
      · have : ∀ c : γ, classEdges col c U W = ∅ := by
          intro c
          refine filter_eq_empty_iff.2 fun q hq => (hU ?_).elim
          exact ⟨⟨q.1, (mem_product.1 hq).1⟩, ⟨q.2, (mem_product.1 hq).2⟩⟩
        have h0 : ∀ c : γ, min (2:ℝ) ((classEdges col c U W).card : ℝ) = 0 := by
          intro c
          rw [this, card_empty, Nat.cast_zero, min_eq_right (by norm_num)]
        simp only [h0, zero_mul, sum_const_zero, abs_zero, mul_zero, zero_add]
        have : (0:ℝ) ≤ logN α β := le_trans zero_le_one hL1
        positivity
  refine cover.trans ((Pr_or_le hp0 hp1 _ _).trans ((add_le_add hE1 hE2).trans ?_))
  have hxx : x ≤ (N ^ 20)⁻¹ * (1 / 1048576) := by
    rw [hxval, mul_pow, mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  have hx1 : x ≤ 1 := by
    rw [hx]
    exact Real.exp_le_one_iff.2 (by linarith)
  have h8 : 8 * N ^ 2 * x ^ 2 ≤ 2 * N ^ 3 * x := by
    have : 8 * x ≤ 2 * N := by
      have hxs : x ≤ 1 / 2 := by
        refine hxx.trans ?_
        have : (N ^ 20)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
        linarith
      linarith
    have := mul_le_mul_of_nonneg_left this (show 0 ≤ N ^ 2 * x by positivity)
    nlinarith
  refine (add_le_add le_rfl h8).trans ?_
  have hfin : 4 * N ^ 3 * x ≤ (N ^ 10)⁻¹ := by
    have h1 := mul_le_mul_of_nonneg_left hxx (show (0:ℝ) ≤ 4 * N ^ 3 by positivity)
    refine h1.trans ?_
    have hN0 : (0:ℝ) < N := by linarith
    have e : 4 * N ^ 3 * ((N ^ 20)⁻¹ * (1 / 1048576)) = (N ^ 10)⁻¹ * (4 / 1048576 * (N ^ 7)⁻¹) := by
      field_simp
    rw [e]
    have h7 : (N ^ 7)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith))
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine le_trans ?_ hfin
  exact le_of_eq (by ring)

lemma Ex_card_filter {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (q : ℝ) :
    Ex q (fun ζ : ι → Bool => ((S.filter fun x => ζ x).card : ℝ)) = q * S.card := by
  have e : (fun ζ : ι → Bool => ((S.filter fun x => ζ x).card : ℝ))
      = fun ζ => ∑ x ∈ S, bit (ζ x) := by
    funext ζ
    rw [natCast_card_filter]
    rfl
  rw [e, Ex_sum, sum_congr rfl fun x _ => Ex_bit q x, sum_const, nsmul_eq_mul, mul_comm]

lemma absorb {E P K τ η : ℝ} (hτ : τ = η / 32) (h32 : τ ≤ 1 / 32) (h0 : 0 < τ) (hP : 0 ≤ P)
    (hK : 0 ≤ K) (h : E ≤ 4 * τ * E + (9 + 4 * τ) * τ * P + K) :
    E ≤ η * P + 2 * K := by
  have c1 : (9 + 4 * τ) * τ ≤ (1 - 4 * τ) * η := by
    have : η = 32 * τ := by rw [hτ]; ring
    rw [this]
    nlinarith
  have c2 := mul_le_mul_of_nonneg_right c1 hP
  have h4 : (7/8 : ℝ) ≤ 1 - 4 * τ := by linarith
  have h6 : (1 - 4 * τ) * E ≤ (1 - 4 * τ) * (η * P + 2 * K) := by
    have := mul_le_mul_of_nonneg_right h4 hK
    nlinarith
  exact le_of_mul_le_mul_left h6 (by linarith : (0:ℝ) < 1 - 4 * τ)

set_option maxHeartbeats 2000000 in
-- one long estimate with many local quantities in context
/-- The estimate on one rectangle, given both sampling events. -/
lemma rect_of_good (hcol : IsProper col) (hp0 : 0 ≤ p) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hN : 2 ≤ Fintype.card α + Fintype.card β) {ξ : γ → Bool}
    (g1 : Good1 col p (η / 32) ξ) (g2 : Good2 col p (η / 32) ξ)
    (A : Finset α) (B : Finset β) :
    |(selectedCount col ξ A B : ℝ) - p * edgeCount col A B|
      ≤ η * p * edgeCount col A B
        + 1000000 * (η ^ (-(5:ℝ) / 3) * ((A.card:ℝ) * B.card) ^ ((2:ℝ) / 3)
            * logN α β ^ ((4:ℝ) / 3)
          + η⁻¹ * ((A.card:ℝ) + B.card) * logN α β) := by
  set L := logN α β with hL
  have hL1 : 1 ≤ L := two_le_logN hN
  have hL0 : 0 ≤ L := by linarith
  have rhs0 : 0 ≤ η * p * edgeCount col A B
        + 1000000 * (η ^ (-(5:ℝ) / 3) * ((A.card:ℝ) * B.card) ^ ((2:ℝ) / 3) * L ^ ((4:ℝ) / 3)
          + η⁻¹ * ((A.card:ℝ) + B.card) * L) := by
    have h1 := Real.rpow_nonneg hη0.le (-(5:ℝ) / 3)
    have h2 := Real.rpow_nonneg (by positivity : (0:ℝ) ≤ (A.card:ℝ) * B.card) ((2:ℝ) / 3)
    have h3 := Real.rpow_nonneg hL0 ((4:ℝ) / 3)
    positivity
  rcases (A.card * B.card).eq_zero_or_pos with h0 | h0
  · have e : A ×ˢ B = ∅ := by rw [← card_eq_zero, card_product, h0]
    have e1 : selectedCount col ξ A B = 0 := by simp [selectedCount, e]
    have e2 : edgeCount col A B = 0 := by simp [edgeCount, e]
    rw [e1, e2]
    rw [e2] at rhs0
    simpa using rhs0
  have ha : 0 < A.card := Nat.pos_of_mul_pos_right h0
  have hb : 0 < B.card := Nat.pos_of_mul_pos_left h0
  set a := A.card with haD
  set b := B.card with hbD
  set τ := η / 32 with hτ
  have hτ0 : 0 < τ := by positivity
  have hτ32 : τ ≤ 1 / 32 := by rw [hτ]; linarith
  have hτ1 : τ ≤ 1 := by linarith
  have haR : (1:ℝ) ≤ a := by exact_mod_cast ha
  have hbR : (1:ℝ) ≤ b := by exact_mod_cast hb
  set m : ℝ := (a:ℝ) * b with hm
  have hm1 : 1 ≤ m := one_le_mul_of_one_le_of_one_le haR hbR
  -- the three sixth and cube roots
  set μ : ℝ := m ^ ((1:ℝ) / 6) with hμ
  set lam : ℝ := L ^ ((1:ℝ) / 3) with hlam
  set κ : ℝ := τ ^ ((1:ℝ) / 3) with hκ
  have rp : ∀ (y : ℝ), 0 ≤ y → ∀ (e : ℝ) (n : ℕ), (y ^ e) ^ n = y ^ (e * n) := by
    intro y hy e n
    rw [Real.rpow_mul hy, Real.rpow_natCast]
  have hμ6 : μ ^ 6 = m := by
    rw [hμ, rp m (by positivity)]; norm_num
  have hlam3 : lam ^ 3 = L := by
    rw [hlam, rp L hL0]; norm_num
  have hκ3 : κ ^ 3 = τ := by
    rw [hκ, rp τ hτ0.le]; norm_num
  have hμ1 : 1 ≤ μ := Real.one_le_rpow hm1 (by norm_num)
  have hlam1 : 1 ≤ lam := Real.one_le_rpow hL1 (by norm_num)
  have hκ0 : 0 < κ := Real.rpow_pos_of_pos hτ0 _
  have hκ1 : κ ≤ 1 := Real.rpow_le_one hτ0.le hτ1 (by norm_num)
  set R : ℝ := μ ^ 2 * lam ^ 2 / κ ^ 4 with hR
  have hR1 : 1 ≤ R := by
    rw [hR, one_le_div (by positivity)]
    exact (pow_le_one₀ hκ0.le hκ1).trans
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hμ1) (one_le_pow₀ hlam1))
  have hR0 : 0 < R := by linarith
  set X : ℝ := μ ^ 4 * lam ^ 4 / κ ^ 5 with hX
  have X1 : L ^ 2 * m / (τ ^ 3 * R) = X := by
    rw [hR, hX, ← hμ6, ← hlam3, ← hκ3]
    field_simp
  have hsq : √(m * R) = μ ^ 4 * lam / κ ^ 2 := by
    have : m * R = (μ ^ 4 * lam / κ ^ 2) ^ 2 := by
      rw [hR, ← hμ6]; field_simp
    rw [this, Real.sqrt_sq (by positivity)]
  have X2 : L * √(m * R) / τ = X := by
    rw [hsq, hX, ← hlam3, ← hκ3]
    field_simp
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hm0 : 0 ≤ m := by linarith
  clear_value m R X μ lam κ
  -- the multiplicities
  set r : Used col → ℕ := fun c => (classEdges col c.1 A B).card with hr
  have hrle : ∀ c, r c ≤ min a b := fun c => card_classEdges_le hcol c.1 A B
  set Z : Used col → ℝ := fun c => bit (ξ c.1) - p with hZ
  set s : ℝ := 1 / R with hs
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := by rw [hs, div_le_one hR0]; exact hR1
  set d : ℕ → ℝ := incr s with hd
  have hd0 : ∀ n, 0 ≤ d n := incr_nonneg hs0 hs1
  have hd1 : ∀ n, d n ≤ 1 := incr_le_one hs0 hs1
  -- the decoded sets
  have pred_ex : ∀ i : ℕ, i ∈ Icc 1 (min a b) → ∃ l ∈ family col τ a b i,
      ∀ c : Used col, |(r c : ℝ) - √m * pred (fun c : Used col => colourMatrix col c.1)
        (prec τ a b i) l c| ≤ τ * i := by
    intro i hi
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    have hi0 : (0:ℝ) < i := by exact_mod_cast hi1
    have hsm : 0 < √m := Real.sqrt_pos.2 (by linarith)
    have eprec : prec τ a b i = τ * i / √m := by rw [prec, ← hm]
    have hu0 : 0 < prec τ a b i := eprec ▸ div_pos (mul_pos hτ0 hi0) hsm
    have hu1 : prec τ a b i ≤ 1 := by
      rw [eprec, div_le_one hsm]
      refine (mul_le_of_le_one_left hi0.le hτ1).trans ?_
      refine Real.le_sqrt_of_sq_le ?_
      have i1 : (i:ℝ) ≤ a := by exact_mod_cast le_trans hi2 (min_le_left _ _)
      have i2 : (i:ℝ) ≤ b := by exact_mod_cast le_trans hi2 (min_le_right _ _)
      rw [sq, hm]
      exact mul_le_mul i1 i2 hi0.le (Nat.cast_nonneg _)
    have : Nonempty (α ⊕ β) := by
      obtain ⟨x, _⟩ := card_pos.1 ha
      exact ⟨Sum.inl x⟩
    obtain ⟨l, hlen, hl⟩ := exists_prediction (M := fun c : Used col => colourMatrix col c.1)
      (fun c => colourMatrix_symm c.1) (fun c x => colourMatrix_sq_le hcol c.1 x) hu0 hu1
      (rectVec_norm ha hb)
    refine ⟨l, ?_, fun c => ?_⟩
    · apply mem_lists
      apply Nat.le_floor
      rwa [Fintype.card_sum, Nat.cast_add] at hlen
    · have h1 := hl c
      rw [qf_rectVec, ← haD, ← hbD, ← hm] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 hsm.le
      have e : √m * |(r c : ℝ) / √m - pred (fun c : Used col => colourMatrix col c.1)
          (prec τ a b i) l c|
          = |(r c : ℝ) - √m * pred (fun c : Used col => colourMatrix col c.1)
            (prec τ a b i) l c| := by
        rw [← abs_of_pos hsm, ← abs_mul, abs_of_pos hsm, mul_sub, mul_div_cancel₀ _ hsm.ne']
      have e2 : √m * prec τ a b i = τ * i := by
        rw [eprec, mul_div_cancel₀ _ hsm.ne']
      rwa [e, e2] at h2
  choose! l hlmem hlpred using pred_ex
  set F : ℕ → Finset (Used col) := fun i => decoded col τ a b i (l i) with hF
  have F_of : ∀ i ∈ Icc 1 (min a b), ∀ c, i ≤ r c → c ∈ F i := by
    intro i hi c hc
    have h := (abs_le.1 (hlpred i hi c)).2
    have : (i:ℝ) ≤ r c := by exact_mod_cast hc
    simp only [hF, decoded, mem_filter, mem_univ, true_and, ← hm]
    linarith
  have of_F : ∀ i ∈ Icc 1 (min a b), ∀ c, c ∈ F i → (1 - 2 * τ) * i ≤ r c := by
    intro i hi c hc
    have h := (abs_le.1 (hlpred i hi c)).1
    simp only [hF, decoded, mem_filter, mem_univ, true_and, ← hm] at hc
    linarith
  set Dh : Used col → ℝ := fun c => ∑ n ∈ range (min a b), if c ∈ F (n + 1) then d n else 0
    with hDh
  set D : ℕ → ℝ := fun k => ∑ n ∈ range k, d n with hD
  have memI : ∀ n ∈ range (min a b), n + 1 ∈ Icc 1 (min a b) := by
    intro n hn
    rw [mem_Icc]; rw [mem_range] at hn; omega
  have D_le : ∀ c, D (r c) ≤ Dh c := by
    intro c
    have : D (r c) = ∑ n ∈ range (r c), if c ∈ F (n + 1) then d n else 0 := by
      refine sum_congr rfl fun n hn => ?_
      rw [mem_range] at hn
      rw [ite_eq_left]
      exact F_of _ (memI n (mem_range.2 (lt_of_lt_of_le hn (hrle c)))) c (by omega)
    rw [this]
    refine sum_le_sum_of_subset_of_nonneg (range_mono (hrle c)) fun n _ _ => ?_
    split
    · exact hd0 n
    · exact le_rfl
  have Dh_le : ∀ c, Dh c - D (r c) ≤ 4 * τ * r c := by
    intro c
    have e : Dh c - D (r c) = ∑ n ∈ Ico (r c) (min a b), if c ∈ F (n + 1) then d n else 0 := by
      have : D (r c) = ∑ n ∈ range (r c), if c ∈ F (n + 1) then d n else 0 := by
        refine sum_congr rfl fun n hn => ?_
        rw [mem_range] at hn
        rw [ite_eq_left]
        exact F_of _ (memI n (mem_range.2 (lt_of_lt_of_le hn (hrle c)))) c (by omega)
      rw [this, sum_Ico_eq_sub _ (hrle c)]
    rw [e]
    have h12 : (0:ℝ) < 1 - 2 * τ := by linarith
    set q : ℝ := r c / (1 - 2 * τ) with hq
    have hq0 : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) h12.le
    have hsub : (Ico (r c) (min a b)).filter (fun n => c ∈ F (n + 1)) ⊆ Ico (r c) ⌊q⌋₊ := by
      intro n hn
      rw [mem_filter, mem_Ico] at hn
      rw [mem_Ico]
      refine ⟨hn.1.1, ?_⟩
      have h := of_F _ (memI n (mem_range.2 hn.1.2)) c hn.2
      have : ((n + 1 : ℕ) : ℝ) ≤ q := by
        rw [hq, le_div_iff₀ h12, mul_comm]
        exact h
      have := Nat.le_floor this
      omega
    have hrq : (r c : ℝ) ≤ q := by
      rw [hq, le_div_iff₀ h12]
      nlinarith [Nat.cast_nonneg (α := ℝ) (r c)]
    have hrf : r c ≤ ⌊q⌋₊ := Nat.le_floor hrq
    calc (∑ n ∈ Ico (r c) (min a b), if c ∈ F (n + 1) then d n else 0)
        = ∑ n ∈ (Ico (r c) (min a b)).filter (fun n => c ∈ F (n + 1)), d n := by
          rw [sum_filter]
      _ ≤ ∑ n ∈ (Ico (r c) (min a b)).filter (fun n => c ∈ F (n + 1)), (1:ℝ) :=
          sum_le_sum fun n _ => hd1 n
      _ ≤ ((Ico (r c) ⌊q⌋₊).card : ℝ) := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast card_le_card hsub
      _ = (⌊q⌋₊ : ℝ) - r c := by rw [Nat.card_Ico, Nat.cast_sub hrf]
      _ ≤ q - r c := by linarith [Nat.floor_le hq0]
      _ ≤ 4 * τ * r c := by
          have : q ≤ (1 + 4 * τ) * r c := by
            rw [hq, div_le_iff₀ h12]
            have h8 : 1 ≤ (1 + 4 * τ) * (1 - 2 * τ) := by nlinarith
            nlinarith [mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg (α := ℝ) (r c))]
          linarith
  -- the large multiplicities
  have large : |∑ c, Dh c * Z c| ≤ τ * p * (∑ c, Dh c) + 448 * X := by
    have swap : ∀ w : Used col → ℝ, ∑ c, Dh c * w c
        = ∑ n ∈ range (min a b), d n * ∑ c ∈ F (n + 1), w c := by
      intro w
      simp only [hDh, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_sum]
      simp only [ite_mul, zero_mul]
      rw [sum_ite_mem, univ_inter]
    have h1 : ∑ c, Dh c = ∑ n ∈ range (min a b), d n * (F (n + 1)).card := by
      have := swap (fun _ => 1)
      simpa using this
    have each : ∀ n ∈ range (min a b), |d n * ∑ c ∈ F (n + 1), Z c|
        ≤ τ * p * (d n * (F (n + 1)).card)
          + 112 * L ^ 2 * m / τ ^ 3 * (d n / ((n:ℝ) + 1) ^ 2) := by
      intro n hn
      have hi := memI n hn
      obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
      have ia : n + 1 ≤ a := le_trans hi2 (min_le_left _ _)
      have ib : n + 1 ≤ b := le_trans hi2 (min_le_right _ _)
      have haa : a ≤ Fintype.card α := card_le_univ A
      have hbb : b ≤ Fintype.card β := card_le_univ B
      have h := g1 a b (n + 1) haa hbb hi1 ia ib (l (n + 1)) (hlmem _ hi)
      rw [← hL, ← hm] at h
      have it : (((n + 1 : ℕ)) : ℝ) = (n:ℝ) + 1 := by push_cast; ring
      rw [it] at h
      set i : ℝ := (n:ℝ) + 1 with hidef
      have hi0 : 0 < i := by rw [hidef]; positivity
      have i2m : i ^ 2 ≤ m := by
        have i1 : i ≤ a := by rw [hidef]; exact_mod_cast ia
        have i2 : i ≤ b := by rw [hidef]; exact_mod_cast ib
        rw [sq, hm]; exact mul_le_mul i1 i2 hi0.le (by positivity)
      have tbound : 4 * (8 * L ^ 2 * m / (τ ^ 2 * i ^ 2) + 20 * L) / τ
          ≤ 112 * L ^ 2 * m / τ ^ 3 * (1 / i ^ 2) := by
        have e : 112 * L ^ 2 * m / τ ^ 3 * (1 / i ^ 2)
            = 4 * (28 * L ^ 2 * m / (τ ^ 2 * i ^ 2)) / τ := by
          field_simp
          ring
        rw [e]
        have h20 : 20 * L ≤ 20 * L ^ 2 * m / (τ ^ 2 * i ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          have t1 : τ ^ 2 ≤ 1 := pow_le_one₀ hτ0.le hτ1
          have t2 : τ ^ 2 * i ^ 2 ≤ L * m :=
            mul_le_mul (t1.trans hL1) i2m (sq_nonneg _) hL0
          have := mul_le_mul_of_nonneg_left t2 (show 0 ≤ 20 * L by linarith)
          nlinarith
        have e2 : 28 * L ^ 2 * m / (τ ^ 2 * i ^ 2)
            = 8 * L ^ 2 * m / (τ ^ 2 * i ^ 2) + 20 * L ^ 2 * m / (τ ^ 2 * i ^ 2) := by ring
        rw [e2]
        gcongr
      rw [abs_mul, abs_of_nonneg (hd0 n)]
      refine (mul_le_mul_of_nonneg_left (h.trans (add_le_add le_rfl tbound)) (hd0 n)).trans_eq ?_
      simp only [hF]
      ring
    rw [swap Z]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum each).trans ?_)
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← h1]
    refine add_le_add le_rfl ?_
    have hsum := sum_incr_div_le hR1 (min a b)
    rw [← hs, ← hd] at hsum
    refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
    rw [← X1]
    field_simp
    ring
  -- the small multiplicities
  set φ : Used col → ℝ := fun c => R * trunc s (r c) with hφ
  have split_r : ∀ c, (r c : ℝ) = D (r c) + φ c := by
    intro c
    have := sum_incr hR0.ne' (r c)
    rw [← hs, ← hd] at this
    simp only [hD, hφ]
    linarith
  have hφ0 : ∀ c, 0 ≤ φ c := by
    intro c
    have : ∀ k, 0 ≤ trunc s k := by
      intro k
      induction k with
      | zero => rw [trunc_zero]
      | succ k ih =>
        have h := trunc_succ s k
        have : 0 ≤ atMostOne s k := by
          unfold atMostOne
          have : 0 ≤ 1 - s := by linarith
          positivity
        have := mul_nonneg hs0 this
        linarith
    exact mul_nonneg hR0.le (this _)
  have small : |∑ c, φ c * Z c| ≤ τ * p * (∑ c, φ c) + 160 * X + 80 * L * (a + b) / τ := by
    set qA : ℝ := if √((b:ℝ) / (a * R)) ≤ 1 then
      (if √((a:ℝ) / (b * R)) ≤ 1 then √((b:ℝ) / (a * R)) else 1 / R) else 1 with hqA
    set qB : ℝ := if √((b:ℝ) / (a * R)) ≤ 1 then
      (if √((a:ℝ) / (b * R)) ≤ 1 then √((a:ℝ) / (b * R)) else 1) else 1 / R with hqB
    clear_value qA qB
    have ha0 : (0:ℝ) < a := by linarith
    have hb0 : (0:ℝ) < b := by linarith
    have over : ∀ x y : ℝ, 0 < x → 0 < y → ¬ √(y / (x * R)) ≤ 1 →
        x * R ≤ y ∧ x * R ≤ √(m * R) ∨ x * y ≠ m := by
      intro x y hx hy h
      by_cases hxy : x * y = m
      · left
        have h1 : x * R < y := by
          by_contra hc
          apply h
          rw [Real.sqrt_le_one, div_le_one (by positivity)]
          exact le_of_not_gt hc
        refine ⟨h1.le, Real.le_sqrt_of_sq_le ?_⟩
        have := mul_le_mul_of_nonneg_left h1.le (show 0 ≤ x * R by positivity)
        rw [← hxy]
        nlinarith
      · exact Or.inr hxy
    have facts : 0 ≤ qA ∧ qA ≤ 1 ∧ 0 ≤ qB ∧ qB ≤ 1 ∧ qA * qB = 1 / R ∧
        R * (a * qA + b * qB) ≤ 2 * √(m * R) + a + b := by
      have iR : 1 / R ≤ 1 := hs1
      have iR0 : 0 ≤ 1 / R := hs0
      have hsm0 : 0 ≤ √(m * R) := Real.sqrt_nonneg _
      by_cases h1 : √((b:ℝ) / (a * R)) ≤ 1
      · by_cases h2 : √((a:ℝ) / (b * R)) ≤ 1
        · have eA : qA = √((b:ℝ) / (a * R)) := by rw [hqA, ite_eq_left h1, ite_eq_left h2]
          have eB : qB = √((a:ℝ) / (b * R)) := by rw [hqB, ite_eq_left h1, ite_eq_left h2]
          have ea : (a:ℝ) * qA * R = √(m * R) := by
            rw [eA]
            symm
            have h0 : (0:ℝ) ≤ b / (a * R) ∧ (0:ℝ) ≤ a / (b * R) :=
              ⟨div_nonneg hb0.le (mul_nonneg ha0.le hR0.le),
                div_nonneg ha0.le (mul_nonneg hb0.le hR0.le)⟩
            rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg hm0 hR0.le) (mul_nonneg (mul_nonneg
              (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hR0.le), mul_pow, mul_pow,
              Real.sq_sqrt h0.1, hm]
            field_simp
          have eb : (b:ℝ) * qB * R = √(m * R) := by
            rw [eB]
            symm
            have h0 : (0:ℝ) ≤ b / (a * R) ∧ (0:ℝ) ≤ a / (b * R) :=
              ⟨div_nonneg hb0.le (mul_nonneg ha0.le hR0.le),
                div_nonneg ha0.le (mul_nonneg hb0.le hR0.le)⟩
            rw [Real.sqrt_eq_iff_eq_sq (mul_nonneg hm0 hR0.le) (mul_nonneg (mul_nonneg
              (Nat.cast_nonneg _) (Real.sqrt_nonneg _)) hR0.le), mul_pow, mul_pow,
              Real.sq_sqrt h0.2, hm]
            field_simp
          refine ⟨eA ▸ Real.sqrt_nonneg _, eA ▸ h1, eB ▸ Real.sqrt_nonneg _, eB ▸ h2, ?_, ?_⟩
          · rw [eA, eB, ← Real.sqrt_mul
              (div_nonneg hb0.le (mul_nonneg ha0.le hR0.le)),
              show (b:ℝ) / (a * R) * (a / (b * R)) = (1 / R) ^ 2 by field_simp,
              Real.sqrt_sq iR0]
          · nlinarith
        · have eA : qA = 1 / R := by rw [hqA, ite_eq_left h1, ite_eq_right h2]
          have eB : qB = 1 := by rw [hqB, ite_eq_left h1, ite_eq_right h2]
          have o := over b a hb0 ha0 h2
          rcases o with ⟨o1, o2⟩ | o
          swap
          · exact (o (by rw [hm, mul_comm])).elim
          refine ⟨eA ▸ iR0, eA ▸ iR, eB ▸ zero_le_one, eB.le, by rw [eA, eB, mul_one], ?_⟩
          have e : R * ((a:ℝ) * qA + b * qB) = a + b * R := by rw [eA, eB]; field_simp
          rw [e]; linarith
      · have eA : qA = 1 := by rw [hqA, ite_eq_right h1]
        have eB : qB = 1 / R := by rw [hqB, ite_eq_right h1]
        rcases over a b ha0 hb0 h1 with ⟨o1, o2⟩ | o
        swap
        · exact (o hm.symm).elim
        refine ⟨eA ▸ zero_le_one, eA.le, eB ▸ iR0, eB ▸ iR, by rw [eA, eB, one_mul], ?_⟩
        have e : R * ((a:ℝ) * qA + b * qB) = a * R + b := by rw [eA, eB]; field_simp
        rw [e]; linarith
    obtain ⟨qA0, qA1, qB0, qB1, qAB, qsum⟩ := facts
    set U : (α → Bool) → Finset α := fun ζ => A.filter fun x => ζ x with hU
    set W : (β → Bool) → Finset β := fun ζ => B.filter fun y => ζ y with hW
    have kept_eq : ∀ (c : γ) ζ ζ', (classEdges col c (U ζ) (W ζ')).card
        = kept (classEdges col c A B) ζ ζ' := by
      intro c ζ ζ'
      unfold kept classEdges
      congr 1
      ext q
      simp only [mem_filter, mem_product, hU, hW]
      tauto
    set Φ : (α → Bool) → (β → Bool) → ℝ := fun ζ ζ' =>
      ∑ c : Used col, min 2 ((classEdges col c.1 (U ζ) (W ζ')).card : ℝ) * Z c with hΦ
    set Ψ : (α → Bool) → (β → Bool) → ℝ := fun ζ ζ' =>
      ∑ c : Used col, min 2 ((classEdges col c.1 (U ζ) (W ζ')).card : ℝ) with hΨ
    have Emin : ∀ c : Used col, Ex qA (fun ζ => Ex qB (fun ζ' =>
        min 2 ((classEdges col c.1 (U ζ) (W ζ')).card : ℝ))) = trunc s (r c) := by
      intro c
      simp_rw [kept_eq]
      rw [Ex_min_kept _ (classEdges_fst hcol c.1 A B) (classEdges_snd hcol c.1 A B), qAB]
    have avg : ∀ w : Used col → ℝ, Ex qA (fun ζ => Ex qB (fun ζ' =>
        ∑ c : Used col, min 2 ((classEdges col c.1 (U ζ) (W ζ')).card : ℝ) * w c))
        = ∑ c, trunc s (r c) * w c := by
      intro w
      have inner : ∀ ζ, Ex qB (fun ζ' =>
          ∑ c : Used col, min 2 ((classEdges col c.1 (U ζ) (W ζ')).card : ℝ) * w c)
          = ∑ c : Used col, Ex qB (fun ζ' =>
            min 2 ((classEdges col c.1 (U ζ) (W ζ')).card : ℝ)) * w c := by
        intro ζ
        rw [Ex_sum]
        exact sum_congr rfl fun c _ => Ex_mul_const _ _ _
      simp_rw [inner]
      rw [Ex_sum]
      exact sum_congr rfl fun c _ => by rw [Ex_mul_const, Emin]
    have e1 : ∑ c, φ c * Z c = R * Ex qA (fun ζ => Ex qB (Φ ζ)) := by
      rw [hΦ, avg, mul_sum]
      exact sum_congr rfl fun c _ => by simp only [hφ]; ring
    have e2 : ∑ c, φ c = R * Ex qA (fun ζ => Ex qB (Ψ ζ)) := by
      have := avg (fun _ => 1)
      simp only [mul_one] at this
      rw [hΨ, this, mul_sum]
    have bnd : |Ex qA (fun ζ => Ex qB (Φ ζ))|
        ≤ τ * p * Ex qA (fun ζ => Ex qB (Ψ ζ)) + 80 * L / τ * (a * qA + b * qB) := by
      have pt : ∀ ζ ζ', |Φ ζ ζ'| ≤ τ * p * Ψ ζ ζ'
          + (80 * L / τ * (U ζ).card + 80 * L / τ * (W ζ').card) := by
        intro ζ ζ'
        refine (g2 (U ζ) (W ζ')).trans_eq ?_
        simp only [hΨ]
        rw [← hL]
        ring
      refine (abs_Ex_le qA0 qA1 _).trans ?_
      refine (Ex_mono qA0 qA1 fun ζ => (abs_Ex_le qB0 qB1 _).trans
        (Ex_mono qB0 qB1 (pt ζ))).trans_eq ?_
      have i1 : ∀ ζ, Ex qB (fun ζ' => τ * p * Ψ ζ ζ'
            + (80 * L / τ * (U ζ).card + 80 * L / τ * (W ζ').card))
          = τ * p * Ex qB (Ψ ζ) + (80 * L / τ * (U ζ).card + 80 * L / τ * (qB * b)) := by
        intro ζ
        rw [Ex_add, Ex_add, Ex_const_mul, Ex_const, Ex_const_mul, hbD]
        rw [show Ex qB (fun ζ' => ((W ζ').card : ℝ)) = qB * B.card from Ex_card_filter B qB]
      simp_rw [i1]
      rw [Ex_add, Ex_add, Ex_const_mul, Ex_const_mul, Ex_const,
        show Ex qA (fun ζ => ((U ζ).card : ℝ)) = qA * A.card from Ex_card_filter A qA, ← haD]
      ring
    rw [e1, e2, abs_mul, abs_of_pos hR0]
    refine (mul_le_mul_of_nonneg_left bnd hR0.le).trans ?_
    have h80 : (0:ℝ) ≤ 80 * L / τ := by positivity
    have := mul_le_mul_of_nonneg_left qsum h80
    have e3 : 80 * L / τ * (2 * √(m * R) + a + b) = 160 * X + 80 * L * (a + b) / τ := by
      rw [← X2]; ring
    rw [e3] at this
    linarith
  -- assembly
  have eE : ∑ c : Used col, (r c : ℝ) = edgeCount col A B := sum_class_one A B
  have eS : ∑ c : Used col, (r c : ℝ) * bit (ξ c.1) = selectedCount col ξ A B :=
    sum_class_bit ξ A B
  set e : ℝ := (edgeCount col A B : ℝ) with he
  set ep : ℝ := (selectedCount col ξ A B : ℝ) with hep
  set E : ℝ := |ep - p * e| with hE
  have he0 : 0 ≤ e := Nat.cast_nonneg _
  have rZ : ∑ c, (r c : ℝ) * Z c = ep - p * e := by
    rw [← eS, ← eE, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun c _ => by simp only [hZ]; ring
  have decomp : ep - p * e
      = (∑ c, φ c * Z c) + (∑ c, Dh c * Z c) - ∑ c, (Dh c - D (r c)) * Z c := by
    rw [← rZ, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [split_r c]; ring
  have err : |∑ c, (Dh c - D (r c)) * Z c| ≤ 4 * τ * (ep + p * e) := by
    have : ∀ c, |(Dh c - D (r c)) * Z c| ≤ 4 * τ * ((r c : ℝ) * bit (ξ c.1) + p * r c) := by
      intro c
      have h1 := D_le c
      have h2 := Dh_le c
      have hz : |Z c| ≤ bit (ξ c.1) + p := by
        have := bit_nonneg (ξ c.1)
        simp only [hZ]
        rw [abs_le]; constructor <;> linarith
      rw [abs_mul, abs_of_nonneg (by linarith)]
      refine (mul_le_mul h2 hz (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun c _ => this c).trans_eq ?_)
    rw [← mul_sum, sum_add_distrib, eS, ← mul_sum, eE]
  have tot : (∑ c, φ c) + (∑ c, Dh c) ≤ (1 + 4 * τ) * e := by
    rw [← sum_add_distrib, ← eE, mul_sum]
    refine sum_le_sum fun c _ => ?_
    have := Dh_le c
    have := split_r c
    linarith
  have hep' : ep ≤ E + p * e := by
    have := le_abs_self (ep - p * e)
    linarith
  have main : E ≤ 4 * τ * E + (9 + 4 * τ) * τ * p * e
      + (608 * X + 80 * L * (a + b) / τ) := by
    have h1 : E ≤ |∑ c, φ c * Z c| + |∑ c, Dh c * Z c| + |∑ c, (Dh c - D (r c)) * Z c| := by
      rw [hE, decomp]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have h2 := mul_le_mul_of_nonneg_left tot (show 0 ≤ τ * p by positivity)
    have h3 := mul_le_mul_of_nonneg_left hep' (show 0 ≤ 4 * τ by positivity)
    nlinarith
  have hXnn : 0 ≤ X := hX0
  have hadd : 0 ≤ 80 * L * ((a:ℝ) + b) / τ := by positivity
  have final : E ≤ η * p * e + (1216 * X + 160 * L * (a + b) / τ) := by
    have h := absorb (E := E) (P := p * e) (K := 608 * X + 80 * L * ((a:ℝ) + b) / τ) hτ hτ32 hτ0
      (mul_nonneg hp0 he0) (add_nonneg (mul_nonneg (by norm_num) hXnn) hadd)
      (main.trans_eq (by ring))
    exact h.trans_eq (by ring)
  refine final.trans (add_le_add le_rfl ?_)
  have k5 : κ ^ 5 = τ ^ ((5:ℝ) / 3) := by
    rw [hκ, rp τ hτ0.le]; norm_num
  have m23 : μ ^ 4 = m ^ ((2:ℝ) / 3) := by
    rw [hμ, rp m (by positivity)]; norm_num
  have l43 : lam ^ 4 = L ^ ((4:ℝ) / 3) := by
    rw [hlam, rp L hL0]; norm_num
  have hXb : X ≤ 512 * (η ^ (-(5:ℝ) / 3) * m ^ ((2:ℝ) / 3) * L ^ ((4:ℝ) / 3)) := by
    have h32 : (32:ℝ) ^ ((5:ℝ) / 3) ≤ 512 := by
      have : (32:ℝ) = 2 ^ (5:ℝ) := by norm_num
      rw [this, ← Real.rpow_mul (by norm_num)]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (show (5:ℝ) * (5 / 3) ≤ (9:ℕ) by norm_num)).trans_eq ?_
      rw [Real.rpow_natCast]; norm_num
    have hτi : (τ ^ ((5:ℝ) / 3))⁻¹ = 32 ^ ((5:ℝ) / 3) * η ^ (-(5:ℝ) / 3) := by
      rw [hτ, Real.div_rpow hη0.le (by norm_num), inv_div, neg_div, Real.rpow_neg hη0.le,
        div_eq_mul_inv]
    have e : X = 32 ^ ((5:ℝ) / 3) * (η ^ (-(5:ℝ) / 3) * m ^ ((2:ℝ) / 3) * L ^ ((4:ℝ) / 3)) := by
      rw [hX, div_eq_mul_inv, k5, hτi, m23, l43]; ring
    rw [e]
    refine mul_le_mul_of_nonneg_right h32 ?_
    have h1 := Real.rpow_nonneg hη0.le (-(5:ℝ) / 3)
    have h2 := Real.rpow_nonneg (by positivity : (0:ℝ) ≤ m) ((2:ℝ) / 3)
    have h3 := Real.rpow_nonneg hL0 ((4:ℝ) / 3)
    positivity
  have hadd' : 160 * L * ((a:ℝ) + b) / τ = 5120 * (η⁻¹ * (a + b) * L) := by
    rw [hτ]; field_simp; ring
  rw [hadd']
  have h1 := Real.rpow_nonneg hη0.le (-(5:ℝ) / 3)
  have h2 := Real.rpow_nonneg (by positivity : (0:ℝ) ≤ m) ((2:ℝ) / 3)
  have h3 := Real.rpow_nonneg hL0 ((4:ℝ) / 3)
  have p1 : 0 ≤ η ^ (-(5:ℝ) / 3) * m ^ ((2:ℝ) / 3) * L ^ ((4:ℝ) / 3) := by positivity
  have p2 : 0 ≤ η⁻¹ * ((a:ℝ) + b) * L := by positivity
  nlinarith

open Classical in
/-- **The rectangle theorem.** Colour the edges of a bipartite graph properly and select every
colour independently with probability `p`. With probability at least `1 - N⁻¹⁰`, where `N` is the
number of vertices, every rectangle satisfies the two-sided estimate. -/
theorem rectangle_estimate (col : α → β → Option γ) (hcol : IsProper col) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hN : 2 ≤ Fintype.card α + Fintype.card β) :
    1 - (((Fintype.card α : ℝ) + Fintype.card β) ^ 10)⁻¹
      ≤ Pr p fun ξ : γ → Bool => ∀ (A : Finset α) (B : Finset β),
        |(selectedCount col ξ A B : ℝ) - p * edgeCount col A B|
          ≤ η * p * edgeCount col A B
            + 1000000 * (η ^ (-(5:ℝ) / 3) * ((A.card:ℝ) * B.card) ^ ((2:ℝ) / 3)
                * logN α β ^ ((4:ℝ) / 3)
              + η⁻¹ * ((A.card:ℝ) + B.card) * logN α β) := by
  have bad := Pr_bad (col := col) hp0 hp1 (τ := η / 32) (by positivity) (by linarith) hN
  have mono := Pr_mono (ι := γ) hp0 hp1
    (E := fun ξ => Good1 col p (η / 32) ξ ∧ Good2 col p (η / 32) ξ)
    (F := fun ξ => ∀ (A : Finset α) (B : Finset β),
        |(selectedCount col ξ A B : ℝ) - p * edgeCount col A B|
          ≤ η * p * edgeCount col A B
            + 1000000 * (η ^ (-(5:ℝ) / 3) * ((A.card:ℝ) * B.card) ^ ((2:ℝ) / 3)
                * logN α β ^ ((4:ℝ) / 3)
              + η⁻¹ * ((A.card:ℝ) + B.card) * logN α β))
    (fun ξ h A B => rect_of_good hcol hp0 hη0 hη1 hN h.1 h.2 A B)
  have compl := Pr_compl p (fun ξ : γ → Bool =>
    Good1 col p (η / 32) ξ ∧ Good2 col p (η / 32) ξ)
  linarith

end Main

end RandomCayleyIndependence
