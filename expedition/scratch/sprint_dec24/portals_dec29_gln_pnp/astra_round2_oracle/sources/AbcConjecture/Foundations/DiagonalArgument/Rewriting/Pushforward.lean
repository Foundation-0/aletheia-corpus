module

public import AbcConjecture.Foundations.DiagonalArgument.ExpansionStep

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical
open Fintype (card)
noncomputable section
variable {D lo hi : ℕ}

section
variable {Y X : Type} [Fintype Y]
def pushWt (w : Y → WeightRing) (r : Y → X) (x : X) : WeightRing := ∑ y, ind (x = r y) * w y

lemma epochs_pushWt {w : Y → WeightRing} (h : ∀ y, VariablesInRange lo hi (w y)) (r : Y → X) (x : X) : VariablesInRange lo hi (pushWt w r x) :=
  VariablesInRange.sum fun y _ => (IsSignOrZero.ind _).ep.mul (h y)

variable [Fintype X]
lemma sum_push_mul (w : Y → WeightRing) (r : Y → X) (G : X → WeightRing) : ∑ x, pushWt w r x * G x = ∑ y, w y * G (r y) := by
  simp only [pushWt, sum_mul, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_ind' (r y) fun x => w y * G x

lemma sum_nrm_push (w : Y → WeightRing) (r : Y → X) : ∑ x, nrm D (pushWt w r x) ≤ ∑ y, nrm D (w y) := by
  refine (sum_le_sum fun x _ => nrm_sum_le _ _).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun y _ => le_of_eq ?_
  rw [Fintype.sum_eq_single (r y) fun x hx => by rw [ind_neg hx, zero_mul, nrm_zero], ind_pos rfl, one_mul]
end

lemma sum_nrm_mul_le {A B : Type} [Fintype A] [Fintype B] {c m : ℕ} {L : A → WeightRing} {M : A → B → WeightRing}
    (hL : ∑ a, nrm D (L a) ≤ 2 ^ c) (hM : ∀ a, ∑ b, nrm D (M a b) ≤ 2 ^ m) :
    ∑ a, ∑ b, nrm D (L a * M a b) ≤ 2 ^ (c + m) := by
  calc ∑ a, ∑ b, nrm D (L a * M a b) ≤ ∑ a, nrm D (L a) * 2 ^ m := by
        refine sum_le_sum fun a _ => (sum_le_sum fun b _ => nrm_mul_le).trans ?_
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (hM a) (nrm_nonneg _ _)
    _ ≤ 2 ^ (c + m) := by
        rw [← sum_mul, pow_add]
        exact mul_le_mul_of_nonneg_right hL (by positivity)

lemma sum_nrm_le_card {A : Type} [Fintype A] {g m : ℕ} {f : A → WeightRing} (hA : card A ≤ 2 ^ g)
    (hf : ∀ a, nrm D (f a) ≤ 2 ^ m) : ∑ a, nrm D (f a) ≤ 2 ^ (g + m) := by
  refine (sum_le_card_nsmul _ _ _ fun a _ => hf a).trans ?_
  rw [card_univ, nsmul_eq_mul, pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA) (by positivity)

lemma nrm_mul_le_pow {a b : WeightRing} {c m : ℕ} (ha : nrm D a ≤ 2 ^ c) (hb : nrm D b ≤ 2 ^ m) :
    nrm D (a * b) ≤ 2 ^ (c + m) :=
  nrm_mul_le.trans (pow_add (2 : ℝ) c m ▸ mul_le_mul ha hb (nrm_nonneg _ _) (by positivity))

lemma sum_prod_nrm_le {Q A B : Type} [Fintype Q] [Fintype A] [Fintype B] {n m : ℕ} {M : Q → A → B → WeightRing}
    (hQ : card Q ≤ n) (hM : ∀ q, ∑ a, ∑ b, nrm D (M q a b) ≤ 2 ^ m) :
    ∑ y : (Q → A) × (Q → B), ∏ q, nrm D (M q (y.1 q) (y.2 q)) ≤ 2 ^ (n * m) := by
  calc _ = ∏ q, ∑ a, ∑ b, nrm D (M q a b) := by simp only [Fintype.sum_prod_type, ← sum_pi_prod]
    _ ≤ ∏ _ : Q, 2 ^ m :=
        prod_le_prod₀ (fun q _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => nrm_nonneg _ _) fun q _ => hM q
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hQ)

section
variable {K Z A T T' : Type} [AddCommMonoid K] [Fintype Z] [Fintype A] [Fintype T] [Fintype T']
lemma sum_rotate (G : Z → A → T → K) : ∑ z, ∑ a, ∑ b, G z a b = ∑ a, ∑ b, ∑ z, G z a b :=
  sum_comm.trans (sum_congr rfl fun _ _ => sum_comm)

lemma sum_faces (G : (Z × (T' × T) × (T' × T)) × A → K) :
    ∑ q, G q = ∑ a, ∑ b, ∑ q : (Z × T' × T') × A, G ((q.1.1, (q.1.2.1, a), (q.1.2.2, b)), q.2) := by
  simp only [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv
    ⟨fun q => (q.1.2.1.2, q.1.2.2.2, (q.1.1, q.1.2.1.1, q.1.2.2.1), q.2),
      fun p => ((p.2.2.1.1, (p.2.2.1.2.1, p.1), (p.2.2.1.2.2, p.2.1)), p.2.2.2), fun _ => rfl, fun _ => rfl⟩
    _ _ fun _ => rfl
end

namespace FactorsThroughWidthLe
variable {X Y Y' J : Type} {n : ℝ}
lemma nonneg {T : X → Y → WeightRing} (h : FactorsThroughWidthLe n T) : 0 ≤ n :=
  let ⟨_, _, _, _, e, _⟩ := h; (Nat.cast_nonneg _).trans e

lemma sum_right [Fintype Y'] {T : X → Y × Y' → WeightRing} (h : FactorsThroughWidthLe n T) : FactorsThroughWidthLe n fun x y => ∑ b, T x (y, b) :=
  (FactorsThroughWidthLe.sum (X' := Unit) (h.comp Prod.fst id)).congr fun x y => by simp

lemma mul_right {T : X → Y → WeightRing} (h : FactorsThroughWidthLe n T) (f : Y → WeightRing) : FactorsThroughWidthLe n fun x y => T x y * f y :=
  (h.mul (FactorsThroughWidthLe.right f)).mono (mul_one n).le

lemma index [Fintype J] (A : J → X → WeightRing) (B : Y → WeightRing) (j : Y → J) : FactorsThroughWidthLe (card J) fun x y => A (j y) x * B y :=
  ⟨J, inferInstance, A, fun m y => ind (m = j y) * B y, le_rfl, fun x y => by
    simp only [mul_left_comm (A _ x)]
    exact (sum_ind' (j y) fun m => A m x * B y).symm⟩
end FactorsThroughWidthLe

lemma matrix_rank_add_le {X Y : Type} [Fintype Y] (A B : Matrix X Y ℚ) : (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  refine le_trans ?_ (Submodule.finrank_add_le_finrank_add_finrank _ _)
  refine Submodule.finrank_mono ?_
  rw [Matrix.mulVecLin_add]
  exact LinearMap.range_add_le _ _

lemma Frame.Flat.window {Fr : Frame} {i i' j h : ℕ} (hF : Fr.Flat i i' h) (e : i ≤ j) (e' : j < i') :
    1 ≤ j ∧ Fr.H (j - 1) ≤ h ∧ h ≤ Fr.H j :=
  ⟨hF.1.trans e, (hF.sub e e'.le le_rfl).2.1, (hF.2.2 j e e').ge⟩

lemma kept_add_of_flat {Fr : Frame} {i k h : ℕ} {w : WeightRing} (hF : Fr.Flat i (i + k) h) (he : VariablesInRange 0 i w) :
    kept Fr.H (i + k) w = kept Fr.H i w := by
  have all j (hj : j ≤ k) : kept Fr.H (i + j) w = kept Fr.H i w := by
    induction j with
    | zero => rfl
    | succ j ih =>
      obtain ⟨h1, h2, h3⟩ := hF.window (j := i + j) (by omega) (by omega)
      rw [← ih (by omega)]
      exact kept_succ h1 (he.mono le_rfl (Nat.le_add_right ..)) (h2.trans h3)
  exact all k le_rfl

end
end AbcFoundations.Diagonal
