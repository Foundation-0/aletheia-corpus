module

public import AbcConjecture.Foundations.Spectral.Preorder

@[expose] public section

open Finset

namespace AbcFoundations.OrderDual

open ModOne

set_option linter.unusedSectionVars false

variable {V : Type} {X Y X' Y' : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (X' v)] [∀ v, Fintype (Y' v)]

theorem zero_intRestriction [Nonempty V] (T : (∀ v, Y v) → ℚ) : IsIntegerRestriction (0 : (∀ v, X v) → ℚ) T :=
  ⟨fun _ _ _ => 0, fun x => by simp [tensorImage]⟩

theorem intRestriction_sum_of_marks {ι : Type} [Fintype ι] [DecidableEq ι] {S : ι → (∀ v, X v) → ℚ} {T : ι → (∀ v, Y v) → ℚ}
    (μ : ∀ v, Y v → ι) (hμ : ∀ i y, T i y ≠ 0 → ∀ v, μ v (y v) = i) (h : ∀ i, IsIntegerRestriction (S i) (T i)) :
    IsIntegerRestriction (∑ i, S i) (∑ i, T i) := by
  refine (IsIntegerRestriction.sum_zRes_tensorDirectSum (W := fun _ => Y) h).trans
    (IsIntegerRestriction.sub (fun v z => if z.1 = μ v z.2 then 1 else 0) (fun _ z => z.2) fun z => ?_)
  rw [directSum_eq_sum_directSumTerm, Finset.sum_apply, Finset.sum_apply, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hterm : directSumTerm (W := fun _ => Y) T i z = if ∀ v, (z v).1 = i then T i fun v => (z v).2 else 0 := by
    unfold directSumTerm
    split_ifs with hz
    · exact congrArg _ (funext fun v => eq_rec_constant ..)
    · rfl
  rw [hterm]
  by_cases h0 : T i (fun v => (z v).2) = 0
  · simp [h0]
  · simp [hμ i _ h0, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole]

theorem tApprox_weights {ι : Type} [Fintype ι] [Nonempty ι] {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ}
    {T' : (∀ v, Y' v) → ℚ} {θ acc J H M : ℝ} (h : TApprox θ acc J H S T) (φ : ι → (∀ v, X' v) → ∀ v, X v)
    (m : ι → (∀ v, X' v) → ℚ) (hm : ∀ i, Integral (m i)) (hM1 : 1 ≤ M) (hM : ∀ x, ∑ i, |(m i x : ℝ)| ≤ M)
    (hres : ∀ Q : (∀ v, X v) → ℚ, IsIntegerRestriction Q T → IsIntegerRestriction (∑ i, fun x => Q (φ i x) * m i x) T') :
    TApprox θ (acc * M) J (H * M) (∑ i, fun x => S (φ i x) * m i x) T' := by
  obtain ⟨κ, _, R, c, W, hJ, hR, h⟩ := h
  choose w hw using hm
  have key : ∀ (f : (∀ v, X v) → ℝ) (b : ℝ) (x : ∀ v, X' v), 0 ≤ b → (∀ y, |f y| ≤ b) →
      |∑ i, f (φ i x) * m i x| ≤ b * M := fun f b x hb hf => by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_left (hM x) hb))
    rw [mul_sum]
    exact sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf _) (abs_nonneg _)
  refine ⟨κ, _, fun k => ∑ i, fun x => R k (φ i x) * m i x, c, fun x => ∑ i, W (φ i x) * w i x, hJ,
    fun k => ⟨?_, fun x => ?_⟩, fun x => ?_⟩
  · obtain ⟨q, hq, hqH, hZ⟩ := (hR k).1
    refine ⟨q, hq, hqH.trans (le_mul_of_one_le_right ((Nat.cast_nonneg q).trans hqH) hM1), ?_⟩
    convert hres _ hZ using 1
    funext x
    simp [Finset.sum_apply, mul_sum, mul_assoc]
  · simpa [Finset.sum_apply] using key _ H x (zero_le_one.trans (hR k).1.one_le) (hR k).2
  · convert key _ acc x ((abs_nonneg _).trans (h (φ (Classical.arbitrary ι) x))) h using 2
    simp only [Finset.sum_apply, hw, sub_mul, sum_sub_distrib, sum_mul, mul_assoc]
    push_cast
    rw [sum_comm, mul_sum]
    simp only [mul_sum]

def lanes {n : ℕ} (s : Finset (Fin n)) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) : ℚ :=
  ∏ i ∈ s, R fun v => x v i

theorem tensorPow_add_eq_sum_lanes (n : ℕ) (S R : (∀ v, X v) → ℚ) :
    pw n (S + R) = ∑ s : Finset (Fin n), fun x => lanes s S x * lanes sᶜ R x := by
  funext x
  simp only [pw, lanes, Pi.add_apply, Finset.sum_apply]
  exact Fintype.prod_add _ _

theorem integral_lanes {n : ℕ} (s : Finset (Fin n)) {R : (∀ v, X v) → ℚ} (hR : Integral R) :
    Integral (lanes s R) := fun x => by
  choose r hr using hR
  exact ⟨∏ i ∈ s, r fun v => x v i, by simp [lanes, hr]⟩

theorem sum_abs_lanes_le (n : ℕ) (R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    ∑ s : Finset (Fin n), |(lanes sᶜ R x : ℝ)| ≤ Real.exp (l1 R * n) := by
  have h := Fintype.prod_add (fun _ : Fin n => (1 : ℝ)) fun i => |(R fun v => x v i : ℝ)|
  simp only [prod_const_one, one_mul] at h
  simp only [lanes, Rat.cast_prod, abs_prod]
  rw [← h, mul_comm, Real.exp_nat_mul, ← Fin.prod_const]
  refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
  linarith [abs_le_l1 R fun v => x v i, Real.add_one_le_exp (l1 R)]

def Apart (T R : (∀ v, X v) → ℚ) : Prop :=
  ∃ μ : ∀ v, X v → Prop, (∀ x, T x ≠ 0 → ∀ v, μ v (x v)) ∧ ∀ x, R x ≠ 0 → ∀ v, ¬μ v (x v)

theorem Apart.intRestriction_sum_tensorPow_add {T R : (∀ v, X v) → ℚ} (h : Apart T R) {n : ℕ} {Q : Finset (Fin n) → (∀ v, Y v) → ℚ}
    (hQ : ∀ s, IsIntegerRestriction (Q s) fun x => lanes s T x * lanes sᶜ R x) : IsIntegerRestriction (∑ s, Q s) (pw n (T + R)) := by
  classical
  obtain ⟨μ, hT, hR⟩ := h
  rw [tensorPow_add_eq_sum_lanes]
  refine intRestriction_sum_of_marks (fun v x => univ.filter fun i => μ v (x i)) (fun s x hx v => ?_) hQ
  ext i
  simp only [mem_filter, mem_univ, true_and]
  refine ⟨fun hi => by_contra fun his => ?_, fun hi => ?_⟩
  · exact hR _ (prod_ne_zero_iff.1 (right_ne_zero_of_mul hx) i (mem_compl.2 his)) v hi
  · exact hT _ (prod_ne_zero_iff.1 (left_ne_zero_of_mul hx) i hi) v

theorem lanes_map {k n : ℕ} (a : Fin k ↪ Fin n) (S : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    lanes (univ.map a) S x = pw k S fun v j => x v (a j) := prod_map ..

theorem intRestriction_lanes_word {k n : ℕ} (a : Fin k ↪ Fin n) {T : (∀ v, X v) → ℚ} (R : (∀ v, X v) → ℚ)
    {Q : (∀ v, Fin k → X v) → ℚ} (hQ : IsIntegerRestriction Q (pw k T)) :
    IsIntegerRestriction (fun x : ∀ v, Fin n → X v => Q (fun v j => x v (a j)) * lanes (univ.map a)ᶜ R x)
      fun x => lanes (univ.map a) T x * lanes (univ.map a)ᶜ R x := by
  refine (IsIntegerRestriction.sub' (T := kr Q (lanes (univ.map a)ᶜ R)) (fun v x => (fun j => x (a j), x)) fun _ => rfl).trans
    ((hQ.kr (IsIntegerRestriction.refl _)).trans (IsIntegerRestriction.sub' (fun v z => Function.extend a z.1 z.2) fun z => ?_))
  rw [lanes_map, kr]
  simp only [a.injective.extend_apply]
  congr 1
  refine prod_congr rfl fun i hi => congrArg R (funext fun v => (Function.extend_apply' _ _ _ ?_).symm)
  simpa using hi

def layer (n k : ℕ) (S R : (∀ v, X v) → ℚ) : (∀ v, Fin n → X v) → ℚ :=
  ∑ s : Finset (Fin n), fun x => lanes s S x * if s.card = k then lanes sᶜ R x else 0

theorem tensorPow_add_eq_sum_layer (n : ℕ) (S R : (∀ v, X v) → ℚ) (x : ∀ v, Fin n → X v) :
    pw n (S + R) x = ∑ k : Fin (n + 1), layer n k S R x := by
  simp only [tensorPow_add_eq_sum_lanes, layer, Finset.sum_apply]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  have hs : s.card < n + 1 := Nat.lt_succ_of_le ((card_le_univ s).trans_eq (Fintype.card_fin n))
  rw [Fintype.sum_eq_single ⟨s.card, hs⟩ fun k hk => ?_, ite_eq_left rfl]
  rw [ite_eq_right fun e => hk (Fin.ext e.symm), mul_zero]

theorem Apart.tApprox_layer [Nonempty V] {S T R : (∀ v, X v) → ℚ} (h : Apart T R) (hR : Integral R) {n k : ℕ}
    (hk : k ≤ n) {θ acc J H : ℝ} (hA : TApprox θ acc J H (pw k S) (pw k T)) :
    TApprox θ (acc * Real.exp (l1 R * n)) J (H * Real.exp (l1 R * n)) (layer n k S R) (pw n (T + R)) := by
  have ha : ∀ s : Finset (Fin n), ∃ a : Fin k ↪ Fin n, s.card = k → univ.map a = s := fun s => by
    by_cases hs : s.card = k
    · exact ⟨(s.orderEmbOfFin hs).toEmbedding, fun _ => s.map_orderEmbOfFin_univ hs⟩
    · exact ⟨Fin.castLEEmb hk, fun e => absurd e hs⟩
  choose a ha using ha
  have key := tApprox_weights (T' := pw n (T + R)) hA (fun s (x : ∀ v, Fin n → X v) v j => x v (a s j))
    (fun s x => if s.card = k then lanes sᶜ R x else 0) (fun s x => ?_)
    (Real.one_le_exp (mul_nonneg (l1_nonneg R) n.cast_nonneg))
    (fun x => le_trans (sum_le_sum fun s _ => ?_) (sum_abs_lanes_le n R x)) fun Q hQ => h.intRestriction_sum_tensorPow_add fun s => ?_
  · convert key using 1
    refine sum_congr rfl fun s _ => funext fun x => ?_
    split_ifs with hs
    · rw [← lanes_map, ha s hs]
    · simp
  · split_ifs
    exacts [integral_lanes _ hR x, ⟨0, rfl⟩]
  · split_ifs <;> simp
  · by_cases hs : s.card = k
    · simpa only [ha s hs, hs, ite_true] using intRestriction_lanes_word (a s) R hQ
    · simp only [hs, ite_false, mul_zero]
      exact zero_intRestriction _

theorem tApprox_entries [Nonempty V] (S : (∀ v, X v) → ℚ) {T : (∀ v, Y v) → ℚ} (hT : Integral T) (h0 : T ≠ 0)
    (k : ℕ) (θ : ℝ) : TApprox θ 0 (Fintype.card (∀ v, X v)) (l1 T ^ k) S (pw k T) := by
  classical
  have hone : IsBoundedDenomRestriction (l1 T ^ k) (pw 0 T) (pw k T) := IsBoundedDenomRestriction.tensorPow_ratRestriction_of_le hT h0 (abs_le_l1 T) k.zero_le
  refine ⟨∀ v, X v, inferInstance, fun x₀ x => if x = x₀ then 1 else 0, fun x₀ => θ * S x₀, 0, le_rfl,
    fun x₀ => ⟨IsIntegerRestriction.trans_isBoundedDenomRestriction ?_ hone, fun x => ?_⟩, fun x => ?_⟩
  · refine IsIntegerRestriction.sub (fun v x => if x = x₀ v then 1 else 0) (fun _ _ => Fin.elim0) fun x => ?_
    simp [pw, apply_ite (Int.cast : ℤ → ℚ), Fintype.prod_boole, funext_iff]
  · have := hone.one_le
    by_cases hx : x = x₀ <;> simp [hx, this, zero_le_one.trans this]
  · simp [apply_ite (Rat.cast : ℚ → ℝ)]

end AbcFoundations.OrderDual
