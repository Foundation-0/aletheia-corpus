module

public import AbcConjecture.Foundations.DiagonalArgument.WeightAlgebraDigits
import AbcConjecture.Foundations.DiagonalArgument.ExpansionStep.DroppedParts
import AbcConjecture.Foundations.DiagonalArgument.ExpansionStep.RankBounds

@[expose] public section

namespace AbcFoundations.Diagonal
open Finset SortingNetworks Classical ExpansionStep
open Fintype (card)
noncomputable section
variable {D i : ℕ} {H : ℕ → ℕ}

def Bud {U : Type} [Fintype U] (σ : ℕ) (st : U → UseState) : Prop := ∀ b, #{u | st u = some b} ≤ σ

theorem expansionStep {Y U : Type} [Fintype Y] [Fintype U] {c s h σ : ℕ} (p : UseSizes) (ℓ : Y → ℚ) (I : Y → U → Prop)
    (g : Y → U → UseState → ℚ) (hℓ : ∑ y, |ℓ y| ≤ 2 ^ c) (hpole : ∀ y, TwoPowDvd (-(h : ℤ)) (ℓ y))
    (hg : ∀ y u, ∑ t, g y u t = ind (I y u) ∧ |g y u (some false)| ≤ 1 / 2 ^ p.e ∧
      TwoPowDvd (-p.b) (g y u (some false)) ∧ TwoPowDvd p.ζ (g y u (some true)))
    (hc : c + s ≤ h) (hp : p.Fits h (card U) σ) :
    Cong (1 / 2 ^ s) (∑ y, ℓ y * ∏ u, ind (I y u))
      (∑ y, ℓ y * ∑ st : U → UseState, ind (Bud σ st) * ∏ u, g y u (st u)) := by
  set manyE : Y → ℚ := fun y => ∑ st : U → UseState, ind (σ < #{u | st u = some false}) * ∏ u, g y u (st u)
  set manyZ : Y → ℚ := fun y => ∑ st : U → UseState,
    ind (#{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}) * ∏ u, g y u (st u)
  have hsplit : ∀ y, (∏ u, ind (I y u) : ℚ) =
      ∑ st : U → UseState, ind (Bud σ st) * ∏ u, g y u (st u) + manyE y + manyZ y := fun y => by
    simp only [manyE, manyZ, ← sum_add_distrib, ← add_mul, ← fun u => (hg y u).1, ← sum_pi_prod]
    refine sum_congr rfl fun st _ => ?_
    rw [Bud, ← one_eq_ind_add fun b => #{u | st u = some b}, one_mul]
  have hE : ∀ y, |manyE y| ≤ 1 / 2 ^ h := fun y => by
    refine (abs_sum_many_false_le (g y) (fun u => ?_) fun u => (hg y u).2.1).trans ?_
    · rw [(hg y u).1]
      by_cases hI : I y u <;> simp [hI]
    · rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul, add_comm]
      exact pow_le_pow_right₀ one_le_two hp.1
  have hZ : ∀ y, TwoPowDvd h (manyZ y) := fun y => dvd2_sum fun st _ => by
    by_cases hst : #{u | st u = some false} ≤ σ ∧ σ < #{u | st u = some true}
    · rw [ind_pos hst, one_mul]
      refine dvd2_mono (twoPowDvd_prod_of_many_true (g y) (fun u => (hg y u).1 ▸ dvd2_ind _) (fun u => (hg y u).2.2.1)
        (fun u => (hg y u).2.2.2) st hst.2) ?_
      have : (h : ℤ) + p.b * card U ≤ p.ζ * σ := by exact_mod_cast hp.2
      linarith
    · rw [ind_neg hst, zero_mul]
      exact dvd2_zero
  obtain ⟨z, hz⟩ : TwoPowDvd 0 (∑ y, ℓ y * manyZ y) :=
    dvd2_sum fun y _ => dvd2_mono (dvd2_mul (hpole y) (hZ y)) (by omega)
  rw [zpow_zero, one_mul] at hz
  refine ⟨z, ?_⟩
  simp only [hsplit, mul_add, sum_add_distrib, hz]
  rw [add_assoc, add_sub_cancel_left, add_sub_cancel_right]
  calc |∑ y, ℓ y * manyE y| ≤ ∑ y, |ℓ y| * (1 / 2 ^ h) :=
        (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun y _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hE y) (abs_nonneg _))
    _ ≤ 2 ^ c * (1 / 2 ^ h) := by rw [← sum_mul]; gcongr
    _ ≤ 1 / 2 ^ s := by
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, one_mul]
        exact pow_le_pow_right₀ one_le_two hc

private lemma nrm_words_le {U : Type} [Fintype U] {m u σ : ℕ} (g : U → UseState → WeightRing) (hg : ∀ v t, nrm D (g v t) ≤ 2 ^ m)
    (hU : card U ≤ u) : nrm D (∑ st : U → UseState, ind (Bud σ st) * ∏ v, g v (st v)) ≤ 2 ^ (u * (m + 2)) :=
  calc _ ≤ ∑ st : U → UseState, ∏ v, nrm D (g v (st v)) :=
        (nrm_sum_le _ _).trans (sum_le_sum fun st _ => nrm_mul_le.trans
          ((mul_le_of_le_one_left (nrm_nonneg _ _) (nrm_ind_le _)).trans (nrm_prod_le _ _)))
    _ = ∏ v, ∑ t, nrm D (g v t) := sum_pi_prod fun v t => nrm D (g v t)
    _ ≤ ∏ _v : U, (2 : ℝ) ^ (m + 2) := by
        refine prod_le_prod₀ (fun v _ => sum_nonneg fun t _ => nrm_nonneg _ _) fun v _ => ?_
        rw [sum_useState, pow_add]
        linarith [hg v none, hg v (some true), hg v (some false), pow_pos (two_pos : (0 : ℝ) < 2) m]
    _ ≤ _ := by
        rw [prod_const, card_univ, ← pow_mul, mul_comm]
        exact pow_le_pow_right₀ one_le_two (Nat.mul_le_mul_right _ hU)

theorem expansion_truncation_step {Y U : Type} [Fintype Y] [Fintype U] {c s h u σ : ℕ} {p : UseSizes} (L : Y → WeightRing) (I : Y → U → Prop)
    (g : Y → U → UseState → WeightRing) (hi : 1 ≤ i) (h0 : H (i - 1) ≤ h) (h1 : h ≤ H i) (hL : ∀ y, VariablesInRange 0 i (L y))
    (hn : ∑ y, nrm D (L y) ≤ 2 ^ c) (hg : ∀ y u, Tri D i p (I y u) (g y u)) (hU : card U ≤ u)
    (hc : c + u * (p.m + 2) + s ≤ h) (hp : p.Fits h u σ) :
    Cong (2 / 2 ^ s) (kept H i (∑ y, L y * ∏ u, ind (I y u)))
      (kept H (i + 1) (∑ y, L y * ∑ st : U → UseState, ind (Bud σ st) * ∏ u, g y u (st u))) := by
  have hkept : ∀ b : Y → WeightRing, (∀ y, VariablesInRange i (i + 1) (b y)) →
      kept H i (∑ y, L y * b y) = ∑ y, kept H i (L y) * ev (b y) := fun b hb =>
    (keptValueOn_sum _ _).trans (sum_congr rfl fun y _ => keptValueOn_mul_of_variablesInRange (inTruncationWindow_shift le_rfl) (hb y))
  have hep : ∀ y, VariablesInRange i (i + 1) (∑ st : U → UseState, ind (Bud σ st) * ∏ u, g y u (st u)) := fun y =>
    VariablesInRange.sum fun st _ => (IsSignOrZero.ind _).ep.mul (VariablesInRange.prod fun v _ => (hg y v).ep _)
  have hev : ∀ y, ev (∑ st : U → UseState, ind (Bud σ st) * ∏ u, g y u (st u)) =
      ∑ st : U → UseState, ind (Bud σ st) * ∏ u, ev (g y u (st u)) := fun y =>
    (keptValueOn_sum _ _).trans (sum_congr rfl fun st _ => by rw [← ev, ev_mul, ev_ind, ev_prod])
  have hℓ : ∑ y, |kept H i (L y)| ≤ 2 ^ c := by
    have : ∑ y, (|kept H i (L y)| : ℝ) ≤ 2 ^ c := (sum_le_sum fun y _ => abs_kept_le hi (hL y)).trans hn
    exact_mod_cast this
  have hA := expansionStep (s := s) p (fun y => kept H i (L y)) I (fun y v t => ev (g y v t)) hℓ
    (fun y => dvd2_mono (kept_pole hi (hL y)) (neg_le_neg (Int.ofNat_le.2 h0)))
    (fun y v => ⟨(hg y v).sum, (hg y v).small, (hg y v).pole, (hg y v).div⟩) (by omega)
    ⟨by have := hp.1; omega, (Nat.add_le_add_left (Nat.mul_le_mul_left _ hU) _).trans hp.2⟩
  have hT : Cong (1 / 2 ^ s) (kept H i (∑ y, L y * ∑ st : U → UseState, ind (Bud σ st) * ∏ u, g y u (st u)))
      (kept H (i + 1) (∑ y, L y * ∑ st : U → UseState, ind (Bud σ st) * ∏ u, g y u (st u))) := by
    refine trunc (D := D) (c := c + u * (p.m + 2))
      (VariablesInRange.sum fun y _ => ((hL y).mono le_rfl i.le_succ).mul ((hep y).mono i.zero_le le_rfl)) ?_ (hc.trans h1)
    calc _ ≤ ∑ y, nrm D (L y) * 2 ^ (u * (p.m + 2)) :=
          (nrm_sum_le _ _).trans (sum_le_sum fun y _ => nrm_mul_le.trans (mul_le_mul_of_nonneg_left
            (nrm_words_le (g y) (fun v => (hg y v).norm) hU) (nrm_nonneg _ _)))
      _ ≤ _ := by rw [← sum_mul, pow_add]; gcongr
  rw [hkept _ hep] at hT
  rw [hkept _ fun y => (IsSignOrZero.prod fun v => IsSignOrZero.ind (I y v)).ep]
  simp only [hev] at hT
  simp only [ev_prod, ev_ind]
  exact (hA.trans hT).mono (le_of_eq (by ring))

lemma Tri.idle (p : UseSizes) : Tri D i p True fun s => ind (s = none) where
  ep _ := (IsSignOrZero.ind _).ep
  sum := by simp [ev_ind]
  small := by rw [ev_ind]; simp
  pole := ⟨0, by rw [ev_ind]; simp⟩
  div := ⟨0, by rw [ev_ind]; simp⟩
  norm _ := (nrm_ind_le _).trans (one_le_pow₀ one_le_two)

lemma Tri.mono {p p' : UseSizes} {I : Prop} {g : UseState → WeightRing} (h : Tri D i p I g) (h1 : p'.e ≤ p.e) (h2 : p.b ≤ p'.b)
    (h3 : p'.ζ ≤ p.ζ) (h4 : p.m ≤ p'.m) : Tri D i p' I g where
  ep := h.ep
  sum := h.sum
  small := h.small.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h1))
  pole := dvd2_mono h.pole (by omega)
  div := dvd2_mono h.div (by omega)
  norm s := (h.norm s).trans (pow_le_pow_right₀ one_le_two h4)

theorem rank_kept {X Y : Type} [Fintype X] [Fintype Y] {n : ℝ} {d : ℕ} (P : ExponentVector → Prop) (T : X → Y → WeightRing)
    (hT : FactorsThroughWidthLe n T) (he : ∀ x y, VariablesInRange 0 i (T x y)) (hd : ∀ x y, ∀ e ∈ (T x y).coeff.support, len e ≤ d) :
    ((Matrix.of fun x y => keptValueOn P (T x y)).rank : ℝ) ≤ (2 * d + 1) ^ i * n := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := hT
  have h := rank_keptValueOn_le (i := i) (d := d) P T A B hT fun x y e h => ⟨fun j hj => (he x y e h j hj).2, hd x y e h⟩
  calc _ ≤ (((2 * d + 1) ^ i * card M : ℕ) : ℝ) := Nat.cast_le.2 h
    _ ≤ _ := by push_cast; gcongr

theorem rank_of_odd {X : Type} [Fintype X] {h : ℕ} (A : Matrix X X ℚ) (hA : ∀ x y, |A x y| ≤ 2 ^ h)
    (hc : ∀ x y, Cong (1 / (16 * card X)) (ind (x = y) / 2) (A x y)) :
    card X ≤ A.rank * (h + Nat.log 2 (card X) + 8) := card_le_rank_mul A hA hc

namespace FactorsThroughWidthLe
variable {X Y X' Y' J : Type} {n n' : ℝ} {T T' : X → Y → WeightRing}
lemma mono (h : FactorsThroughWidthLe n T) (e : n ≤ n') : FactorsThroughWidthLe n' T := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, A, B, hM.trans e, hT⟩
lemma congr (h : FactorsThroughWidthLe n T) (e : ∀ x y, T' x y = T x y) : FactorsThroughWidthLe n T' := by
  rwa [show T' = T from funext₂ e]
lemma comp (h : FactorsThroughWidthLe n T) (f : X' → X) (g : Y' → Y) : FactorsThroughWidthLe n fun x y => T (f x) (g y) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, fun m x => A m (f x), fun m y => B m (g y), hM, fun x y => hT _ _⟩
lemma swap (h : FactorsThroughWidthLe n T) : FactorsThroughWidthLe n fun y x => T x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  exact ⟨M, iM, B, A, hM, fun y x => (hT x y).trans (sum_congr rfl fun m _ => mul_comm _ _)⟩
lemma left (f : X → WeightRing) : FactorsThroughWidthLe 1 fun x (_ : Y) => f x :=
  ⟨Unit, inferInstance, fun _ => f, fun _ _ => 1, by simp, fun x y => by simp⟩
lemma right (f : Y → WeightRing) : FactorsThroughWidthLe 1 fun (_ : X) y => f y := (left f).swap
lemma triv [Fintype X] (T : X → Y → WeightRing) : FactorsThroughWidthLe (card X) T :=
  ⟨X, inferInstance, fun m x => ind (m = x), T, le_rfl, fun x y => (sum_ind' x fun m => T m y).symm⟩
lemma mul (h : FactorsThroughWidthLe n T) (h' : FactorsThroughWidthLe n' T') : FactorsThroughWidthLe (n * n') fun x y => T x y * T' x y := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  obtain ⟨M', iM', A', B', hM', hT'⟩ := h'
  refine ⟨M × M', inferInstance, fun m x => A m.1 x * A' m.2 x, fun m y => B m.1 y * B' m.2 y, ?_, fun x y => ?_⟩
  · rw [Fintype.card_prod, Nat.cast_mul]
    exact mul_le_mul hM hM' (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hM)
  · beta_reduce
    rw [hT, hT', sum_mul_sum, Fintype.sum_prod_type]
    exact sum_congr rfl fun m _ => sum_congr rfl fun m' _ => mul_mul_mul_comm ..
lemma terms [Fintype J] {T : J → X → Y → WeightRing} (h : ∀ j, FactorsThroughWidthLe n (T j)) :
    FactorsThroughWidthLe (card J * n) fun x y => ∑ j, T j x y := by
  choose M iM A B hM hT using h
  refine ⟨Σ j, M j, inferInstance, fun m => A m.1 m.2, fun m => B m.1 m.2, ?_, fun x y => ?_⟩
  · rw [Fintype.card_sigma, Nat.cast_sum, ← nsmul_eq_mul, ← card_univ]
    exact sum_le_card_nsmul _ _ _ fun j _ => hM j
  · rw [Fintype.sum_sigma]
    exact sum_congr rfl fun j _ => hT j x y
lemma sum [Fintype X'] [Fintype Y'] {T : X × X' → Y × Y' → WeightRing} (h : FactorsThroughWidthLe n T) :
    FactorsThroughWidthLe n fun x y => ∑ a, ∑ b, T (x, a) (y, b) := by
  obtain ⟨M, iM, A, B, hM, hT⟩ := h
  refine ⟨M, iM, fun m x => ∑ a, A m (x, a), fun m y => ∑ b, B m (y, b), hM, fun x y => ?_⟩
  simp only [hT, sum_mul_sum]
  calc ∑ a, ∑ b, ∑ m, A m (x, a) * B m (y, b) = ∑ a, ∑ m, ∑ b, A m (x, a) * B m (y, b) :=
        sum_congr rfl fun a _ => sum_comm
    _ = _ := sum_comm
end FactorsThroughWidthLe

open W (F)
def Cut {Λ : Type} (sd : Λ → Bool) (b : ℝ) (T : (Λ → F) → WeightRing) : Prop :=
  FactorsThroughWidthLe (2 ^ b) fun x y : Λ → F => T fun j => cond (sd j) y x j
namespace Cut
variable {Λ Λ' J : Type} {sd : Λ → Bool} {b b' : ℝ} {T T' : (Λ → F) → WeightRing}
lemma mono (h : Cut sd b T) (e : b ≤ b') : Cut sd b' T :=
  FactorsThroughWidthLe.mono h (Real.rpow_le_rpow_of_exponent_le one_le_two e)
lemma congr (h : Cut sd b T) (e : ∀ x, T' x = T x) : Cut sd b T' := by rwa [funext e]
lemma zero : Cut sd b fun _ => 0 :=
  ⟨Empty, inferInstance, fun _ _ => 0, fun _ _ => 0, by simp; positivity, fun x y => by simp⟩
lemma sub {sd' : Λ' → Bool} (h : Cut sd b T) (g : (Λ' → F) → Λ → F)
    (hg : ∀ i x y, (∀ j, sd' j = sd i → x j = y j) → g x i = g y i) : Cut sd' b fun x => T (g x) := by
  refine (FactorsThroughWidthLe.comp h g g).congr fun x y => congrArg T (funext fun i => ?_)
  cases hi : sd i
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_false]
  · exact hg i _ _ fun j hj => by rw [hj, hi, Bool.cond_true]
lemma cut_reindex {sd' : Λ' → Bool} (h : Cut sd b T) (r : Λ → Λ') (e : ∀ i, sd' (r i) = sd i) :
    Cut sd' b fun x => T fun i => x (r i) := h.sub _ fun i _ _ H => H _ (e i)
lemma loc (p : Bool) (h : ∀ x y, (∀ j, sd j = p → x j = y j) → T x = T y) : Cut sd 0 T := by
  rw [Cut, Real.rpow_zero]
  cases p
  · exact (FactorsThroughWidthLe.left T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_false]
  · exact (FactorsThroughWidthLe.right T).congr fun x y => h _ _ fun j hj => by rw [hj, Bool.cond_true]
lemma mul (h : Cut sd b T) (h' : Cut sd b' T') : Cut sd (b + b') fun x => T x * T' x := by
  rw [Cut, Real.rpow_add two_pos]
  exact FactorsThroughWidthLe.mul h h'
lemma prod [Fintype J] {b : J → ℝ} {T : J → (Λ → F) → WeightRing} (h : ∀ j, Cut sd (b j) (T j)) :
    Cut sd (∑ j, b j) fun x => ∏ j, T j x := by
  induction (univ : Finset J) using Finset.induction_on with
  | empty => exact loc true fun _ _ _ => rfl
  | insert j s e i => simpa only [sum_insert e, prod_insert e] using (h j).mul i
lemma sum [Fintype Λ'] {T : (Λ ⊕ Λ' → F) → WeightRing} (p : Λ' → Bool) (h : Cut (Sum.elim sd p) b T) :
    Cut sd b fun x => ∑ u, T (Sum.elim x u) := by
  let e := (Equiv.piEquivPiSubtypeProd (fun j => p j = true) fun _ => F).symm
  have h' := FactorsThroughWidthLe.sum (FactorsThroughWidthLe.comp h (fun z : (Λ → F) × ({j // ¬ p j = true} → F) => Sum.elim z.1 (e (0, z.2)))
    fun z : (Λ → F) × ({j // p j = true} → F) => Sum.elim z.1 (e (z.2, 0)))
  refine h'.congr fun x y => ?_
  beta_reduce
  rw [← e.sum_comp, Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => congrArg T (funext ?_)
  rintro (j | j)
  · cases hj : sd j <;> simp [hj]
  · cases hj : p j <;> simp [hj, e]
lemma wire_cut_indicator_eq (i j : Λ) : Cut sd (if sd i = sd j then 0 else 1) fun x => ind (x i = x j) := by
  split_ifs with hij
  · exact loc (sd i) fun x y e => by rw [e i rfl, e j hij.symm]
  · have h : FactorsThroughWidthLe (2 ^ (1 : ℝ)) fun a c : F => (ind (a = c) : WeightRing) := (FactorsThroughWidthLe.triv _).mono (by simp)
    cases hi : sd i
    · have hj : sd j = true := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
    · have hj : sd j = false := by simpa [hi] using hij
      exact (h.comp (· i) (· j)).swap.congr fun x y => by simp only [hi, hj, Bool.cond_true, Bool.cond_false]
lemma terms [Fintype J] {n : ℕ} (hn : card J ≤ 2 ^ n) {T : J → (Λ → F) → WeightRing} (h : ∀ j, Cut sd b (T j)) :
    Cut sd (b + n) fun x => ∑ j, T j x := by
  refine (FactorsThroughWidthLe.terms h).mono ?_
  rw [Real.rpow_add two_pos, Real.rpow_natCast, mul_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) (by positivity)
end Cut

end
end AbcFoundations.Diagonal
