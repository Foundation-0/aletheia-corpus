module

public import AbcConjecture.Foundations.Spectral.ArrayDefs
public import AbcConjecture.Foundations.Spectral.PlacedFunctional

@[expose] public section

open Finset

namespace AbcFoundations

namespace SpectralArray.ArrayContraction
variable {g k : ℕ} {Q : Type}

def siteAt (i : Fin 2) (a n : Fin g) : Site g := fun t => if t = i then a else n

theorem arm_siteAt_eq (i : Fin 2) (a n : Fin g) (b : Bool) :
    arm (siteAt i a n) (i, b) = (i, if b then a.succ else a.castSucc, n) := by
  have hi : i.rev ≠ i := by revert i; decide
  simp [arm, siteAt, hi]

theorem exists_arm_eq (v : Joint g) : ∃ s l, arm s l = v := by
  obtain ⟨i, a, n⟩ := v
  induction a using Fin.lastCases with
  | cast a => exact ⟨siteAt i a n, (i, false), by simp [arm_siteAt_eq]⟩
  | last =>
    obtain _ | g := g
    · exact n.elim0
    · exact ⟨siteAt i (Fin.last g) n, (i, true), by simp [arm_siteAt_eq]⟩

theorem arms_agree_iff (e : Joint g → Q) :
    (∀ s i, e (arm s (i, true)) = e (arm s (i, false))) ↔ ∀ i a n, e (i, a, n) = e (i, 0, n) := by
  constructor
  · intro h i a n
    induction a using Fin.induction with
    | zero => rfl
    | succ a ih =>
      have := h (siteAt i a n) i
      simp only [arm_siteAt_eq, ite_true, Bool.false_eq_true, ite_false] at this
      exact this.trans ih
  · intro h s i
    exact (h _ _ _).trans (h _ _ _).symm

variable [Fintype Q] [DecidableEq Q]

theorem array_wires_eq_lines : arr (fun _ : Site g => crossingWiresTensor Q) = lines g Q := by
  funext x
  have hterm : ∀ e : Joint g → Q,
      (if ∀ p, e (port p) = x p then ∏ s : Site g, crossingWiresTensor Q (fun l => e (arm s l)) else 0) =
        if e = fun v => x (v.1, false, v.2.2) then lines g Q x else 0 := by
    intro e
    simp only [crossingWiresTensor, Fintype.prod_boole, arms_agree_iff, lines, ← ite_and]
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨hp, hc⟩
      have h0 : ∀ i n, e (i, 0, n) = x (i, false, n) := fun i n => hp (i, false, n)
      refine ⟨funext fun v => (hc v.1 v.2.1 v.2.2).trans (h0 _ _), fun i n => ?_⟩
      exact (hp (i, true, n)).symm.trans ((hc _ _ _).trans (h0 _ _))
    · rintro ⟨rfl, hx⟩
      refine ⟨?_, fun _ _ _ => rfl⟩
      rintro ⟨i, _ | _, n⟩
      · rfl
      · exact (hx i n).symm
  simp only [arr, hterm, sum_ite_eq', mem_univ, ite_true]

theorem array_sum_eq_sum {ι : Type} [Fintype ι] [DecidableEq ι] (B : Site g → ι → (Leg → Q) → ℚ) :
    arr (fun s => ∑ i, B s i) = ∑ i : Site g → ι, arr fun s => B s (i s) := by
  funext x
  simp only [arr, Finset.sum_apply, Fintype.prod_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

theorem array_eq_zero_of_site {B : Site g → (Leg → Q) → ℚ} {s : Site g} (h : B s = 0) : arr B = 0 := by
  funext x
  refine sum_eq_zero fun e _ => ?_
  rw [prod_eq_zero (mem_univ s) (by rw [h]; rfl), ite_self]

theorem array_ite (c : Site g → Prop) [DecidablePred c] (B : Site g → (Leg → Q) → ℚ) :
    arr (fun s => if c s then B s else 0) = if ∀ s, c s then arr B else 0 := by
  split_ifs with h
  · simp only [h, ite_true]
  · obtain ⟨s, hs⟩ := not_forall.1 h
    exact array_eq_zero_of_site (s := s) (by simp [hs])

theorem abs_array_le_prod (B : Site g → (Leg → Q) → ℚ) (x) : |(arr B x : ℝ)| ≤ ∏ s, ∑ z, |(B s z : ℝ)| := by
  have hinj : Function.Injective fun (e : Joint g → Q) (s : Site g) (l : Leg) => e (arm s l) := by
    intro e e' h
    funext v
    obtain ⟨s, l, rfl⟩ := exists_arm_eq v
    exact congrFun (congrFun h s) l
  calc |(arr B x : ℝ)| ≤ ∑ e : Joint g → Q, ∏ s, |(B s (fun l => e (arm s l)) : ℝ)| := by
        rw [arr, Rat.cast_sum]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        split_ifs
        · rw [Rat.cast_prod, abs_prod]
        · rw [Rat.cast_zero, abs_zero]; positivity
    _ ≤ ∑ z : Site g → Leg → Q, ∏ s, |(B s (z s) : ℝ)| := by
        rw [← sum_image (f := fun z : Site g → Leg → Q => ∏ s, |(B s (z s) : ℝ)|) hinj.injOn]
        exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    _ = ∏ s, ∑ z, |(B s z : ℝ)| := (Fintype.prod_sum fun s z => |(B s z : ℝ)|).symm

theorem array_intRestriction_kroneckerPi (B : Site g → (Leg → Q) → ℚ) :
    IsIntegerRestriction (push port (arr B)) (tensorProdFamily fun s => push (arm s) (B s)) := by
  refine ⟨fun v x y => ∑ q : Q, if y = fun _ _ => q then (if ∀ p, port p = v → q = x p then 1 else 0) else 0,
    fun x => ?_⟩
  push_cast
  rw [tableImage_sum_tables fun (v : Joint g) (q : Q) (x : End g → Q) (y : Site g → Leg → Q) =>
    if y = fun _ _ => q then (if ∀ p, port p = v → q = x p then (1 : ℚ) else 0) else 0]
  simp only [push, arr, Finset.sum_apply]
  refine sum_congr rfl fun e _ => ?_
  refine Eq.trans ?_ (tableImage_subst (Y := fun _ => Site g → Leg → Q)
    (fun (v : Joint g) (x : End g → Q) => if ∀ p, port p = v → e v = x p then (1 : ℚ) else 0)
    (fun v _ _ _ => e v) _ x).symm
  rw [Fintype.prod_boole, ite_mul, one_mul, zero_mul]
  refine if_congr ⟨fun h v p hp => hp ▸ h p, fun h p => h _ p rfl⟩ rfl rfl

theorem val_array_le_sum {P : Type} (F : PFun P) (B : Site g → (Leg → Q) → ℚ) (Φ : Joint g → P) :
    F.val (at' (arr B) (Φ ∘ port)) ≤ ∑ s, F.val (at' (B s) (Φ ∘ arm s)) := by
  by_cases h : ∀ s, B s ≠ 0
  · rw [← F.push']
    refine (F.res (array_intRestriction_kroneckerPi B).res Φ).trans_eq ?_
    rw [F.val_kroneckerPi _ fun s => push_ne_zero (h s) _]
    exact sum_congr rfl fun s _ => F.push' _ _ _
  · obtain ⟨s, hs⟩ := not_forall.1 h
    rw [array_eq_zero_of_site (not_not.1 hs), F.zero]
    exact sum_nonneg fun s _ => F.nonneg _

omit [Fintype Q] in
theorem tensorPow_lines_apply (n : ℕ) (x : End g → Fin n → Q) :
    pw n (lines g Q) x = if ∀ i d l, x (d, true, l) i = x (d, false, l) i then 1 else 0 := by
  simp only [pw, lines, Fintype.prod_boole]
  congr

omit [Fintype Q] in
theorem exists_coarse_subst [Nonempty Q] {a h j n : ℕ} (hn : n ≤ h * k * j) :
    ∃ r : ∀ _ : End (a * h), (Fin n → Q) → Fin j → Fin k → Q, ∀ x : End a → Fin n → Q,
      pw n (lines a Q) x = pw j (lines (a * h) (Fin k → Q)) fun e => r e (x (coarse e)) := by
  obtain ⟨ι⟩ : Nonempty (Fin n ↪ Fin h × Fin j × Fin k) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_right_comm, mul_assoc, mul_comm j k] using hn)
  obtain ⟨q₀⟩ := ‹Nonempty Q›
  refine ⟨fun e u j' k' => Function.extend ι u (fun _ => q₀) (e.2.2.modNat, j', k'), fun x => ?_⟩
  rw [tensorPow_lines_apply, tensorPow_lines_apply]
  refine if_congr ⟨fun H j' d l => ?_, fun H i d l => ?_⟩ rfl rfl
  · simp only [coarse]
    rw [show x (d, true, l.divNat) = x (d, false, l.divNat) from funext fun i => H i d _]
  · have := congrFun (H (ι i).2.1 d (finProdFinEquiv (l, (ι i).1))) (ι i).2.2
    have hd : (finProdFinEquiv (l, (ι i).1)).divNat = l :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    have hm : (finProdFinEquiv (l, (ι i).1)).modNat = (ι i).1 :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (l, (ι i).1))
    simpa only [coarse, hd, hm, Prod.mk.eta, ι.injective.extend_apply] using this

end SpectralArray.ArrayContraction

end AbcFoundations
