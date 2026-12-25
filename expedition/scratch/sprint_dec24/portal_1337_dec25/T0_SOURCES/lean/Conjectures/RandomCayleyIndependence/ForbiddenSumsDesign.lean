import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Forbidden sums: weak designs

Rows `e i : Fin ℓ ↪ Idx` with `∑_{j < i} 2 ^ |e i ∩ e j| ≤ r - 1`, built from blocks of
independent random rows of `ℓ` coordinates of `4ℓ` choices each.
-/
open Finset

namespace RandomCayleyIndependence.ForbiddenSums

/-- Number of agreeing coordinates. -/
def agree {ℓ M : ℕ} (a b : Fin ℓ → Fin M) : ℕ := (univ.filter fun t => a t = b t).card

lemma sum_two_pow_agree (ℓ M : ℕ) (b : Fin ℓ → Fin M) :
    ∑ a : Fin ℓ → Fin M, 2 ^ agree a b = (M + 1) ^ ℓ := by
  have h : ∀ a : Fin ℓ → Fin M, 2 ^ agree a b = ∏ t, (if a t = b t then 2 else 1) := by
    intro a
    rw [agree, Finset.card_filter]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    rw [Finset.card_filter]
  simp_rw [h]
  have := Finset.prod_univ_sum (fun _ : Fin ℓ => (univ : Finset (Fin M)))
    (fun t a => if a = b t then (2:ℕ) else 1)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  have h2 : ∀ t : Fin ℓ, ∑ a : Fin M, (if a = b t then (2:ℕ) else 1) = M + 1 := by
    intro t
    rw [Finset.sum_ite]
    simp
    have e1 : (univ.filter fun x : Fin M => x = b t).card = 1 := by rw [Finset.filter_eq']; simp
    have e2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin M)))
      (fun x : Fin M => x = b t)
    simp only [Finset.card_univ, Fintype.card_fin] at e2
    rw [e1] at e2
    omega
  simp [h2]


lemma pow_succ_le_two_mul (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : (4 * ℓ + 1) ^ ℓ ≤ 2 * (4 * ℓ) ^ ℓ := by
  have hM : (0 : ℝ) < 4 * ℓ := by positivity
  have h1 : ((4 * (ℓ : ℝ) + 1) / (4 * ℓ)) ^ ℓ ≤ 2 := by
    have e : (4 * (ℓ : ℝ) + 1) / (4 * ℓ) = 1 + 1 / (4 * ℓ) := by field_simp
    rw [e]
    have h2 : 1 + 1 / (4 * (ℓ : ℝ)) ≤ Real.exp (1 / (4 * ℓ)) := by
      have := Real.add_one_le_exp (1 / (4 * (ℓ : ℝ))); linarith
    calc (1 + 1 / (4 * (ℓ : ℝ))) ^ ℓ ≤ (Real.exp (1 / (4 * ℓ))) ^ ℓ :=
          pow_le_pow_left₀ (by positivity) h2 _
      _ = Real.exp (ℓ * (1 / (4 * ℓ))) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (1 / 4) := by congr 1; field_simp
      _ ≤ 2 := by
        have hx : |(1 / 4 : ℝ)| ≤ 1 := by rw [abs_of_pos (by norm_num)]; norm_num
        have := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le hx)).2
        nlinarith
  have h3 : ((4 * (ℓ : ℝ) + 1)) ^ ℓ ≤ 2 * (4 * ℓ) ^ ℓ := by
    rw [div_pow, div_le_iff₀ (by positivity)] at h1
    linarith
  exact_mod_cast h3

lemma exists_c (ℓ : ℕ) (hℓ : 1 ≤ ℓ) {κ : Type*} (J : Finset κ) (f : κ → (Fin ℓ → Fin (4 * ℓ))) :
    ∃ c : Fin ℓ → Fin (4 * ℓ), ∑ j ∈ J, 2 ^ agree c (f j) ≤ 2 * J.card := by
  by_contra hcon
  push Not at hcon
  have h1 : ∑ c : Fin ℓ → Fin (4 * ℓ), ∑ j ∈ J, 2 ^ agree c (f j) = J.card * (4 * ℓ + 1) ^ ℓ := by
    rw [Finset.sum_comm]
    simp_rw [sum_two_pow_agree]
    simp
  have h2 : ∑ c : Fin ℓ → Fin (4 * ℓ), (2 * J.card + 1) ≤
      ∑ c : Fin ℓ → Fin (4 * ℓ), ∑ j ∈ J, 2 ^ agree c (f j) :=
    Finset.sum_le_sum fun c _ => hcon c
  rw [h1] at h2
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul] at h2
  have h3 := pow_succ_le_two_mul ℓ hℓ
  have h4 : 0 < (4 * ℓ) ^ ℓ := by positivity
  nlinarith


/-- A weak design: the rows `e i` are injective and satisfy the weak overlap condition. -/
def IsDesign {Idx : Type*} [DecidableEq Idx] {r ℓ : ℕ} (e : Fin r → Fin ℓ → Idx) : Prop :=
  (∀ i, Function.Injective (e i)) ∧
    ∀ i : Fin r, ∑ j ∈ univ.filter (fun j : Fin r => j < i),
      2 ^ (univ.filter fun b : Fin ℓ => ∃ b', e i b = e j b').card ≤ r - 1

section construction

variable (r ℓ : ℕ)

/-- The block of a row. -/
def blk (i : Fin r) : ℕ := Nat.log 2 (r - i)

lemma blk_le (i : Fin r) : blk r i ≤ Nat.log 2 r :=
  Nat.log_mono_right (Nat.sub_le _ _)

lemma exists_rows (hℓ : 1 ≤ ℓ) : ∃ c : Fin r → (Fin ℓ → Fin (4 * ℓ)), ∀ i : Fin r,
    ∑ j ∈ univ.filter (fun j : Fin r => j < i ∧ blk r j = blk r i), 2 ^ agree (c i) (c j)
      ≤ 2 * (univ.filter (fun j : Fin r => j < i ∧ blk r j = blk r i)).card := by
  have key : ∀ n, n ≤ r → ∃ c : Fin r → (Fin ℓ → Fin (4 * ℓ)), ∀ i : Fin r, i.val < n →
      ∑ j ∈ univ.filter (fun j : Fin r => j < i ∧ blk r j = blk r i), 2 ^ agree (c i) (c j)
        ≤ 2 * (univ.filter (fun j : Fin r => j < i ∧ blk r j = blk r i)).card := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ⟨fun _ _ => ⟨0, by omega⟩, fun i hi => by omega⟩
    | succ n ih =>
      intro hn
      obtain ⟨c, hc⟩ := ih (by omega)
      let i0 : Fin r := ⟨n, by omega⟩
      obtain ⟨x, hx⟩ := exists_c ℓ hℓ (univ.filter (fun j : Fin r => j < i0 ∧ blk r j = blk r i0)) c
      refine ⟨Function.update c i0 x, fun i hi => ?_⟩
      by_cases hi0 : i = i0
      · subst hi0
        rw [Function.update_self]
        calc _ = ∑ j ∈ univ.filter (fun j : Fin r => j < i0 ∧ blk r j = blk r i0),
              2 ^ agree x (c j) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have : j ≠ i0 := by
                have := (Finset.mem_filter.1 hj).2.1
                exact ne_of_lt this
              rw [Function.update_of_ne this]
          _ ≤ _ := hx
      · have hin : i.val < n := by
          have : i.val ≠ n := fun h => hi0 (Fin.ext h)
          omega
        rw [Function.update_of_ne hi0]
        calc _ = ∑ j ∈ univ.filter (fun j : Fin r => j < i ∧ blk r j = blk r i),
              2 ^ agree (c i) (c j) := by
              refine Finset.sum_congr rfl fun j hj => ?_
              have : j ≠ i0 := by
                have := (Finset.mem_filter.1 hj).2.1
                intro h
                subst h
                have : (i0 : ℕ) < i := this
                simp [i0] at this
                omega
              rw [Function.update_of_ne this]
          _ ≤ _ := hc i hin
  obtain ⟨c, hc⟩ := key r le_rfl
  exact ⟨c, fun i => hc i i.2⟩


lemma card_lt (i : Fin r) : (univ.filter fun j : Fin r => j < i).card = i.val := by
  have : (univ.filter fun j : Fin r => j < i) = Finset.Iio i := by
    ext j; simp
  rw [this, Fin.card_Iio]

lemma card_block_le (i : Fin r) :
    (univ.filter fun j : Fin r => j < i ∧ blk r j = blk r i).card ≤ r - i - 1 := by
  have hi : 2 ^ blk r i ≤ r - i := Nat.pow_log_le_self 2 (by omega)
  have hmap : (univ.filter fun j : Fin r => j < i ∧ blk r j = blk r i).card ≤
      (Finset.Ioo (r - i) (2 ^ (blk r i + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun j => r - j.val) ?_ ?_
    · intro j hj
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hj
      simp only [Finset.coe_Ioo, Set.mem_Ioo]
      refine ⟨by have := hj.1; have := j.2; have := i.2; simp at *; omega, ?_⟩
      have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (r - j.val)
      have e : Nat.log 2 (r - j.val) = blk r i := hj.2
      rw [e] at this
      exact this
    · intro a ha b hb hab
      have := a.2; have := b.2
      apply Fin.ext
      simp only at hab
      omega
  rw [Nat.card_Ioo] at hmap
  have : 2 ^ (blk r i + 1) = 2 * 2 ^ blk r i := by ring
  omega

end construction

theorem exists_design (r ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    ∃ e : Fin r → Fin ℓ → Fin (Nat.log 2 r + 1) × Fin ℓ × Fin (4 * ℓ), IsDesign e := by
  obtain ⟨c, hc⟩ := exists_rows r ℓ hℓ
  refine ⟨fun i b => (⟨blk r i, Nat.lt_succ_of_le (blk_le r i)⟩, b, c i b), ?_, ?_⟩
  · intro i b b' h
    simpa using congrArg (fun x => x.2.1) h
  · intro i
    have hov : ∀ j : Fin r, (univ.filter fun b : Fin ℓ => ∃ b',
        ((⟨blk r i, Nat.lt_succ_of_le (blk_le r i)⟩, b, c i b) :
          Fin (Nat.log 2 r + 1) × Fin ℓ × Fin (4 * ℓ)) =
        (⟨blk r j, Nat.lt_succ_of_le (blk_le r j)⟩, b', c j b')).card
        = if blk r j = blk r i then agree (c i) (c j) else 0 := by
      intro j
      by_cases h : blk r j = blk r i
      · rw [agree]
        simp only [h, ite_true]
        congr 1
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨b', hb'⟩
          simp only [Prod.mk.injEq] at hb'
          obtain ⟨_, rfl, h2⟩ := hb'
          exact h2
        · intro h2
          exact ⟨b, by simp [h2]⟩
      · simp only [h, ite_false]
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro b _ ⟨b', hb'⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at hb'
        exact h hb'.1.symm
    simp_rw [hov]
    set A := univ.filter (fun j : Fin r => j < i) with hA
    have h1 : ∑ j ∈ A, 2 ^ (if blk r j = blk r i then agree (c i) (c j) else 0)
        = ∑ j ∈ A, (if blk r j = blk r i then 2 ^ agree (c i) (c j) else 1) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> simp
    rw [h1, Finset.sum_ite, Finset.sum_const, smul_eq_mul, mul_one]
    have hf : A.filter (fun j => blk r j = blk r i)
        = univ.filter (fun j : Fin r => j < i ∧ blk r j = blk r i) := by
      rw [hA, Finset.filter_filter]
    rw [hf]
    have h2 := hc i
    have h3 : (A.filter fun j => ¬ blk r j = blk r i).card +
        (univ.filter fun j : Fin r => j < i ∧ blk r j = blk r i).card = i.val := by
      rw [← hf, add_comm, Finset.card_filter_add_card_filter_not, hA, card_lt]
    have h4 := card_block_le r i
    have := i.2
    omega

end RandomCayleyIndependence.ForbiddenSums
