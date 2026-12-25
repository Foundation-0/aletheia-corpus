import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Forbidden sums: the hybrid argument

If a seeded family of maps has many seeds with small image, then some coordinate of the output is
predictable from the earlier coordinates and the seed, with advantage `1 / (4 r p)`.
-/
open Finset

set_option linter.unusedSectionVars false

namespace RandomCayleyIndependence.ForbiddenSums

/-- The abstract gain estimate: grouping the sample points `x ∈ U` by (prefix, symbol), the
advantage of a bounded nonnegative test is bounded by that of the best predictor. -/
lemma abstract_gain {X T : Type*} [DecidableEq T] [Fintype T] (p : ℕ) [Fact p.Prime]
    (U : Finset X) (t : X → T) (a : X → ZMod p) (Ψ : T → ZMod p → ℝ) (M : ℝ)
    (h0 : ∀ t a, 0 ≤ Ψ t a) (hM : ∀ t a, Ψ t a ≤ M) (hM0 : 0 ≤ M) :
    ∃ g : T → ZMod p,
      (U.card : ℝ) ≤ p * ((U.filter fun x => a x = g (t x)).card : ℝ) ∧
      ∑ x ∈ U, Ψ (t x) (a x) - ∑ x ∈ U, (1 / (p : ℝ)) * ∑ b, Ψ (t x) b
        ≤ M * (p * ((U.filter fun x => a x = g (t x)).card : ℝ) - U.card) := by
  classical
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hp0 : (0 : ℝ) < p := by linarith
  set n : T → ZMod p → ℝ := fun t0 a0 => ((U.filter fun x => t x = t0 ∧ a x = a0).card : ℝ)
    with hn
  have I1 : ∀ F : T → ZMod p → ℝ, ∑ x ∈ U, F (t x) (a x) = ∑ t0, ∑ a0, n t0 a0 * F t0 a0 := by
    intro F
    have : ∀ t0 a0, n t0 a0 * F t0 a0 = ∑ x ∈ U, if t x = t0 ∧ a x = a0 then F t0 a0 else 0 := by
      intro t0 a0
      rw [hn]
      simp only [Finset.card_filter]
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs <;> simp
    simp_rw [this]
    have e : ∑ t0, ∑ a0, ∑ x ∈ U, (if t x = t0 ∧ a x = a0 then F t0 a0 else 0)
        = ∑ x ∈ U, ∑ t0, ∑ a0, (if t x = t0 ∧ a x = a0 then F t0 a0 else 0) := by
      calc _ = ∑ t0, ∑ x ∈ U, ∑ a0, (if t x = t0 ∧ a x = a0 then F t0 a0 else 0) :=
            Finset.sum_congr rfl fun t0 _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    rw [e]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [ite_and]
  set nT : T → ℝ := fun t0 => ∑ a0, n t0 a0 with hnT
  have hsumU : ∑ t0, nT t0 = U.card := by
    have := I1 (fun _ _ => 1)
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    simp only [hnT]
    exact this.symm
  have hI2 : ∑ x ∈ U, (1 / (p : ℝ)) * ∑ b, Ψ (t x) b
      = ∑ t0, ∑ a0, (nT t0 / p) * Ψ t0 a0 := by
    rw [I1 (fun t0 _ => (1 / (p : ℝ)) * ∑ b, Ψ t0 b)]
    refine Finset.sum_congr rfl fun t0 _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    show nT t0 * ((1 / (p : ℝ)) * ∑ b, Ψ t0 b) = (nT t0 / p) * ∑ a0, Ψ t0 a0
    ring
  have hex : ∀ t0, ∃ g0 : ZMod p, ∀ a0, n t0 a0 ≤ n t0 g0 := by
    intro t0
    obtain ⟨g0, _, hg0⟩ := Finset.exists_max_image (univ : Finset (ZMod p)) (n t0)
      ⟨0, Finset.mem_univ _⟩
    exact ⟨g0, fun a0 => hg0 a0 (Finset.mem_univ _)⟩
  choose g hg using hex
  have hcount : ((U.filter fun x => a x = g (t x)).card : ℝ) = ∑ t0, n t0 (g t0) := by
    have := I1 (fun t0 a0 => if a0 = g t0 then (1 : ℝ) else 0)
    rw [Finset.card_filter]
    push_cast
    rw [this]
    refine Finset.sum_congr rfl fun t0 _ => ?_
    simp
  have hmax : ∀ t0, nT t0 ≤ p * n t0 (g t0) := by
    intro t0
    calc nT t0 = ∑ a0, n t0 a0 := rfl
      _ ≤ ∑ a0 : ZMod p, n t0 (g t0) := Finset.sum_le_sum fun a0 _ => hg t0 a0
      _ = p * n t0 (g t0) := by simp [ZMod.card]
  refine ⟨g, ?_, ?_⟩
  · rw [hcount, ← hsumU, Finset.mul_sum]
    exact Finset.sum_le_sum fun t0 _ => hmax t0
  · rw [I1 Ψ, hI2, ← Finset.sum_sub_distrib]
    have hterm : ∀ t0, ∑ a0, n t0 a0 * Ψ t0 a0 - ∑ a0, (nT t0 / p) * Ψ t0 a0
        ≤ M * (p * n t0 (g t0) - nT t0) := by
      intro t0
      rw [← Finset.sum_sub_distrib]
      calc ∑ a0, (n t0 a0 * Ψ t0 a0 - nT t0 / p * Ψ t0 a0)
          ≤ ∑ a0 : ZMod p, (n t0 (g t0) - nT t0 / p) * M := by
            refine Finset.sum_le_sum fun a0 _ => ?_
            have hD : 0 ≤ n t0 (g t0) - nT t0 / p := by
              have := hmax t0
              have : nT t0 / p ≤ n t0 (g t0) := by rw [div_le_iff₀ hp0]; linarith
              linarith
            have hle := hg t0 a0
            have h1 := h0 t0 a0
            have h2 := hM t0 a0
            have : (n t0 a0 - nT t0 / p) * Ψ t0 a0 ≤ (n t0 (g t0) - nT t0 / p) * M := by
              by_cases hc : 0 ≤ n t0 a0 - nT t0 / p
              · calc (n t0 a0 - nT t0 / p) * Ψ t0 a0 ≤ (n t0 a0 - nT t0 / p) * M :=
                      mul_le_mul_of_nonneg_left h2 hc
                  _ ≤ (n t0 (g t0) - nT t0 / p) * M :=
                      mul_le_mul_of_nonneg_right (by linarith) hM0
              · have : (n t0 a0 - nT t0 / p) * Ψ t0 a0 ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith) h1
                have : 0 ≤ (n t0 (g t0) - nT t0 / p) * M := mul_nonneg hD hM0
                linarith
            linarith
        _ = M * (p * n t0 (g t0) - nT t0) := by
            simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
            field_simp
    calc ∑ t0, (∑ a0, n t0 a0 * Ψ t0 a0 - ∑ a0, (nT t0 / p) * Ψ t0 a0)
        ≤ ∑ t0, M * (p * n t0 (g t0) - nT t0) := Finset.sum_le_sum fun t0 _ => hterm t0
      _ = M * (p * ((U.filter fun x => a x = g (t x)).card : ℝ) - U.card) := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hsumU, hcount]


section hybrid

variable {p : ℕ} [Fact p.Prime] {r : ℕ}

/-- First `i` coordinates from `t`, the rest from `u`. -/
def fill (i : ℕ) (t u : Fin r → ZMod p) : Fin r → ZMod p :=
  fun k => if k.val < i then t k else u k

/-- Keep the first `i` coordinates. -/
def trunc (i : ℕ) (z : Fin r → ZMod p) : Fin r → ZMod p :=
  fun k => if k.val < i then z k else 0

lemma fill_trunc (i : ℕ) (z u : Fin r → ZMod p) : fill i (trunc i z) u = fill i z u := by
  funext k
  simp only [fill, trunc]
  split_ifs <;> rfl

lemma fill_succ (i : Fin r) (z u : Fin r → ZMod p) :
    fill (i.val + 1) z u = Function.update (fill i.val z u) i (z i) := by
  funext k
  by_cases h : k = i
  · subst h; simp [fill]
  · rw [Function.update_of_ne h]
    have : k.val ≠ i.val := fun e => h (Fin.ext e)
    simp only [fill]
    by_cases hk : k.val < i.val
    · simp [hk]; omega
    · have : ¬ k.val < i.val + 1 := by omega
      simp [hk, this]

lemma sum_fiber_eq (i : Fin r) (G : (Fin r → ZMod p) → ℝ)
    (hG : ∀ u c, G (u + Pi.single i c) = G u) (b : ZMod p) :
    ∑ u, G u = p * ∑ u ∈ univ.filter (fun u : Fin r → ZMod p => u i = b), G u := by
  classical
  have hS : ∀ c, ∑ u, (if u i = c then G u else 0) = ∑ u, (if u i = b then G u else 0) := by
    intro c
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i (c - b) : Fin r → ZMod p))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same, hG]
    have : (u i + (c - b) = c) ↔ (u i = b) := by
      constructor
      · intro h; linear_combination h
      · intro h; rw [h]; ring
    simp only [this]
  have h1 : ∑ u, G u = ∑ c, ∑ u, (if u i = c then G u else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp
  rw [h1]
  simp_rw [hS]
  simp [ZMod.card, Finset.sum_filter]


lemma count_avg (Im : Finset (Fin r → ZMod p)) (i : Fin r) (t : Fin r → ZMod p) :
    ((univ.filter fun u => fill i.val t u ∈ Im).card : ℝ)
      = (1 / (p : ℝ)) * ∑ b : ZMod p,
        ((univ.filter fun u => Function.update (fill i.val t u) i b ∈ Im).card : ℝ) := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set G : ZMod p → (Fin r → ZMod p) → ℝ := fun b u =>
    if Function.update (fill i.val t u) i b ∈ Im then 1 else 0 with hGdef
  have hinv : ∀ b u c, G b (u + Pi.single i c) = G b u := by
    intro b u c
    have : Function.update (fill i.val t (u + Pi.single i c)) i b
        = Function.update (fill i.val t u) i b := by
      funext k
      by_cases hk : k = i
      · subst hk; simp
      · rw [Function.update_of_ne hk, Function.update_of_ne hk]
        simp [fill, hk]
    simp only [hGdef, this]
  have hL : ((univ.filter fun u => fill i.val t u ∈ Im).card : ℝ)
      = ∑ b, ∑ u ∈ univ.filter (fun u : Fin r → ZMod p => u i = b), G b u := by
    rw [Finset.card_filter]
    push_cast
    have : ∀ u : Fin r → ZMod p, (if fill i.val t u ∈ Im then (1 : ℝ) else 0)
        = ∑ b, if u i = b then G b u else 0 := by
      intro u
      have e : Function.update (fill i.val t u) i (u i) = fill i.val t u := by
        funext k
        by_cases hk : k = i
        · subst hk; simp [fill]
        · rw [Function.update_of_ne hk]
      simp [hGdef, e]
    simp_rw [this]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_filter]
  rw [hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h2 := sum_fiber_eq i (G b) (hinv b) b
  have h3 : ((univ.filter fun u => Function.update (fill i.val t u) i b ∈ Im).card : ℝ)
      = ∑ u, G b u := by
    rw [Finset.card_filter]; push_cast; rfl
  rw [h3, h2]
  field_simp

lemma hybrid_step {X : Type*} (U : Finset X) (z : X → (Fin r → ZMod p))
    (Im : Finset (Fin r → ZMod p)) (i : Fin r) :
    ∃ g : (Fin r → ZMod p) → ZMod p,
      (U.card : ℝ) ≤ p * ((U.filter fun x => z x i = g (trunc i.val (z x))).card : ℝ) ∧
      ∑ x ∈ U, ((univ.filter fun u => fill (i.val + 1) (z x) u ∈ Im).card : ℝ)
        - ∑ x ∈ U, ((univ.filter fun u => fill i.val (z x) u ∈ Im).card : ℝ)
        ≤ (p : ℝ) ^ r * (p * ((U.filter fun x => z x i = g (trunc i.val (z x))).card : ℝ)
            - U.card) := by
  classical
  set Ψ : (Fin r → ZMod p) → ZMod p → ℝ := fun t a =>
    ((univ.filter fun u => Function.update (fill i.val t u) i a ∈ Im).card : ℝ) with hΨ
  have hcard : ((univ : Finset (Fin r → ZMod p)).card : ℝ) = (p : ℝ) ^ r := by
    simp [ZMod.card]
  obtain ⟨g, hg1, hg2⟩ := abstract_gain p U (fun x => trunc i.val (z x)) (fun x => z x i) Ψ
    ((p : ℝ) ^ r) (fun t a => Nat.cast_nonneg _)
    (fun t a => by
      simp only [hΨ]; rw [← hcard]; exact_mod_cast Finset.card_filter_le _ _) (by positivity)
  refine ⟨g, hg1, ?_⟩
  have e1 : ∑ x ∈ U, ((univ.filter fun u => fill (i.val + 1) (z x) u ∈ Im).card : ℝ)
      = ∑ x ∈ U, Ψ (trunc i.val (z x)) (z x i) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hΨ, fill_trunc, fill_succ]
  have e2 : ∑ x ∈ U, ((univ.filter fun u => fill i.val (z x) u ∈ Im).card : ℝ)
      = ∑ x ∈ U, (1 / (p : ℝ)) * ∑ b, Ψ (trunc i.val (z x)) b := by
    refine Finset.sum_congr rfl fun x _ => ?_
    have := count_avg Im i (trunc i.val (z x))
    simp only [fill_trunc] at this
    simp only [hΨ, fill_trunc]
    exact this
  rw [e1, e2]
  exact hg2


theorem hybrid {Y X : Type*} [Fintype Y] (U : Finset X) (hr : 1 ≤ r)
    (Z : Y → X → (Fin r → ZMod p))
    (hbad : (Fintype.card Y : ℝ) ≤
      2 * ((univ.filter fun y : Y => 2 * (U.image (Z y)).card ≤ p ^ r).card : ℝ)) :
    ∃ (i : Fin r) (g : Y → (Fin r → ZMod p) → ZMod p),
      (1 / (p : ℝ) + 1 / (4 * r * p)) * Fintype.card Y * U.card ≤
        ∑ y, ((U.filter fun x => Z y x i = g y (trunc i.val (Z y x))).card : ℝ) := by
  classical
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hex : ∀ (y : Y) (i : Fin r), ∃ g : (Fin r → ZMod p) → ZMod p,
      (U.card : ℝ) ≤ p * ((U.filter fun x => Z y x i = g (trunc i.val (Z y x))).card : ℝ) ∧
      ∑ x ∈ U, (((univ : Finset (Fin r → ZMod p)).filter
          fun u => fill (i.val + 1) (Z y x) u ∈ U.image (Z y)).card : ℝ)
        - ∑ x ∈ U, (((univ : Finset (Fin r → ZMod p)).filter
          fun u => fill i.val (Z y x) u ∈ U.image (Z y)).card : ℝ)
        ≤ (p : ℝ) ^ r * (p * ((U.filter fun x => Z y x i = g (trunc i.val (Z y x))).card : ℝ)
            - U.card) :=
    fun y i => hybrid_step U (Z y) (U.image (Z y)) i
  choose g hg1 hg2 using hex
  set s : Y → Fin r → ℝ := fun y i =>
    ((U.filter fun x => Z y x i = g y i (trunc i.val (Z y x))).card : ℝ) with hs
  set d : Y → Fin r → ℝ := fun y i => (p : ℝ) ^ r * (p * s y i - U.card) with hd
  have hd0 : ∀ y i, 0 ≤ d y i := by
    intro y i
    have := hg1 y i
    have : 0 ≤ (p : ℝ) * s y i - U.card := by simpa [hs] using sub_nonneg.2 this
    exact mul_nonneg (by positivity) this
  set A : Y → ℕ → ℝ := fun y k => ∑ x ∈ U, (((univ : Finset (Fin r → ZMod p)).filter
      fun u => fill k (Z y x) u ∈ U.image (Z y)).card : ℝ) with hA
  have hA0 : ∀ y, A y 0 = U.card * (U.image (Z y)).card := by
    intro y
    simp only [hA]
    have : ∀ x ∈ U, (((univ : Finset (Fin r → ZMod p)).filter
        fun u => fill 0 (Z y x) u ∈ U.image (Z y)).card : ℝ) = (U.image (Z y)).card := by
      intro x _
      have e : ((univ : Finset (Fin r → ZMod p)).filter
          fun u => fill 0 (Z y x) u ∈ U.image (Z y)) = U.image (Z y) := by
        ext u
        have h0 : fill 0 (Z y x) u = u := by funext k; simp [fill]
        simp [h0]
      rw [e]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hAr : ∀ y, A y r = U.card * (p : ℝ) ^ r := by
    intro y
    simp only [hA]
    have : ∀ x ∈ U, (((univ : Finset (Fin r → ZMod p)).filter
        fun u => fill r (Z y x) u ∈ U.image (Z y)).card : ℝ) = (p : ℝ) ^ r := by
      intro x hx
      have e : ((univ : Finset (Fin r → ZMod p)).filter
          fun u => fill r (Z y x) u ∈ U.image (Z y)) = univ := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        have : fill r (Z y x) u = Z y x := by
          funext k; simp [fill, k.2]
        rw [this]
        exact Finset.mem_image_of_mem _ hx
      rw [e]; simp [ZMod.card]
    rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have hstep : ∀ y (i : Fin r), A y (i.val + 1) - A y i.val ≤ d y i := by
    intro y i
    exact hg2 y i
  have htel : ∀ y, A y r - A y 0 ≤ ∑ i : Fin r, d y i := by
    intro y
    have := Finset.sum_range_sub (A y) r
    rw [← this, ← Fin.sum_univ_eq_sum_range (fun k => A y (k + 1) - A y k) r]
    exact Finset.sum_le_sum fun i _ => hstep y i
  -- bad seeds
  set B : Finset Y := univ.filter fun y => 2 * (U.image (Z y)).card ≤ p ^ r with hB
  have hbadsum : ∀ y ∈ B, (U.card : ℝ) * (p : ℝ) ^ r / 2 ≤ ∑ i : Fin r, d y i := by
    intro y hy
    have h2 : 2 * ((U.image (Z y)).card : ℝ) ≤ (p : ℝ) ^ r := by
      have := (Finset.mem_filter.1 hy).2
      exact_mod_cast this
    have := htel y
    rw [hA0, hAr] at this
    have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    nlinarith
  have htot : (Fintype.card Y : ℝ) * ((U.card : ℝ) * (p : ℝ) ^ r) / 4 ≤ ∑ y, ∑ i : Fin r, d y i := by
    calc (Fintype.card Y : ℝ) * ((U.card : ℝ) * (p : ℝ) ^ r) / 4
        ≤ (B.card : ℝ) * ((U.card : ℝ) * (p : ℝ) ^ r / 2) := by
          have hUp : 0 ≤ (U.card : ℝ) * (p : ℝ) ^ r := by positivity
          nlinarith
      _ = ∑ y ∈ B, (U.card : ℝ) * (p : ℝ) ^ r / 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ y ∈ B, ∑ i : Fin r, d y i := Finset.sum_le_sum hbadsum
      _ ≤ ∑ y, ∑ i : Fin r, d y i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun y _ _ => Finset.sum_nonneg fun i _ => hd0 y i)
  -- pigeonhole over coordinates
  obtain ⟨i, hi⟩ : ∃ i : Fin r, (Fintype.card Y : ℝ) * ((U.card : ℝ) * (p : ℝ) ^ r) / (4 * r)
      ≤ ∑ y, d y i := by
    by_contra hcon
    push Not at hcon
    have : ∑ i : Fin r, ∑ y, d y i < ∑ i : Fin r, (Fintype.card Y : ℝ) *
        ((U.card : ℝ) * (p : ℝ) ^ r) / (4 * r) :=
      Finset.sum_lt_sum_of_nonempty ⟨⟨0, hr⟩, Finset.mem_univ _⟩ fun i _ => hcon i
    rw [Finset.sum_comm] at this
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    have e : (r : ℝ) * ((Fintype.card Y : ℝ) * ((U.card : ℝ) * (p : ℝ) ^ r) / (4 * r))
        = (Fintype.card Y : ℝ) * ((U.card : ℝ) * (p : ℝ) ^ r) / 4 := by
      field_simp
    linarith
  refine ⟨i, fun y => g y i, ?_⟩
  have hpr : (0 : ℝ) < (p : ℝ) ^ r := by positivity
  have h1 : ∑ y, d y i = (p : ℝ) ^ r * (p * ∑ y, s y i - Fintype.card Y * U.card) := by
    simp only [hd]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  rw [h1] at hi
  have h2 : (Fintype.card Y : ℝ) * (U.card : ℝ) / (4 * r) ≤
      p * ∑ y, s y i - Fintype.card Y * U.card := by
    have : (p : ℝ) ^ r * ((Fintype.card Y : ℝ) * (U.card : ℝ) / (4 * r)) ≤
        (p : ℝ) ^ r * (p * ∑ y, s y i - Fintype.card Y * U.card) := by
      calc _ = (Fintype.card Y : ℝ) * ((U.card : ℝ) * (p : ℝ) ^ r) / (4 * r) := by ring
        _ ≤ _ := hi
    exact le_of_mul_le_mul_left this hpr
  have h3 : (1 / (p : ℝ) + 1 / (4 * r * p)) * Fintype.card Y * U.card
      = (Fintype.card Y * U.card + Fintype.card Y * U.card / (4 * r)) / p := by
    field_simp
  rw [h3, div_le_iff₀ hp0]
  have : ∑ y, ((U.filter fun x => Z y x i = g y i (trunc i.val (Z y x))).card : ℝ)
      = ∑ y, s y i := rfl
  rw [this]
  nlinarith

end hybrid

end RandomCayleyIndependence.ForbiddenSums
