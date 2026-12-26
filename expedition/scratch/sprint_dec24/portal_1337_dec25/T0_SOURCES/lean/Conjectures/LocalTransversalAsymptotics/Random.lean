import Mathlib.Tactic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Product measures, exposure and labellings

Finite averaging tools for Sections 4 and 5 of the written proof.
-/

set_option linter.unusedSectionVars false

namespace LocalTransversalAsymptotics

open Finset

/-- Expectation when each element of `N` is chosen independently with probability `p`. -/
def expect (p : ℝ) (N : Finset ℕ) (f : Finset ℕ → ℝ) : ℝ :=
  ∑ M ∈ N.powerset, p ^ M.card * (1 - p) ^ (N \ M).card * f M

variable {p : ℝ} {N : Finset ℕ}

theorem expect_mono (hp : 0 ≤ p) (hp1 : p ≤ 1) {f g : Finset ℕ → ℝ}
    (h : ∀ M ⊆ N, f M ≤ g M) : expect p N f ≤ expect p N g := by
  refine sum_le_sum fun M hM => mul_le_mul_of_nonneg_left (h M (mem_powerset.1 hM)) ?_
  exact mul_nonneg (pow_nonneg hp _) (pow_nonneg (by linarith) _)

theorem expect_add (f g : Finset ℕ → ℝ) :
    expect p N (fun M => f M + g M) = expect p N f + expect p N g := by
  simp only [expect, mul_add, sum_add_distrib]

theorem expect_mul (c : ℝ) (f : Finset ℕ → ℝ) :
    expect p N (fun M => c * f M) = c * expect p N f := by
  simp only [expect, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem expect_sum {ι : Type*} (I : Finset ι) (f : ι → Finset ℕ → ℝ) :
    expect p N (fun M => ∑ i ∈ I, f i M) = ∑ i ∈ I, expect p N (f i) := by
  simp only [expect, mul_sum]
  exact sum_comm

theorem expect_insert {v : ℕ} (hv : v ∉ N) (f : Finset ℕ → ℝ) :
    expect p (insert v N) f = p * expect p N (fun M => f (insert v M))
      + (1 - p) * expect p N f := by
  unfold expect
  rw [sum_powerset_insert hv, add_comm, mul_sum, mul_sum]
  congr 1
  · refine sum_congr rfl fun M hM => ?_
    rw [mem_powerset] at hM
    have hvM : v ∉ M := fun h => hv (hM h)
    have e : insert v N \ insert v M = N \ M := by
      rw [insert_sdiff_insert, sdiff_insert_of_notMem hv]
    rw [e, card_insert_of_notMem hvM, pow_succ]; ring
  · refine sum_congr rfl fun M hM => ?_
    rw [mem_powerset] at hM
    have hvM : v ∉ M := fun h => hv (hM h)
    rw [insert_sdiff_of_notMem _ hvM, card_insert_of_notMem (fun h => hv (mem_sdiff.1 h).1),
      pow_succ]
    ring

theorem expect_const (c : ℝ) : expect p N (fun _ => c) = c := by
  induction N using Finset.induction with
  | empty => simp [expect]
  | insert v N hv ih => rw [expect_insert hv, ih]; ring

/-- The probability that all of `I` is chosen. -/
theorem expect_subset {I : Finset ℕ} (hI : I ⊆ N) :
    expect p N (fun M => if I ⊆ M then 1 else 0) = p ^ I.card := by
  induction N using Finset.induction generalizing I with
  | empty =>
    rw [subset_empty.1 hI]
    simp [expect]
  | insert v N hv ih =>
    rw [expect_insert hv]
    by_cases hvI : v ∈ I
    · have h1 : I.erase v ⊆ N := by
        intro x hx
        rw [mem_erase] at hx
        exact (mem_insert.1 (hI hx.2)).resolve_left hx.1
      have e1 : (fun M => if I ⊆ insert v M then (1 : ℝ) else 0)
          = fun M => if I.erase v ⊆ M then 1 else 0 := by
        funext M
        exact ite_congr (propext subset_insert_iff) (fun _ => rfl) fun _ => rfl
      have e2 : expect p N (fun M => if I ⊆ M then (1 : ℝ) else 0) = 0 := by
        refine sum_eq_zero fun M hM => ?_
        dsimp only
        rw [ite_eq_right fun h => hv (mem_powerset.1 hM (h hvI)), mul_zero]
      rw [e1, ih h1, e2, ← card_erase_add_one hvI, pow_succ]; ring
    · have h1 : I ⊆ N := fun x hx =>
        (mem_insert.1 (hI hx)).resolve_left fun h => hvI (h ▸ hx)
      have e1 : (fun M => if I ⊆ insert v M then (1 : ℝ) else 0)
          = fun M => if I ⊆ M then 1 else 0 := by
        funext M
        exact ite_congr (propext (subset_insert_iff_of_notMem hvI)) (fun _ => rfl) fun _ => rfl
      rw [e1, ih h1]; ring

/-- The exposure estimate: the weight `a v` is known before `v` is revealed. -/
theorem exposure (hp : 0 ≤ p) (hp1 : p ≤ 1) (η : ℝ) (a : ℕ → Finset ℕ → ℝ)
    (ha0 : ∀ v M, 0 ≤ a v M) (ha1 : ∀ v M, a v M ≤ 1)
    (hdep : ∀ v M, a v M = a v (M.filter fun u => u < v)) :
    expect p N (fun M => Real.exp (∑ v ∈ N,
      (η * a v M * (if v ∈ M then 1 else 0) - p * (Real.exp η - 1) * a v M))) ≤ 1 := by
  induction N using Finset.induction_on_max with
  | empty => simp [expect]
  | insert v N hlt ih =>
    have hv : v ∉ N := fun h => lt_irrefl v (hlt v h)
    rw [expect_insert hv, ← expect_mul, ← expect_mul, ← expect_add]
    refine le_trans (expect_mono hp hp1 fun M hM => ?_) ih
    have hvM : v ∉ M := fun h => hv (hM h)
    have hav : a v (insert v M) = a v M := by
      rw [hdep v (insert v M), hdep v M, filter_insert, ite_eq_right (lt_irrefl v)]
    have hau : ∀ u ∈ N, a u (insert v M) = a u M := by
      intro u hu
      rw [hdep u (insert v M), hdep u M, filter_insert,
        ite_eq_right (not_lt.2 (hlt u hu).le)]
    have hind : ∀ u ∈ N, (u ∈ insert v M ↔ u ∈ M) := by
      intro u hu
      rw [mem_insert, or_iff_right]
      rintro rfl
      exact hv hu
    have h1 : ∑ u ∈ N, (η * a u (insert v M) * (if u ∈ insert v M then 1 else 0)
          - p * (Real.exp η - 1) * a u (insert v M))
        = ∑ u ∈ N, (η * a u M * (if u ∈ M then 1 else 0) - p * (Real.exp η - 1) * a u M) :=
      sum_congr rfl fun u hu => by
        rw [hau u hu, ite_congr (propext (hind u hu)) (fun _ => rfl) fun _ => rfl]
    rw [sum_insert hv, sum_insert hv, h1, hav, ite_eq_left (mem_insert_self v M),
      ite_eq_right hvM]
    obtain ⟨S, hS⟩ : ∃ S, S = ∑ u ∈ N,
        (η * a u M * (if u ∈ M then 1 else 0) - p * (Real.exp η - 1) * a u M) := ⟨_, rfl⟩
    rw [← hS]
    obtain ⟨x, hx⟩ : ∃ x, x = a v M := ⟨_, rfl⟩
    rw [← hx]
    have hx0 : 0 ≤ x := hx ▸ ha0 v M
    have hx1 : x ≤ 1 := hx ▸ ha1 v M
    have hconv : Real.exp (η * x) ≤ 1 + x * (Real.exp η - 1) := by
      have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ η)
        (show 0 ≤ 1 - x by linarith) hx0 (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
      rw [mul_comm η x]
      linarith
    have hkey : p * Real.exp (η * x) + (1 - p) ≤ Real.exp (p * (Real.exp η - 1) * x) := by
      have h1 := mul_le_mul_of_nonneg_left hconv hp
      have h2 := Real.add_one_le_exp (p * (Real.exp η - 1) * x)
      linarith
    have e1 : η * x * 1 - p * (Real.exp η - 1) * x + S
        = η * x + (-(p * (Real.exp η - 1) * x)) + S := by ring
    have e2 : η * x * 0 - p * (Real.exp η - 1) * x + S
        = (-(p * (Real.exp η - 1) * x)) + S := by ring
    rw [e1, e2, Real.exp_add, Real.exp_add, Real.exp_add]
    have h3 := mul_le_mul_of_nonneg_right hkey
      (show 0 ≤ Real.exp (-(p * (Real.exp η - 1) * x)) * Real.exp S by positivity)
    have h4 : Real.exp (p * (Real.exp η - 1) * x) *
        (Real.exp (-(p * (Real.exp η - 1) * x)) * Real.exp S) = Real.exp S := by
      rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    rw [h4] at h3
    linarith

/-! ## Uniform labellings -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Averaging the agreement set of a uniform labelling with a fixed one. -/
theorem sum_agreement {β : Type*} [Fintype β] [DecidableEq β] [Nonempty β] (g : ι → β)
    (f : Finset ι → ℝ) :
    ∑ h : ι → β, f (univ.filter fun i => h i = g i)
      = (Fintype.card β : ℝ) ^ Fintype.card ι *
        ∑ M ∈ (univ : Finset ι).powerset, (1 / (Fintype.card β : ℝ)) ^ M.card *
          (1 - 1 / (Fintype.card β : ℝ)) ^ (univ \ M).card * f M := by
  have hR : 0 < Fintype.card β := Fintype.card_pos
  have hR' : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast hR.ne'
  have hfib : ∀ M : Finset ι, (univ.filter fun h : ι → β =>
      (univ.filter fun i => h i = g i) = M).card = (Fintype.card β - 1) ^ (univ \ M).card := by
    intro M
    have e : (univ.filter fun h : ι → β => (univ.filter fun i => h i = g i) = M)
        = Fintype.piFinset fun i => if i ∈ M then {g i} else univ.erase (g i) := by
      ext h
      simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
      constructor
      · rintro rfl i
        split_ifs with hi
        · simpa using hi
        · simpa using hi
      · intro H
        ext i
        have := H i
        split_ifs at this with hi
        · simpa [hi] using this
        · simpa [hi] using this
    rw [e, Fintype.card_piFinset]
    have : ∀ i, (if i ∈ M then ({g i} : Finset β) else univ.erase (g i)).card
        = if i ∈ M then 1 else Fintype.card β - 1 := by
      intro i
      split_ifs
      · exact card_singleton _
      · rw [card_erase_of_mem (mem_univ _), card_univ]
    simp only [this]
    rw [prod_ite, prod_const_one, one_mul, prod_const, filter_not, filter_mem_eq_inter,
      univ_inter]
  rw [← sum_fiberwise_of_maps_to (s := (univ : Finset (ι → β)))
    (t := (univ : Finset ι).powerset) (g := fun h => univ.filter fun i => h i = g i)
    (fun h _ => mem_powerset.2 (subset_univ _)), mul_sum]
  refine sum_congr rfl fun M _ => ?_
  rw [sum_congr rfl (g := fun _ => f M) fun h hh => by rw [(mem_filter.1 hh).2], sum_const,
    hfib, nsmul_eq_mul]
  have hcard : M.card + (univ \ M).card = Fintype.card ι := by
    rw [card_sdiff_of_subset (subset_univ M), card_univ]
    have := card_le_univ M
    omega
  have e : (Fintype.card β : ℝ) ^ Fintype.card ι * ((1 / (Fintype.card β : ℝ)) ^ M.card *
      (1 - 1 / (Fintype.card β : ℝ)) ^ (univ \ M).card)
      = ((Fintype.card β - 1 : ℕ) : ℝ) ^ (univ \ M).card := by
    rw [← hcard, pow_add, Nat.cast_sub hR, Nat.cast_one]
    have h1 : (Fintype.card β : ℝ) ^ M.card * (1 / (Fintype.card β : ℝ)) ^ M.card = 1 := by
      rw [← mul_pow, mul_one_div_cancel hR', one_pow]
    have h2 : (Fintype.card β : ℝ) ^ (univ \ M).card *
        (1 - 1 / (Fintype.card β : ℝ)) ^ (univ \ M).card
        = ((Fintype.card β : ℝ) - 1) ^ (univ \ M).card := by
      rw [← mul_pow, mul_sub, mul_one, mul_one_div_cancel hR']
    rw [← h2]
    linear_combination ((Fintype.card β : ℝ) ^ (univ \ M).card *
      (1 - 1 / (Fintype.card β : ℝ)) ^ (univ \ M).card) * h1
  rw [Nat.cast_pow, ← e]; ring

/-- A uniform labelling repeats a label on two given points with probability `1 / l`. -/
theorem card_collision {β : Type*} [Fintype β] [DecidableEq β] {x y : ι} (hxy : x ≠ y) :
    (univ.filter fun f : ι → β => f x = f y).card * Fintype.card β
      = Fintype.card (ι → β) := by
  have h : ((univ.filter fun f : ι → β => f x = f y) ×ˢ (univ : Finset β)).card
      = (univ : Finset (ι → β)).card := by
    refine card_nbij' (fun a => Function.update a.1 x a.2)
      (fun f => (Function.update f x (f y), f x)) (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro f _
      rw [mem_coe, mem_product, mem_filter]
      refine ⟨⟨mem_univ _, ?_⟩, mem_univ _⟩
      dsimp only
      rw [Function.update_self, Function.update_of_ne hxy.symm]
    · intro a ha
      rw [mem_coe, mem_product, mem_filter] at ha
      have h1 : Function.update a.1 x a.2 y = a.1 y := Function.update_of_ne hxy.symm _ _
      refine Prod.ext ?_ (Function.update_self _ _ _)
      dsimp only
      rw [h1, Function.update_idem, ← ha.1.2, Function.update_eq_self]
    · intro f _
      dsimp only
      rw [Function.update_idem, Function.update_eq_self]
  rwa [card_product, card_univ, card_univ] at h

end LocalTransversalAsymptotics
