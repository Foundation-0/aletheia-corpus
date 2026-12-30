import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace PCurvatureTheory.Zero.Spectral
open Submodule
variable {P M : Type*} [CommRing P] [AddCommGroup M] [Module P M] {n : ℕ} (m : ℕ) (T : (Fin n → ℕ) → M)

def weight (β : Fin n → ℕ) : ℕ := ∑ l, β l * m ^ (l : ℕ)

variable (P) in
def light (N : ℕ) : Submodule P M := span P (T '' {β | weight m β < N})

variable (P) in
def Derivatives : Prop :=
  ∀ l, ∃ D : M →+ M, (∀ f : P, ∃ g : P, ∀ t, D (f • t) = g • t + f • D t) ∧ ∀ β, D (T β) = T (β + Pi.single l 1)

variable {m T}

theorem mem_light {β : Fin n → ℕ} {N : ℕ} (h : weight m β < N) : T β ∈ light P m T N := subset_span ⟨β, h, rfl⟩

theorem light_mono {k N : ℕ} (h : k ≤ N) : light P m T k ≤ light P m T N := span_mono (Set.image_mono fun _ hβ => Nat.lt_of_lt_of_le hβ h)

theorem Derivatives.shift (hT : Derivatives P T) (hm : 0 < m) {d : P} (γ β : Fin n → ℕ) (h : d • T β ∈ light P m T (weight m β)) :
    d • T (β + γ) ∈ light P m T (weight m (β + γ)) := by
  have add (β γ : Fin n → ℕ) : weight m (β + γ) = weight m β + weight m γ := by simp [weight, add_mul, Finset.sum_add_distrib]
  induction γ using Pi.single_induction generalizing β with
  | zero => simpa
  | add f g hf hg => exact add_assoc β f g ▸ hg _ (hf _ h)
  | single l k =>
    induction k with
    | zero => simpa
    | succ k ih =>
      rw [Pi.single_add, ← add_assoc]
      generalize β + Pi.single l k = β at ih
      obtain ⟨D, leibniz, hD⟩ := hT l
      choose δ leibniz using leibniz
      have mem {t} (ht : t ∈ light P m T (weight m β)) : D t ∈ light P m T (weight m (β + Pi.single l 1)) := by
        induction ht using span_induction with
        | mem _ h => obtain ⟨γ, hγ, rfl⟩ := h; exact hD γ ▸ mem_light (by simpa [add] using hγ)
        | zero => simp
        | add _ _ _ _ hx hy => exact map_add D _ _ ▸ add_mem hx hy
        | smul f t ht ih =>
          rw [leibniz]
          exact add_mem (smul_mem _ _ (light_mono (by simp [add]) ht)) (smul_mem _ _ ih)
      simpa [leibniz, hD] using sub_mem (mem ih) (smul_mem _ (δ d) (mem_light (β := β) (by rw [add]; simp [weight, Pi.single_apply, hm])))

theorem exists_leading {c : (Fin n → Fin m) → P} (hc : c ≠ 0) (h : ∑ β, c β • T (β ·) = 0) :
    ∃ β, c β ≠ 0 ∧ c β • T (β ·) ∈ light P m T (weight m (β ·)) := by
  classical
  obtain ⟨β, hβ, top⟩ := Set.exists_max_image {β | c β ≠ 0} finFunctionFinEquiv (Set.toFinite _) (Function.ne_iff.1 hc)
  refine ⟨β, hβ, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β)] at h
  rw [eq_neg_of_add_eq_zero_left h]
  refine neg_mem (sum_mem fun γ hγ => ?_)
  by_cases zero : c γ = 0
  · simp [zero]
  · exact smul_mem _ _ (mem_light (Fin.lt_def.1 ((top γ zero).lt_of_ne (by simpa using hγ))))

theorem Derivatives.dependent [IsDomain P] {T S : (Fin (n + 1) → ℕ) → M} (hT : Derivatives P T) {c : (Fin (n + 1) → Fin m) → P} (hc : c ≠ 0)
    (h : ∑ β, c β • T (β ·) = 0) (p : ℕ) (hS : ∀ γ, S γ ∈ span P (T '' {β | ∀ l, β l ≤ p * γ l})) : ¬LinearIndependent P S := by
  classical
  intro ind
  obtain ⟨α, hα, lead⟩ := exists_leading hc h
  have hm : 0 < m := (α 0).pos
  obtain ⟨b, hb⟩ := exists_gt (weight m fun _ : Fin (n + 1) => p)
  obtain ⟨u, hu⟩ := exists_gt ((n + 1) * m * b ^ n)
  have u0 : 0 < u := by omega
  let edge (e : Fin (n + 1) × Fin m × (Fin n → Fin (b * u))) : M := T (e.1.insertNth e.2.1 (e.2.2 ·))
  have key (k : ℕ) (hk : k ≤ b * u) : light P m T k ≤ (span P (Set.range edge)).comap (c α ^ k • .id) := by
    induction k with
    | zero => simp [light]
    | succ k ih =>
      refine span_le.2 ?_
      rintro _ ⟨β, (hβ : weight m β < k + 1), rfl⟩
      change c α ^ (k + 1) • T β ∈ span P _
      by_cases! small : ∃ l, β l < m
      · obtain ⟨l, hl⟩ := small
        have le (i) : β i ≤ weight m β :=
          (Nat.le_mul_of_pos_right _ (by positivity)).trans (Finset.single_le_sum (f := fun l => β l * m ^ (l : ℕ)) (by simp) (Finset.mem_univ i))
        exact smul_mem _ _ (subset_span ⟨(l, ⟨_, hl⟩, fun i => ⟨_, ((le (l.succAbove i)).trans_lt hβ).trans_le hk⟩), congrArg T (Fin.insertNth_self_removeNth l β)⟩)
      · obtain ⟨γ, rfl⟩ : ∃ γ, β = (fun l => (α l : ℕ)) + γ := exists_add_of_le fun l => (α l).2.le.trans (small l)
        rw [pow_succ, mul_smul]
        exact ih (by omega) (light_mono (Nat.le_of_lt_succ hβ) (hT.shift hm γ _ lead))
  have ind' : LinearIndependent P fun γ : Fin (n + 1) → Fin u => c α ^ (b * u) • S (γ ·) := by
    have := Fintype.linearIndependent_iff.1 (ind.comp _ (Fin.val_injective (n := u)).comp_left)
    exact Fintype.linearIndependent_iff.2 fun g hg γ => by simpa [hα] using this (g · * c α ^ (b * u)) (by simp only [mul_smul]; exact hg) γ
  have := (linearIndependent_le_span_aux' _ ind' (Set.range edge) ?_).trans (Fintype.card_range_le edge)
  · simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_pow, pow_succ] at this
    nlinarith [mul_lt_mul_of_pos_right hu (pow_pos u0 n)]
  rintro _ ⟨γ, rfl⟩
  refine key _ le_rfl (span_mono (Set.image_mono fun β hβ => lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hb u0)) (hS _))
  rw [weight, weight, Finset.sum_mul]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ ((hβ l).trans (Nat.mul_le_mul_left _ (γ l).2.le))

end PCurvatureTheory.Zero.Spectral
