module

public import Mathlib

@[expose] public section

open Polynomial
noncomputable section
namespace AbcFoundations.JetTheory.SteinbergExtension
variable {K : Type} [Field K]

theorem reg_div {c : K} (p : K[X]) {q : K[X]} (hq : q.eval c ≠ 0) :
    (algebraMap K[X] (RatFunc K) p / algebraMap K[X] (RatFunc K) q).denom.eval c ≠ 0 :=
  fun h => hq (eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_div_dvd p q) h)

theorem reg_or_inv (c : K) (r : RatFunc K) : r.denom.eval c ≠ 0 ∨ r⁻¹.denom.eval c ≠ 0 := by
  by_cases h : r.denom.eval c = 0
  · right
    have hn : r.num.eval c ≠ 0 := by
      intro hn
      obtain ⟨a, b, hab⟩ := r.isCoprime_num_denom
      have := congrArg (eval c) hab
      simp [h, hn] at this
    rw [← r.num_div_denom, inv_div]
    exact reg_div _ hn
  · exact Or.inl h

def regFin (c : K) : ValuationSubring (RatFunc K) where
  carrier := {r | r.denom.eval c ≠ 0}
  mul_mem' {a b} ha hb h := by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_mul_dvd a b) h
    rw [eval_mul] at this
    exact mul_ne_zero ha hb this
  one_mem' := by simp
  add_mem' {a b} ha hb h := by
    have := eval_eq_zero_of_dvd_of_eval_eq_zero (RatFunc.denom_add_dvd a b) h
    rw [eval_mul] at this
    exact mul_ne_zero ha hb this
  zero_mem' := by simp
  neg_mem' {a} ha := by
    have := reg_div (-a.num) ha
    rwa [map_neg, neg_div, a.num_div_denom] at this
  mem_or_inv_mem' := reg_or_inv c

def regInf (K : Type) [Field K] : ValuationSubring (RatFunc K) where
  carrier := {r | r.intDegree ≤ 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    by_cases h₁ : a = 0
    · simp [h₁]
    by_cases h₂ : b = 0
    · simp [h₂]
    rw [RatFunc.intDegree_mul h₁ h₂]
    omega
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    by_cases h₁ : a + b = 0
    · simp [h₁]
    by_cases h₂ : b = 0
    · simpa [h₂] using ha
    exact (RatFunc.intDegree_add_le h₂ h₁).trans (max_le ha hb)
  zero_mem' := by simp
  neg_mem' {a} ha := by simpa [RatFunc.intDegree_neg] using ha
  mem_or_inv_mem' r := by
    simp only [Set.mem_ofPred_eq, RatFunc.intDegree_inv]
    omega

def reg (s : OnePoint K) : ValuationSubring (RatFunc K) := s.elim (regInf K) regFin

theorem mem_reg {s : OnePoint K} {r : RatFunc K} :
    r ∈ reg s ↔ s.elim (r.intDegree ≤ 0) fun c => r.denom.eval c ≠ 0 := by
  induction s using OnePoint.rec <;> exact Iff.rfl

theorem mem_reg_coe {c : K} {r : RatFunc K} : r ∈ reg (c : OnePoint K) ↔ r.denom.eval c ≠ 0 := Iff.rfl

theorem C_mem_reg (s : OnePoint K) (a : K) : RatFunc.C a ∈ reg s := by
  rw [mem_reg]
  induction s using OnePoint.rec <;> simp

theorem X_mem_reg (c : K) : (RatFunc.X : RatFunc K) ∈ reg (c : OnePoint K) := by
  simp [mem_reg_coe]

theorem smul_mem_reg {s : OnePoint K} (a : K) {r : RatFunc K} (hr : r ∈ reg s) : a • r ∈ reg s := by
  rw [RatFunc.smul_eq_C_mul]
  exact mul_mem (C_mem_reg s a) hr

def ev (c : K) : reg (c : OnePoint K) →+* K where
  toFun r := RatFunc.eval (RingHom.id K) c r.1
  map_one' := by simp
  map_mul' a b := RatFunc.eval_mul _ _ a.2 b.2
  map_zero' := by simp
  map_add' a b := RatFunc.eval_add _ _ a.2 b.2

theorem ev_apply {c : K} (r : reg (c : OnePoint K)) : ev c r = RatFunc.eval (RingHom.id K) c r.1 := rfl

theorem exists_taylor {c : K} (r : reg (c : OnePoint K)) :
    ∃ r' ∈ reg (c : OnePoint K), r.1 = RatFunc.C (ev c r) + (RatFunc.X - RatFunc.C c) * r' := by
  obtain ⟨r, hr⟩ := r
  have hd : r.denom.eval c ≠ 0 := hr
  set v := ev c ⟨r, hr⟩ with hv
  have hroot : (r.num - C v * r.denom).IsRoot c := by
    have : v = r.num.eval c / r.denom.eval c := rfl
    simp [IsRoot, this, hd]
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.2 hroot
  refine ⟨_, reg_div q hd, ?_⟩
  have h0 : algebraMap K[X] (RatFunc K) r.denom ≠ 0 := RatFunc.algebraMap_ne_zero r.denom_ne_zero
  have h1 := congrArg (algebraMap K[X] (RatFunc K)) hq
  simp only [map_sub, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X] at h1
  rw [← mul_div_assoc, ← h1, sub_div, mul_div_assoc, div_self h0, r.num_div_denom]
  ring

theorem eq_zero_of_C_eq {c a : K} {r : RatFunc K} (hr : r ∈ reg (c : OnePoint K))
    (h : RatFunc.C a = (RatFunc.X - RatFunc.C c) * r) : a = 0 := by
  have h' : (⟨_, C_mem_reg _ a⟩ : reg (c : OnePoint K)) = (⟨_, X_mem_reg c⟩ - ⟨_, C_mem_reg _ c⟩) * ⟨r, hr⟩ :=
    Subtype.ext h
  have := congrArg (ev c) h'
  rw [map_mul, map_sub] at this
  simpa [ev_apply] using this
end AbcFoundations.JetTheory.SteinbergExtension
