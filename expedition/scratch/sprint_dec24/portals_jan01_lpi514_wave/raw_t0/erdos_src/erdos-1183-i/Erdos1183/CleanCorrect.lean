import Erdos1183.CleanBudget
import Erdos1183.CleanSurvive

/-!
The finite ordinary-gate result. Histories failing a key-load bound
are removed and the remaining law normalized. Positive mass preserves
the old support and all active tests. Posterior query bounds allow a
different support at every old history, with a uniform size bound.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {τ Ω K : Type*} [Fintype τ] [DecidableEq τ] [Fintype Ω] [Fintype K]
  [DecidableEq K] {μ : Law Ω} {p δ : ℝ} {hp : p ∈ Set.Icc (0:ℝ) 1}
  {test : τ → Ω → Test K} {fee : K → ℝ}

def badKey (hp : p ∈ Set.Icc (0:ℝ) 1) (test : τ → Ω → Test K) (δ : ℝ) (k : K) :=
  {x | δ/4 < ∑ j, ((test j x).atKey k).demand hp}

def passing (hp : p ∈ Set.Icc (0:ℝ) 1) (test : τ → Ω → Test K) (δ : ℝ) :=
  (someHit univ (badKey hp test δ))ᶜ

omit [DecidableEq τ] in
theorem passing_mass (hd : 0 < δ)
    (h : ∀ k : K, Budget μ hp (fun j x => (test j x).atKey k) (δ/4) (fee k)) :
    1 - ∑ k, fee k ≤ μ.P (passing hp test δ) := by
  have he := hit_price μ (ts := univ) (H := badKey hp test δ)
    (fun k _ => (h k).tail (by positivity))
  have hk := μ.P_split Set.univ (someHit univ (badKey hp test δ))
  have hs : ∀ B : Set Ω, Set.univ \ B = Bᶜ := by intro B; ext; simp
  rw [hs,Set.univ_inter,Law.P_univ] at hk
  unfold passing
  linarith only [hk,he]

def Safe (hp : p ∈ Set.Icc (0:ℝ) 1) (test : τ → Ω → Test K) (δ : ℝ)
    (x : Ω) (ν : Law (K → Bool)) :=
  (∀ y, 0 < ν.mass y → ∀ j, y ∉ (test j x).bad) ∧
  (∀ (q : Finset K) (f : (K → Bool) → ℝ), Reads q f → (∀ y, 0 ≤ f y) →
    ν.E f ≤ Real.exp (δ*q.card) * (toss K hp).E f)

omit [Fintype Ω] in
theorem safe_kernel (hp : p ∈ Set.Icc (0:ℝ) 1) (hd : 0 < δ) (hs : δ ≤ 1/2)
    (size : ∀ x ∈ passing hp test δ, ∀ j, 0 < (test j x).length ∧
      δ*(test j x).length ≤ 1/2) :
    ∃ T : Ω → Law (K → Bool), ∀ x ∈ passing hp test δ, Safe hp test δ x (T x) := by
  refine Classical.axiomOfChoice (r := fun x (ν : Law (K → Bool)) =>
    x ∈ passing hp test δ → Safe hp test δ x ν) ?_
  intro x
  by_cases hx : x ∈ passing hp test δ
  · have hl : ∀ k : K, (∑ j ∈ univ with k ∈ (test j x).scope,
        (test j x).demand hp) ≤ δ/4 := by
      intro k
      rw [← Test.atKey_load hp k univ (fun j => test j x)]
      exact le_of_not_gt fun he => hx ⟨k,mem_univ _,he⟩
    obtain ⟨ν,hpass,hquery⟩ := Test.solve hp univ (fun j => test j x) hd.le hs
      (fun j _ => size x hx j) hl
    exact ⟨ν,fun _ => ⟨fun y hy j => hpass y hy j (mem_univ _),hquery⟩⟩
  · exact ⟨toss K hp,fun h => (hx h).elim⟩

omit [DecidableEq τ] in
theorem advance {T : Ω → Law (K → Bool)} {a : ℝ}
    (ha : 0 < a) (hl : a ≤ μ.P (passing hp test δ)) (hd : 0 ≤ δ)
    (ht : ∀ x ∈ passing hp test δ, Safe hp test δ x (T x)) :
    ∃ ρ : Law (Ω × (K → Bool)),
      (∀ x y, 0 < ρ.mass (x,y) → 0 < μ.mass x ∧ x ∈ passing hp test δ ∧
        ∀ j, y ∉ (test j x).bad) ∧
      (∀ (v : ℕ) (f : Ω × (K → Bool) → ℝ), (∀ z, 0 ≤ f z) →
        (∀ x ∈ passing hp test δ, ∃ q : Finset K, q.card ≤ v ∧
          Reads q (fun y => f (x,y))) →
        a * ρ.E f ≤ Real.exp (δ*v) * μ.E (fun x => (toss K hp).E (fun y => f (x,y)))) := by
  have hpos := ha.trans_le hl
  let ρ := (μ.cond hpos).step T
  refine ⟨ρ,?_,?_⟩
  · intro x y he
    have hh := step_support he
    have hx := μ.cond_support hpos hh.1
    refine ⟨?_,hx,(ht x hx).1 y hh.2⟩
    have hx' := hh.1
    change 0 < μ.mass x * ind (passing hp test δ) x / μ.P (passing hp test δ) at hx'
    rw [ind_of_mem hx,mul_one] at hx'
    simpa using (lt_div_iff₀ hpos).mp hx'
  · intro v f hn hr
    refine (mul_le_mul_of_nonneg_right hl (ρ.E_nn hn)).trans ?_
    unfold ρ
    rw [Law.E_step,Law.E_cond,mul_div_cancel₀ _ hpos.ne',← Law.E_mul]
    apply μ.E_mono
    intro x
    by_cases hx : x ∈ passing hp test δ
    · rw [cut,ite_eq_left hx]
      obtain ⟨q,hq,hr⟩ := hr x hx
      refine ((ht x hx).2 q _ hr (fun y => hn (x,y))).trans ?_
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hq) hd))
        ((toss K hp).E_nn (fun _ => hn _))
    · rw [cut,ite_eq_right hx]
      exact mul_nonneg (Real.exp_pos _).le ((toss K hp).E_nn (fun _ => hn _))

theorem correct (hd : 0 < δ) (hs : δ ≤ 1/2)
    (size : ∀ x ∈ passing hp test δ, ∀ j, 0 < (test j x).length ∧
      δ*(test j x).length ≤ 1/2)
    (h : ∀ k : K, Budget μ hp (fun j x => (test j x).atKey k) (δ/4) (fee k))
    (total : ∑ k, fee k < 1) :
    ∃ ρ : Law (Ω × (K → Bool)),
      (∀ x y, 0 < ρ.mass (x,y) → 0 < μ.mass x ∧ x ∈ passing hp test δ ∧
        ∀ j, y ∉ (test j x).bad) ∧
      (∀ (v : ℕ) (f : Ω × (K → Bool) → ℝ), (∀ z, 0 ≤ f z) →
        (∀ x ∈ passing hp test δ, ∃ q : Finset K, q.card ≤ v ∧
          Reads q (fun y => f (x,y))) →
        (1 - ∑ k, fee k) * ρ.E f ≤
          Real.exp (δ*v) * μ.E (fun x => (toss K hp).E (fun y => f (x,y)))) := by
  obtain ⟨T,ht⟩ := safe_kernel hp hd hs size
  exact advance (sub_pos.mpr total) (passing_mass hd h) hd.le ht

end
end Erdos1183.Near
