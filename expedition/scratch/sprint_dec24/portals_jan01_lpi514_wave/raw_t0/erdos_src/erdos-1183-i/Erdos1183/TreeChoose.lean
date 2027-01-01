import Erdos1183.TreeWord

/-! Select one word, common to every instance and colour. A conditional
phase may be fixed first, using a bound on the mean site cost over phases. -/

namespace Erdos1183.Tree
open Finset
open scoped Classical BigOperators

variable {Ω Θ : Type*} [Fintype Ω] [Fintype Θ]
  {N : ℕ} {w : Ω → ℕ → Bool} {f : Ω → ℕ → ℝ} {H K C : ℝ} {bad : Set Ω}

noncomputable def defectSum (N : ℕ) (f : Ω → ℕ → ℝ) (ω : Ω) :=
  ∑ z ∈ range (N+1), f ω z

omit [Fintype Ω] in
theorem defectSum_nn (hf : ∀ ω z, 0 ≤ f ω z) (N : ℕ) (ω : Ω) : 0 ≤ defectSum N f ω :=
  sum_nonneg fun z _ => hf ω z

theorem defect_mean (μ : Law Ω)
    (h : ∀ z ≤ N, μ.E (fun ω => f ω z) ≤ C) :
    μ.E (defectSum N f) ≤ C * (N+1 : ℕ) := by
  rw [show defectSum N f = fun ω => ∑ z ∈ range (N+1), f ω z from rfl,
    μ.E_sum _ (fun z ω => f ω z)]
  have hu := sum_le_sum (s := range (N+1)) (g := fun _ => C)
    (fun z hz => h z (Nat.lt_succ_iff.mp (mem_range.mp hz)))
  rwa [sum_const,card_range,nsmul_eq_mul,mul_comm] at hu

namespace GoodWord

theorem of_law (μ : Law Ω) (hC : 0 ≤ C) (hf : ∀ ω z, 0 ≤ f ω z)
    (he : μ.E (defectSum N f) ≤ C * (N+1 : ℕ)) (hp : μ.P bad ≤ 1/2)
    (hc : ∀ ω, 0 < μ.mass ω → ω ∉ bad → Certified N (w ω) (f ω) H K) :
    GoodWord N H K (2*(C+1)) := by
  let t : ℝ := 2*(C+1)*(N+1 : ℕ)
  have hn : 0 < ((N+1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_succ _)
  have ht : 0 < t := by unfold t; positivity
  have h1 : μ.E (defectSum N f) + t * μ.P bad < t := by
    refine (add_le_add he (mul_le_mul_of_nonneg_left hp ht.le)).trans_lt ?_
    unfold t
    linarith only [hn]
  obtain ⟨ω,hω,hpass,hl⟩ := μ.select_cost (defectSum_nn hf _) ht h1
  exact ⟨w ω,f ω,hf ω,hl.le,hc ω hω hpass⟩

/-- Uniform over a phase or origin is sufficient. The exceptional
probability bound may be proved separately after fixing that phase. -/
theorem of_phases (ν : Law Θ) (μ : Θ → Law Ω)
    {word : Θ → Ω → ℕ → Bool} {cost : Θ → Ω → ℕ → ℝ} {fail : Θ → Set Ω}
    (hC : 0 ≤ C) (hf : ∀ θ ω z, 0 ≤ cost θ ω z)
    (he : ν.E (fun θ => (μ θ).E (defectSum N (cost θ))) ≤ C * (N+1 : ℕ))
    (hp : ∀ θ, 0 < ν.mass θ → (μ θ).P (fail θ) ≤ 1/2)
    (hc : ∀ θ, 0 < ν.mass θ → ∀ ω, 0 < (μ θ).mass ω → ω ∉ fail θ →
      Certified N (word θ ω) (cost θ ω) H K) :
    GoodWord N H K (2*(C+1)) := by
  obtain ⟨θ,hθ,hmean⟩ := ν.exists_le (fun θ => (μ θ).E (defectSum N (cost θ)))
  exact of_law (μ θ) hC (hf θ) (hmean.trans he) (hp θ hθ) (hc θ hθ)

open Words
variable {V β κ : Type*} {S : System V β κ Ω} {μ : Law Ω} {p : β → ℝ} {B : V → ℝ}

theorem of_system (h : S.Supported μ p) (hb : S.toMenu.Costs p B)
    (d : ℕ) (roots : Finset V)
    (hr : (∑ v ∈ roots, ((∑ x ∈ S.primitive v, p x) + B v)) ≤ 1/2)
    (hC : 0 ≤ C) (hf : ∀ ω z, 0 ≤ f ω z)
    (he : μ.E (defectSum N f) ≤ C * (N+1 : ℕ))
    (hc : ∀ ω, 0 < μ.mass ω → (∀ v ∈ roots, ¬ S.fails d v ω) →
      Certified N (w ω) (f ω) H K) :
    GoodWord N H K (2*(C+1)) :=
  of_law μ hC hf he ((h.roots hb d roots).trans hr)
    (fun ω hω hn => hc ω hω (fun v hv hh => hn ⟨v,hv,hh⟩))

end GoodWord
end Erdos1183.Tree

