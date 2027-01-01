import Erdos1183.ProductLaw
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
A local lemma for independent finite tables. A failure may be covered by
a sum of nonnegative queries, each using few coordinates. Its entire
cost is still charged at every coordinate of the full event.
-/
namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
variable {ν : Type*} {Ω : Type*}

def avoid (B : ν → Set Ω) (s : Finset ν) : Set Ω := {x | ∀ a ∈ s, x ∉ B a}

theorem avoid_anti (B : ν → Set Ω) {r s : Finset ν} (h : r ⊆ s) :
    avoid B s ⊆ avoid B r :=
  fun _ hx a ha => hx a (h ha)

theorem avoid_insert [DecidableEq ν] (B : ν → Set Ω) (a : ν) (s : Finset ν) :
    avoid B (insert a s) = avoid B s \ B a := by
  ext x
  simp [avoid,and_comm]

@[simp] theorem avoid_empty (B : ν → Set Ω) : avoid B ∅ = Set.univ := by
  ext
  simp [avoid]

def Controlled (μ : Law (∀ i, κ i)) (A : Set (∀ i, κ i)) (δ : ℝ) : Prop :=
  ∀ (q : Finset ι) (f : (∀ i, κ i) → ℝ), Reads q f → (∀ x, 0 ≤ f x) →
    μ.E (cut A f) ≤ (μ.P A * Real.exp (δ*q.card)) * μ.E f

def Risk (μ : Law (∀ i, κ i)) (δ : ℝ) (B : Set (∀ i, κ i)) (d : ℝ) : Prop :=
  ∀ A, Controlled μ A δ → μ.P (A ∩ B) ≤ μ.P A * (1 - Real.exp (-d))

/-- The special case of a failure event read directly on q. -/
theorem basicRisk {μ : Law (∀ i, κ i)} {δ d : ℝ}
    {B : Set (∀ i, κ i)} {q : Finset ι}
    (hr : Reads q (ind B))
    (hp : Real.exp (δ*q.card) * μ.P B ≤ 1 - Real.exp (-d)) :
    Risk μ δ B d := by
  intro A hA
  calc
    _ = μ.E (cut A (ind B)) := by
      apply μ.E_congr
      intro x
      by_cases h : x ∈ A <;> simp [cut,ind,h]
    _ ≤ _ := by
      apply le_trans (hA q _ hr (ind_nn B))
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hp (μ.P_nn _)

theorem coverRisk {μ : Law (∀ i, κ i)} {δ d : ℝ}
    {B : Set (∀ i, κ i)} {T : Type*} (r : Finset T)
    (q : T → Finset ι) (f : T → (∀ i, κ i) → ℝ)
    (hr : ∀ t ∈ r, Reads (q t) (f t))
    (hf : ∀ t ∈ r, ∀ x, 0 ≤ f t x)
    (hb : ∀ x, ind B x ≤ ∑ t ∈ r, f t x)
    (hp : ∑ t ∈ r, Real.exp (δ*(q t).card) * μ.E (f t) ≤ 1 - Real.exp (-d)) :
    Risk μ δ B d := by
  intro A hA
  calc
    _ ≤ μ.E (fun x => ∑ t ∈ r, cut A (f t) x) := by
      apply μ.E_mono
      intro x
      by_cases h : x ∈ A
      · simpa [cut,ind,h] using hb x
      · simp [cut,ind,h]
    _ = ∑ t ∈ r, μ.E (cut A (f t)) := μ.E_sum r (fun t => cut A (f t))
    _ ≤ μ.P A * ∑ t ∈ r, Real.exp (δ*(q t).card) * μ.E (f t) := by
      rw [mul_sum]
      apply sum_le_sum
      intro t ht
      rw [← mul_assoc]
      exact hA _ _ (hr t ht) (hf t ht)
    _ ≤ _ := mul_le_mul_of_nonneg_left hp (μ.P_nn _)

end
end Erdos1183.Law
