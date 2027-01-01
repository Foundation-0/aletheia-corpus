import Erdos1183.Factors
import Erdos1183.CleanIndependent
import Erdos1183.CleanTransport

/-! A finite product law can be certified on products of scalar
tests. This also applies to dependent finite alphabets. -/
namespace Erdos1183.Law
open Finset Near
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]
    {Ω : Type*} [Fintype Ω]

theorem split_tests {μ ν : Law (∀ i, κ i)}
    (h : ∀ f : ∀ i, κ i → ℝ, μ.E (fun y => ∏ i, f i (y i)) =
      ν.E (fun y => ∏ i, f i (y i))) : μ = ν := by
  have eq (x : ∀ i, κ i) (y : ∀ i, κ i) :
      (∏ i, if x i = y i then (1:ℝ) else 0) = if x = y then 1 else 0 := by
    by_cases he : x = y
    · subst x
      simp
    have hn : ∃ i, x i ≠ y i := by
      by_contra! h'
      exact he (funext h')
    obtain ⟨i,hi⟩ := hn
    rw [ite_eq_right he]
    exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  cases μ
  cases ν
  congr 1
  funext x
  have hm := h (fun i y => if x i = y then 1 else 0)
  simp only [eq] at hm
  simpa [E] using hm

theorem certify_product (μ : Law Ω) (q : Ω → ∀ i, κ i) (p : ∀ i, Law (κ i))
    (h : ∀ f : ∀ i, κ i → ℝ, μ.E (fun y => ∏ i, f i (q y i)) =
      ∏ i, (p i).E (f i)) (F : (∀ i, κ i) → ℝ) :
    μ.E (fun y => F (q y)) = (product p).E F := by
  have hh : transport μ q = product p := by
    apply split_tests
    intro f
    rw [transport_E,E_prod p univ f]
    exact h f
  rw [← transport_E,hh]

def pick (s : Finset ι) (x y : ∀ i, κ i) : ∀ i, κ i :=
  fun i => if i ∈ s then y i else x i

theorem pick_E (p r : ∀ i, Law (κ i)) (s : Finset ι) (F : (∀ i, κ i) → ℝ) :
    (product p).E (fun x => (product r).E (fun y => F (pick s x y))) =
      (product (fun i => if i ∈ s then r i else p i)).E F := by
  rw [← E_step (product p) (fun _ => product r)
    (fun z => F (pick s z.1 z.2))]
  refine certify_product ((product p).step (fun _ => product r))
    (fun z => pick s z.1 z.2) (fun i => if i ∈ s then r i else p i) ?_ F
  intro f
  rw [E_step]
  let g := fun i (a : κ i) => (r i).E (fun b => f i (if i ∈ s then b else a))
  have hh (x : ∀ i, κ i) :
      (product r).E (fun y => ∏ i, f i (pick s x y i)) = ∏ i, g i (x i) :=
    E_prod r univ (fun i b => f i (if i ∈ s then b else x i))
  refine ((product p).E_congr hh).trans ?_
  rw [E_prod p univ g]
  apply prod_congr rfl
  intro i _
  by_cases hi : i ∈ s <;> simp only [g,hi,ite_true,ite_false,E_const]

end
end Erdos1183.Law
