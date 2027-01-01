import Erdos1183.FiniteLaw
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos1183.Law
open Finset
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*}

def Reads {β : Type*} (s : Finset ι) (f : (∀ i, κ i) → β) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → f x = f y

theorem Reads.mono {β : Type*} {s t : Finset ι} {f : (∀ i, κ i) → β}
    (hf : Reads s f) (hst : s ⊆ t) : Reads t f :=
  fun x y h => hf x y fun i hi => h i (hst hi)

theorem reads_i (i : ι) : Reads (κ := κ) {i} (fun x => x i) :=
  fun _ _ h => h i (mem_singleton_self _)

theorem Reads.comp {β γ : Type*} {s : Finset ι} {f : (∀ i, κ i) → β}
    (hf : Reads s f) (g : β → γ) : Reads s (g ∘ f) :=
  fun x y h => congrArg g (hf x y h)

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (κ i)]

def product (p : ∀ i, Law (κ i)) : Law (∀ i, κ i) where
  mass x := ∏ i, (p i).mass (x i)
  nonneg x := prod_nonneg fun i _ => (p i).nonneg _
  total := by
    rw [← Fintype.prod_sum (fun i => (p i).mass)]
    simp [Law.total]

abbrev Pair (κ : ι → Type*) := (∀ i, κ i) × (∀ i, κ i)

def swap (s : Finset ι) (z : Pair κ) : Pair κ :=
  (fun i => if i ∈ s then z.2 i else z.1 i,
   fun i => if i ∈ s then z.1 i else z.2 i)

omit [Fintype ι] [∀ i, Fintype (κ i)] in
theorem swap_inv (s : Finset ι) : Function.Involutive (swap (κ := κ) s) := by
  intro z
  ext i <;> by_cases h : i ∈ s <;> simp [swap,h]

theorem swap_mass (p : ∀ i, Law (κ i)) (s : Finset ι) (z : Pair κ) :
    (product p).mass (swap s z).1 * (product p).mass (swap s z).2 =
    (product p).mass z.1 * (product p).mass z.2 := by
  dsimp only [product]
  rw [← prod_mul_distrib,← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  by_cases h : i ∈ s <;> simp [swap,h,mul_comm]


/-- Exchange coordinates in the second set between independent copies. -/
theorem factor (p : ∀ i, Law (κ i)) {s t : Finset ι} {f g : (∀ i, κ i) → ℝ}
    (hf : Reads s f) (hg : Reads t g) (hd : Disjoint s t) :
    (product p).E (fun x => f x * g x) = (product p).E f * (product p).E g := by
  let μ := product p
  let a (z : Pair κ) := μ.mass z.1 * μ.mass z.2 * (f z.1 * g z.1)
  let b (z : Pair κ) := μ.mass z.1 * μ.mass z.2 * (f z.1 * g z.2)
  have heq : (∑ z, a z) = ∑ z, b z := by
    let e : Pair κ ≃ Pair κ := ⟨swap t,swap t,swap_inv _,swap_inv _⟩
    refine Fintype.sum_equiv e a b ?_
    intro z
    have ef : f (swap t z).1 = f z.1 := hf _ _ (by
      intro i hi
      simp [swap, show i ∉ t from disjoint_left.mp hd hi])
    have eg : g (swap t z).2 = g z.1 := hg _ _ (by
      intro i hi
      simp [swap,hi])
    change a z = b (swap t z)
    dsimp only [a,b,μ]
    rw [swap_mass, ef, eg]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at heq
  change μ.E _ = μ.E f * μ.E g
  rw [E,E,E,Finset.sum_mul]
  refine Eq.trans ?_ (heq.trans ?_)
  · apply sum_congr rfl
    intro x _
    dsimp only [a]
    rw [← Finset.sum_mul, ← Finset.mul_sum, μ.total,mul_one]
  · apply sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    exact sum_congr rfl fun y _ => by dsimp [b]; ring

end
end Erdos1183.Law
