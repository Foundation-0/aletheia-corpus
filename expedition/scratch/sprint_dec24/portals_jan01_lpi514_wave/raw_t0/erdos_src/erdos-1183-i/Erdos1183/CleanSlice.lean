import Erdos1183.Factors

/-!
Partial resampling inside the finite product comparison. All previous
queries may be held fixed whenever their scopes avoid the new trials.
The bound on a bad section may depend on the exterior assignment.
-/
namespace Erdos1183.Near
open Finset Law
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [DecidableEq ι]
    {q r : Finset ι} {β : Type*}

def renew (q : Finset ι) (x y : ∀ i, κ i) : ∀ i, κ i := (swap q (x,y)).1

@[simp] theorem renew_inside {i : ι} (h : i ∈ q) (x y : ∀ i, κ i) :
    renew q x y i = y i := by simp [renew,swap,h]

@[simp] theorem renew_outside {i : ι} (h : i ∉ q) (x y : ∀ i, κ i) :
    renew q x y i = x i := by simp [renew,swap,h]

theorem fixed {f : (∀ i, κ i) → β} (hr : Reads r f)
    (hd : Disjoint r q) (x y : ∀ i, κ i) :
    f (renew q x y) = f x :=
  hr _ _ fun _ hi => renew_outside (disjoint_left.mp hd hi) _ _

theorem redrawn {f : (∀ i, κ i) → β} (hr : Reads r f)
    (hd : r ⊆ q) (x y : ∀ i, κ i) :
    f (renew q x y) = f y :=
  hr _ _ fun _ hi => renew_inside (hd hi) _ _

variable [Fintype ι] [∀ i, Fintype (κ i)]

theorem resample (p : ∀ i, Law (κ i)) (q : Finset ι) (f : (∀ i, κ i) → ℝ) :
    (product p).E f = (product p).E fun x => (product p).E fun y => f (renew q x y) := by
  let μ := product p
  let a (z : Pair κ) := μ.mass z.1 * μ.mass z.2 * f z.1
  let b (z : Pair κ) := μ.mass z.1 * μ.mass z.2 * f (renew q z.1 z.2)
  have heq : (∑ z, b z) = ∑ z, a z := by
    let e : Pair κ ≃ Pair κ := ⟨swap q,swap q,swap_inv _,swap_inv _⟩
    refine Fintype.sum_equiv e b a ?_
    intro z
    change b z = a (swap q z)
    dsimp only [a,b,μ]
    rw [swap_mass]
    rfl
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at heq
  change μ.E _ = μ.E _
  rw [E,E]
  refine Eq.trans ?_ (heq.symm.trans ?_)
  · apply sum_congr rfl
    intro x _
    dsimp only [a]
    rw [← sum_mul, ← mul_sum, μ.total,mul_one]
  · apply sum_congr rfl
    intro x _
    rw [E,mul_sum]
    exact sum_congr rfl fun y _ => by simp only [b,μ,mul_assoc]

def sectionAt (B : Set (∀ i, κ i)) (q : Finset ι) (x : ∀ i, κ i) :=
  {y | renew q x y ∈ B}

theorem slice (p : ∀ i, Law (κ i)) {B : Set (∀ i, κ i)}
    {f : (∀ i, κ i) → ℝ} (hr : Reads r f) (hd : Disjoint r q) :
    (product p).E (fun x => f x * ind B x) =
      (product p).E (fun x => f x * (product p).P (sectionAt B q x)) := by
  rw [resample p q]
  apply (product p).E_congr
  intro x
  rw [P,← Law.E_mul]
  apply (product p).E_congr
  intro y
  rw [fixed hr hd x y]
  rfl

theorem slice_le (p : ∀ i, Law (κ i)) {B : Set (∀ i, κ i)}
    {f g : (∀ i, κ i) → ℝ} (hr : Reads r f) (hd : Disjoint r q) (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, 0 < f x → (product p).P (sectionAt B q x) ≤ g x) :
    (product p).E (fun x => f x * ind B x) ≤ (product p).E (fun x => f x * g x) := by
  rw [slice p hr hd]
  apply (product p).E_mono
  intro x
  rcases (hn x).eq_or_lt with hz|hp
  · simp [← hz]
  exact mul_le_mul_of_nonneg_left (hb x hp) hp.le

theorem slice_flat (p : ∀ i, Law (κ i)) {B : Set (∀ i, κ i)}
    {f : (∀ i, κ i) → ℝ} {u : ℝ} (hr : Reads r f) (hd : Disjoint r q)
    (hn : ∀ x, 0 ≤ f x)
    (hb : ∀ x, 0 < f x → (product p).P (sectionAt B q x) ≤ u) :
    (product p).E (fun x => f x * ind B x) ≤ u * (product p).E f := by
  refine (slice_le (g := fun _ => u) p hr hd hn hb).trans_eq ?_
  rw [← Law.E_mul]
  exact (product p).E_congr fun _ => mul_comm _ _

end
end Erdos1183.Near
