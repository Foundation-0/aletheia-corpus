import Erdos1183.CleanBank
import Erdos1183.History

/-!
Flatten independent columns and disjoint banks to a single bank of
labelled Bernoulli entries. The equalities hold for arbitrary real
functions of the decoded assignments.
-/
namespace Erdos1183.Near.Bank
open Finset Law
open scoped Classical
noncomputable section

variable {ι γ : Type*} {κ : ι → Type*}

def join (p : Bank ι) (q : Bank γ) : Bank (ι ⊕ γ) := Sum.elim p q

def collect (p : ∀ i, Bank (κ i)) : Bank (Σ i, κ i) := fun x => p x.1 x.2

def left (x : ι ⊕ γ → Bool) := fun i : ι => x (.inl i)
def right (x : ι ⊕ γ → Bool) := fun j : γ => x (.inr j)
def split (x : (Σ i, κ i) → Bool) := fun i k => x ⟨i,k⟩

def pairDecode : (ι ⊕ γ → Bool) ≃ (ι → Bool) × (γ → Bool) where
  toFun x := (left x,right x)
  invFun y := Sum.elim y.1 y.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv y := rfl

def matrixDecode : ((Σ i, κ i) → Bool) ≃ (∀ i, κ i → Bool) where
  toFun := split
  invFun y := fun k => y k.1 k.2
  left_inv _ := rfl
  right_inv _ := rfl

variable [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
    [∀ i, Fintype (κ i)] [∀ i, DecidableEq (κ i)]

theorem join_E (p : Bank ι) (q : Bank γ) (f : (ι → Bool) → (γ → Bool) → ℝ) :
    (p.join q).law.E (fun x => f (left x) (right x)) =
      p.law.E (fun y => q.law.E (f y)) := by
  rw [← E_step p.law (fun _ => q.law) (fun z => f z.1 z.2)]
  unfold E
  apply Fintype.sum_equiv pairDecode
  intro x
  change ((p.join q).law.mass x) * f (left x) (right x) =
    p.law.mass (left x) * q.law.mass (right x) * f (left x) (right x)
  simp only [law,product,Fintype.prod_sum_type]
  rfl

theorem collect_E (p : ∀ i, Bank (κ i)) (f : (∀ i, κ i → Bool) → ℝ) :
    (collect p).law.E (fun x => f (split x)) =
      (product (fun i => (p i).law)).E f := by
  unfold E
  apply Fintype.sum_equiv matrixDecode
  intro x
  change ((collect p).law.mass x) * f (split x) =
    (product (fun i => (p i).law)).mass (split x) * f (split x)
  simp only [law,product,Fintype.prod_sigma]
  rfl

end
end Erdos1183.Near.Bank
