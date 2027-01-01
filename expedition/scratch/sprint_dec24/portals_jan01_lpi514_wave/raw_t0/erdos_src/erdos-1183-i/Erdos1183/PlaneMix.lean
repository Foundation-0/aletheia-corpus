import Erdos1183.FactorLaw
import Erdos1183.CleanYKernel
import Erdos1183.CleanFlatten

/-! Allocate one independent vector to every fresh group slab and
one unconditional thinning bit to every legal slow key. Irrelevant
coordinates of either source are discarded by projection. -/
namespace Erdos1183.Near.Remote.Plane
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n : ℕ}
  [Fintype G] [Fintype W] [DecidableEq W] {p : Plane W G Λ D J n}

abbrev Stack (W : Type) {G : Type*} (Λ : G → Type*) := Sigma Λ → W → Bool

abbrev Cells (W : Type) {G : Type*} (Λ : G → Type*) :=
  W ⊕ (Σ _ : Sigma Λ, W)

def pair (a : W → Bool) (b : Stack W Λ) : Draws W Λ
  | .inl w => a w
  | .inr z => b z

def unpair : Draws W Λ ≃ (W → Bool) × Stack W Λ where
  toFun x := (fun w => x (.inl w),fun z => x (.inr z))
  invFun x := pair x.1 x.2
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl

def thinBank (p : Plane W G Λ D J n) : Bank W :=
  fun _ => ⟨_,thinning_valid p.epoch p.bound⟩

def freshBank (J : ℕ) (W : Type) (z : Sigma Λ) : Bank W :=
  fun _ => ⟨_,valid (rate_nn J)⟩

def free (p : Plane W G Λ D J n) : Bank (Cells W Λ) :=
  Bank.join p.thinBank (Bank.collect (κ := fun _ : Sigma Λ => W) (freshBank J W))

variable [DecidableEq G] [∀ g, DecidableEq (Λ g)] [∀ g, Fintype (Λ g)]

def Kernel.hybridLaw (r : p.Kernel Ω) (x : Ω) (s : Finset G) :
    ∀ z, Law (Letter W Λ z)
  | .inl w => r.law x (.inl w)
  | .inr z => if z.1 ∈ s then toss W (valid (rate_nn J)) else r.first x z

def mix (s : Finset G) (a : Stack W Λ) (b : Cells W Λ → Bool) : Draws W Λ :=
  pair (Bank.left b) (fun z => if z.1 ∈ s then Bank.split (Bank.right b) z else a z)

theorem pair_E (q : ∀ z, Law (Letter W Λ z)) (F : Draws W Λ → ℝ) :
    (product q).E F = (product (κ := fun _ : W => Bool) (fun w => q (.inl w))).E
      (fun a => (product (κ := fun _ : Sigma Λ => W → Bool) (fun z => q (.inr z))).E
        (fun b => F (pair a b))) := by
  rw [← E_step (product (κ := fun _ : W => Bool) (fun w => q (.inl w)))
    (fun _ => product (κ := fun _ : Sigma Λ => W → Bool) (fun z => q (.inr z)))
    (fun z => F (pair z.1 z.2))]
  unfold E
  apply Fintype.sum_equiv unpair
  intro z
  refine congrArg₂ (· * ·) ?_ (congrArg F (unpair.left_inv z).symm)
  exact Fintype.prod_sum_type (fun i : Index W Λ => (q i).mass (z i))

theorem commute {α β : Type*} [Fintype α] [Fintype β] (a : Law α) (b : Law β)
    (f : α → β → ℝ) :
    a.E (fun x => b.E (f x)) = b.E (fun y => a.E (fun x => f x y)) := by
  simp only [E,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => mul_left_comm _ _ _

end
end Erdos1183.Near.Remote.Plane
