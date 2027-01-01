import Erdos1183.CleanYRows
import Erdos1183.CleanYAccuracy
import Erdos1183.CleanZExecute

/-!
The actual product has one variable per final thinning coin and one
variable per first-conditioned slab in each active group. To avoid
partial tables a slab contains a full vector on W. Only components
belonging to that slab are ever read.
-/
namespace Erdos1183.Near.Remote
open Finset Law Growth
open scoped Classical
noncomputable section

variable {W : Type} {D G : Type*} {Λ : G → Type*} {J n : ℕ}

abbrev Index (W : Type) {G : Type*} (Λ : G → Type*) := W ⊕ Sigma Λ

def Letter (W : Type) {G : Type*} (Λ : G → Type*) : Index W Λ → Type _
  | .inl _ => Bool
  | .inr _ => W → Bool

instance [Fintype W] [DecidableEq W] (z : Index W Λ) : Fintype (Letter W Λ z) :=
  match z with
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr _ => inferInstanceAs (Fintype (W → Bool))

abbrev Draws (W : Type) {G : Type*} (Λ : G → Type*) := ∀ z, Letter W Λ z

variable [Fintype G]

structure Plane (W : Type) (G : Type*) (Λ : G → Type*) (D : Type*) [Fintype G] (J n : ℕ) where
  epoch : 4 ≤ J
  bound : Fintype.card G ≤ lg J+1
  band : G → ℕ
  active : ∀ g, Active (band g) J n
  slab : ∀ g, W → Λ g
  block : ∀ g, Λ g → Finset W
  touch : ∀ g w, w ∈ block g (slab g w)
  width : ∀ g b, (block g b).card ≤ 2^(2^(J/16)+1)
  coarse : W → D
  common : ∀ g w v, slab g w = slab g v → coarse w = coarse v

namespace Plane
variable (p : Plane W G Λ D J n)

def point (w : W) : Option G → Index W Λ
  | none => .inl w
  | some g => .inr ⟨g,p.slab g w⟩

def piece : Index W Λ → Finset W
  | .inl w => {w}
  | .inr z => p.block z.1 z.2

theorem belong (w : W) (j : Option G) : w ∈ p.piece (p.point w j) := by
  cases j with
  | none => exact mem_singleton_self _
  | some g => exact p.touch g w

theorem small (z : Index W Λ) : (p.piece z).card ≤ 2^(2^(J/16)+1) := by
  cases z with
  | inl w => rw [piece,card_singleton]; exact Nat.pow_pos (by decide)
  | inr z => exact p.width _ _

theorem same {w v : W} {j k : Option G} (he : p.point w j = p.point v k) :
    j = k ∧ p.coarse w = p.coarse v := by
  cases j <;> cases k <;> simp only [point] at he
  · cases he
    exact ⟨rfl,rfl⟩
  · contradiction
  · contradiction
  obtain ⟨hg,hb⟩ := Sigma.mk.inj (Sum.inr.inj he)
  subst hg
  exact ⟨rfl,p.common _ w v (eq_of_heq hb)⟩

theorem injective (w : W) : Function.Injective (p.point w) :=
  fun _ _ h => (p.same h).1

def test (w : W) (j : Option G) (x : Draws W Λ) : Bool :=
  match j with
  | none => x (.inl w)
  | some g => x (.inr ⟨g,p.slab g w⟩) w

def takes (w : W) := {x : Draws W Λ | ∀ j, p.test w j x = true}

variable [DecidableEq W] [DecidableEq G] [∀ g, DecidableEq (Λ g)]

def points (w : W) := univ.image (p.point w)

theorem touches {w : W} {z : Index W Λ} (h : z ∈ p.points w) : w ∈ p.piece z := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  exact p.belong _ _

theorem count (w : W) : (p.points w).card = Fintype.card G + 1 := by
  rw [points,card_image_of_injective _ (p.injective w),card_univ,Fintype.card_option]

theorem finite (w : W) : (p.points w).card ≤ J+1 := by
  rw [p.count]
  have he : lg J+1 ≤ J := (Nat.lt_two_pow_self (n := lg J)).trans_le
    (lg_lo (by have := p.epoch; omega))
  exact Nat.succ_le_succ (p.bound.trans he)

theorem projects {s : ℕ} (key : Fin s → W) :
    Projects (p.coarse ∘ key) (p.points ∘ key) := by
  intro i j he
  apply disjoint_left.mpr
  intro z hi hj
  obtain ⟨a,_,ha⟩ := mem_image.mp hi
  obtain ⟨b,_,hb⟩ := mem_image.mp hj
  exact he (p.same (ha.trans hb.symm)).2

end Plane
end
end Erdos1183.Near.Remote
