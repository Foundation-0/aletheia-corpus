import Erdos1183.PlaneMix
import Erdos1183.CleanYSelected

/-! A supermask is the conjunction of requested old group hits
and a finite list of independent bits. No later observation is
billed more than once for a single entry. -/
namespace Erdos1183.Near.Remote.Plane
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n : ℕ}
  [Fintype G] [Fintype W] [DecidableEq W] {p : Plane W G Λ D J n}
variable [DecidableEq G] [∀ g, DecidableEq (Λ g)] [∀ g, Fintype (Λ g)]
variable (p : Plane W G Λ D J n) (s : Finset G) (w : W)

def loc (g : G) : Sigma Λ := ⟨g,p.slab g w⟩

def need : Finset (Sigma Λ) := sᶜ.image (p.loc w)

def hit : Set (Stack W Λ) := {y | ∀ z ∈ p.need s w, y z w = true}

def cost (J : ℕ) (s : Finset G) := nominal (remoteRate J) ^ sᶜ.card

def cell (g : G) : Cells W Λ := .inr ⟨p.loc w g,w⟩

def fresh : Finset (Cells W Λ) := insert (.inl w) (s.image (p.cell w))

theorem cost_pos : 0 < cost J s := pow_pos (Real.exp_pos _) _

theorem loc_inj : Function.Injective (p.loc w) :=
  fun _ _ he => congrArg Sigma.fst he

theorem cell_inj : Function.Injective (p.cell w) := by
  intro g h he
  exact p.loc_inj w (Sigma.mk.inj (Sum.inr.inj he)).1

theorem need_size : (p.need s w).card = sᶜ.card := card_image_of_injective _ (p.loc_inj w)

theorem fresh_price :
    (∏ k ∈ p.fresh s w, (p.free k).1) * cost J s = Zrate J := by
  have he : (Sum.inl w : Cells W Λ) ∉ s.image (p.cell w) := by simp [cell]
  rw [fresh,prod_insert he,prod_image (p.cell_inj w).injOn]
  change (thinning J (Fintype.card G) * ∏ _ ∈ s, nominal (remoteRate J)) *
    nominal (remoteRate J) ^ sᶜ.card = _
  rw [prod_const,mul_assoc,← pow_add,card_add_card_compl,assembled]

theorem mix_iff (y : Stack W Λ) (v : Cells W Λ → Bool) :
    mix s y v ∈ p.takes w ↔ y ∈ p.hit s w ∧ v ∈ passes (p.fresh s w) := by
  constructor
  · intro h
    constructor
    · intro z hz
      obtain ⟨g,hg,rfl⟩ := mem_image.mp hz
      have hm := h (some g)
      change (if g ∈ s then Bank.split (Bank.right v) (p.loc w g) else y (p.loc w g)) w = true at hm
      rw [ite_eq_right (mem_compl.mp hg)] at hm
      exact hm
    intro k hk
    rcases mem_insert.mp hk with rfl|hk
    · exact h none
    obtain ⟨g,hg,rfl⟩ := mem_image.mp hk
    have hm := h (some g)
    change (if g ∈ s then Bank.split (Bank.right v) (p.loc w g) else y (p.loc w g)) w = true at hm
    rw [ite_eq_left hg] at hm
    exact hm
  rintro ⟨hy,hv⟩ (_|g)
  · exact hv _ (mem_insert_self ..)
  change (if g ∈ s then Bank.split (Bank.right v) (p.loc w g) else y (p.loc w g)) w = true
  by_cases hg : g ∈ s
  · rw [ite_eq_left hg]
    exact hv _ (mem_insert_of_mem (mem_image_of_mem _ hg))
  rw [ite_eq_right hg]
  exact hy _ (mem_image_of_mem _ (mem_compl.mpr hg))

end
end Erdos1183.Near.Remote.Plane
