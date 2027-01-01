import Erdos1183.PlaneLot

/-! Project the selected old-hit estimate onto any distinct set of
current keys. No old slab is assumed to have independent entries. -/
namespace Erdos1183.Near.Remote.Plane
open Finset Law Growth Schedule
open scoped Classical
noncomputable section

variable {W : Type} {D G Ω : Type*} {Λ : G → Type*} {J n : ℕ}
  [Fintype G] [Fintype W] [DecidableEq W] {p : Plane W G Λ D J n}
variable [DecidableEq G] [∀ g, DecidableEq (Λ g)] [∀ g, Fintype (Λ g)]
variable (r : p.Kernel Ω) (x : Ω) (s : Finset G)

def Kernel.bundle : Bundle (Sigma Λ) (fun _ => W) where
  epoch _ := J
  band z := p.band z.1
  law := r.first x
  cost := r.cost x
  small z := (p.active z.1).tolerated

def Kernel.menu : (r.bundle x).Menu W where
  origin _ := 2
  stop := 3 + live 2
  startOf _ := J
  A _ := 0
  nn _ := le_rfl
  grown _ := le_rfl
  need w _ := p.need s w
  bit w _ _ _ := w
  timed _ _ _ _ := rfl
  width w _ := by
    rw [p.need_size]
    exact (card_le_univ _).trans p.bound

theorem Kernel.saved (I : Finset W) :
    (product (r.first x)).P {y | ∀ w ∈ I, y ∈ p.hit s w} ≤
      ∏ _ ∈ I, 2*Plane.cost J s := by
  have ha : (r.menu x s).Apart I := fun _ _ _ _ _ _ _ _ _ _ _ h => h
  have hs := (r.menu x s).selected ha I (Subset.refl _) (fun _ => 3 + live 2)
    (fun _ _ => mem_Ioc.mpr ⟨Nat.add_lt_add_right (by decide : 2 < 3) _,le_rfl⟩)
  refine hs.trans_eq ?_
  apply prod_congr rfl
  intro w _
  change 2*nominal (remoteRate J) ^ (p.need s w).card = 2*Plane.cost J s
  rw [p.need_size,Plane.cost]

theorem Kernel.request {ι : Type*} (I : Finset ι) (v : ι → W) (hi : Set.InjOn v ↑I) :
    (product (r.first x)).P {y | ∀ j ∈ I, y ∈ p.hit s (v j)} ≤
      ∏ _ ∈ I, 2*Plane.cost J s := by
  have he := r.saved x s (I.image v)
  rw [prod_image hi] at he
  refine le_trans ((product (r.first x)).P_mono ?_) he
  intro y hy w hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hw
  exact hy _ hj

end
end Erdos1183.Near.Remote.Plane
