import Erdos1183.CleanYPlane

/-!
The kernel field is the first-conditioned law on each slab. All
remaining coordinates are independent thinning coins at the declared
rate. The law of each component is recovered by a product projection.
-/
namespace Erdos1183.Near.Remote
open Finset Law Growth
open scoped Classical
noncomputable section

variable {ι : Type*} {κ : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (κ i)]

theorem event_at (P : ∀ i, Law (κ i)) (i : ι) (E : Set (κ i)) :
    (product P).P {y | y i ∈ E} = (P i).P E := by
  rw [Law.P,Law.P,← E_eval P i]
  apply (product P).E_congr
  intro y
  simp [ind,cut]

namespace Plane
variable {W : Type} {Ω D G : Type*} {Λ : G → Type*} {J n : ℕ}
    [Fintype G] [Fintype W] [DecidableEq W]
    {p : Plane W G Λ D J n}

structure Kernel (p : Plane W G Λ D J n) (Ω : Type*) where
  first : Ω → Sigma Λ → Law (W → Bool)
  cost : ∀ x z, Controls (first x z) (rate_nn J) (charge (p.band z.1) J)

namespace Kernel
variable (r : p.Kernel Ω)

def law (x : Ω) : ∀ z, Law (Letter W Λ z)
  | .inl _ => coin _ (thinning_valid p.epoch p.bound)
  | .inr z => r.first x z

variable [DecidableEq G] [∀ g, DecidableEq (Λ g)] [∀ g, Fintype (Λ g)]

theorem coin_hit (x : Ω) (w : W) :
    (product (r.law x)).P {y | p.test w none y = true} = thinning J (Fintype.card G) := by
  have he := event_at (r.law x) (.inl w) {b : Bool | b = true}
  exact he.trans (coin_yes (thinning_valid p.epoch p.bound))

theorem group_hit (x : Ω) (w : W) (g : G) :
    Relative (product (r.law x)) {y | p.test w (some g) y = true}
      (nominal (remoteRate J)) (tolerance J) := by
  let z : Sigma Λ := ⟨g,p.slab g w⟩
  have he : (product (r.law x)).P {y | p.test w (some g) y = true} =
      (r.first x z).P (ask w true) := event_at (r.law x) (.inr z) (ask w true)
  rw [Relative,he]
  exact (p.active g).relative (r.cost x z) w

def pins (x : Ω) : Pins (r.law x) (witnessRate J) W where
  pos := by unfold witnessRate; positivity
  tag := Sum.inl
  bit y w := p.test w none y
  unique := fun _ _ => Sum.inl.inj
  reads w := fun _ _ h => h _ (mem_singleton_self _)
  small w := (r.coin_hit x w).trans_le (thinning_small p.epoch p.bound)

end Kernel
end Plane
end
end Erdos1183.Near.Remote
