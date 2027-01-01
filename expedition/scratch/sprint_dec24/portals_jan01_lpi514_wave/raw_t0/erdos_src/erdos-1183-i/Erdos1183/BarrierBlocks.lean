import Erdos1183.BarrierMerge
import Erdos1183.BarrierSelect
/-! Physical site certificates for a list of anchored tests. -/
namespace Erdos1183.World.Barrier
open Finset Law Near Near.Schedule Growth Growth.Time Growth.Design Word Filter
open Tree.Compare.Clock Terminal.Run Terminal.Run.Recipe.Tuning
open scoped Classical
noncomputable section

variable {P : World} {S T H Y Z : Finset ℕ} {i J n l t m C g U Q : ℕ} {w : Bool}
variable {L : List (FixedAnchor P S i)} {a : FixedAnchor P S i} {V : Finset ℕ} {r : Record}

def startsCount (L : List (FixedAnchor P S i)) := (L.map FixedAnchor.q).sum

theorem starts_price (L : List (FixedAnchor P S i)) :
    (L.map FixedAnchor.price).prod = anchorPrice i (startsCount L) 32 := by
  induction L with
  | nil => simp [startsCount,anchorPrice]
  | cons a L ih =>
    rw [List.map_cons,List.prod_cons,ih]
    have h : startsCount (a::L) = a.q + startsCount L := by simp [startsCount]
    rw [h,FixedAnchor.price,anchorPrice,anchorPrice,anchorPrice,← Real.exp_add]
    push_cast
    congr 1
    ring

theorem in_sites (a : FixedAnchor P S i) (j : Fin a.q) {k : ℕ} (hk : k < a.n) :
    a.x j+k*a.d ∈ a.sites :=
  mem_biUnion.mpr ⟨j,mem_univ _,mem_image.mpr ⟨k,mem_range.mpr hk,rfl⟩⟩

structure Collected (L : List (FixedAnchor P S i)) (m g : ℕ) (H : Finset ℕ) : Prop where
  legal : H ⊆ S
  localSite : H ⊆ allSites FixedAnchor.sites L
  size : H.card ≤ startsCount L*Time.pad i
  unique : Set.InjOn (P.phase.name i (group i)) ↑H
  miss : ∀ r : Record, r.Legal P S → P.Issued S m r → ∀ w : Bool, ∀ U : ℕ,
    (∀ x ∈ allSites FixedAnchor.sites L, r.shift P g U x = w) →
    fails P H i g U w (area i*startsCount L/8) r

theorem first_block (a : FixedAnchor P S i) (hi : Large i)
    (ht : i < P.day m) (hg : assign (epoch P.B i) ≤ g) :
    ∃ H, Collected [a] m g H := by
  have h : Anchored P S a.sites i a.n a.d a.t a.x :=
    {a.valid with support := fun j _ hk => in_sites a j hk}
  obtain ⟨H,hs,hl,hh,hu,hw⟩ := Family.select_local h hi ht hg
  have hz : startsCount [a] = a.q := by simp [startsCount]
  have hm : H.card ≤ a.q*Time.pad i := by
    rcases eq_zero_or_pos a.q with h₀|h₀
    · simpa [h₀] using hh
    exact hh.trans (Nat.mul_le_mul_left _ (h.fits ⟨0,h₀⟩).bound)
  refine ⟨H,hs,by simpa [allSites],by rwa [hz],hu,?_⟩
  intro r hr ho w U hv
  rw [hz]
  simp only [allSites,union_empty] at hv
  exact hw r hr ho w U (fun j _ hk => hv _ (in_sites a j hk))

end
end Erdos1183.World.Barrier
