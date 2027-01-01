import Erdos1183.CleanLidUpdate

/-!
Each current conditioning slab has its own unique pre-remote
region. The entire padded ray lies there if any of its sites
touches that slab. A query of any touched site at a later
cutoff observes the entire pre-remote region.
-/
namespace Erdos1183.World
open Finset Law Near Near.Schedule Growth Growth.Time Word
open scoped Classical
noncomputable section

variable {P : World} {S T L : Finset ℕ} {J n A B U x y : ℕ} {G : Type*} {r : Ray}

namespace Lid

theorem wide (P : World) (A : ℕ) : 6*A ≤ Remote.previous P.B A := by
  have hh := Remote.slab_cut (le_trans
    (Nat.pow_pos (by decide) : 1 ≤ 2^(order A)) (rank_lower A)) (Remote.begins_low P.B A)
  have ht := next_small (P.large.trans (show P.B < Remote.previous P.B A from epoch_gt ..).le)
  unfold Remote.begins at hh
  omega

theorem room (P : World) (hu : P.B < U) : U ≤ slab U := by
  have he := epoch_le hu
  have hs := (assigned_here ..).trans_le (assign_mono ((P.ahead U hu).trans he))
  exact (Nat.le_add_right U 2).trans
    ((P.ready U hu).footprint.trans (P.inside U hu U hs))

theorem sites (hr : r.Fits P S) (hi : r.i ≤ U) {j k : ℕ}
    (hj : j ≤ pad r.i) (hk : k ≤ pad r.i) :
    P.zone (slab U) (r.point j) = P.zone (slab U) (r.point k) := by
  have hu := hr.active.trans_le hi
  have hs := (assigned_here ..).trans_le
    (assign_mono ((P.ahead _ hr.active).trans ((epoch_le hr.active).trans hi)))
  exact coarsen (P.inside _ hu _ hs) (Layout.key_eq.mpr
    (Layout.Agree.of_quot ((hr.localize j hj).trans (hr.localize k hk).symm) hr.top))

namespace Setup
variable (v : Setup P S L J n G) (g : G) (b : v.slab g)

def area (U : ℕ) := S.filter fun x =>
  ∃ y ∈ S, P.phase.high J (6*v.groups.band g) y = b.val ∧
    P.zone (Time.slab U) x = P.zone (Time.slab U) y

theorem within (U : ℕ) : v.area g b U ⊆ S := filter_subset ..

theorem together (hu : P.B < U) (hw : 6*v.groups.band g ≤ U)
    (hx : x ∈ v.area g b U) (hy : y ∈ v.area g b U) :
    P.zone (Time.slab U) x = P.zone (Time.slab U) y := by
  obtain ⟨x',_,he,hx'⟩ := (mem_filter.mp hx).2
  obtain ⟨y',_,hf,hy'⟩ := (mem_filter.mp hy).2
  rw [hx',hy']
  exact Layout.key_eq.mpr
    ((P.phase.high_eq.mp (he.trans hf.symm)).mono (hw.trans (room P hu)) le_rfl (Nat.zero_le _))

theorem region (hu : P.B < U) (hw : 6*v.groups.band g ≤ U) :
    P.phase.Region (v.area g b U) (Time.slab U) :=
  fun _ hx _ hy => Layout.key_eq.mp (v.together g b hu hw hx hy)

variable [Fintype G]

theorem at_key (U : ℕ) (hx : x ∈ S)
    (he : v.plane.slab g (P.phase.key S J 0 ⟨x,hx⟩) = b) : x ∈ v.area g b U :=
  mem_filter.mpr ⟨hx,x,hx,(P.phase.roof_key _ _).symm.trans
    (congrArg Subtype.val he),rfl⟩

theorem seen (hu : P.B < U) (hw : 6*v.groups.band g ≤ U) (hb : U ≤ B)
    (hx : x ∈ S) (ht : x ∈ T) (he : v.plane.slab g (P.phase.key S J 0 ⟨x,hx⟩) = b) :
    v.area g b U ⊆ P.around S (Time.slab B) T := by
  intro y hy
  exact mem_filter.mpr ⟨v.within g b U hy,x,ht,
    coarsen (slab_mono hb) (v.together g b hu hw hy (v.at_key g b U hx he))⟩

theorem full (hr : r.Full P S) (hi : r.i ≤ U)
    (hp : (hr.toFits.piece J (range r.n) (v.zone g b)).Nonempty) :
    r.Full P (v.area g b U) := by
  obtain ⟨j,hj⟩ := hp
  obtain ⟨hj,he⟩ := mem_filter.mp hj
  have ht := (mem_range.mp hj).le.trans hr.bound
  change v.plane.slab g (hr.toFits.name J j) = b at he
  rw [hr.toFits.name_at ht] at he
  have hv := (mem_filter.mp (v.at_key g b U (hr.legal _ ht) he)).2
  obtain ⟨x,hx,hb,hz⟩ := hv
  refine ⟨{hr.toFits with legal := ?_},hr.exactLen⟩
  exact fun k hk => mem_filter.mpr ⟨hr.legal _ hk,x,hx,hb,
    (sites hr.toFits hi hk ht).trans hz⟩

end Setup
end Lid
end
end Erdos1183.World
