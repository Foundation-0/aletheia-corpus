import Erdos1183.WorldFrozen

/-! Spatial partitions are by upper key, retaining both raw and
refined components. Empty children are harmless. A total owner
function is convenient for joining records at arbitrary sites. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {K : Type} {q : Ray} {r : Record}

structure Partition (P : World) (S : Finset ℕ) (b : ℕ) (K : Type) where
  atSite : ℕ → K
  eq : ∀ x ∈ S, ∀ y ∈ S, atSite x = atSite y ↔ P.zone b x = P.zone b y

def divide (P : World) (S : Finset ℕ) (b : ℕ) : P.Partition S b (World.Keys S (P.zone b)) :=
  ⟨entry S (P.zone b),fun _ hx _ hy => entry_eq hx hy⟩

def CoversSigns (P : World) (b D : ℕ) :=
  ∀ i, P.B < i → i < D → border i ≤ b

theorem covers_signs (h : P.B < J) : P.CoversSigns (slab J) (assign J) :=
  fun _ _ hi => P.inside _ h _ hi

namespace Partition
variable (a : P.Partition S b K) {k' : K}

def portion (T : Finset ℕ) (k : K) := T.filter fun x => a.atSite x = k
def part := a.portion S

theorem child (k : K) : a.part k ⊆ S := filter_subset _ _
theorem intro_site (hx : x ∈ S) : x ∈ a.part (a.atSite x) := mem_filter.mpr ⟨hx,rfl⟩
theorem target (hx : x ∈ a.part k') : a.atSite x = k' := (mem_filter.mp hx).2

theorem region (k : K) : P.phase.Region (a.part k) b := by
  intro x hx y hy
  exact Layout.key_eq.mp ((a.eq _ (a.child _ hx) _ (a.child _ hy)).mp
    ((a.target hx).trans (a.target hy).symm))

theorem mark (hx : x ∈ S) (hy : y ∈ S)
    (he : P.phase.name u l x = P.phase.name u l y) : a.atSite x = a.atSite y :=
  (a.eq _ hx _ hy).mpr (Layout.key_eq.mpr ((Layout.w_eq.mp (Prod.mk.inj he).1).mono
    (Nat.zero_le _) le_rfl (Nat.zero_le _)))

theorem base (hx : x ∈ S) (hy : y ∈ S)
    (he : P.baseName x = P.baseName y) : a.atSite x = a.atSite y :=
  (a.eq _ hx _ hy).mpr (Layout.key_eq.mpr ((Layout.w_eq.mp he).mono (Nat.zero_le _) le_rfl le_rfl))

theorem sign (hx : x ∈ S) (hy : y ∈ S) (hi : P.B < i) (hb : border i ≤ b)
    (he : P.refined i x = P.refined i y) : a.atSite x = a.atSite y := by
  have h₁ := (border_gt (P.ready _ hi).pos).le.trans hb
  have h₂ := (P.ready _ hi).back.trans h₁
  have hh := Layout.key_eq.mp he
  apply (a.eq _ hx _ hy).mpr
  exact Layout.key_eq.mpr ⟨hh.top,fun _ hj => hh.raw _ (h₂.trans hj),
    fun _ hj => hh.rough _ (h₂.trans hj),fun _ hj ht _ =>
      hh.fine _ (h₂.trans hj) ht (h₁.trans hj),fun _ _ _ h => False.elim (Nat.not_lt_zero _ h)⟩

theorem project (ht : T ⊆ S) (k : K) : a.portion T k ⊆ a.part k :=
  filter_subset_filter _ ht

theorem ray (hf : q.Fits P S) (hb : border q.i ≤ b) : q.Fits P (a.part (a.atSite q.x)) := by
  have hx : q.x ∈ S := by simpa [Ray.point] using hf.legal 0 (Nat.zero_le _)
  refine { hf with legal := ?_ }
  intro j hj
  have hu := hf.legal j hj
  exact mem_filter.mpr ⟨hu,(a.eq _ hu _ hx).mpr (Layout.key_eq.mpr
    ((Layout.Agree.of_quot (hf.localize j hj) hf.top).mono hb le_rfl le_rfl))⟩

end Partition
end World
end
end Erdos1183
