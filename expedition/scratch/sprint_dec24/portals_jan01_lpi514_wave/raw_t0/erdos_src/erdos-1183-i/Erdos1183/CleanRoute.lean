import Erdos1183.CleanUnsign
import Erdos1183.CleanVacancy

/-!
The late price uses residual supermask entries and all trials down
to the original fast prefix. At a fresh site these are private even
if many heights reuse the same supermask.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s u v : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*} [DecidableEq ι]
  {a : Board s ι κ} {p : Bank ι} {b : ℕ → ℕ} {old : Finset ι} {S : Sites s}

def ordinary (a : Board s ι κ) (u : ℕ) (j : Fin s) :=
  (range (group a.i+1)).image (fun k => a.tag u k j)

def route (a : Board s ι κ) (j : Fin s) (u : ℕ) :=
  a.zbits u j ∪ a.ordinary u j

omit [DecidableEq ι] in
theorem late (hu : u ∈ a.event.times) : a.i < u ∧ u ≤ a.t := by
  change u ∈ Ioc (a.i+live a.i) a.t at hu
  exact ⟨(Nat.le_add_right _ _).trans_lt (mem_Ioc.mp hu).1,(mem_Ioc.mp hu).2⟩

omit [DecidableEq ι] in
theorem listed_late (hu : u ∈ a.event.times) {k : ℕ} (hk : k ≤ group a.i) :
    a.listed u k :=
  a.path (late hu).1.le (late hu).2 (hk.trans (group_mono a.scale.large.1 (late hu).1.le))
    (hk.trans (a.reached ((late hu).1.trans_le (late hu).2)).1)

theorem ordinary_slot {i : ι} {j : Fin s} (hi : i ∈ a.ordinary u j) :
    ∃ k ≤ group a.i, a.tag u k j = i := by
  obtain ⟨k,hk,h⟩ := mem_image.mp hi
  exact ⟨k,Nat.le_of_lt_succ (mem_range.mp hk),h⟩

theorem permitted (hu : u ∈ a.event.times) {x : ι → Bool} {j : Fin s}
    (hj : j ∈ ((a.sample x).masks u).through (group a.i)) :
    a.allowed u j ∧ x ∈ passes (a.route j u) := by
  obtain ⟨ho,hz,ht⟩ := (a.through ((late hu).1.trans_le (late hu).2)
    x (listed_late hu le_rfl) j).mp hj
  refine ⟨ho,?_⟩
  intro i hi
  rcases mem_union.mp hi with hi|hi
  · exact hz _ hi
  obtain ⟨k,hk,rfl⟩ := ordinary_slot hi
  exact ht _ hk

namespace Wired
variable (w : a.Wired p b)
include w

theorem residual_disjoint (hu : u ∈ a.event.times) (hv : v ∈ a.event.times) (j k : Fin s) :
    Disjoint (a.zbits u j) (a.ordinary v k) := by
  apply disjoint_left.mpr
  intro i hi he
  obtain ⟨l,hl,rfl⟩ := ordinary_slot he
  exact w.noPin u (a.scale.epoch.trans (late hu).1.le) (late hu).2 (a.key u 0 j) v l
    (listed_late hv hl) (a.key v l k) hi

theorem ordinary_disjoint (hu : u ∈ a.event.times) (hv : v ∈ a.event.times)
    {j k : Fin s} (hn : a.sign j ≠ a.sign k) :
    Disjoint (a.ordinary u j) (a.ordinary v k) := by
  apply disjoint_left.mpr
  intro i hi he
  obtain ⟨l,hl,rfl⟩ := ordinary_slot hi
  obtain ⟨m,hm,he⟩ := ordinary_slot he
  exact hn (w.main _ _ (late hu).1.le (listed_late hu hl) _ _
    (w.equal_tags (listed_late hu hl) (listed_late hv hm) he.symm).2.2)

theorem routes (h : a.MainFree old S) :
    Separate (univ \ S) (fun j => a.event.times.biUnion (a.route j)) := by
  intro j _ k _ hn
  apply disjoint_left.mpr
  intro i hi he
  obtain ⟨u,hu,hi⟩ := mem_biUnion.mp hi
  obtain ⟨v,hv,he⟩ := mem_biUnion.mp he
  have hs := h.one.ne hn
  have hd : Disjoint (a.route j u) (a.route k v) := by
    rw [route,route,disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨w.parts _ _ (late hu).1.le (late hu).2 (late hv).1.le (late hv).2 j k hs,
      w.residual_disjoint hu hv _ _⟩,⟨(w.residual_disjoint hv hu _ _).symm,
      w.ordinary_disjoint hu hv hs⟩⟩
  exact disjoint_left.mp hd hi he

theorem route_value (hu : u ∈ a.event.times) (j : Fin s) :
    (∏ i ∈ a.route j u, (p i).1) =
    (∏ i ∈ a.zbits u j, (p i).1) * (density (a.A u) u (group a.i) / Zrate (b u)) := by
  rw [route,prod_union (w.residual_disjoint hu hu j j),ordinary,prod_image,
    ← gate_product (a.scale.large.sixteen.trans (late hu).1.le)
      (group_mono a.scale.large.1 (late hu).1.le)]
  · exact congrArg (_ * ·) (prod_congr rfl fun k hk =>
      w.rate u k (late hu).1.le (listed_late hu (Nat.le_of_lt_succ (mem_range.mp hk))) _)
  · intro k hk l hl he
    exact (w.equal_tags (listed_late hu (Nat.le_of_lt_succ (mem_range.mp hk)))
      (listed_late hu (Nat.le_of_lt_succ (mem_range.mp hl))) he).2.1

end Wired
end
end Erdos1183.Near.Schedule.Board
