import Erdos1183.TerminalGiantPatch
import Erdos1183.TerminalGiantAngle
import Erdos1183.TerminalCount

/-! Realise arbitrary temporal positions with a prescribed number
of selected maxima. The light interval admits witnesses from below
at accuracy the largest light weight. -/

namespace Erdos1183.Terminal.Giant
open Finset
open scoped Classical

variable {α : Type*} [PartialOrder α] [Fintype α] [DecidableEq α]
variable {V : Window α} {u v t e a H j : ℕ} {F Y D Z : Finset α}
variable {wt : α → ℕ} {S : Finset ℕ}

theorem approximate_ideal (hp : ∀ x, 0 < wt x) (hw : ∀ x, wt x ≤ H) (hj : j ≤ weight wt univ) :
    ∃ I, IsIdeal I ∧ weight wt I ≤ j ∧ j ≤ weight wt I + H := by
  let R := (ideals α).filter fun I => weight wt I ≤ j
  have hn : R.Nonempty := ⟨∅,mem_filter.mpr ⟨mem_ideals.mpr
    (fun _ _ _ h => (notMem_empty _ h).elim),by simp [weight]⟩⟩
  obtain ⟨I,hi,hmax⟩ := exists_max_image R (weight wt) hn
  obtain ⟨hi,hj'⟩ := mem_filter.mp hi
  have hu := mem_ideals.mp hi
  refine ⟨I,hu,hj',?_⟩
  by_cases hc : I = univ
  · exact hj.trans (by rw [hc]; exact Nat.le_add_right _ _)
  have hx : (univ \ I).Nonempty := sdiff_nonempty.mpr
    (fun hs => hc (Subset.antisymm (subset_univ _) hs))
  obtain ⟨x,hx,hx'⟩ := insert_candidate (fun _ _ _ _ => mem_univ _) hu hx
  have he : weight wt (insert x I) = wt x + weight wt I := sum_insert (mem_sdiff.mp hx).2
  by_cases hle : weight wt (insert x I) ≤ j
  · have hmax' := hmax _ (mem_filter.mpr ⟨mem_ideals.mpr hx',hle⟩)
    have hmin := hp x
    omega
  · have := hw x
    omega

theorem approximate (hp : ∀ x ∈ Y, 0 < wt x) (hw : ∀ x ∈ Y, wt x ≤ H)
    (hj : j ≤ weight wt Y) :
    ∃ Z ∈ Tree.traces Y, weight wt Z ≤ j ∧ j ≤ weight wt Z + H := by
  have hj' := hj
  rw [← Tree.extend_weight_full wt Y] at hj'
  obtain ⟨I,hi,hl,hu⟩ := approximate_ideal (wt := fun x : ↥Y => wt x.val)
    (fun x => hp x.val x.property) (fun x => hw x.val x.property) hj'
  exact ⟨Tree.extend I,Tree.extend_ideal hi,by rw [Tree.extend_weight]; exact hl,
    by rw [Tree.extend_weight]; exact hu⟩

namespace Side

omit [Fintype α] in
theorem chosen (p : Side wt) {U : Finset α} (hu : U ⊆ p.movers) :
    Peaks wt p.step (p.base ∪ U) U := by
  have hc : Cube wt p.step p.base U :=
    ⟨p.cube.bottom,p.cube.disj.mono_right hu,fun _ _ h hy => p.cube.base h (hu hy),
      fun x hx => p.cube.equal _ (hu hx)⟩
  exact hc.peaks

omit [Fintype α] in
theorem selected (p : Side wt) {U : Finset α} (hu : U ⊆ p.movers) :
    weight wt (p.base ∪ U) = weight wt p.base + U.card*p.step :=
  add_weight wt (p.cube.disj.mono_right hu) (fun _ hx => p.cube.equal _ (hu hx))

def display (p : Side wt) (a : ℕ) : RunRow :=
  ⟨a+weight wt p.base,p.step,p.movers.card⟩

omit [Fintype α] [DecidableEq α] in
theorem display_sites (p : Side wt) (a : ℕ) :
    (p.display a).sites 0 = p.points.image (a + ·) := by
  ext z
  rw [RunRow.mem_sites,mem_image]
  simp only [display,points,mem_row,Nat.add_zero]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨_,⟨t,ht,rfl⟩,(Nat.add_assoc _ _ _).symm⟩
  · rintro ⟨_,⟨t,ht,rfl⟩,rfl⟩
    exact ⟨t,ht,Nat.add_assoc _ _ _⟩

end Side

omit [Fintype α] in
theorem Pair.union_bound {ok : ℕ → Prop} {r m T : ℕ} (P : Pair wt ok r m T) (a : ℕ) :
    2*r ≤ ((P.p.display a).sites 0 ∪ (P.q.display a).sites 0).card + m := by
  rw [Side.display_sites,Side.display_sites,← image_union,
    card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h)]
  exact P.union

namespace Patch

variable (hh : Patch V u v F Y D)
include hh

theorem point (p : Side (inducedWeight wt F)) {U : Finset ↥F} (hu : U ⊆ p.movers)
    (a : ℕ) (hz : Z ∈ Tree.traces Y) :
    Angle.point (p.display (a+Erdos1183.weight wt D)) (Erdos1183.weight wt Z) U.card =
      a + Erdos1183.weight wt (lift D (p.base ∪ U) Z) := by
  rw [hh.weight wt _ hz,p.selected hu]
  unfold Angle.point Side.display
  dsimp only
  omega

theorem all_starts (p : Side (inducedWeight wt F))
    (hs : ∀ I, IsIdeal I → a+Erdos1183.weight wt I ∈ S) :
    AllStarts S wt Y (p.display (a+Erdos1183.weight wt D)) := by
  intro Z hz z hm
  obtain ⟨j,hj,rfl⟩ := RunRow.mem_sites.mp hm
  obtain ⟨U,hu,rfl⟩ := exists_subset_card_eq hj
  change Angle.point (p.display (a+Erdos1183.weight wt D)) (Erdos1183.weight wt Z) U.card ∈ S
  rw [hh.point p hu a hz]
  exact hs _ (hh.support (p.chosen hu).ideal hz)

end Patch
end Erdos1183.Terminal.Giant
