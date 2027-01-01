import Erdos1183.CleanWitnessBook

/-!
The incidence inventory stores literal time-key pairs. A time
index distinguishes two occurrences of the same physical name.
The arbitrary enumeration is used only to invoke the finite tail
bounds for a restriction.
-/
namespace Erdos1183.World.Lid
open Finset Near Near.Remote
open scoped Classical
noncomputable section

variable {W : Type*} [DecidableEq W]

abbrev Graph (W : Type*) := Finset (ℕ × W)

def graph (I : Finset ℕ) (k : ℕ → W) : Graph W := I.image fun t => (t,k t)

namespace Graph
variable (T : Graph W) (I : Finset ℕ) (k : ℕ → W) (b : ℝ) (n : ℕ)
    {w : W} {j : ℕ}

def test : Restriction W where
  length := T.card
  key i := (T.equivFin.symm i).val.2
  cap := quota b n

theorem touches (h : w ∈ (T.test b n).test.scope) : ∃ j, (j,w) ∈ T := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp h
  exact ⟨_,(T.equivFin.symm i).property⟩

theorem member : (j,w) ∈ graph I k ↔ j ∈ I ∧ k j = w := by
  simp [graph]

theorem size : (graph I k).card = I.card :=
  card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1)

omit [DecidableEq W] in
theorem enumerate (A : W → Bool) :
    (univ.filter (fun i => A ((T.test b n).key i))).card =
      (T.filter (fun z => A z.2)).card := by
  apply card_bij (fun i _ => (T.equivFin.symm i).val)
  · exact fun i hi => mem_filter.mpr ⟨(T.equivFin.symm i).property,(mem_filter.mp hi).2⟩
  · exact fun _ _ _ _ h => T.equivFin.symm.injective (Subtype.ext h)
  intro z hz
  obtain ⟨ht,ha⟩ := mem_filter.mp hz
  refine ⟨T.equivFin ⟨z,ht⟩,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · simpa only [test,Equiv.symm_apply_apply] using ha
  rw [Equiv.symm_apply_apply]

theorem count (A : W → Bool) :
    ((graph I k).filter (fun z => A z.2)).card = (I.filter fun j => A (k j)).card := by
  rw [← size _ k]
  congr 1
  ext ⟨j,w⟩
  simp only [mem_filter,member]
  constructor
  · rintro ⟨⟨hj,rfl⟩,hw⟩
    exact ⟨⟨hj,hw⟩,rfl⟩
  rintro ⟨⟨hj,hw⟩,rfl⟩
  exact ⟨⟨hj,rfl⟩,hw⟩

theorem keeps (f : W → Bool) :
    ((graph I k).test b n).keeps f ↔
      ((I.filter (fun j => f (k j))).card:ℝ) ≤ quota b n := by
  rw [Restriction.keeps,draw,enumerate _ _ _ f,count _ _ f]
  exact Iff.rfl

theorem bounded (h : ∀ w, (I.filter fun j => k j = w).card ≤ 2) :
    Double ((graph I k).test b n).key := by
  intro w
  have he := (graph I k).enumerate b n (fun x => decide (x = w))
  rw [count I k (fun x => decide (x = w))] at he
  simp only [decide_eq_true_eq] at he
  exact he.le.trans (h w)

end Graph
end
end Erdos1183.World.Lid
