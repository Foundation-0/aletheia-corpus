import Erdos1183.WorldBatch

/-!
A static inventory of distinct opening rows. The signature records
the observations needed by the input word and the supermask test.
-/
namespace Erdos1183.World.Lid
open Finset Growth Growth.Time Near.Schedule
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J : ℕ} {z q : P.Item S L}

abbrev Stamp := ℕ × ℕ × Cut × Set (ℕ × ℕ)

def stamp (J : ℕ) (z : P.Item S L) : Stamp :=
  (z.val.1.i,z.val.1.n,z.val.2,
    {t | t.1 < z.val.1.n ∧ P.Sight (exacted J) (group z.val.1.i) (z.val.1.point t.1) t.2})

def same (J : ℕ) (z q : P.Item S L) :=
  z.val.1.i = q.val.1.i ∧ z.val.1.n = q.val.1.n ∧ z.val.2 = q.val.2 ∧
  ∀ j < z.val.1.n, P.Sight (exacted J) (group z.val.1.i) (z.val.1.point j) (q.val.1.point j)

theorem stamp_eq : stamp J z = stamp J q ↔ same J z q := by
  simp only [stamp,Prod.mk.injEq,same]
  constructor
  · rintro ⟨hi,hn,hc,hh⟩
    refine ⟨hi,hn,hc,?_⟩
    intro j hj
    exact (show j < z.val.1.n ∧ P.Sight (exacted J) (group z.val.1.i)
      (z.val.1.point j) (q.val.1.point j) from
      (Set.ext_iff.mp hh (j,q.val.1.point j)).mpr ⟨hj.trans_eq hn,rfl,rfl⟩).2
  rintro ⟨hi,hn,hc,hs⟩
  refine ⟨hi,hn,hc,?_⟩
  ext ⟨j,y⟩
  simp only [Set.mem_ofPred_eq,← hi,← hn]
  apply and_congr_right
  intro hj
  obtain ⟨hw,hf⟩ := hs j hj
  rw [Sight,Sight,hw,hf]

def entrants (P : World) (S L : Finset ℕ) (J : ℕ) :=
  (univ : Finset (P.Item S L)).filter (fun z => J ≤ z.val.1.i)

abbrev Sample (P : World) (S L : Finset ℕ) (J : ℕ) :=
  ↥((entrants P S L J).image (stamp J))

namespace Sample
variable (x y : Sample P S L J)

def row : P.Item S L := (mem_image.mp x.property).choose

theorem fresh : J ≤ x.row.val.1.i :=
  (mem_filter.mp (mem_image.mp x.property).choose_spec.1).2

theorem chosen : stamp J x.row = x.val := (mem_image.mp x.property).choose_spec.2

theorem unique (h : same J x.row y.row) : x = y :=
  Subtype.ext (x.chosen.symm.trans ((stamp_eq.mpr h).trans y.chosen))

end Sample

theorem represents (hz : J ≤ z.val.1.i) : ∃ x : Sample P S L J, same J z x.row := by
  let x : Sample P S L J :=
    ⟨stamp J z,mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,hz⟩)⟩
  exact ⟨x,stamp_eq.mp x.chosen.symm⟩

end
end Erdos1183.World.Lid
