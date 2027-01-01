import ExteriorHigh.FlowSections
namespace UniversalDet.ExteriorHigh.Flow
noncomputable section
open Foundations ZFSet Search.Code Search.Code.Small Iteration Order Preserve
open Foundations.Tower Foundations.Stretch Companion Successor Forcing
open Foundations.Program Foundations.Auxiliary Foundations.Band
open Foundations.Race (AtNode Deck Ready Frame Bid Stream Can Landing Landed Answer Answered Past Stored
  State Linked Request Motion FromParent Route Round init Upper Scale Logged Listed Interlace Low)
variable {M P X Y Z' C Q R S T E K U V G F A B I J L H D a w : Z}
variable {α β κ δ η ζ : Ord} {ι : Type} {n : ℕ}
variable {j ρ : Z → Z}

open Descriptive

def Closed (K B : Z) :=
  ∀ l : List (Letter K), ∀ z : Letter K, posZ (l ++ [z]) ∈ B → posZ l ∈ B

def Rel : Forcing.Binary (Fin 3) := fun _ v p q =>
  ∃ n ∈ v 0, Node (v 1) (v 2) n p q ∧ Matches (v 1) (v 2) n p q

theorem rel_code : Forcing.Definable Rel := by
  intro β v i y
  unfold Rel Node Matches Entry Auxiliary.Record
  firstOrder

theorem first {p : List (Letter X)} {x : Letter X} {b : Z} {i : ℕ}
    (h : i < p.length) (a : pair (natZ i) b ∈ posZ (p ++ [x])) :
    pair (natZ i) b ∈ posZ p := by
  obtain ⟨_,e⟩ := (posZ_iff _ _ _).mp a
  exact (posZ_iff _ _ _).mpr ⟨h,by rwa [List.getElem_append_left h] at e⟩

def branches (X : Z) (c : Closed K B) : tree (Letter X × Letter K) :=
  ⟨{l | posZ (l.map Prod.snd) ∈ slice X K B (natZ l.length) (posZ (l.map Prod.fst))}, by
    intro l x h
    change posZ ((l++[x]).map Prod.snd) ∈ slice X K B (natZ (l++[x]).length) (posZ ((l++[x]).map Prod.fst)) at h
    change posZ (l.map Prod.snd) ∈ slice X K B (natZ l.length) (posZ (l.map Prod.fst))
    obtain ⟨a,_,g⟩ := mem_sep.mp h
    rw [List.map_append,List.map_singleton] at a
    refine mem_sep.mpr ⟨c _ _ a,(node l).2,?_⟩
    intro i hi
    obtain ⟨j,hj,rfl⟩ := natZ_cases hi
    obtain ⟨b,hb,i,v,hv,w,hw,z,hz,u,o⟩ := g _ (natZ_lt.mpr (by simp;omega : j < (l++[x]).length))
    rw [List.map_append,List.map_singleton] at i u
    exact ⟨b,hb,first (by simpa using hj) i,v,hv,w,hw,z,hz,first (by simpa using hj) u,o⟩⟩

theorem section_mem (c : Closed K B) (l : List (Letter X)) (q : Z) :
    pair (posZ l) q ∈ treeZ (branches X c) ↔ q ∈ slice X K B (natZ l.length) (posZ l) := by
  constructor
  · intro h
    obtain ⟨⟨r,g⟩,e⟩ := mem_range.mp h
    change nodeZ r = pair (posZ l) q at e
    obtain ⟨u,rfl⟩ := pair_inj.mp e
    change posZ (r.map Prod.snd) ∈ slice X K B (natZ r.length) (posZ (r.map Prod.fst)) at g
    have i := (node r).1
    rw [u] at i g
    rwa [← length_of i]
  intro h
  obtain ⟨r,p,rfl⟩ := posZ_onto (mem_sep.mp h).2.1
  rw [← nodeZ_zip p.symm,mem_treeZ]
  change posZ ((l.zip r).map Prod.snd) ∈
    slice X K B (natZ (l.zip r).length) (posZ ((l.zip r).map Prod.fst))
  simpa [List.map_fst_zip p.ge,List.map_snd_zip p.le,p] using h

end
end UniversalDet.ExteriorHigh.Flow
