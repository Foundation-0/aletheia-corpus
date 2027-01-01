import Continuum.Retaining
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

local notation "Z₀" => marks M I R λ₀
local notation "Y₀" => space M λ₀
local notation "W₀" => support M I R λ₀ λ₀ T p
local notation "D₀" => milestones M I R λ₀ T W₀

def Survived (P Y V i G a : Z) :=
  ∀ j ∈ i, ∀ E ∈ P, ∀ F ∈ Y, pair j E ∈ G → pair E F ∈ V → a ∈ F

namespace Arena
variable (d : Arena M I R κ)
include d

theorem seed (c : Stage M I R κ C p) (h : i ∈ λ₀) (m : G ∈ M) (f : IsFunc i P₀ G)
    (u : Prepared P₀ S₀ p i G) :
    ∃ D E, Stage M I R κ D E ∧ relates S₀ E p ∧ BelowList i P₀ S₀ G E ∧
      ∀ a ∈ C, Survived P₀ Y₀ Z₀ i G a → a ∈ D := by
  have o := d.forcing d.toBoard.all.1
  by_cases z : i.Nonempty
  · have k := nested_of_descends (d.base.model.trans _ d.levels h) (d.ordinal.mem h) m f u.1
    have b := d.short k h
    have e := d.bound_stage k b
    obtain ⟨j,hj⟩ := z
    obtain ⟨q,l,_⟩ := f.2 j hj
    have t := o.chain (d.bound_le k b l) (u.2 _ hj _ (pair_mem_prod.mp (f.1 l)).2 l)
    refine ⟨_,_,e,t,fun _ _ _ _ v => d.bound_le k b v,?_⟩
    intro a ha w
    refine (d.survive k).mpr ⟨c.club.sub ha,?_⟩
    intro j D E y g
    exact w _ (pair_mem_prod.mp (f.1 y)).1 _ g.cond _ (in_space.mpr ⟨g.club.sub,g.club.mem⟩) y g.mark
  exact ⟨C,p,c,o.reflexive c.cond,fun j hj => (z ⟨j,hj⟩).elim,fun _ a _ => a⟩

end Arena

namespace Setting
variable (d : Setting M I R κ)
include d

theorem advance (c : Stage M I R κ C p) (v : Down λ₀ S₀ T) (t : T ∈ M)
    (w : Settled M I R λ₀ λ₀ T p) (h : i ∈ λ₀) (m : G ∈ M) (f : IsFunc i P₀ G)
    (u : Prepared P₀ S₀ p i G) :
    ∃ B ∈ P₀, Record P₀ S₀ Y₀ Z₀ C p D₀ i G B := by
  obtain ⟨D,E,e,l,k,r⟩ := d.seed c h m f u
  obtain ⟨y,z,n⟩ := d.through_level h
  obtain ⟨F,B,b,s,a⟩ := d.complete_front e y z n d.levels t v h l w
  have o := d.forcing d.toBoard.all.1
  have j := below_iff.mpr ⟨b.cond,e.cond,s.1⟩
  refine ⟨B,b.cond,o.chain j l,fun x hx q hq g => o.chain j (k _ hx _ hq g),
    (d.milestone_iff h b).mpr a,F,in_space.mpr ⟨b.club.sub,b.club.mem⟩,b.mark,?_⟩
  intro x hx xi e'
  have g : x ∈ D ∩ through i := mem_inter.mpr ⟨r x hx e',mem_insert_iff.mpr xi.symm⟩
  rw [← s.2] at g
  exact (mem_inter.mp g).1

theorem run (c : Stage M I R κ C p) (v : Down λ₀ S₀ T) (t : T ∈ M)
    (w : Settled M I R λ₀ λ₀ T p) :
    ∃ G, Nested M I R λ₀ λ₀ G ∧ Retains M I R κ C G ∧
      (∀ i ∈ λ₀, ∀ B, pair i B ∈ G → relates S₀ B p ∧ pair i B ∈ D₀) ∧
      Descends λ₀ P₀ S₀ G := by
  have o := d.forcing d.toBoard.all.1
  have a := d.milestones_mem t (d.support_mem d.levels t c.cond)
  obtain ⟨G,m,f,l,r⟩ := traverse d.zfc o d.levels (d.base.model.power _ d.levels) d.marks_mem
    c.club.mem c.cond a (fun _ i _ h => d.advance c v t w i h)
  have n := nested_of_descends d.levels d.ordinal m f l
  refine ⟨G,n,?_,fun _ i _ h => ⟨(r _ i _ h).1,(r _ i _ h).2.2.1⟩,l⟩
  intro i hi B D g b x hx xi s
  obtain ⟨F,_,z,u⟩ := (r _ hi B g).2.2.2
  rw [Stage.unique d.toBoard b (d.mark_iff.mp z)]
  exact u _ hx xi (fun _ j _ _ _ _ y e => s _ j _ _ (take_pair.mp y).1 (d.mark_iff.mp e))

end Setting

end
end CanonicalContinuum.Coding
