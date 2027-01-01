import Continuum.Run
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

def Reads (M I R K T W D E : Z) :=
  ∀ i ∈ K, Complete M I R K K T W (through i) i D E

namespace Arena
variable (d : Arena M I R κ)
include d

theorem retained (c : Stage M I R κ C p) (n : Nested M I R λ₀ λ₀ G)
    (w : Retains M I R κ C G) (l : Descends λ₀ P₀ S₀ G)
    (b : Stage M I R κ D B) (g : pair i B ∈ G) (e : relates S₀ B p)
    (k : a ∈ D) (r : a ∈ through i) : a ∈ survivors M I R λ₀ λ₀ G := by
  have hi := (pair_mem_prod.mp (n.fn.1 g)).1
  have ac := club_sub b.club.sub c.club.sub b.split c.split d.nonempty (below_iff.mp e).2.2 k
  refine (d.survive n).mpr ⟨b.club.sub k,?_⟩
  intro j
  induction j using ZFSet.inductionOn with
  | _ j ih =>
    intro F E q t
    have hj := (pair_mem_prod.mp (n.fn.1 q)).1
    rcases (d.ordinal.mem hj).mem_trichotomous (d.ordinal.mem hi) with y|rfl|y
    · have sub := (below_iff.mp (l _ hi _ y _ b.cond _ t.cond g q)).2.2
      exact club_sub b.club.sub t.club.sub b.split t.split d.nonempty sub k
    · have eq := isFunc_unique n.fn g q
      subst E
      rw [Stage.unique d.toBoard t b]
      exact k
    have aj : a ∈ j := (mem_insert_iff.mp r).elim (fun z => z.symm ▸ y)
      (fun z => (d.ordinal.mem hj).isTransitive _ y z)
    exact w _ hj _ _ q t a ac (.inl aj) (fun _ v _ _ f s => ih _ v _ _ f s)

theorem preserves (c : Stage M I R κ C p) (n : Nested M I R λ₀ λ₀ G)
    (w : Retains M I R κ C G) (l : Descends λ₀ P₀ S₀ G)
    (b : Stage M I R κ D B) (g : pair i B ∈ G) (e : relates S₀ B p) :
    Keeps D B (through i) (survivors M I R λ₀ λ₀ G) (bound M I R λ₀ λ₀ G) := by
  refine ⟨fun _ x => ((d.bound_iff n).mp x).2 _ _ g,?_⟩
  ext a
  rw [mem_inter,mem_inter]
  exact ⟨fun ⟨k,u⟩ => ⟨((d.survive n).mp k).2 _ _ _ g b,u⟩,
    fun ⟨k,u⟩ => ⟨d.retained c n w l b g e k u,u⟩⟩

end Arena

namespace Setting
variable (d : Setting M I R κ)
include d

theorem all_fronts (a : p ∈ P₀) (v : Down λ₀ S₀ T) (t : T ∈ M)
    (w : Settled M I R λ₀ λ₀ T p) :
    ∃ D E, Stage M I R κ D E ∧ relates S₀ E p ∧ Reads M I R λ₀ T W₀ D E := by
  obtain ⟨C,z,y⟩ := club_iff.mp a
  have c : Stage M I R κ C p := ⟨z,y⟩
  obtain ⟨G,n,h,k,l⟩ := d.run c v t w
  have u := d.fusion_high c.club n h
  have e := d.bound_stage n u
  refine ⟨_,_,e,?_,?_⟩
  · have i : omegaZ ∈ λ₀ := Ordinal.toZFSet_mem_toZFSet_iff.mpr d.big.uncountable
    obtain ⟨B,g,_⟩ := n.fn.2 _ i
    exact (d.forcing d.toBoard.all.1).chain (d.bound_le n u g) (k _ i _ g).1
  intro i hi
  obtain ⟨B,g,_⟩ := n.fn.2 i hi
  obtain ⟨D,f,j⟩ := club_iff.mp (pair_mem_prod.mp (n.fn.1 g)).2
  have b : Stage M I R κ D B := ⟨f,j⟩
  obtain ⟨r,s⟩ := k _ hi _ g
  exact d.complete_mono b e (d.preserves c n h l b g r) (d.through_level hi).1 v hi
    ((d.milestone_iff hi b).mp s)

end Setting

end
end CanonicalContinuum.Coding
