import Continuum.Recovery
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

variable {N : Z}
local notation "g₀" => realized I λ₀ G
local notation "x₀" => readBits λ₀ G T
local notation "z₀" => classes M I λ₀ W g₀

def Generates (M x y : Z) :=
  ∀ N, ModelsZF N → M ⊆ N → x ∈ N → y ∈ N

theorem Generates.trans (u : Generates M x y) (v : Generates M y z) : Generates M x z :=
  fun _ m s a => v _ m s (u _ m s a)

theorem Generates.refl (M x : Z) : Generates M x x := fun _ _ _ a => a

def ReadYes (Y C F Z' P B I T i : Z) :=
  ∃ L ∈ Y, Early C i L ∧ ∃ t ∈ F, pair i t ∈ Z' ∧
    ∃ r ∈ P, IsBranch I L B t r ∧ pair i r ∈ T

def ReadClass (K F Y C I P S B T W x z : Z) :=
  ∃ i ∈ K, ∃ t ∈ F, z = pair i t ∧ ∃ L ∈ Y, Early C i L ∧
    ∃ H ∈ Y, Early K i H ∧ ∃ y ∈ B, Matches W H t y ∧
      ∃ r ∈ P, IsBranch I L B y r ∧ Fits P S K T r x

namespace Arena
variable (d : Arena M I R κ)
include d

theorem early_mem (b : Stage M I R κ C B) (h : H ∈ λ₀) : C ∩ H ∈ space M λ₀ :=
  in_space.mpr ⟨fun _ i => b.club.sub (mem_inter.mp i).1,
    d.base.model.intersection b.club.mem (d.base.model.trans _ d.levels h)⟩

theorem decode_bits (g : Generic M P₀ S₀ G) (b : Stage M I R κ C B) (a : B ∈ G)
    (v : Down λ₀ S₀ T) (t' : T ∈ M) (r : Reads M I R λ₀ T W C B)
    (k : W = support M I R λ₀ λ₀ T B) : Generates M z₀ x₀ := by
  intro N m s z
  have eq : x₀ = (λ₀).sep (ReadYes (space M λ₀) C F₀ z₀ P₀ B I T) := by
    ext i
    rw [mem_sep]
    constructor
    · intro y
      have h := (mem_sep.mp y).1
      obtain ⟨t,j,u,q⟩ := (d.recover_bit g b a v r k h).mp y
      have l := (d.through_level h).1
      have e := d.assignment l j
      exact ⟨h,_,d.early_mem b l,early_iff.mpr rfl,t,e,u,_,
        (d.branch b l e).cond,isBranch_iff.mpr rfl,q⟩
    rintro ⟨h,L,_,w,t,_,u,p,_,f,q⟩
    rw [early_iff.mp w] at f
    rw [isBranch_iff.mp f] at q
    exact (d.recover_bit g b a v r k h).mpr ⟨t,((classes_iff d.ordinal).mp u).2.1,u,q⟩
  have e : Expressible (fun _ (v : Option (Fin 8) → Z) =>
      ReadYes (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
        (v (some 5)) (v (some 6)) (v (some 7)) (v none)) := by
    unfold ReadYes Early IsBranch
    firstOrder
  rw [eq]
  exact e.sep m (s d.levels) ![space M λ₀,C,F₀,z₀,P₀,B,I,T] (by
    intro i; fin_cases i
    · exact s (d.base.model.power _ d.levels)
    · exact s b.club.mem
    · exact s d.frame.matrices
    · exact z
    · exact s (d.poset_mem d.toBoard.all.1)
    · exact s b.split.body
    · exact s d.toBoard.all.1
    · exact s t')

theorem decode_row (g : Generic M P₀ S₀ G) (b : Stage M I R κ C B) (a : B ∈ G)
    (v : Down λ₀ S₀ T) (r : Reads M I R λ₀ T W C B) (f : FilterCode M I R W)
    (hi : i ∈ λ₀) (ht : t ∈ assignments M I (through i)) :
    ReadClass λ₀ F₀ (space M λ₀) C I P₀ S₀ B T W x₀ (pair i t) ↔ Matches W (through i) t g₀ := by
  have h := (d.through_level hi).1
  have e : λ₀ ∩ through i = through i := ZFSet.ext fun _ =>
    ⟨fun k => (mem_inter.mp k).2,fun k => mem_inter.mpr ⟨d.ordinal.subset_of_mem h k,k⟩⟩
  constructor
  · rintro ⟨_,_,_,_,q,L,_,l,H,_,u,y,hy,w,p,_,g',m⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    rw [early_iff.mp l] at g'
    rw [isBranch_iff.mp g'] at m
    rw [early_iff.mp u,e] at w
    exact d.matches_trans f w (d.surviving g b a v r f hi hy m)
  intro w
  obtain ⟨y,hy,q⟩ := d.traces g h a
  have z := d.hits_branch g h a b
  rw [← segment_eq q,branch_congr (segment_agrees _ _ y) B C] at z
  have u := d.matches_trans f w (f.agrees q).symm
  have hm := in_space.mpr ⟨d.ordinal.subset_of_mem h,d.base.model.trans _ d.levels h⟩
  exact ⟨i,hi,t,d.assignment h ht,rfl,_,d.early_mem b h,early_iff.mpr rfl,_,hm,
    early_iff.mpr e.symm,y,hy,u,_,g.cond _ z,isBranch_iff.mpr rfl,fits_read g v z⟩

set_option maxHeartbeats 800000 in
theorem decode_classes (g : Generic M P₀ S₀ G) (b : Stage M I R κ C B) (a : B ∈ G)
    (v : Down λ₀ S₀ T) (k : T ∈ M) (r : Reads M I R λ₀ T W C B) (f : FilterCode M I R W)
    (w : W ∈ M) : Generates M x₀ z₀ := by
  intro N m s x
  have eq : (tags M I λ₀).sep (ReadClass λ₀ F₀ (space M λ₀) C I P₀ S₀ B T W x₀) = z₀ := by
    refine classes_eq d.ordinal sep_subset ?_
    intro i hi t ht
    rw [mem_sep,and_iff_right ((tags_iff d.ordinal).mpr ⟨hi,ht⟩)]
    exact d.decode_row g b a v r f hi ht
  have e : Expressible (fun _ (v : Option (Fin 11) → Z) =>
      ReadClass (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4))
        (v (some 5)) (v (some 6)) (v (some 7)) (v (some 8)) (v (some 9)) (v (some 10))
        (v none)) := by
    unfold ReadClass Early Matches IsBranch Fits NoBit relates
    firstOrder
  have o := d.forcing d.toBoard.all.1
  rw [← eq]
  exact e.sep m (s d.tags_mem) ![λ₀,F₀,space M λ₀,C,I,P₀,S₀,B,T,W,x₀] (by
    intro j; fin_cases j
    · exact s d.levels
    · exact s d.frame.matrices
    · exact s (d.base.model.power _ d.levels)
    · exact s b.club.mem
    · exact s d.toBoard.all.1
    · exact s o.order.conditions
    · exact s o.order.order
    · exact s b.split.body
    · exact s k
    · exact s w
    · exact x)
end Arena

end
end CanonicalContinuum.Coding
