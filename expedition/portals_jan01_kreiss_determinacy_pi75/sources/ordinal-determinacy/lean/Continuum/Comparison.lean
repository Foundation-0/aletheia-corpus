import Continuum.Decode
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

/-- This comparison ranges over actual intermediate transitive ZFC sets.
Later identifications with a least model and definable grounds are separate. -/
def Below (M V x y : Z) :=
  ∀ N, ModelsZFC N → M ⊆ N → N ⊆ V → y ∈ N → x ∈ N

theorem Generates.below (u : Generates M y x) (V : Z) : Below M V x y :=
  fun _ m s _ k => u _ m.1 s k

theorem Below.trans (u : Below M V x y) (v : Below M V y z) : Below M V x z :=
  fun _ m s k a => u _ m s k (v _ m s k a)

def Coarse (K F W Z' z : Z) :=
  ∃ i ∈ K, ∃ t ∈ F, z = pair i t ∧ ∃ u ∈ F, pair i u ∈ Z' ∧
    ∃ H ∈ K, Early K i H ∧ Matches W H t u

namespace Arena
variable (d : Arena M I R κ)
include d

theorem coarsen (g : Generic M P₀ S₀ G) (v : FilterCode M I R W) (w : W ∈ M)
    (a : FilterCode M I R X) (s : X ⊆ W) :
    Generates M (classes M I λ₀ X g₀) z₀ := by
  let Z' := classes M I λ₀ X g₀
  have eq : (tags M I λ₀).sep (Coarse λ₀ F₀ W Z') = z₀ := by
    refine classes_eq d.ordinal sep_subset ?_
    intro i hi t ht
    have h := (d.through_level hi).1
    have e : λ₀ ∩ through i = through i := ZFSet.ext fun _ =>
      ⟨fun k => (mem_inter.mp k).2,fun k => mem_inter.mpr ⟨d.ordinal.subset_of_mem h k,k⟩⟩
    rw [mem_sep,and_iff_right ((tags_iff d.ordinal).mpr ⟨hi,ht⟩)]
    constructor
    · rintro ⟨_,_,_,_,q,u,_,l,H,_,r,p⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp q
      rw [early_iff.mp r,e] at p
      exact d.matches_trans v p (Matches.weaken s ((classes_iff d.ordinal).mp l).2.2)
    intro q
    have k := d.segment_ground g h
    have l := a.agrees (segment_agrees I (through i) g₀)
    exact ⟨_,hi,_,d.assignment h ht,rfl,_,d.assignment h k,(classes_iff d.ordinal).mpr ⟨hi,k,l⟩,
      _,h,early_iff.mpr e.symm,d.matches_trans v q (Matches.weaken s l.symm)⟩
  intro N m l x
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      Coarse (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none)) := by
    unfold Coarse Early Matches
    firstOrder
  rw [← eq]
  exact e.sep m (l d.tags_mem) ![λ₀,F₀,W,Z'] (by
    intro j; fin_cases j; exact l d.levels; exact l d.frame.matrices; exact l w; exact x)

theorem reverse_order (g : Generic M P₀ S₀ G) (v : FilterCode M I R W) (w : W ∈ M)
    (a : FilterCode M I R X) (k : X ∈ M) :
    Below M (extension M G) z₀ (classes M I λ₀ X g₀) ↔ X ⊆ W := by
  refine ⟨?_,fun s => (d.coarsen g v w a s).below _⟩
  intro l J j
  have r := d.lattice_iff.mp (a.1 j)
  obtain ⟨m,h,s,_⟩ := (d.restricts r).intermediate g d.zfc.2
  exact (d.exact_test v w g r).mp (l _ m h s (d.projected_classes a k g j))

end Arena

namespace Setting
variable (d : Setting M I R κ)
include d

theorem read_both (g : Generic M P₀ S₀ G) (s : x ⊆ λ₀) (v : x ∈ extension M G) :
    ∃ W ∈ M, FilterCode M I R W ∧
      (∀ J, Region M I R J → (x ∈ intermediateModel M I R λ₀ J G ↔ J ∈ W)) ∧
      Generates M x (classes M I λ₀ W g₀) ∧ Generates M (classes M I λ₀ W g₀) x := by
  obtain ⟨T,t,r,rfl,W,w,f,h,D,E,a,b,u,k,_⟩ := d.read_generic g s v
  exact ⟨W,w,f,h,d.decode_classes g b a r t u f w,d.decode_bits g b a r t u k⟩

theorem degree_test (g : Generic M P₀ S₀ G) (s : x ⊆ λ₀) (v : x ∈ extension M G)
    (t : y ⊆ λ₀) (w : y ∈ extension M G) :
    Below M (extension M G) x y ↔
      ∀ J, Region M I R J → y ∈ intermediateModel M I R λ₀ J G →
        x ∈ intermediateModel M I R λ₀ J G := by
  constructor
  · intro l J j i
    obtain ⟨m,h,k,_⟩ := (d.restricts j).intermediate g d.zfc.2
    exact l _ m h k i
  intro l
  obtain ⟨W,m,f,h,_,k⟩ := d.read_both g s v
  obtain ⟨X,_,a,r,i,_⟩ := d.read_both g t w
  have sub : X ⊆ W := by
    intro J j
    have u := d.lattice_iff.mp (a.1 j)
    exact (h _ u).mp (l _ u ((r _ u).mpr j))
  exact ((i.trans (d.coarsen g f m a sub)).trans k).below _

end Setting

end
end CanonicalContinuum.Coding
