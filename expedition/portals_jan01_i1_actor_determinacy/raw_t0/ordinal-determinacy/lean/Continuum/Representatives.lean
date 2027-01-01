import Continuum.TagList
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

def encode (K F x : Z) := K.sep fun i => ∃ t ∈ x, pair i t ∈ F
def representative (M I K F G W : Z) := encode K F (classes M I K W (realized I K G))
def AllFilters (M I R W : Z) := W ∈ M ∧ FilterCode M I R W

theorem encode_sub : encode K F x ⊆ K := sep_subset

theorem encode_from (a : K ∈ M) (b : F ∈ M) : Generates M x (encode K F x) := by
  intro N m s u
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ t ∈ v (some 0), pair (v none) t ∈ v (some 1)) := by firstOrder
  exact e.sep m (s a) ![x,F] (by intro i; fin_cases i; exact u; exact s b)

theorem encode_to (a : Y ∈ M) (b : F ∈ M) (w : Approx.Surjects K Y F) (v : x ⊆ Y) :
    Generates M (encode K F x) x := by
  intro N m s u
  have eq : x = Y.sep fun y => ∃ i ∈ encode K F x, pair i y ∈ F := by
    ext y
    rw [mem_sep]
    constructor
    · intro z
      obtain ⟨i,hi,p⟩ := w.2 _ (v z)
      exact ⟨v z,i,mem_sep.mpr ⟨hi,y,z,p⟩,p⟩
    rintro ⟨_,i,h,p⟩
    obtain ⟨_,t,ht,q⟩ := mem_sep.mp h
    exact (isFunc_unique w.1 q p) ▸ ht
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ t ∈ v (some 0), pair t (v none) ∈ v (some 1)) := by firstOrder
  have k := e.sep m (s a) ![encode K F x,F] (by intro i; fin_cases i; exact u; exact s b)
  exact eq.symm ▸ k

def Represents (M V K x y : Z) :=
  x ∈ V ∧ x ⊆ K ∧ Generates M x y ∧ Generates M y x

local notation "V₀" => extension M G
local notation "r₀" => representative M I λ₀ F G
local notation "Y₁" => tags M I λ₀

namespace Arena
variable (d : Arena M I R κ)
include d

theorem via_code (g : Generic M P₀ S₀ G) (a : F ∈ M) (h : Approx.Surjects λ₀ Y₁ F)
    (w : W ∈ M) : Represents M V₀ λ₀ (r₀ W) z₀ := by
  have e := d.forcing d.toBoard.all.1
  have f : Generates M z₀ (r₀ W) := encode_from d.levels a
  exact ⟨f _ (e.zf g) (e.ground g) (d.code_inside w g),encode_sub,
    encode_to d.tags_mem a h classes_sub,f⟩

theorem bit_test (g : Generic M P₀ S₀ G) (a : F ∈ M) (h : Approx.Surjects λ₀ Y₁ F)
    (w : AllFilters M I R W) (j : Region M I R J) :
    r₀ W ∈ intermediateModel M I R λ₀ J G ↔ J ∈ W := by
  obtain ⟨m,s,_⟩ := (d.restricts j).intermediate g d.zfc.2
  obtain ⟨_,_,u,v⟩ := d.via_code g a h w.1
  exact (show r₀ W ∈ intermediateModel M I R λ₀ J G ↔
      z₀ ∈ intermediateModel M I R λ₀ J G from ⟨u _ m.1 s,v _ m.1 s⟩).trans
    (d.exact_test w.2 w.1 g j)

theorem bit_order (g : Generic M P₀ S₀ G) (a : F ∈ M) (h : Approx.Surjects λ₀ Y₁ F)
    (w : AllFilters M I R W) (x : AllFilters M I R X) :
    Below M V₀ (r₀ W) (r₀ X) ↔ X ⊆ W := by
  obtain ⟨_,_,u,v⟩ := d.via_code g a h w.1
  obtain ⟨_,_,k,l⟩ := d.via_code g a h x.1
  exact ⟨fun p => (d.reverse_order g w.2 w.1 x.2 x.1).mp
      ((u.below _).trans (p.trans (l.below _))),
    fun p => ((k.trans (d.coarsen g w.2 w.1 x.2 p)).trans v).below _⟩

end Arena

namespace Setting
variable (d : Setting M I R κ)
include d

theorem all_degrees (g : Generic M P₀ S₀ G) (a : F ∈ M) (h : Approx.Surjects λ₀ Y₁ F)
    (s : x ⊆ λ₀) (v : x ∈ V₀) :
    ∃ W, AllFilters M I R W ∧ Generates M x (r₀ W) ∧ Generates M (r₀ W) x := by
  obtain ⟨W,w,f,_,k,l⟩ := d.read_both g s v
  obtain ⟨_,_,p,q⟩ := d.via_code g a h w
  exact ⟨W,⟨w,f⟩,k.trans q,p.trans l⟩

theorem classification (g : Generic M P₀ S₀ G) :
    ∃ F ∈ M, Approx.Surjects λ₀ Y₁ F ∧
      (∀ W, AllFilters M I R W → representative M I λ₀ F G W ∈ V₀ ∧
        representative M I λ₀ F G W ⊆ λ₀ ∧
        ∀ J, Region M I R J → (representative M I λ₀ F G W ∈ intermediateModel M I R λ₀ J G ↔ J ∈ W)) ∧
      (∀ W X, AllFilters M I R W → AllFilters M I R X →
        (Below M V₀ (representative M I λ₀ F G W) (representative M I λ₀ F G X) ↔ X ⊆ W)) ∧
      (∀ x ∈ V₀, x ⊆ λ₀ → ∃! W, AllFilters M I R W ∧
        Below M V₀ x (representative M I λ₀ F G W) ∧ Below M V₀ (representative M I λ₀ F G W) x) := by
  obtain ⟨F,a,h⟩ := d.enumerate_tags
  refine ⟨F,a,h,?_,fun _ _ w k => d.bit_order g a h w k,?_⟩
  · intro W w
    exact ⟨(d.via_code g a h w.1).1,encode_sub,fun _ j => d.bit_test g a h w j⟩
  intro x hx s
  obtain ⟨W,w,u,v⟩ := d.all_degrees g a h s hx
  refine ⟨W,⟨w,v.below _,u.below _⟩,?_⟩
  rintro X ⟨k,l,r⟩
  have f := (d.bit_order g a h w k).mp ((u.below _).trans l)
  have q := (d.bit_order g a h k w).mp (r.trans (v.below _))
  exact ZFSet.ext fun _ => ⟨fun i => f i,fun i => q i⟩

end Setting

end
end CanonicalContinuum.Coding
