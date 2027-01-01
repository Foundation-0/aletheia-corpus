import Continuum.Classes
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

def lockTable (M I R K W : Z) :=
  (prod (tags M I K) (poset M I R K I)).sep fun z =>
    ∃ y ∈ tags M I K, ∃ p ∈ poset M I R K I, z = pair y p ∧
      ∃ i ∈ K, ∃ t ∈ space M (prod I K), y = pair i t ∧
        ∃ J ∈ W, ∀ u ∈ p, ∀ j ∈ J, ∀ a ∈ K, (a = i ∨ a ∈ i) → (pair j a ∈ u ↔ pair j a ∈ t)

theorem lock_iff (hi : i ∈ λ₀) (ht : t ∈ assignments M I (through i)) (a : p ∈ P₀) :
    pair (pair i t) p ∈ lockTable M I R λ₀ W ↔ ∃ J ∈ W, Pins J (through i) p t := by
  have o := isOrdinal_toZFSet κ
  constructor
  · intro v
    obtain ⟨_,_,_,_,_,y,_,_,_,_,s,J,j,w⟩ := mem_sep.mp v
    obtain ⟨rfl,rfl⟩ := pair_inj.mp y
    obtain ⟨rfl,rfl⟩ := pair_inj.mp s
    refine ⟨J,j,?_⟩
    intro x hx z hz
    obtain ⟨k,hk,b,hb,rfl⟩ := mem_prod.mp hz
    have q := mem_insert_iff.mp hb
    exact w _ hx _ hk _ (q.elim (fun e => e.symm ▸ hi) (fun e => o.isTransitive _ hi e)) q
  rintro ⟨J,j,w⟩
  have y := (tags_iff o).mpr ⟨hi,ht⟩
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨y,a⟩,_,y,_,a,rfl,_,hi,_,((bounded_iff hi o).mp ht).1,
    rfl,_,j,fun _ u _ s _ _ k => w _ u _ (pair_mem_prod.mpr ⟨s,mem_insert_iff.mpr k⟩)⟩

theorem lock_down : Down (tags M I λ₀) S₀ (lockTable M I R λ₀ W) := by
  intro z p q hz l a
  obtain ⟨i,_,t,_,rfl⟩ := mem_prod.mp (mem_sep.mp hz).1
  obtain ⟨hi,ht⟩ := (tags_iff (isOrdinal_toZFSet κ)).mp hz
  obtain ⟨v,u,k⟩ := below_iff.mp l
  obtain ⟨J,j,h⟩ := (lock_iff hi ht u).mp a
  exact (lock_iff hi ht v).mpr ⟨J,j,h.sub k⟩

namespace Arena
variable (d : Arena M I R κ)
include d

theorem table_mem (h : W ∈ M) : lockTable M I R λ₀ W ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ y ∈ v (some 0), ∃ p ∈ v (some 1), v none = pair y p ∧
        ∃ i ∈ v (some 2), ∃ t ∈ v (some 3), y = pair i t ∧
          ∃ J ∈ v (some 4), ∀ u ∈ p, ∀ j ∈ J, ∀ a ∈ v (some 2),
            (a = i ∨ a ∈ i) → (pair j a ∈ u ↔ pair j a ∈ t)) := by firstOrder
  have b := d.poset_mem d.toBoard.all.1
  exact e.sep d.base.model (d.base.model.product d.tags_mem b) ![tags M I λ₀,P₀,λ₀,F₀,W] (by
    intro i; fin_cases i; exact d.tags_mem; exact b; exact d.levels; exact d.frame.matrices; exact h)

theorem table_read (f : FilterCode M I R W) (g : Generic M P₀ S₀ G) :
    readBits (tags M I λ₀) G (lockTable M I R λ₀ W) = classes M I λ₀ W (realized I λ₀ G) := by
  refine classes_eq d.ordinal (by unfold readBits; exact sep_subset) ?_
  intro i hi t ht
  have h := (d.through_level hi).1
  rw [readBits,mem_sep,and_iff_right ((tags_iff d.ordinal).mpr ⟨hi,ht⟩),matches_iff]
  constructor
  · rintro ⟨p,hp,a⟩
    obtain ⟨J,j,w⟩ := (lock_iff hi ht (g.cond _ hp)).mp a
    have l := d.lattice_iff.mp (f.1 j)
    have p' := Pins.generic g hp (prod_sub l.2.1 (d.ordinal.subset_of_mem h)) w
    exact ⟨J,j,fun _ k => (p' _ k).symm⟩
  rintro ⟨J,j,w⟩
  obtain ⟨p,hp,k⟩ := d.prefix_lock g h
  have l := d.lattice_iff.mp (f.1 j)
  exact ⟨p,hp,(lock_iff hi ht (g.cond _ hp)).mpr
    ⟨J,j,(k.left l.2.1).change (fun _ i => (w _ i).symm)⟩⟩

end Arena

end
end CanonicalContinuum.Coding
