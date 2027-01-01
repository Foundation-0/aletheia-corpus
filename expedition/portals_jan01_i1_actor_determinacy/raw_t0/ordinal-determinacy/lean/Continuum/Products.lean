import Continuum.Small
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

variable {Y : Z} {α β : UniversalDet.Ord}

theorem Short.product (w : Short M κ X) (v : Short M κ Y)
    (m : ModelsZF M) (k : λ₀ ∈ M) (l : PowerBound M κ) (a : X ∈ M) (b : Y ∈ M)
    (n : (prod X Y).Nonempty) : Short M κ (prod X Y) := by
  obtain ⟨α,r,F,h,g⟩ := w
  obtain ⟨β,s,G,t,u⟩ := v
  let A := (max α β).toZFSet
  let U := space M (space M A)
  have q : max α β < κ := max_lt r s
  have am : A ∈ M := m.trans _ k (Ordinal.toZFSet_mem_toZFSet_iff.mpr q)
  have um : U ∈ M := m.power _ (m.power _ am)
  have size : Short M κ U := (l _ q).power m k l (m.power _ am)
  have pm := m.product a b
  let E := (prod U (prod X Y)).sep fun z => ∃ i ∈ A, ∃ j ∈ A, ∃ x ∈ X, ∃ y ∈ Y,
    (∃ p ∈ U, ∃ q ∈ prod X Y, z = pair p q ∧ p = pair i j ∧ q = pair x y) ∧ pair i x ∈ F ∧ pair j y ∈ G
  have code : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      ∃ i ∈ v (some 0), ∃ j ∈ v (some 0), ∃ x ∈ v (some 1), ∃ y ∈ v (some 2),
        (∃ p ∈ v (some 5), ∃ q ∈ v (some 6), v none = pair p q ∧ p = pair i j ∧ q = pair x y) ∧
          pair i x ∈ v (some 3) ∧ pair j y ∈ v (some 4)) := by
    firstOrder
  have e : E ∈ M := code.sep m (m.product um pm) ![A,X,Y,F,G,U,prod X Y] (by
    intro i; fin_cases i; exact am; exact a; exact b; exact h; exact t; exact um; exact pm)
  refine size.partialImage m um pm n e ?_ ?_
  · intro p _ y _ z _ f j
    obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,e,rfl,rfl⟩,f₁,f₂⟩ := mem_sep.mp f
    obtain ⟨_,_,_,_,_,_,_,_,_,⟨_,_,_,_,d,rfl,rfl⟩,g₁,g₂⟩ := mem_sep.mp j
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨eq,rfl⟩ := pair_inj.mp d
    obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
    rw [isFunc_unique g.1 f₁ g₁,isFunc_unique u.1 f₂ g₂]
  intro p hp
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hp
  obtain ⟨i,hi,z⟩ := g.2 _ hx
  obtain ⟨j,hj,w⟩ := u.2 _ hy
  have ai : i ∈ A := Ordinal.toZFSet_subset_toZFSet_iff.mpr (le_max_left α β) hi
  have aj : j ∈ A := Ordinal.toZFSet_subset_toZFSet_iff.mpr (le_max_right α β) hj
  have ij := pair_code m am ai aj
  exact ⟨_,ij,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨ij,pair_mem_prod.mpr ⟨hx,hy⟩⟩,
    i,ai,j,aj,x,hx,y,hy,⟨_,ij,_,pair_mem_prod.mpr ⟨hx,hy⟩,rfl,rfl,rfl⟩,z,w⟩⟩

structure Setting (M I R : Z) (κ : UniversalDet.Ord) : Prop extends Arena M I R κ where
  limit : PowerBound M κ
  size : Short M κ I

def assignments (M I H : Z) := space M (prod I H)

namespace Setting
variable (d : Setting M I R κ)
include d

theorem lattice_short : Short M κ (lattice M I R) := by
  have a := d.toBoard.all.1
  have m := d.base.model
  exact (d.size.power m d.levels d.limit a).sub m (m.power _ a)
    d.lattice_mem ⟨I,d.lattice_iff.mpr d.toBoard.all⟩ sep_subset

theorem families_old (g : Generic M P₀ S₀ G) (w : F ∈ extension M G)
    (s : F ⊆ space M (lattice M I R)) : F ∈ M :=
  d.short_absolute g (d.base.model.power _ d.lattice_mem)
    (d.lattice_short.power d.base.model d.levels d.limit d.lattice_mem) w s

theorem subsets_old (g : Generic M P₀ S₀ G) (w : F ∈ extension M G)
    (s : F ⊆ lattice M I R) : F ∈ M := d.short_absolute g d.lattice_mem d.lattice_short w s

theorem support_ground (g : Generic M P₀ S₀ G) (a : X ∈ M) (sub : x ⊆ X)
    (w : x ∈ extension M G) :
    ∃ H ∈ M, FilterCode M I R H ∧
      ∀ J, Region M I R J → (x ∈ intermediateModel M I R λ₀ J G ↔ J ∈ H) :=
  d.classify_support d.lattice_short g a sub w

theorem segment_size (h : H ∈ λ₀) (n : H.Nonempty) : Short M κ (prod I H) := by
  obtain ⟨α,a,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  obtain ⟨i,hi⟩ := d.nonempty
  obtain ⟨x,hx⟩ := n
  have m := d.base.model
  exact d.size.product (small_ordinal m d.levels a) m d.levels d.limit d.toBoard.all.1
    (d.small_level a) ⟨_,pair_mem_prod.mpr ⟨hi,hx⟩⟩

theorem assignments_mem (h : H ∈ λ₀) : assignments M I H ∈ M :=
  d.base.model.power _ (d.base.model.product d.toBoard.all.1 (d.base.model.trans _ d.levels h))

theorem front_size (h : H ∈ λ₀) (n : H.Nonempty) : Short M κ (assignments M I H) :=
  (d.segment_size h n).power d.base.model d.levels d.limit
    (d.base.model.product d.toBoard.all.1 (d.base.model.trans _ d.levels h))

theorem pair_size (h : H ∈ λ₀) (n : H.Nonempty) :
    Short M κ (prod (assignments M I H) (assignments M I H)) := by
  have t := d.front_size h n
  have e : (∅ : Z) ∈ assignments M I H := empty_space d.base.model _
  exact t.product t d.base.model d.levels d.limit (d.assignments_mem h) (d.assignments_mem h)
    ⟨_,pair_mem_prod.mpr ⟨e,e⟩⟩

end Setting

end
end CanonicalContinuum.Coding
