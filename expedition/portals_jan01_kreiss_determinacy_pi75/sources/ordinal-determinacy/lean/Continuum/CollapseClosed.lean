import Continuum.Collapse
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet

local notation "P₀" => conditions B L₁ D₁
local notation "R₀" => reverse P₀

open UniversalDet.Columns
namespace Context
variable (c : Context B ι δ)
include c

theorem combined_bound (h : α < ι) (f : F ∈ B) (g : IsFunc α.toZFSet P₀ F) :
    ∃ a ∈ L₁, ∀ i ∈ α.toZFSet, ∀ p ∈ P₀, pair i p ∈ F → BoundedAt L₁ D₁ p a := by
  have m := c.model.1
  have a := c.regular.low m h
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
    ∃ i ∈ v (some 0), ∃ a ∈ v (some 1), v none = pair i a ∧
      ∃ p ∈ v (some 2), pair i p ∈ v (some 3) ∧ BoundedAt (v (some 1)) (v (some 4)) p a) := by
    unfold BoundedAt
    firstOrder
  let S := (prod α.toZFSet L₁).sep fun z =>
    ∃ i ∈ α.toZFSet, ∃ a ∈ L₁, z = pair i a ∧ ∃ p ∈ P₀, pair i p ∈ F ∧ BoundedAt L₁ D₁ p a
  have v : S ∈ B := e.sep m (m.product a c.row) ![α.toZFSet,L₁,P₀,F,D₁] (by
    intro i; fin_cases i; exact a; exact c.row; exact c.od.1; exact f; exact c.target)
  have w (i) (hi : i ∈ α.toZFSet) : ∃ s ∈ L₁, pair i s ∈ S := by
    obtain ⟨p,k,b⟩ := (isFunc_iff.mp g).2.2 _ hi
    obtain ⟨s,j,l⟩ := (mem.mp k).2.2
    exact ⟨s,j,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,j⟩,_,hi,_,j,rfl,_,k,b,l⟩⟩
  obtain ⟨Q,q,t,u⟩ := Omega.select c.model a c.row v w
  obtain ⟨β,b,l⟩ := c.regular.reg _ h _ q t
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr b,?_⟩
  intro i hi p _ k j hj y hy r
  obtain ⟨s,z,_⟩ := t.2 _ hi
  obtain ⟨_,_,_,_,_,e,_,_,w',p'⟩ := mem_sep.mp (u z)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain rfl := isFunc_unique g k w'
  exact l _ hi _ z (p' _ hj _ hy r)

theorem joined (h : α < ι) (f : F ∈ B) (g : IsFunc α.toZFSet P₀ F)
    (v : UniqueValues (joint P₀ α.toZFSet F)) : joint P₀ α.toZFSet F ∈ P₀ := by
  have m := c.model.1
  obtain ⟨a,k,t⟩ := c.combined_bound h f g
  refine mem.mpr ⟨⟨?_,joint_in m c.od.1 (c.regular.low m h) f⟩,v,a,k,?_⟩
  · intro x b
    obtain ⟨p,i,_,_,_,u⟩ := joint_mem.mp b
    exact (mem.mp i).1.1 u
  intro j hj y hy p
  obtain ⟨r,b,i,u,v',w⟩ := joint_mem.mp p
  exact t _ u _ b v' _ hj _ hy w

theorem ordinal_closed (h : α < ι) : OrdinalClosed B P₀ R₀ α := by
  intro β l F f g d
  have j := c.joined (l.trans_lt h) f g (desc_uv (fun _ p => (mem.mp p).2.1) g d)
  exact ⟨_,j,fun _ i _ p v => reverse_mem.mpr ⟨j,p,fun _ k => joint_mem.mpr ⟨_,p,_,i,v,k⟩⟩⟩

theorem closed : LiteralClosed B P₀ R₀ := by
  intro f m l
  have q : ∀ i j : ℕ, i ≤ j → (f i).val ⊆ (f j).val := by
    intro i j o
    induction o with
    | refl => exact fun _ v => v
    | step u ih => exact fun _ v => (reverse_mem.mp (l _)).2.2 (ih v)
  have u : UniqueValues (joint P₀ omegaZ (playZ f)) := by
    apply chain_uv (fun _ k => (mem.mp k).2.1)
    rintro p _ ⟨i,_,x⟩ r _ ⟨j,_,y⟩
    obtain ⟨a,v⟩ := mem_range.mp x
    obtain ⟨b,w⟩ := mem_range.mp y
    rw [← (pair_inj.mp v).2,← (pair_inj.mp w).2]
    exact (le_total a b).imp (q _ _) (q _ _)
  have t := c.joined c.regular.uncountable m (play_isFunc f) u
  refine ⟨_,t,fun i => reverse_mem.mpr ⟨t,(f i).property,?_⟩⟩
  exact fun _ v => joint_mem.mpr ⟨_,(f i).property,_,natZ_in_omega i,mem_range.mpr ⟨i,rfl⟩,v⟩

end Context
end
end CanonicalContinuum.Collapse
