import Continuum.Principal
namespace CanonicalContinuum.Rebuild
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R K J H G F T W B D X Y V E U A C p q r i j k x y z : Z}

def inclusionLE (X Y : Z) := X ⊆ Y

structure DirectedSet (P : Z → Prop) (le : Z → Z → Prop) (X : Z) : Prop where
  nonempty : X.Nonempty
  points : ∀ i ∈ X, P i
  pair : ∀ i ∈ X, ∀ j ∈ X, ∃ k ∈ X, le i k ∧ le j k

structure Join (P : Z → Prop) (le : Z → Z → Prop) (X z : Z) : Prop where
  point : P z
  upper : ∀ i ∈ X, le i z
  least : ∀ y, P y → (∀ i ∈ X, le i y) → le z y

def Compact (M : Z) (P : Z → Prop) (le : Z → Z → Prop) (p : Z) :=
  P p ∧ ∀ X ∈ M, DirectedSet P le X → ∀ z, Join P le X z → le p z → ∃ i ∈ X, le p i

def generated (M I R F : Z) :=
  (space M (lattice M I R)).sep fun Y =>
    ∃ J ∈ F, ∀ H ∈ lattice M I R, (H ∈ Y ↔ ∀ x ∈ J, x ∈ H)


local notation "Fil" => AllFilters M I R
local notation "Pr" => principal M I R
namespace OrderData
variable (d : OrderData M I R)
include d

theorem directed_union (a : X ∈ M) (u : DirectedSet Fil inclusionLE X) :
    Join Fil inclusionLE X (⋃₀ X) := by
  have s : ∀ i ∈ X, i ⊆ ⋃₀ X := fun _ h _ p => mem_sUnion_of_mem p h
  have m := d.base.model
  obtain ⟨B,b⟩ := u.nonempty
  refine ⟨⟨m.union _ a,?_,s _ b (u.points _ b).2.2.top,?_,?_⟩,s,?_⟩
  · intro J h
    obtain ⟨i,k,r⟩ := mem_sUnion.mp h
    exact (u.points _ k).2.1 r
  · intro J H j h k r
    obtain ⟨i,g,y⟩ := mem_sUnion.mp r
    exact s _ g ((u.points _ g).2.2.up j h k y)
  · intro J H j h k r
    obtain ⟨i,g,y⟩ := mem_sUnion.mp k
    obtain ⟨l,w,z⟩ := mem_sUnion.mp r
    obtain ⟨t,q,v,f⟩ := u.pair _ g _ w
    exact s _ q ((u.points _ q).2.2.meet j h (v y) (f z))
  intro _ _ h i k
  obtain ⟨t,g,y⟩ := mem_sUnion.mp k
  exact h t g y

theorem principal_compact (j : Region M I R J) : Compact M Fil inclusionLE (Pr J) := by
  refine ⟨d.principal_filter j,?_⟩
  intro X h u Z' b s
  have k := d.directed_union h u
  have y := b.least _ k.point k.upper (s (d.principal_self j))
  obtain ⟨i,a,l⟩ := mem_sUnion.mp y
  exact ⟨i,a,(d.principal_sub j (u.points _ a)).mpr l⟩

theorem generated_mem (h : F ∈ M) : generated M I R F ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ J ∈ v (some 0), ∀ H ∈ v (some 1), (H ∈ v none ↔ ∀ x ∈ J, x ∈ H)) := by firstOrder
  have m := d.base.model
  exact e.sep m (m.power _ d.lattice_mem) ![F,lattice M I R] (by
    intro j; fin_cases j; exact h; exact d.lattice_mem)

theorem generated_iff (f : Fil F) :
    Y ∈ generated M I R F ↔ ∃ J ∈ F, Y = Pr J := by
  constructor
  · intro h
    obtain ⟨a,J,j,v⟩ := mem_sep.mp h
    refine ⟨J,j,?_⟩
    ext H
    rw [principal,mem_sep]
    exact ⟨fun b => ⟨(in_space.mp a).1 b,(v _ ((in_space.mp a).1 b)).mp b⟩,
      fun b => (v _ b.1).mpr b.2⟩
  rintro ⟨J,j,rfl⟩
  have p := d.principal_filter (d.lattice_iff.mp (f.2.1 j))
  exact mem_sep.mpr ⟨in_space.mpr ⟨p.2.1,p.1⟩,J,j,fun _ h => mem_sep.trans (and_iff_right h)⟩

theorem directed_principals (f : Fil F) :
    DirectedSet Fil inclusionLE (generated M I R F) ∧ Join Fil inclusionLE (generated M I R F) F := by
  have l : ∀ J ∈ F, Region M I R J := fun _ j => d.lattice_iff.mp (f.2.1 j)
  have a : ∀ J ∈ F, Pr J ∈ generated M I R F :=
    fun _ j => (d.generated_iff f).mpr ⟨_,j,rfl⟩
  refine ⟨⟨⟨_,a _ f.2.2.top⟩,?_,?_⟩,f,?_,?_⟩
  · intro y hy
    obtain ⟨J,j,rfl⟩ := (d.generated_iff f).mp hy
    exact d.principal_filter (l _ j)
  · intro y hy z hz
    obtain ⟨J,j,rfl⟩ := (d.generated_iff f).mp hy
    obtain ⟨H,h,rfl⟩ := (d.generated_iff f).mp hz
    have v := f.2.2.meet (l _ j) (l _ h) j h
    exact ⟨_,a _ v,(d.reverse (l _ j) (l _ v)).mpr (fun _ i => (mem_inter.mp i).1),
      (d.reverse (l _ h) (l _ v)).mpr (fun _ i => (mem_inter.mp i).2)⟩
  · intro y hy
    obtain ⟨J,j,rfl⟩ := (d.generated_iff f).mp hy
    exact (d.principal_sub (l _ j) f).mpr j
  intro _ _ b J j
  exact b _ (a _ j) (d.principal_self (l _ j))

theorem compact_iff : Compact M Fil inclusionLE F ↔ ∃ J, Region M I R J ∧ F = Pr J := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨u,k⟩ := d.directed_principals f
    obtain ⟨p,a,v⟩ := h _ (d.generated_mem f.1) u _ k (fun _ i => i)
    have l := k.upper _ a
    obtain ⟨J,j,rfl⟩ := (d.generated_iff f).mp a
    exact ⟨J,d.lattice_iff.mp (f.2.1 j),ZFSet.ext fun _ => ⟨fun i => v i,fun i => l i⟩⟩
  rintro ⟨J,j,rfl⟩
  exact d.principal_compact j

end OrderData
end
end CanonicalContinuum.Rebuild
