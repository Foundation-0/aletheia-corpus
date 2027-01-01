import V3Transfer.Companion
namespace V3Transfer
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Limit.Packing
open UniversalDet.Measure UniversalDet.TA UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Coding CanonicalContinuum.Matrix
open CanonicalContinuum.Collapse
open UniversalDet.Boundary
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Λ" => κ.toZFSet
local notation "Ω₀" => Ordinal.omega0
variable {Z₁ Z₂ Z₃ Z₄ : Z}
open UniversalDet.MitchellChoice.Descent

def agreesOn (A U H : Z) := ∀ X ∈ A, X ∈ U ↔ X ∈ H
def lifted (M V I X : Z) := (normals V I).sep (fun H => ∃ U ∈ X, agreesOn (powers M I) U H)
def NormalFamily (M I X : Z) := X ∈ M ∧ ∀ U ∈ X, OrdNormal M I U

def Bijection (V I X Y : Z) :=
  ∃ F ∈ V, Onto X Y F ∧ CanonicalContinuum.Collapse.One X F ∧
    ∀ U ∈ X, ∀ H, pair U H ∈ F ↔ H = plus V I U

namespace Transport
variable (d₀ : Transport M V I)
include d₀

theorem matching (u : OrdNormal M I U) (h : OrdNormal V I H) :
    agreesOn (powers M I) U H ↔ H = plus V I U := by
  constructor
  · intro w
    have e : restrictTo M I H = U := by
      ext X
      exact ⟨fun x => (w _ (mem_sep.mp x).1).mpr (mem_sep.mp x).2,
        fun x => mem_sep.mpr ⟨u.onAlgebra x,(w _ (u.onAlgebra x)).mp x⟩⟩
    exact (d₀.down h).2.symm.trans (congrArg (plus V I) e)
  rintro rfl X x
  have e := restrict_plus d₀.sub u
  exact ⟨fun z => inside d₀.sub u z,
    fun z => by rw [← e]; exact mem_sep.mpr ⟨x,z⟩⟩

theorem unique_extension (u : OrdNormal M I U) (h : OrdNormal V I H) (s : U ⊆ H) :
    H = plus V I U := by
  refine ((d₀.up u).toIsMeasure.equal_of_subset h.toIsMeasure ?_).symm
  intro A a
  obtain ⟨k,_,p,q⟩ := mem_sep.mp a
  exact h.upward _ (s p) _ k q

theorem lifted_iff (x : NormalFamily M I X) :
    H ∈ lifted M V I X ↔ ∃ U ∈ X, H = plus V I U := by
  have w := normal_member (I := I) (U := H) d₀.tgt.1 (d₀.sub d₀.mem)
  constructor
  · intro h
    obtain ⟨j,U,k,t⟩ := mem_sep.mp h
    exact ⟨_,k,(d₀.matching (x.2 _ k) (w.mp j)).mp t⟩
  rintro ⟨U,k,rfl⟩
  have u := x.2 _ k
  have l := d₀.up u
  exact mem_sep.mpr ⟨(normal_member d₀.tgt.1 (d₀.sub d₀.mem)).mpr l,_,k,
    (d₀.matching u l).mpr rfl⟩

theorem family (x : NormalFamily M I X) : NormalFamily V I (lifted M V I X) := by
  have m := d₀.tgt.1
  have k := d₀.sub d₀.mem
  have z := d₀.sub x.1
  have h : powers M I ∈ V := d₀.sub (d₀.src.1.power _ d₀.mem)
  refine ⟨Rel.sep m (normals_in m k) (by unfold agreesOn; zf),?_⟩
  exact fun _ w => (normal_member m k).mp (mem_sep.mp w).1

theorem bijection (x : NormalFamily M I X) : Bijection V I X (lifted M V I X) := by
  have m := d₀.tgt.1
  have z := d₀.sub x.1
  have y := d₀.family x
  have h : powers M I ∈ V := d₀.sub (d₀.src.1.power _ d₀.mem)
  let F := filterPairs (prod X (lifted M V I X)) (agreesOn (powers M I))
  have f : F ∈ V := rel_pairs m z y.1 (by unfold Pred₂ agreesOn; zf)
  have eq (U) (p : U ∈ X) (H) : pair U H ∈ F ↔ H = plus V I U := by
    refine ⟨fun k => (d₀.matching (x.2 _ p) (y.2 _ (pair_mem_prod.mp (pair_filterPairs.mp k).1).2)).mp
      (pair_filterPairs.mp k).2,?_⟩
    rintro rfl
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,(d₀.lifted_iff x).mpr ⟨_,p,rfl⟩⟩,
      (d₀.matching (x.2 _ p) (d₀.up (x.2 _ p))).mpr rfl⟩
  refine ⟨_,f,⟨⟨fun _ k => (mem_sep.mp k).1,?_⟩,?_⟩,?_,eq⟩
  · exact fun i p => ⟨_,(eq i p _).mpr rfl,fun _ k => (eq i p _).mp k⟩
  · intro H w
    obtain ⟨U,p,e⟩ := (d₀.lifted_iff x).mp w
    exact ⟨_,p,(eq U p H).mpr e⟩
  intro U p H q i a b
  exact d₀.inj (x.2 _ p) (x.2 _ q) (((eq _ p i).mp a).symm.trans ((eq _ q i).mp b))

theorem all : Bijection V I (normals M I) (normals V I) := by
  have x : NormalFamily M I (normals M I) := ⟨normals_in d₀.src.1 d₀.mem,
    fun _ p => (normal_member d₀.src.1 d₀.mem).mp p⟩
  have e : lifted M V I (normals M I) = normals V I := by
    ext H
    rw [d₀.lifted_iff x,normal_member d₀.tgt.1 (d₀.sub d₀.mem)]
    refine ⟨by rintro ⟨U,k,rfl⟩; exact d₀.up (x.2 _ k),fun h => ?_⟩
    obtain ⟨U,p,rfl⟩ := d₀.onto h
    exact ⟨_,(normal_member d₀.src.1 d₀.mem).mpr p,rfl⟩
  rw [← e]
  exact d₀.bijection x
end Transport

end
end V3Transfer
