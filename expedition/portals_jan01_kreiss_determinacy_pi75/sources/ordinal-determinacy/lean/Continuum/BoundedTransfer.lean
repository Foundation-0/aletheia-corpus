import Continuum.SmallCriterion
namespace CanonicalContinuum.Positions
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration
open UniversalDet.Search.Code UniversalDet.Search.Code.Small UniversalDet.Successor
variable {M D V W B F T U P R Q A C I S X Y x f g h i j t : Z}
variable {η α β δ ρ : UniversalDet.Ord}
variable {ι : Type} {κ : Type*}
local notation "E" => η.toZFSet
open CanonicalContinuum.Algebras CanonicalContinuum.Referee
open UniversalDet.Limit.Packing UniversalDet.Foundations
variable {d : Bool} {K y L : Z}
local notation "Λ" => α.toZFSet
local notation "F₀" => Long.lists M I Y
local notation "C₀" => trace M I
variable {s₀ : Presentation} {G H Z₁ Z₂ : Z}
local notation "V₁" => extension D G
local notation "J₀" => Expanded.carrier (Berkeley.N V)

theorem alphabet (a : ModelsZF V) (h : E ∈ V) : Berkeley.sets V E ∈ J₀ := by
  have z : (0 : UniversalDet.Ord).toZFSet ∈ V := by rw [Ordinal.toZFSet_zero]; exact a.empty
  refine (Berkeley.mem_iff a).mpr ⟨η,h,0,z,?_⟩
  change Berkeley.sets V E ∈ Construct.stage (Berkeley.base (Berkeley.sets V E)) (Berkeley.filter V E) 0
  rw [Construct.initial]
  exact Berkeley.mem_base.mpr (.inl rfl)

theorem lift_prefix (w : Long.Restores s₀ U D G P R)
    (l : ListsFrom D V ρ) (k : V ∈ U)
    (c : CutOrder s₀ D P R β A S t) :
    Base V A S ∧ LiteralClosed V A S ∧ Forcing.Generic V A S (G ∩ A) ∧
      PrefixWorld D G A ⊆ PrefixWorld V G A := by
  have a := w.present
  have b := base_up ⟨l.ground,c.base⟩ l.outer.1 l.sub
  have g : Forcing.Generic V A S (G ∩ A) :=
    c.proj.generic a.trans a.sep a.order (fun _ i => a.trans _ k i) a.generic
  exact ⟨b,closure_up l.plays c.base.conditions c.closed,g,
    evaluations_subset (eval_extension _ _) (b.zf g)
      (fun _ i => b.ground g (l.sub i)) (b.generic_mem g)⟩

/-- The only two local obligations still used at a bounded cut are
preservation of the short lists in the exterior and the small-support
test there. Canonical preservation will follow from countable closure. -/
def Local (s : Presentation) (D V G P R : Z) (α : UniversalDet.Ord) :=
  ∀ β A S t, CutOrder s D P R β A S t →
    ListsFrom V (PrefixWorld V G A) α ∧
    ∀ η : UniversalDet.Ord, η.toZFSet ∈ V → Criterion (PrefixWorld V G A) α.toZFSet η.toZFSet

structure System (s : Presentation) (U D V G P R : Z) (ρ α : UniversalDet.Ord) : Prop where
  restore : Long.Restores s U D G P R
  small : (V : Set Z).Countable
  large : UnboundedExtendibles V
  inside : V ∈ U
  width : α ≤ ρ
  first : Next V Ordinal.omega0 α
  left : ListsFrom D V ρ
  right : ListsFrom D (extension D G) ρ
  auxiliary : (Berkeley.N V).carrier ⊆ D
  original : ∀ η : UniversalDet.Ord, η.toZFSet ∈ V → Criterion V α.toZFSet η.toZFSet
  stages : Local s D V G P R α

namespace System
variable (w : System s₀ U D V G P R ρ α)
include w

theorem first_D : Next D Ordinal.omega0 α :=
  (w.left.successor w.left.ground.omega_mem w.left.infinite).mpr w.first

theorem first_B : Next V₁ Ordinal.omega0 α :=
  (w.right.successor w.right.ground.omega_mem w.right.infinite).mp w.first_D

theorem old (h : E ∈ D) : result D Λ E = Berkeley.sets V E :=
  (w.original _ (w.left.sub h)).restrict w.left w.first_D.mem h (sub w.width)
    (w.auxiliary (alphabet w.left.outer.1 (w.left.sub h)))

theorem test (h : E ∈ D) : Test V Λ E X ↔ Test V₁ Λ E X := by
  have l := w.left
  have r := w.right
  have i := w.first_D.mem
  have z := sub w.width
  exact (w.original _ (l.sub h)).shared l.outer.1 r.outer.1 (l.sub i) (l.sub h) (r.sub i) (r.sub h)
    ((Shared.trace_eq l i z).trans (Shared.trace_eq r i z).symm)
    ((Shared.functions l i z h).trans (Shared.functions r i z h).symm)

theorem no_new (h : E ∈ D) (x : X ∈ V₁) (l : X ⊆ E) (d : Test V Λ E X) :
    X ∈ Berkeley.sets V E := by
  obtain ⟨β,A,S,t,c,a⟩ := bounded_name w.restore.present w.restore.cuts x
  obtain ⟨b,k,g,p⟩ := lift_prefix w.restore w.left w.inside c
  have e := Canonical.closed w.left.outer w.small w.large b c.top k g
  have i := w.first.mem
  have y := w.left.sub h
  obtain ⟨u,r⟩ := w.stages _ _ _ _ c
  have z := r _ y
  have j : Λ ⊆ Λ := fun _ q => q
  have v := z.shared u.outer.1 u.ground (u.sub i) (u.sub y) i y
    (Shared.trace_eq u i j) (Shared.functions u i j y) (S := X)
  rw [e.letters _ y]
  change X ∈ Berkeley.sets (PrefixWorld V G A) E
  rw [← z.full u.outer.1 (u.sub i) (u.sub y)]
  exact result_iff.mpr ⟨⟨l,p a⟩,v.mpr d⟩

theorem restored (h : E ∈ V₁) : result V₁ Λ E = Berkeley.sets V E := by
  have k := w.restore.present.ordinals h
  have i := w.first.mem
  have y := w.left.sub k
  ext X
  rw [result_iff,← w.test k]
  constructor
  · exact fun ⟨⟨l,x⟩,d⟩ => w.no_new k x l d
  intro a
  have x := w.right.sub (w.left.ground.trans _ (w.auxiliary (alphabet w.left.outer.1 y)) a)
  rw [← (w.original _ y).full w.left.outer.1 i y,result_iff] at a
  exact ⟨⟨a.1.1,x⟩,a.2⟩

end System
end
end CanonicalContinuum.Positions
