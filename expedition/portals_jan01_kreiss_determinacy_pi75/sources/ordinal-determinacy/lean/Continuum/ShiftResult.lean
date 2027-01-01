import Continuum.ShiftTests
import Continuum.Result93
import Continuum.SameCanonical
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open CanonicalContinuum.Reuse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Successor UniversalDet.Companion
open UniversalDet.Foundations UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Referee CanonicalContinuum.Algebras
local notation "Ord" => UniversalDet.Ord
variable {Ω : Cardinal.{0}} {α β γ : Ord} {V W U D K A B C G P R H Q T : Z}
variable {high : Bool} {f g : Form (Fin 1)} {χ : Form (Fin 2)}
local notation "J₁" => Expanded.carrier (Berkeley.N V)


structure Result96 (χ : Form (Fin 2)) (high : Bool) (V K A B C : Z) (α β γ : Ord) : Prop where
  pair : ∃ U f g G P R H Q T, ClassProduct V P R Q T G H ∧
    Pair91 high V U α β γ f g K G P R H Q T ∧ A = extension K G ∧ B = extension K H
  world : K = Long.listModel V (Long.targetWidth high α β)
  comparison : Long.Comparison91 V K A B
  coded : HOD A = HOD K ∧ HOD B = HOD K
  recognized : Recognizes V K χ ∧ Recognizes V B χ
  recovered : Recovered V K B
  common : ∀ X ∈ (Berkeley.N V).carrier, X.Nonempty →
    ∀ Y, IsPayoff (Berkeley.N V).carrier X Y →
      ∀ i, (Wins V X Y i ↔ Wins A X Y i) ∧ (Wins V X Y i ↔ Wins B X Y i)
  enough : (∀ η : Ord, η.toZFSet ∈ K → 0 < η →
    ∀ Y, IsPayoff K η.toZFSet Y → OD K Y → Y ∈ (Berkeley.N V).carrier) →
      UniversalOD A ∧ UniversalOD B
  exact : UniversalOD A ∧ UniversalOD B ↔ Psi K
  ch : Collapse.CH A
  two : Geology.Compared B C
  identity : CanonicalContinuum.Canonical.Identity B C
  expanded : Berkeley.N A = Berkeley.N C
  hod : HOD C = HOD K
  pays : ∀ X ∈ K, ∀ Y, (IsPayoff C X Y ∧ OD C Y) ↔ (IsPayoff K X Y ∧ OD K Y)
  parameters : ∀ X ∈ K, ∀ z ∈ K, ∀ Y,
    (IsPayoff C X Y ∧ Def C (With z) Y) ↔ (IsPayoff K X Y ∧ Def K (With z) Y)
  test : UniversalOD C ↔ Psi K
  size : high = true → CanonicalContinuum.Canonical.ContinuumTwo V →
    CanonicalContinuum.Canonical.ContinuumTwo B ∧ ¬ Collapse.CH B ∧ Reflection.AtContinuum B α β

theorem size_long (m : Reflection.MMPlusPlus V α)
    (p : Pair91 high V U α β γ f g K G P R H Q T)
    (h : high = true) (size : CanonicalContinuum.Canonical.ContinuumTwo V) :
    CanonicalContinuum.Canonical.ContinuumTwo (extension K H) ∧ ¬ Collapse.CH (extension K H) ∧
      Reflection.AtContinuum (extension K H) α β := by
  subst high
  have l := p.split rfl size
  obtain ⟨a,b,r,y⟩ := bounded_long p m
  obtain ⟨ι,δ,n,o,c⟩ := l.1
  rw [Rows.next_unique n a] at o
  rw [Rows.next_unique o b] at c
  exact ⟨l.1,l.2,a,b,c,r,y⟩

theorem assemble96 (m : Reflection.MMPlusPlus V α)
    (t : Weak.Universal J₁)
    (p : Pair91 high V U α β γ f g K G P R H Q T)
    (u : ClassProduct V P R Q T G H)
    (r : Recognizes V K χ) (s : Recognizes V (extension K H) χ) :
    ∃ C, Result96 χ high V K (extension K G) (extension K H) C α β γ := by
  obtain ⟨d,e,w,k⟩ := comparison93 p t s
  have a := p.comparison
  have b := a.right
  obtain ⟨C,y⟩ := CanonicalContinuum.Canonical.direct b.zfc b.count b.large
  have l := CanonicalContinuum.Canonical.stages_identity y.stages
  have co := (y.transfer.equal y.recovered).2.2.1
  exact ⟨C,⟨U,f,g,G,P,R,H,Q,T,u,p,rfl,rfl⟩,p.exactGround,a,p.same_hod,⟨r,s⟩,d,w,k,e,p.ch,y,l,
    a.expanded.trans l.expanded,y.hod.trans d.hod.2,
    fun X x Y => (y.payoffs (p.longLists.sub x)).trans (d.old X x Y),
    fun X x z h Y => (co X (p.longLists.sub x) z (p.longLists.sub h) Y).trans
      (d.parameters X x z h Y),y.determined.trans d.test,size_long m p⟩

end
end CanonicalContinuum.Flat.Shift

