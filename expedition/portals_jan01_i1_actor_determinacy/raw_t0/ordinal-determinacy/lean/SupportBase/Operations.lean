import SupportBase.Ready

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

open OrdinalDefinition
variable {Y : Z} {fixed : Bool} {r : Family D}

def tagOp : Operation := fun M n X j F A => Construct.tag M n X j F A
def extractOp : Operation := fun _ X A p n B =>
  B ⊆ X ∧ ∀ y ∈ X, y ∈ B ↔ Construct.Extract A p n y

theorem tag_code : OrdinalDefinition.Code tagOp := by
  intro ι i j k l a
  unfold tagOp Construct.tag Table
  firstOrder

theorem extract_code : OrdinalDefinition.Code extractOp := by
  intro ι i j k l a
  unfold extractOp Construct.Extract
  firstOrder

def Ops (fixed : Bool) (r : Family D) (Y : Z) :=
  Ready fixed r Y (OrdinalDefinition.only addOp D) ∧
  Ready fixed r Y (OrdinalDefinition.only eqOp D) ∧
  Ready fixed r Y (OrdinalDefinition.only memOp D) ∧
  Ready fixed r Y (OrdinalDefinition.only tagOp D) ∧
  Ready fixed r Y (OrdinalDefinition.only negOp D) ∧
  Ready fixed r Y (OrdinalDefinition.only bothOp D) ∧
  Ready fixed r Y (OrdinalDefinition.only someOp D) ∧
  Ready fixed r Y (OrdinalDefinition.only extractOp D)

theorem ops (m : ModelsZF D) (h : Y ∈ D) : Uses D (fun r => Ops fixed r Y) :=
  (only m h code_add).join ((only m h code_eq).join ((only m h code_mem).join
    ((only m h tag_code).join ((only m h code_neg).join ((only m h code_both).join
      ((only m h code_some).join (only m h extract_code)))))))

def Seen (fixed : Bool) (r : Family D) (Y x : Z) :=
  x ∈ Y ∧ Represents fixed r Y x

theorem get {R : Op} {a b c d : Z}
    (k : Ready fixed r Y R) (p : Seen fixed r Y a) (q : Seen fixed r Y b)
    (s : Seen fixed r Y c) (t : Seen fixed r Y d) (h : x ∈ Y) (e : R a b c d x) :
    Seen fixed r Y x :=
  ⟨h,k p.1 q.1 s.1 t.1 h p.2 q.2 s.2 t.2 e⟩

def Zone (D X : Z) := powers D (prod omegaZ X)

structure Area (D X Y : Z) : Prop where
  internal : Y ∈ D
  naturals : omegaZ ⊆ Y
  inputs : X ⊆ Y
  maps : Zone D X ⊆ Y
  tables : powers D (Zone D X) ⊆ Y

end
end VerificationMaster.Support
