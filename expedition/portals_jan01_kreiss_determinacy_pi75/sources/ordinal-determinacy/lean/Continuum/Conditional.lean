import Continuum.Anchor
namespace CanonicalContinuum.Geology
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Definition
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q W N L U F H D E S J : Z}
variable {α β κ ι δ : UniversalDet.Ord} {T : Z → Prop}
open CanonicalContinuum.Collapse
local notation "A₁" => extension B G
local notation "C₁" => extension A₁ H

open UniversalDet.Companion

/-- Only the two extensions need the external geology results. -/
def GeologicalPrinciple :=
  ∀ V : Z, ModelsZFC V → (V : Set Z).Countable → UnboundedExtendibles V → Inputs V

def Stages (B C : Z) :=
  ∃ ι δ G β κ H, Pairing B ι δ G β κ H ∧ Ordinal.omega0 ≤ β ∧
    C = extension (extension B G) H ∧ Class C ZFSet.IsOrdinal (extension B G) ∧
    OD C (space B β.toZFSet)

structure Compared (B C : Z) : Prop where
  stages : Stages B C
  ch : CH C
  unbounded : UnboundedExtendibles C
  transfer : Transfer B C
  recovered : Class C ZFSet.IsOrdinal B

theorem via_inputs (u : Pairing B ι δ G β κ H) (a : Anchor M B A₁ β)
    (w : Uniform A₁) (v : Inputs C₁) : Compared B C₁ := by
  obtain ⟨h,p,f⟩ := define_pair u a w v
  exact ⟨⟨ι,δ,G,β,κ,H,u,a.infinite,rfl,h,p⟩,u.end_ch,u.final_large,u.transfer,f⟩

theorem compare (geo : GeologicalPrinciple)
    (m : ModelsZFC B) (n : (B : Set Z).Countable) (l : UnboundedExtendibles B) :
    ∃ C, Compared B C := by
  obtain ⟨ι,δ,G,u,_,t,_⟩ := production m n l
  have s := u.first.shared
  have a := geo _ s.model s.count t
  obtain ⟨M,β,k⟩ := anchor (first_ground u) a
  obtain ⟨κ,H,q⟩ := u.finish l (k.bound (first_ground u))
  have f := q.transfer.shared
  exact ⟨_,via_inputs q k a.uniform (geo _ f.model f.count q.final_large)⟩

namespace Compared
variable (u : Compared B C)
include u

theorem hod : HOD C = HOD B := (u.transfer.equal u.recovered).1
theorem shared : Shared B C := u.transfer.shared

theorem reals_same : reals C = reals B :=
  reals_eq u.transfer.model.1 u.shared.model.1 u.shared.ground u.shared.plays

theorem outcomes (h : X ∈ B) (p : IsPayoff B X Y) :
    IsPayoff C X Y ∧ (∀ i, Wins C X Y i ↔ Wins B X Y i) ∧
    (WinnerIn C X Y ↔ WinnerIn B X Y) ∧ (¬ WinnerIn C X Y ↔ ¬ WinnerIn B X Y) ∧
    ¬ (Wins C X Y .first ∧ Wins C X Y .second) := u.shared.games u.transfer.model.1 h p

theorem payoffs (h : X ∈ B) :
    (IsPayoff C X Y ∧ OD C Y) ↔ (IsPayoff B X Y ∧ OD B Y) :=
  (u.transfer.equal u.recovered).2.1 X h Y

theorem parameters (h : X ∈ B) (o : ∀ y : Z, y.IsOrdinal → T y)
    (d : ∀ y ∈ C, T y → y ∈ B) :
    (IsPayoff C X Y ∧ Def C T Y) ↔ (IsPayoff B X Y ∧ Def B T Y) :=
  pay_equal u.transfer.model.1 u.shared (u.transfer.trace T o d) (u.recovered.enlarge o) h

theorem sequences (h : X ∈ B) (s : ℕ → Z) (w : seqZ s ∈ C)
    (o : ∀ i, (s i).IsOrdinal) :
    seqZ s ∈ B ∧ ((IsPayoff C X Y ∧ Def C (With (seqZ s)) Y) ↔
      (IsPayoff B X Y ∧ Def B (With (seqZ s)) Y)) := by
  have r := (u.transfer.old_list s w o).1
  exact ⟨r,(u.transfer.equal u.recovered).2.2.1 X h _ r Y⟩

theorem determined : UniversalOD C ↔ UniversalOD B := (u.transfer.equal u.recovered).2.2.2

end Compared
end
end CanonicalContinuum.Geology
