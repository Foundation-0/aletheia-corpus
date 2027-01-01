import Continuum.ShiftFront
import Continuum.CodedBoundaries

namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord
open UniversalDet.Forcing UniversalDet.Search.Code UniversalDet.Limit.Packing
variable {P : Type*} [Preorder P] {T : Frame Ord P Z Z} {M H G F N V D : Z}
    {C : Coding M T} {a : Alphabet C} {S : Stages.Series} {i j k γ δ ε : Ord} {t : P}

structure Passage (M N : Z) (γ δ : Ord) : Prop where
  model : ModelsZF M
  count : (M : Set Z).Countable
  level : Rows.Level M γ
  high : δ.toZFSet ∈ M
  permit : Seed.Permit M γ.toZFSet δ.toZFSet
  row : Frame.TwoStep M N γ δ

theorem Passage.induction_step (p : Passage M N γ δ) : Arithmetic.Row M N γ δ := by
  obtain ⟨h,g,rfl⟩ := p.row
  exact Arithmetic.row p.model p.count p.level p.high p.permit g

theorem Passage.double (p : Passage M N γ δ) (q : Passage N V δ ε) :
    Arithmetic.Double M N V γ δ ε := ⟨p.induction_step,q.induction_step⟩

namespace Staged
variable (d : Staged a S H) (e : Levels C S)
include d e

theorem passage (top : ∀ i < T.endPt, T.read t i = ∅) (gen : GenericOver a M G)
    (hi : i < T.endPt) (z : Seed.Chosen M (S i).P (S i).R (C.code t)
      (S i).γ.toZFSet (S i).δ.toZFSet) :
    Passage (front M S G T.endPt i) (front M S G T.endPt (i+1)) (S i).γ (S i).δ := by
  have s := d.pieces e gen hi
  have p := d.permits e top gen hi z
  obtain ⟨K,g,eq⟩ := s
  have ft : front M S G T.endPt i = extension M (G ∩ (S i).P) := by rw [front,ite_eq_left hi]
  rw [ft] at p g eq ⊢
  have w := d.project hi gen
  have m := (d.ctx.ctx _ hi).base
  have l := e.level _ hi _ w
  have a := m.ground w (d.ctx.ctx _ hi).high
  have b := m.zf w
  have cnt := extension_countable d.ctx.count (G ∩ (S i).P)
  have h := (Seed.permit_iff b cnt l.cardinal.1 (Ordinal.omega0_pos.trans l.infinite) a).mp p
  have r := h.2.1.limit b (l.infinite.trans h.1).le
  have u : Columns.Ground (extension M (G ∩ (S i).P)) (S i).γ (S i).δ :=
    ⟨b,l.cardinal.1,a⟩
  rw [Flat.collapse u r] at g
  exact ⟨b,cnt,l,a,p,K,g,eq⟩

end Staged

def flag (bit : Prop) (ε : Ord) := @ite Ord bit (Classical.propDecidable _) (ε+1) 0

theorem TwoStep.last {bit : Prop} (s : TwoStep V D γ (flag bit ε))
    (m : ModelsZF V) (l : Rows.Level V γ) (e : Rows.Level V ε) :
    Arithmetic.Last V γ ε bit D := by
  obtain ⟨K,g,rfl⟩ := s
  by_cases h : bit
  · rw [flag,ite_eq_left h] at g
    have v : Columns.Ground V γ (ε+1) := ⟨m,l.cardinal.1,by
      rw [Ordinal.toZFSet_add_one]; exact m.adjoin e.cardinal.1 e.cardinal.1⟩
    rw [Flat.binary v e.infinite.le] at g
    exact .inr ⟨h,K,g,rfl⟩
  · rw [flag,ite_eq_right h] at g
    have v : Columns.Ground V γ 0 := ⟨m,l.cardinal.1,by simpa using m.empty⟩
    have b := Flat.Ground.base v
    rw [Flat.empty_order v (Ordinal.omega0_pos.trans l.infinite)] at g b
    exact .inl ⟨h,one_extension b g⟩

end
end CanonicalContinuum.Flat.Shift
