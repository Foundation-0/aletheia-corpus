import SupportBase.RealSection

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

open Recurrence
variable {r s t a b p q : Z} {ι : Type}

def Unused (H y : Z) := ∀ j ∈ H, ∀ x ∈ j, ∀ i ∈ x, pair i y ∉ H

def Offer (L F H i y : Z) := i ∈ L ∧ pair i y ∈ F ∧ Unused H y

def Combine (Y T H i s t y : Z) :=
  s ∈ i ∧ t ∈ i ∧ Unused H y ∧ ∃ x ∈ Y, ∃ z ∈ Y,
    pair s x ∈ H ∧ pair t z ∈ H ∧ pair (pair x z) y ∈ T

def Next (Y L F T H i y : Z) :=
  y ∈ Y ∧ ((∃ l ∈ L, Offer L F H l y ∧ ∀ k ∈ l, ∀ v ∈ Y, ¬ Offer L F H k v) ∨
    ((∀ l ∈ L, ∀ v ∈ Y, ¬ Offer L F H l v) ∧
      ∃ s ∈ i, ∃ t ∈ i, Combine Y T H i s t y ∧
        (∀ k ∈ s, ∀ j ∈ i, ∀ v ∈ Y, ¬ Combine Y T H i k j v) ∧
        (∀ j ∈ t, ∀ v ∈ Y, ¬ Combine Y T H i s j v)))

def generate : Recurrence.Rule := fun M z i H y =>
  ∃ Y ∈ M, ∃ L ∈ M, ∃ F ∈ M, ∃ T ∈ M,
    ∃ p ∈ M, ∃ q ∈ M, z = pair p q ∧ p = pair Y L ∧ q = pair F T ∧ Next Y L F T H i y

theorem unused : Unused H y ↔ ∀ i, pair i y ∉ H := by
  constructor
  · intro h i p
    exact h _ p {i} (by simp [ZFSet.pair]) _ (by simp) p
  exact fun h _ _ _ _ _ _ => h _

theorem unused_code (h y : ι) :
    Expressible (fun _ v => Unused (v h) (v y)) := by
  unfold Unused
  firstOrder

theorem shifted_code (a b c h : ι) :
    Expressible (fun _ v => pair (pair (v a) (v b)) (v c) ∈ v h) := by
  have e : Expressible (fun M v => ∃ t ∈ M, t = pair (v a) (v b) ∧ pair t (v c) ∈ v h) := by
    firstOrder
  obtain ⟨p,k⟩ := e
  refine ⟨p,fun M t S v hv => (k M t S v hv).trans ?_⟩
  exact ⟨by rintro ⟨_,_,rfl,z⟩; exact z,fun z => ⟨_,fst_in t (t _ (hv h) z),rfl,z⟩⟩

theorem combine_code (a b h i s t y : ι) :
    Expressible (fun _ v => Combine (v a) (v b) (v h) (v i) (v s) (v t) (v y)) := by
  unfold Combine
  firstOrder
  apply shifted_code

theorem generate_code : Recurrence.Code generate := by
  intro ι z i h y
  unfold generate Next Offer
  firstOrder
  all_goals apply shifted_code

end
end VerificationMaster.Support
