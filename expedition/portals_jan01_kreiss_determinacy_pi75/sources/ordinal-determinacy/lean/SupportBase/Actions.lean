import SupportBase.Layer
import Foundations.MarkedPair

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}

variable {t u : Z} {ι : Type}

/-- Numbered operations for a single-valued evaluation on ordinal-definability codes. -/
def call : ℕ → Operation
  | 0 => rankOp
  | 1 => addOp
  | 2 => eqOp
  | 3 => memOp
  | 4 => negOp
  | 5 => bothOp
  | 6 => someOp
  | _ => readOp

theorem call_code (i : ℕ) : OrdinalDefinition.Code (call i) := by
  cases i with
  | zero => exact code_rank
  | succ i =>
    cases i with
    | zero => exact code_add
    | succ i =>
      cases i with
      | zero => exact code_eq
      | succ i =>
        cases i with
        | zero => exact code_mem
        | succ i =>
          cases i with
          | zero => exact code_neg
          | succ i =>
            cases i with
            | zero => exact code_both
            | succ i =>
              cases i with
              | zero => exact code_some
              | succ i =>
                exact code_read

def HasTag (k : ℕ) (t D a b c d y : Z) :=
  Join.Numeral k t ∧ OrdinalDefinition.only (call k) D a b c d y

def Active (D t a b c d y : Z) :=
  (((HasTag 0 t D a b c d y ∨ HasTag 1 t D a b c d y) ∨ (HasTag 2 t D a b c d y ∨ HasTag 3 t D a b c d y)) ∨
   ((HasTag 4 t D a b c d y ∨ HasTag 5 t D a b c d y) ∨ (HasTag 6 t D a b c d y ∨ HasTag 7 t D a b c d y)))

theorem active_code (s i j k l r : ι) :
    Expressible (fun M v => Active M (v s) (v i) (v j) (v k) (v l) (v r)) := by
  unfold Active HasTag
  repeat' apply Expressible.disj
  all_goals exact Expressible.conj (Join.numeral_code _ _) (only_code (call_code _) _ _ _ _ _)

theorem active_iff : Active D t a b c d y ↔
    ∃ k : ℕ, k < 8 ∧ natZ k = t ∧ OrdinalDefinition.only (call k) D a b c d y := by
  unfold Active HasTag
  simp only [Join.numeral_iff]
  constructor
  · rintro (((h|h)|(h|h))|((h|h)|(h|h)))
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    · exact ⟨4,by decide,h⟩
    · exact ⟨5,by decide,h⟩
    · exact ⟨6,by decide,h⟩
    · exact ⟨7,by decide,h⟩
  rintro ⟨k,l,h⟩
  have e : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (.inl (.inl (.inl h)))
  · exact (.inl (.inl (.inr h)))
  · exact (.inl (.inr (.inl h)))
  · exact (.inl (.inr (.inr h)))
  · exact (.inr (.inl (.inl h)))
  · exact (.inr (.inl (.inr h)))
  · exact (.inr (.inr (.inl h)))
  · exact (.inr (.inr (.inr h)))

theorem active_det (hy : y ∈ D) (p : Active D t a b c d x) (q : Active D t a b c d y) :
    y = x := by
  obtain ⟨k,_,rfl,_,h⟩ := active_iff.mp p
  obtain ⟨l,_,e,u,_⟩ := active_iff.mp q
  obtain rfl := natZ_inj.mp e
  exact h _ hy u

theorem active_any (m : ModelsZF H) (p : rules D a b c d y) :
    ∃ t ∈ H, Active D t a b c d y := by
  rcases p with (((h|h)|(h|h))|((h|h)|(h|h)))
  · exact ⟨_,natZ_mem m 0,active_iff.mpr ⟨0,by decide,rfl,h⟩⟩
  · exact ⟨_,natZ_mem m 1,active_iff.mpr ⟨1,by decide,rfl,h⟩⟩
  · exact ⟨_,natZ_mem m 2,active_iff.mpr ⟨2,by decide,rfl,h⟩⟩
  · exact ⟨_,natZ_mem m 3,active_iff.mpr ⟨3,by decide,rfl,h⟩⟩
  · exact ⟨_,natZ_mem m 4,active_iff.mpr ⟨4,by decide,rfl,h⟩⟩
  · exact ⟨_,natZ_mem m 5,active_iff.mpr ⟨5,by decide,rfl,h⟩⟩
  · exact ⟨_,natZ_mem m 6,active_iff.mpr ⟨6,by decide,rfl,h⟩⟩
  · exact ⟨_,natZ_mem m 7,active_iff.mpr ⟨7,by decide,rfl,h⟩⟩

end Names
end
end VerificationMaster.Support
