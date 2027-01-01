import Goldberg.Transport

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect
variable {n l E O M N : Z}

open Foundations Construct
variable {α β : Type} {f : Z → Z} {d' : α → Z}

def definedBy (X B : Z) (φ : Form (Option α)) (v : α → Z) :=
  B ⊆ X ∧ ∀ x ∈ X, x ∈ B ↔ Holds X φ (bindVar x v)

theorem defined_iff :
    Construct.Definable X ∅ B ↔
      ∃ n : ℕ, ∃ φ : Form (Option (Fin n)), ∃ v, InModel X v ∧ definedBy X B φ v := by
  have e : (fun x : Z => x ∈ (∅ : Z)) = (fun _ => False) :=
    funext fun _ => propext (iff_false_intro (notMem_empty _))
  unfold Construct.Definable
  rw [e]
  constructor
  · rintro ⟨s,n,φ,v,h,b⟩
    exact ⟨_,_,_,h,s,b⟩
  rintro ⟨n,φ,v,h,s,b⟩
  exact ⟨s,_,_,_,h,b⟩

theorem defined_unique {φ : Form (Option α)} (a : definedBy X A φ d') (b : definedBy X B φ d') :
    A = B := by
  ext x
  exact ⟨fun y => (b.2 _ (a.1 y)).mpr ((a.2 _ (a.1 y)).mp y),
    fun y => (a.2 _ (b.1 y)).mpr ((b.2 _ (b.1 y)).mp y)⟩

theorem by_code (φ : Form (Option α)) (i j : β) (k : α → β) :
    Expressible (fun _ v => definedBy (v i) (v j) φ (v ∘ k)) := by
  unfold definedBy
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.iff
  · firstOrder
  refine ⟨Limit.relativize (some i) (Option.map k) φ,?_⟩
  intro W h S v t
  rw [Limit.sat_relativize_pred S (h _ (t (some i))) _ _ _ _ rfl]
  have e : v ∘ Option.map k = bindVar (v none) ((v ∘ some) ∘ k) := by
    funext j; cases j <;> rfl
  rw [e]
  rfl

theorem Passage.defined [Fintype α] (ps : Passage M N f) (a : X ∈ M) (b : B ∈ M)
    (v : InModel X d') (φ : Form (Option α)) :
    definedBy X B φ d' ↔ definedBy (f X) (f B) φ (f ∘ d') := by
  have w : InModel M (bindVar X (bindVar B d')) :=
    Limit.in_bind a (Limit.in_bind b (fun i => ps.source _ a (v i)))
  exact ps.transfer (by_code φ none (some none) (some ∘ some)) w

theorem Passage.defines (ps : Passage M N f) (a : X ∈ M) (b : B ∈ M)
    (t : Construct.Definable X ∅ B) : Construct.Definable (f X) ∅ (f B) := by
  obtain ⟨n,φ,v,k,j⟩ := defined_iff.mp t
  exact defined_iff.mpr ⟨n,φ,_,fun i => (ps.embed_level a).maps (k i),(ps.defined a b k φ).mp j⟩

end
end VerificationMaster.Goldberg
