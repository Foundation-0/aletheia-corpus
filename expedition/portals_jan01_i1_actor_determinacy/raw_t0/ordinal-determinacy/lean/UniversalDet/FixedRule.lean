import UniversalDet.FixedTrace

/-!
# Forcing only the bit of the answer

A is the test read in the first restoration. B is read by an ordinary
name from the second. The bounded rule refers to a fixed set L of
possible traces. It does not require arbitrary new traces to be old.
-/
namespace UniversalDet.Fixed
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration
variable {M D P R q t U V A B C E F L w z a X Y : Z}

variable {n k h : Z}

def Rule (U V L w A B C : Z) :=
  (∀ a ∈ V, ∃ b ∈ V, Included a b ∧ b ∈ C) ∧
    ∀ z ∈ L, Suitable U V w z → Reaches V z C → (z ∈ A ↔ z ∈ B)

theorem rule_code : Expressible (fun _ (v : Fin 7 → Z) =>
    Rule (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold Rule Suitable Reaches Included
  firstOrder

theorem decide (b : Base M P R) (top : IsTop P R t) (gen : Generic M P R h)
    (hu : U ∈ M) (hv : V ∈ M) (hl : L ∈ M) (ha : A ∈ M) (hn : n ∈ M) (hk : k ∈ M)
    (ok : Rule U V L ∅ A (val h n) (val h k)) :
    ∃ q ∈ h, ∀ g, Generic M P R g → q ∈ g → Rule U V L ∅ A (val g n) (val g k) := by
  obtain ⟨φ,e⟩ := rule_code
  let v := ![check t U,check t V,check t L,check t ∅,check t A,n,k]
  have hv' : InModel M v := by
    intro i; fin_cases i
    · exact check_mem b.model (b.point top.1) hu
    · exact check_mem b.model (b.point top.1) hv
    · exact check_mem b.model (b.point top.1) hl
    · exact check_mem b.model (b.point top.1) b.model.empty
    · exact check_mem b.model (b.point top.1) ha
    · exact hn
    · exact hk
  have equiv g (gk : Generic M P R g) :
      Holds (extension M g) φ (val g ∘ v) ↔ Rule U V L ∅ A (val g n) (val g k) := by
    have hm : InModel (extension M g) (val g ∘ v) :=
      fun i => (eval_extension _ _ _).mpr ⟨_,hv' i,rfl⟩
    refine (e _ (b.zf gk).trans (fun _ => False) _ hm).trans ?_
    change Rule (val g (check t U)) (val g (check t V)) (val g (check t L))
      (val g (check t ∅)) (val g (check t A)) (val g n) (val g k) ↔ _
    rw [val_check (top.member gk),val_check (top.member gk),val_check (top.member gk),
      val_check (top.member gk),val_check (top.member gk)]
  obtain ⟨q,hq,hf⟩ := (b.truth gen _ _ hv').mp ((equiv _ gen).mpr ok)
  exact ⟨q,hq,fun g gg l => (equiv _ gg).mp (b.sound gg l _ _ hv' hf)⟩

end
end UniversalDet.Fixed
