import UniversalDet.SuccessorCompare

/-! Testing an ordinal set by the value of one probe, for either sign. -/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Search.Code.Small Forcing
variable {D M Y S : Z} {δ : Ord}

def sign (yes : Bool) (x S : Z) := if yes then x ∈ S else x ∉ S

def preimage (yes : Bool) (f : Probe D Y δ) (S : Z) :=
  (CountableIn D f.support).sep fun a => ∃ x ∈ Y, pair a x ∈ f.graph ∧ sign yes x S

def Tests (yes : Bool) (M : Z) (f : Probe D Y δ) (S : Z) :=
  OnClub M f.support (preimage yes f S)

namespace Board
variable (b : Board D Y δ M) (yes : Bool) {f : Probe D Y δ}
include b

theorem preimage_in (hf : f.Visible M) (hs : S ∈ M) : preimage yes f S ∈ M := by
  have code : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ x ∈ v (some 0), pair (v none) x ∈ v (some 1) ∧ sign yes x (v (some 2))) := by
    cases yes <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> firstOrder
  exact code.sep b.model.1 (b.sub (countable_in b.ground f.inside)) ![Y,f.graph,S]
    (by intro i; fin_cases i; exact b.sub b.bound; exact hf; exact hs)

theorem tests_iff (hf : f.Visible M) (hs : S ∈ M) :
    Tests yes M f S ↔ ∀ k, sign yes (b.score f k).toZFSet ((b.tower.images k).map S) := by
  have sub : preimage yes f S ⊆ CountableIn M f.support := by
    rw [b.same f.inside]
    exact sep_subset
  refine (seed_iff b.model (b.sub f.inside) b.limit f.small b.tower
    (b.preimage_in yes hf hs) sub).trans (forall_congr' ?_)
  intro k
  let j := b.tower.images k
  have code : Expressible (fun _ (v : Fin 5 → Z) =>
      ∀ a ∈ v 0, a ∈ v 4 ↔ ∃ x ∈ v 1, pair a x ∈ v 2 ∧ sign yes x (v 3)) := by
    cases yes <;> simp only [sign,Bool.false_eq_true,↓reduceIte] <;> firstOrder
  have hv : InModel M ![CountableIn D f.support,Y,f.graph,S,preimage yes f S] := by
    intro i; fin_cases i
    · exact b.sub (countable_in b.ground f.inside)
    · exact b.sub b.bound
    · exact hf
    · exact hs
    · exact b.preimage_in yes hf hs
  have test : ∀ a ∈ CountableIn D f.support, a ∈ preimage yes f S ↔
      ∃ x ∈ Y, pair a x ∈ f.graph ∧ sign yes x S :=
    fun _ h => mem_sep.trans (and_iff_right h)
  refine ((code.transfer j.elem b.model.1.trans j.trans _ hv).mp test _ (b.domain f k)).trans ?_
  constructor
  · rintro ⟨x,_,e,t⟩
    obtain rfl := ((b.lifted hf k).2 _ (b.domain f k)).unique (b.score_entry hf k) e
    exact t
  exact fun h => ⟨_,b.score_lt hf k,b.score_entry hf k,h⟩

end Board
end
end UniversalDet.Successor
