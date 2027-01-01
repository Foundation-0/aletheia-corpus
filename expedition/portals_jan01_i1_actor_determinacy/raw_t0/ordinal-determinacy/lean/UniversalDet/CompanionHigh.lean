import UniversalDet.CompanionTests
import UniversalDet.LimitHartogs

/-!
# Club tests under the cofinal canonical tower hypotheses

An ordinary tower only uses its height as an upper bound on supports.
For each rank threshold an internal Hartogs bound supplies a limit
above the threshold. Restricting a higher tower's support range gives
the required club tests without a separate hypothesis on limit heights.
-/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor
variable {W : Z} {N : Z → Expanded} {L : Language}

def lower {δ β : Ord} (s : OrdinaryTower W δ) (lt : β < δ) : OrdinaryTower W β where
  P := s.P
  R := s.R
  t := s.t
  base := s.base
  top := s.top
  Index := s.Index
  images := s.images
  filters := s.filters
  gen := s.gen
  all := s.all
  target := s.target
  name := fun _ h l => s.name _ h (l.trans lt)
  domain := fun _ h l => s.domain _ h (l.trans lt)
  criterion := fun _ h l => s.criterion _ h (l.trans lt)

theorem ample (m : ModelsZF W) (high : Towers W) : Abundant W := by
  intro α hα
  have hg : (max α Ordinal.omega0).toZFSet ∈ W := by
    rcases le_total α Ordinal.omega0 with e|e
    · rw [max_eq_right e]
      exact m.omega_mem
    rw [max_eq_left e]
    exact hα
  obtain ⟨β,h⟩ := Limit.Packing.next_exists m hg
  obtain ⟨δ,lt,⟨s⟩⟩ := high _ h.mem
  have a := h.above m hg
  exact ⟨β,(le_max_left _ _).trans_lt a,
    (h.initial m hg).limit m ((le_max_right _ _).trans a.le),⟨lower s lt⟩⟩

theorem cofinal_tests (m : ModelsZFC W) (cnt : (W : Set Z).Countable)
    (b : Canonical W N L) (p : PaperHigh W N L) (neeman : Disjunctions W) :
    Tests (N W).carrier W := by
  apply tests_high m cnt b p neeman (ample m.1 ?_)
  intro α ha
  obtain ⟨δ,lt,_,_,_,s,_⟩ := p α ha
  exact ⟨δ,lt,⟨s⟩⟩

end
end UniversalDet.Companion
