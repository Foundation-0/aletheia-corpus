import UniversalDet.WeakReferee
import UniversalDet.LimitCutSemantics

/-! An actual strategy in the union extension suffices. Its name
has bounded rank, and a later cofinal cut interprets the same name.
We transfer only the winning implication for plays in that prefix.
No capture of all plays by this cut is needed. -/
namespace UniversalDet.Weak
noncomputable section
open ZFSet Forcing Search.Code Iteration
variable {D M W X A P R G U B t p q τ H : Z} {b : Seat}

theorem of_prefix (o : Base D P R) (top : IsTop P R t) (gen : Generic D P R G)
    (cnt : (D : Set Z).Countable) (cl : LiteralClosed D P R)
    (hx : X ∈ D) (ha : A ∈ D) (hn : τ ∈ D)
    {s : Strategy (Letter X)} (eq : val G τ = strategyZ s)
    (win : ∀ x, playZ x ∈ extension D G → Follows b s x → Outcome b (playZ x) A) :
    Can D X A b := by
  have ok := safe_of_wins (o.zf gen) (o.ground gen hx) win
  rw [← eq] at ok
  obtain ⟨w⟩ := witness o top gen cnt cl hx ha hn ok
  exact ⟨w.program,w.wins⟩

variable {s : Presentation} (u : Presented s U D G P R)
    (cnt : (D : Set Z).Countable) (cuts : CofinalCuts s D G P R)
include u cnt cuts

theorem of_strategy (hx : X ∈ D) (ha : A ∈ D) {z : Strategy (Letter X)}
    (hs : strategyZ z ∈ extension D G)
    (win : ∀ x, playZ x ∈ extension D G → Follows b z x → Outcome b (playZ x) A) :
    Can D X A b := by
  obtain ⟨n,hn,e⟩ := (eval_extension _ _ _).mp hs
  obtain ⟨i,hi,Q,S,t,h,_⟩ := cuts _ (u.union.model.rankOrdinal hn)
  have eq := val_restrict h.union.model.trans (u.restrict h) n (rankIn_iff.mpr ⟨hn,hi⟩)
  have base : Base D Q S := ⟨u.union.model,h.base⟩
  have sub : extension D (G ∩ Q) ⊆ extension D G :=
    evaluations_subset (eval_extension _ _) (u.model cuts).1 u.sub
      (u.partial_mem cuts h.base.conditions)
  exact of_prefix base h.top (u.prefix_generic h) cnt h.closed hx ha hn (eq.trans e)
    (fun x k => win x (sub k))

theorem of_winner (hx : X ∈ D) (ha : A ∈ D) (win : WinnerIn (extension D G) X A) :
    Determined D X A := by
  rcases win with ⟨s,hs,w⟩|⟨s,hs,w⟩
  · exact .inl (of_strategy u cnt cuts hx ha (z := s) hs w)
  · exact .inr (of_strategy u cnt cuts hx ha (z := s) hs w)

theorem of_games (games : AllGroundGames D (extension D G)) : Universal D :=
  fun X hx ne A ha => of_winner u cnt cuts hx ha.1 (games X hx ne A ha)

end
end UniversalDet.Weak
