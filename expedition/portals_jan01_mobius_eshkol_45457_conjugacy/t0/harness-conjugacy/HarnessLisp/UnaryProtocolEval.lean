import HarnessLisp.UnaryProtocol

/-! Thread one parameter through all applications of the protocol.
    The evaluator family needs no universality hypothesis. -/
namespace HarnessLisp.Unary.Protocol
open DataFlow RichTree RichTree.X TreeOrder

def FamilyEffective (U : X → Graph) :=
  ∃ F, Program F ∧ ∀ d p x y, U d p x y ↔ F (cell d (cell p x)) y

variable {U : X → Graph}

/-- Partial computations with a shared, read-only parameter. -/
def Param (F : X → X → X → Prop) :=
  Program (fun z y => F (l z) (r z) y)

theorem Param.total {f : X → X} (h : Total f) :
    Param (fun _ x y => f x = y) := Program.total (Total.snd.comp h)

theorem Param.pair {F G} (hf : Param F) (hg : Param G) :
    Param (fun d x z => ∃ a b, F d x a ∧ G d x b ∧ cell a b = z) :=
  Program.pair hf hg

theorem Param.comp {F G} (hf : Param F) (hg : Param G) :
    Param (fun d x z => ∃ y, F d x y ∧ G d y z) := by
  have work := Program.comp (.pair (.total .fst) hf) hg
  unfold Param
  refine Eq.mp (congrArg Program ?_) work
  funext z y
  apply propext
  constructor
  · rintro ⟨_, ⟨_, w, rfl, f, rfl⟩, g⟩
    exact ⟨w, f, g⟩
  · rintro ⟨w, f, g⟩
    exact ⟨_, ⟨_, w, rfl, f, rfl⟩, g⟩

theorem apply_program (u : FamilyEffective U) :
    Param (fun d z y => U d (l z) (r z) y) := by
  obtain ⟨_, eval, law⟩ := u
  have prep := Total.pair .fst (.pair (.comp .snd .fst) (.comp .snd .snd))
  unfold Param
  refine Eq.mp (congrArg Program ?_) (.comp (.total prep) eval)
  funext z y
  apply propext
  simp only [exists_eq_left', law]

/-- Save the code alongside the result of self-application, then run
    that result on the original code and on itself. -/
theorem split_program (u : FamilyEffective U) :
    Param (fun d z y => ∃ a b, Split (U d) z a b ∧ cell a b = y) := by
  have eval := apply_program u
  have self := Param.comp (.total (.pair .copy .copy)) eval
  have work := Param.comp (.pair self (.total .copy))
    (.pair eval (.comp (.total (.pair .fst .fst)) eval))
  refine Eq.mp (congrArg Param ?_) work
  funext d z y
  apply propext
  simp only [l, r, exists_eq_left']
  constructor
  · rintro ⟨_, ⟨v, _, h, rfl, rfl⟩, a, b, f, g, rfl⟩
    exact ⟨a, b, ⟨v, h, f, g⟩, rfl⟩
  · rintro ⟨a, b, ⟨v, h, f, g⟩, rfl⟩
    exact ⟨cell v z, ⟨v, z, h, rfl, rfl⟩, a, b, f, g, rfl⟩

/-- Dispatch to one of the two continuations according to the incoming state. -/
private theorem packet_program (u : FamilyEffective U) :
    Param (fun d z w => packet (U d) (l z) (r (r z)) (l (r z)) w) := by
  have split := split_program u
  have eval := apply_program u
  have request := Param.comp (.total (.pair .fst (.comp .snd .snd))) eval
  have prep := Param.pair (.comp request split) (.total (.comp .snd .fst))
  have dispatch := Total.test .snd (.lit nil)
    (.pair (.comp .fst .fst) (.comp .fst .fst))
    (.pair (.comp .fst .snd) (.comp .snd previous))
  have work := Param.comp prep (.comp (.total dispatch) eval)
  refine Eq.mp (congrArg Param ?_) work
  funext d z w
  apply propext
  simp only [exists_eq_left']
  have rule (k m s : X) :
      let q := if s = nil then cell k k else cell m (prev s)
      U d (l q) (r q) w ↔ (if s = nil then U d k k w else U d m (prev s) w) := by
    dsimp only
    split <;> rfl
  constructor
  · rintro ⟨_, ⟨_, _, ⟨p, h, k, m, s, rfl⟩, rfl, rfl⟩, f⟩
    exact ⟨p, k, m, h, s, (rule k m _).mp f⟩
  · rintro ⟨p, k, m, h, s, f⟩
    refine ⟨cell (cell k m) (l (r z)), ⟨_, _, ⟨p, h, k, m, s, rfl⟩, rfl, rfl⟩, ?_⟩
    exact (rule k m _).mpr f

private theorem unpack_program (u : FamilyEffective U) :
    Param (fun d w z => ∃ y t, unpack (U d) w y t ∧ cell y t = z) := by
  have split := split_program u
  have state := Total.test .fst .snd (.lit nil) (.comp .snd step)
  have work := Param.comp split (.pair (.total .fst)
    (.comp (.total .snd) (.comp split (.total state))))
  refine Eq.mp (congrArg Param ?_) work
  funext e w z
  apply propext
  simp only [exists_eq_left']
  constructor
  · rintro ⟨_, ⟨y, d, first, rfl⟩, _, _, rfl, ⟨_, ⟨a, b, second, rfl⟩, rfl⟩, rfl⟩
    exact ⟨y, _, ⟨d, a, b, first, second, rfl⟩, rfl⟩
  · rintro ⟨y, _, ⟨d, a, b, first, second, rfl⟩, rfl⟩
    exact ⟨_, ⟨y, d, first, rfl⟩, _, _, rfl, ⟨_, ⟨a, b, second, rfl⟩, rfl⟩, rfl⟩

/-- The evaluator description remains available throughout all calls. -/
theorem family_effective (u : FamilyEffective U) :
    ∃ F, Program F ∧ ∀ d s p x y t,
      run (U d) s p x y t ↔ F (cell d (cell p (cell s x))) (cell y t) := by
  have work := Param.comp (packet_program u) (unpack_program u)
  unfold Param at work
  refine ⟨_, work, fun d s p x y t => ?_⟩
  simp only [run, l, r, X.cell.injEq, ← and_assoc, exists_eq_right]

theorem effective {U : Graph} (u : Godel U) : DataFlow.Effective (run U) := by
  have family : FamilyEffective (fun _ => U) := by
    obtain ⟨_, eval, law⟩ := u.1
    refine ⟨_, .comp (.total .snd) eval, fun d p x y => ?_⟩
    simp only [r, exists_eq_left', law]
  obtain ⟨_, eval, law⟩ := family_effective family
  refine ⟨_, .comp (.total (.pair (.lit nil) .copy)) eval, fun s p x y t => ?_⟩
  simpa only [Action, exists_eq_left'] using law nil s p x y t

end HarnessLisp.Unary.Protocol
