import HarnessLisp.UnaryPadding
import HarnessLisp.UnaryPoint
import HarnessLisp.UnaryTheorem30

/-! Every total computable map commuting with all computable automorphisms of a
    unary Gödel evaluator is the identity. No enumeration of the
    automorphisms is needed. -/
namespace HarnessLisp.Unary
open DataFlow DataRoute RichTree RichTree.X

variable {U V : Graph} {A B : Field}

/-- Use both directions of the matching as a simultaneous renaming. -/
private def matched (d : X)
    (law : ∀ p x y, U p x y ↔ V (go A B d p) (go A B d x) (go A B d y)) :
    Renaming U V where
  code := go A B d
  undo := back A B d
  encode := DataIso.fixed (uniform_go A B) d
  decode := DataIso.fixed (uniform_back A B) d
  left := DataRoute.left A B d
  right := DataRoute.right A B d
  calls := law

/-- The simultaneous-renaming theorem in the unary tree model. -/
theorem simultaneous (u : Godel U) (v : Godel V) : Nonempty (Renaming U V) := by
  obtain ⟨_, a⟩ := padding u
  obtain ⟨_, b⟩ := padding v
  obtain ⟨d, law⟩ := matching u.1 v.1 a b
  exact ⟨matched d law⟩

/-- Discharge the unary premise separately. The reduction itself
    takes only the forward permutation and its graph law. -/
theorem theorem30 : Theorem30 := by
  intro U V u v
  obtain ⟨h⟩ := simultaneous u v
  refine ⟨h.code, h.encode, ?_, fun y => ⟨_, h.right y⟩, h.calls⟩
  intro x y e
  simpa only [h.left] using congrArg h.undo e

/-- Supply a wrapper with its own header, then the original request. -/
private def guarded (A : Field) (m : X) : Field where
  pack k p := A.pack m (cell m (cell k p))
  payload z := r (r (A.payload z))
  extract k p := by rw [A.extract]; rfl
  room k p := Nat.le_trans (by simp; omega) (A.room m (cell m (cell k p)))
  make := (Total.pair (.lit m) (.pair (.lit m) (.pair .fst .snd))).comp A.make
  get := (A.get.comp .snd).comp .snd

/-- A partial computation succeeds exactly on the specified subset. -/
def Semidecidable (P : X → Prop) := Program (fun z y => P z ∧ nil = y)

/-- Test a partial program for a specified result, keeping the input. -/
theorem test_result {F : X → X → Prop} (hf : Program F) {g : X → X} (tg : Total g) :
    Semidecidable (fun z => F z (g z)) := by
  have test := Total.test .fst .snd (.lit nil) (.lit (cell nil nil))
  have work := Program.comp (.pair hf (.total tg))
    (.branch test (.total (.lit nil)) (.base .stop))
  unfold Semidecidable
  refine Eq.mp (congrArg Program ?_) work
  funext z y
  apply propext
  constructor
  · rintro ⟨_, ⟨x, _, ok, rfl, rfl⟩, check⟩
    by_cases e : x = g z
    · simp only [l, r, e, if_true] at check
      exact ⟨show F z (g z) from e ▸ ok, check⟩
    · simp only [l, r, e, if_false, reduceCtorEq] at check
      cases check
  · rintro ⟨ok, rfl⟩
    exact ⟨_, ⟨_, _, ok, rfl, rfl⟩, by simp only [l, r, if_true]⟩

/-- If a test passes on all everywhere-undefined programs, a wrapper
    can test its own index before running another program. The test
    always passes, since failure would make the wrapper undefined. -/
private theorem guarded_field (e : Effective U) (a : Hosts U A)
    {P : X → Prop} (test : Semidecidable P) (dead : ∀ z, (∀ x y, ¬ U z x y) → P z) :
    ∃ B, Hosts U B ∧ ∀ k p, P (B.pack k p) := by
  obtain ⟨E, te, run⟩ := e
  -- Input is ((m,(k,p)),x). The wrapper knows both its index and the old one.
  have self := (Total.pair (Total.fst.comp .fst) .fst).comp A.make
  have old := (Total.fst.comp .snd).comp A.make
  have pair := Program.pair (.comp (.total self) test) (.comp (.total (.pair old .snd)) te)
  obtain ⟨m, rule⟩ := a _ (.comp pair (.total .snd))
  let B := guarded A m
  have law (k p x y : X) :
      U (B.pack k p) x y ↔ P (B.pack k p) ∧ U (A.pack k p) x y := by
    have t := rule (cell m (cell k p)) x y
    simp only [l, r, exists_eq_left', ← run] at t
    constructor
    · intro h
      obtain ⟨_, ⟨_, _, ⟨hit, _⟩, call, rfl⟩, rfl⟩ := t.mp h
      exact ⟨hit, call⟩
    · rintro ⟨hit, call⟩
      exact t.mpr ⟨_, ⟨nil, y, ⟨hit, rfl⟩, call, rfl⟩, rfl⟩
  have passes (k p : X) : P (B.pack k p) := by
    apply Classical.byContradiction
    intro ne
    exact ne (dead _ (fun x y h => ne ((law k p x y).mp h).1))
  refine ⟨B, ?_, passes⟩
  intro F hf
  obtain ⟨k, hk⟩ := a F hf
  refine ⟨k, fun p x y => ?_⟩
  rw [law, hk, and_iff_right (passes k p)]

/-- Any one index can be sent into any semidecidable target set
    containing all everywhere-undefined programs. -/
theorem reach (u : Godel U) (v : Godel V) {P : X → Prop} (test : Semidecidable P)
    (dead : ∀ z, (∀ x y, ¬ V z x y) → P z) (x : X) : ∃ h : Renaming U V, P (h.code x) := by
  obtain ⟨A, a⟩ := padding u
  obtain ⟨_, b⟩ := padding v
  obtain ⟨B, host, passes⟩ := guarded_field v.1 b test dead
  -- All incoming edges on the source side are too large to hit x.
  obtain ⟨d, law⟩ := matching u.1 v.1 (hosts_salted a x) host
  let h := matched d law
  have forward : h.code x = F B d x := by
    rcases edge (salted A x) B d x with eq | eq
    · exact eq
    · exact False.elim ((Nat.ne_of_lt (salt_size A x (l d) _)) (congrArg sizeOf eq))
  exact ⟨h, forward.symm ▸ (show P (F B d x) from passes _ _)⟩

/-- Even a noncomputable equivariant map fixes every divergent index. -/
theorem fixes_dead (u : Godel U) {c : X → X}
    (comm : ∀ h : Renaming U U, ∀ x, h.code (c x) = c (h.code x))
    (z : X) (hz : ∀ x y, ¬ U z x y) : c z = z := by
  obtain ⟨_, a⟩ := padding u
  apply Classical.byContradiction
  intro ne
  obtain ⟨g, fix, moved⟩ := move_other u.1 a z (c z) hz ne
  exact moved ((comm g z).trans (congrArg c fix))

/-- Triviality of the effective centralizer of the automorphism group.
    The map c itself need not be a permutation. -/
theorem centralizer (u : Godel U) {c : X → X} (tc : Total c)
    (comm : ∀ h : Renaming U U, ∀ x, h.code (c x) = c (h.code x)) : ∀ x, c x = x := by
  intro x
  obtain ⟨h, hit⟩ := reach u u (test_result (.total tc) .copy) (fixes_dead u comm) x
  exact (h.left (c x)).symm.trans ((congrArg h.undo ((comm h x).trans hit)).trans (h.left x))

end HarnessLisp.Unary
