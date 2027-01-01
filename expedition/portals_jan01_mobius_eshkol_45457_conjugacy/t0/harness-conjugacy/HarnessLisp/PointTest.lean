import HarnessLisp.Product

/-! The ability to omit a single input from a success domain is an
    invariant of the unmarked machine. A single rectangular corner
    obstructs it, even after arbitrary changes of coordinates. -/
namespace HarnessLisp.PointTest
open Unmarked Recovery

def Punctures (M : System) : Prop :=
  ∀ s : M.S, ∀ a : M.X, ∃ p, ∀ x, M.Succeeds s p x ↔ x ≠ a

variable {M N : System}

private theorem pull (e : Iso M N) (h : Punctures N) : Punctures M := by
  intro s a
  obtain ⟨p, law⟩ := h (e.toHom.state s) (e.toHom.code a)
  refine ⟨e.invHom.code p, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, t, hit⟩ rfl
    have run := e.toHom.run hit
    rw [e.rightX] at run
    exact (law _).mp ⟨_, _, run⟩ rfl
  · intro ne
    have diff : e.toHom.code x ≠ e.toHom.code a := by
      intro eq
      exact ne (by simpa only [e.leftX] using congrArg e.invHom.code eq)
    obtain ⟨_, _, hit⟩ := (law _).mpr diff
    exact ⟨_, _, by simpa only [e.leftS, e.leftX] using e.invHom.run hit⟩

theorem invariant (e : Iso M N) : Punctures M ↔ Punctures N :=
  ⟨pull ⟨e.invHom, e.toHom, e.rightX, e.leftX, e.rightS, e.leftS⟩, pull e⟩

theorem separated (h : Punctures M) : M.Separated := by
  intro x y agree
  obtain ⟨p, law⟩ := h M.start x
  apply Classical.byContradiction
  intro ne
  exact (law x).mp ((agree M.start (fun _ initial _ => initial) p).mpr
    ((law y).mpr (Ne.symm ne))) rfl

/-- A three-point obstruction in one snapshot suffices. Two successes
    cannot force success at a third point when every puncture exists. -/
theorem no_corner (s : M.S) (x y z : M.X) (hx : x ≠ z) (hy : y ≠ z)
    (corner : ∀ p, M.Succeeds s p x → M.Succeeds s p y → M.Succeeds s p z) :
    ¬ Punctures M := by
  intro h
  obtain ⟨p, law⟩ := h s z
  exact (law z).mp (corner p ((law x).mpr hx) ((law y).mpr hy)) rfl

/-- The coordinates may describe just a subgrid of the inputs. -/
theorem no_rectangle {A B : Type} (s : M.S) (f : A → B → M.X) (a a' : A) (b b' : B)
    (left : f a' b ≠ f a b) (right : f a b' ≠ f a b)
    (rect : ∀ p, ∃ l : A → Prop, ∃ r : B → Prop,
      ∀ i j, M.Succeeds s p (f i j) ↔ l i ∧ r j) : ¬ Punctures M := by
  apply no_corner s _ _ _ left right
  intro p x y
  obtain ⟨_, _, law⟩ := rect p
  exact (law a b).mpr ⟨((law a b').mp y).1, ((law a' b).mp x).2⟩

def sync (A B : System) : System where
  X := A.X × B.X
  S := A.S × B.S
  start := (A.start, B.start)
  run s p x y t := A.run s.1 p.1 x.1 y.1 t.1 ∧ B.run s.2 p.2 x.2 y.2 t.2
  det f g := ⟨Prod.ext (A.det f.1 g.1).1 (B.det f.2 g.2).1,
    Prod.ext (A.det f.1 g.1).2 (B.det f.2 g.2).2⟩

theorem no_sync (A B : System) (left : ∃ a a' : A.X, a ≠ a') (right : ∃ b b' : B.X, b ≠ b') :
    ¬ Punctures (sync A B) := by
  obtain ⟨a, a', ha⟩ := left
  obtain ⟨b, b', hb⟩ := right
  refine no_rectangle (sync A B).start Prod.mk a' a b' b
    (fun e => ha (congrArg Prod.fst e)) (fun e => hb (congrArg Prod.snd e)) ?_
  intro p
  refine ⟨A.Succeeds A.start p.1, B.Succeeds B.start p.2, fun i j => ⟨?_, ?_⟩⟩
  · rintro ⟨_, _, l, r⟩
    exact ⟨⟨_, _, l⟩, ⟨_, _, r⟩⟩
  · rintro ⟨⟨y, t, l⟩, ⟨z, u, r⟩⟩
    exact ⟨(y, z), (t, u), l, r⟩

open RichTree RichTree.X

theorem reference : Punctures T := by
  intro s a
  have test := DataFlow.Total.test .snd (.lit a) (.lit nil) .copy
  obtain ⟨p, law⟩ := DataInternal.full UniversalIso.acceptable_T.2 _ (.total test)
  refine ⟨p, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, t, run⟩ rfl
    have e := (law s x y t).mp run
    simp only [DataFlow.r] at e
    cases e
  · intro ne
    exact ⟨s, x, (law s x s x).mpr (if_neg ne)⟩

theorem product : ¬ Punctures Product.D :=
  no_sync T T ⟨nil, cell nil nil, by intro e; cases e⟩ ⟨nil, cell nil nil, by intro e; cases e⟩

end HarnessLisp.PointTest
