import HarnessLisp.Width

/-! A sufficient construction for three live values. One four-call
    block prepares an arbitrary request and replaces the controller.
    Two such blocks and a dispatch constitute a cycle. -/
namespace HarnessLisp.Width
open Unmarked

structure Query (M : System) where
  s : M.S
  p : M.X
  x : M.X

variable {M : System}

/-- The intermediate states are private to this construction. The
    helper b returns three successive values when applied to itself. -/
def Loads (M : System) (a d : M.X) (q : Query M) :=
  ∃ b s₁ s₂ s₃, (∀ s x, M.run s a x b s₁) ∧
    M.run s₁ b b d s₂ ∧ M.run s₂ b b q.x s₃ ∧ M.run s₃ b b q.p q.s

/-- The first call is independent of its input. Two controllers with
    the same behavior must therefore produce the same successor. -/
theorem Loads.successor {a a' d d' : M.X} {q q' : Query M}
    (u : Loads M a d q) (v : Loads M a' d' q') (same : M.SameAction a a') : d = d' := by
  obtain ⟨_, _, _, _, first, get, _⟩ := u
  obtain ⟨_, _, _, _, other, read, _⟩ := v
  obtain ⟨rfl, rfl⟩ := M.det ((same ..).mp (first M.start a)) (other M.start a)
  exact (M.det get read).1

private def frame (s : M.S) (a b c : M.X) : Frame M 3 :=
  ⟨s, fun i => if i = 0 then a else if i = 1 then b else c⟩

private def panel (a : M.X) (q : Query M) := frame (M := M) q.s a q.p q.x

private def firstOp : Op 3 := ⟨0, 0, 1⟩
private def restOps : List (Op 3) := [⟨1, 1, 0⟩, ⟨1, 1, 2⟩, ⟨1, 1, 1⟩]
private def dispatchOp : Op 3 := ⟨1, 2, 2⟩

private theorem slots {P : Fin 3 → Prop} (a : P 0) (b : P 1) (c : P 2) : ∀ i, P i := by
  intro i
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> assumption

private theorem block {a d : M.X} {q : Query M} (load : Loads M a d q)
    (f : Frame M 3) (eq : f.slot 0 = a) :
    Steps (firstOp :: restOps) f (panel d q) := by
  obtain ⟨b, s₁, s₂, s₃, call, h₁, h₂, h₃⟩ := load
  subst a
  refine .cons (g := frame (M := M) s₁ (f.slot 0) b (f.slot 2))
    ⟨b, call _ _, slots rfl rfl rfl⟩ ?_
  refine .cons (g := frame (M := M) s₂ d b (f.slot 2)) ⟨d, h₁, slots rfl rfl rfl⟩ ?_
  refine .cons (g := frame (M := M) s₃ d b q.x) ⟨q.x, h₂, slots rfl rfl rfl⟩ ?_
  exact .cons (g := panel d q) ⟨q.p, h₃, slots rfl rfl rfl⟩ .nil

/-- Both lists of requests are mathematical specifications of the
    controller's behavior. No instruction reads either list. -/
theorem three {raw good : Nat → Query M} {a b : Nat → M.X}
    (one : ∀ n, Loads M (a n) (b n) (raw n))
    (two : ∀ n, Loads M (b n) (a (n+1)) (good n))
    (fresh : Function.Injective b)
    (all : ∀ q, ∃ n, raw n = q)
    (safe : ∀ n, M.Succeeds (good n).s (good n).p (good n).x)
    (cover : ∀ s p x y t, M.run s p x y t → ∃ n, good n = ⟨s, p, x⟩) :
    Feasible M 3 := by
  let y n := Classical.choose (safe n)
  let t n := Classical.choose (Classical.choose_spec (safe n))
  have success (n) : M.run (good n).s (good n).p (good n).x (y n) (t n) :=
    Classical.choose_spec (Classical.choose_spec (safe n))
  let start : Nat → Frame M 3
    | 0 => ⟨M.start, fun _ => a 0⟩
    | n+1 => frame (M := M) (t n) (a (n+1)) (good n).p (y n)
  have init (i) : (start i).slot 0 = a i := by cases i <;> rfl
  refine ⟨⟨a 0, firstOp, restOps, firstOp :: restOps, dispatchOp, start,
    fun n => panel (b n) (raw n), fun n => panel (a (n+1)) (good n), rfl, ?_, ?_, ?_, ?_⟩⟩
  · intro n
    exact ⟨block (one n) _ (init n), block (two n) _ rfl, y n, success n, slots rfl rfl rfl⟩
  · intro s p x
    obtain ⟨n, e⟩ := all ⟨s, p, x⟩
    exact ⟨n, by simp only [e]; exact ⟨rfl, rfl, rfl⟩⟩
  · intro s p x v u h
    obtain ⟨n, e⟩ := cover s p x v u h
    exact ⟨n, by simp only [e]; exact ⟨rfl, rfl, rfl⟩⟩
  · intro i j same
    change M.SameAction ((start i).slot 0) ((start j).slot 0) at same
    rw [init, init] at same
    exact fresh ((one i).successor (one j) same)

end HarnessLisp.Width
