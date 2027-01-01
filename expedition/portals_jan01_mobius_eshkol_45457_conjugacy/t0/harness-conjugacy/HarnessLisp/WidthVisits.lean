import HarnessLisp.Width

/-! A weaker workload exposes only successful requests. It allows
    arbitrary initial registers and a different finite instruction
    sequence between each pair of observations. -/
namespace HarnessLisp.Width
open Unmarked

variable {M : System} {k : Nat}

def Visits (M : System) (k : Nat) :=
  ∃ f : Nat → Frame M k, (∀ n, ∃ w, Steps w (f n) (f (n+1))) ∧
    ∀ s p x y t, M.run s p x y t →
      ∃ n i j, (f n).state = s ∧ (f n).slot i = p ∧ (f n).slot j = x

private theorem append {f g h : Frame M k} {u v}
    (a : Steps u f g) (b : Steps v g h) : Steps (u ++ v) f h := by
  induction a with
  | nil => exact b
  | cons first _ next => exact .cons first (next b)

theorem visits (h : Feasible M k) : Visits M k := by
  obtain ⟨c⟩ := h
  refine ⟨c.ready, ?_, ?_⟩
  · intro n
    obtain ⟨a, b, _⟩ := c.cycle (n+1)
    exact ⟨_, .cons (c.cycle n).2.2 (append a b)⟩
  · intro s p x y t hit
    obtain ⟨n, a⟩ := c.execute _ _ _ _ _ hit
    exact ⟨n, c.dispatch.fn, c.dispatch.arg, a⟩

/-- Two different programs can have identical, effect-free behavior.
    Once every live value is such a program, no sequence of calls can
    change the snapshot. -/
def Idle (M : System) (p : M.X) := ∀ s x, M.run s p x x s

private def Locked (f : Frame M k) (s : M.S) :=
  f.state = s ∧ ∀ i, Idle M (f.slot i)

private theorem preserve {f g : Frame M k} {s : M.S} {w}
    (h : Steps w f g) (locked : Locked f s) : Locked g s := by
  induction h with
  | nil => exact locked
  | @cons a _ f g _ step _ ih =>
    obtain ⟨y, hit, eq⟩ := step
    obtain ⟨out, unchanged⟩ := M.det hit (locked.2 a.fn _ _)
    refine ih ⟨unchanged.trans locked.1, fun i => ?_⟩
    rw [eq, out]
    split <;> exact locked.2 _

/-- No exposure of a divergent request, self-rewrite condition or
    scheduling restriction is used in this lower bound. -/
theorem visits_lower (states : ∃ s t : M.S, s ≠ t)
    (idle : ∃ p q : M.X, p ≠ q ∧ Idle M p ∧ Idle M q)
    (visits : Visits M k) : 3 ≤ k := by
  obtain ⟨f, move, see⟩ := visits
  obtain ⟨s, t, ne⟩ := states
  obtain ⟨p, q, distinct, hp, hq⟩ := idle
  apply Nat.le_of_not_lt
  intro small
  have lock (u : M.S) : ∃ n, Locked (f n) u := by
    obtain ⟨n, i, j, st, a, b⟩ := see _ _ _ _ _ (hp u q)
    have diff : i ≠ j := by
      intro eq
      subst j
      exact distinct (a.symm.trans b)
    refine ⟨n, st, fun m => ?_⟩
    have : m = i ∨ m = j := by omega
    rcases this with rfl | rfl
    · rw [a]; exact hp
    · rw [b]; exact hq
  have persists {u : M.S} {i j} (h : Locked (f i) u) (le : i ≤ j) : Locked (f j) u := by
    induction le with
    | refl => exact h
    | @step m _ ih => exact preserve (Classical.choose_spec (move m)) ih
  obtain ⟨i, a⟩ := lock s
  obtain ⟨j, b⟩ := lock t
  exact ne ((persists a (Nat.le_max_left i j)).1.symm.trans (persists b (Nat.le_max_right i j)).1)

end HarnessLisp.Width
