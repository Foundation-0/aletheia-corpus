import HarnessLisp.Width

/-! Internal generation without a prescribed schedule. Any collection
    of values and snapshots closed under actual calls must contain the
    full system once it contains the initial snapshot and the seeds. -/
namespace HarnessLisp.Width
open Unmarked Recovery

def Generates (M : System) {n : Nat} (seed : Fin n → M.X) : Prop :=
  ∀ (values : M.X → Prop) (states : M.S → Prop), states M.start →
    (∀ i, values (seed i)) →
    (∀ s p x y t, states s → values p → values x → M.run s p x y t → values y ∧ states t) →
    (∀ x, values x) ∧ ∀ s, states s

variable {M N : System} {n k : Nat} {seed : Fin n → M.X}

theorem Generates.positive (h : Generates M seed) (v : Nonempty M.X) : 1 ≤ n := by
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨x⟩ := v
  exact (h (fun _ => False) (fun _ => True) trivial (fun i => by have := i.isLt; omega)
    (fun _ _ _ _ _ _ hp => hp.elim)).1 x

theorem Generates.map (e : Iso M N) (h : Generates M seed) :
    Generates N (fun i => e.toHom.code (seed i)) := by
  intro v s initial base step
  obtain ⟨x, y⟩ := h (fun z => v (e.toHom.code z)) (fun t => s (e.toHom.state t))
    (by simp only [e.toHom.start, initial]) base
    (fun _ _ _ _ _ hs hp hx run => step _ _ _ _ _ hs hp hx (e.toHom.run run))
  exact ⟨fun z => (e.rightX z) ▸ x (e.invHom.code z), fun t => (e.rightS t) ▸ y (e.invHom.state t)⟩

/-- Once the images of the generators are chosen, there is at most
    one extension to a homomorphism into any deterministic system. -/
theorem Generates.hom_ext (h : Generates M seed) {f g : Hom M N}
    (base : ∀ i, f.code (seed i) = g.code (seed i)) : f = g := by
  have eq := h (fun x => f.code x = g.code x) (fun s => f.state s = g.state s)
    (f.start.trans g.start.symm) base (by
      intro _ _ _ _ _ hs hp hx run
      have hit := f.run run
      rw [hs, hp, hx] at hit
      exact N.det hit (g.run run))
  have x := funext eq.1
  have s := funext eq.2
  cases f
  cases g
  cases x
  cases s
  rfl

/-- The unbounded sequence of observations implies a purely algebraic
    closure property with a single generator. -/
theorem Schedule.generates (c : Schedule M k) : Generates M (fun _ : Fin 1 => c.seed) := by
  intro v s initial base step
  let ok (f : Frame M k) := s f.state ∧ ∀ i, v (f.slot i)
  have one {a} {f g : Frame M k} (h : Step a f g) (hf : ok f) : ok g := by
    obtain ⟨y, call, out⟩ := h
    obtain ⟨hy, hg⟩ := step _ _ _ _ _ hf.1 (hf.2 a.fn) (hf.2 a.arg) call
    refine ⟨hg, fun i => ?_⟩
    rw [out]
    split
    · exact hy
    · exact hf.2 _
  have many {w} {f g : Frame M k} (h : Steps w f g) (hf : ok f) : ok g := by
    induction h with
    | nil => exact hf
    | cons a _ ih => exact ih (one a hf)
  have boot (r) : ok (c.start r) := by
    induction r with
    | zero => rw [c.boot]; exact ⟨initial, fun _ => base 0⟩
    | succ r ih =>
      obtain ⟨a, b, d⟩ := c.cycle r
      exact one d (many b (many a ih))
  have shown (r) := many (c.cycle r).1 (boot r)
  constructor
  · intro x
    obtain ⟨r, _, eq, _⟩ := c.expose M.start x c.seed
    rw [← eq]
    exact (shown r).2 _
  · intro t
    obtain ⟨r, eq, _⟩ := c.expose t c.seed c.seed
    rw [← eq]
    exact (shown r).1

end HarnessLisp.Width
