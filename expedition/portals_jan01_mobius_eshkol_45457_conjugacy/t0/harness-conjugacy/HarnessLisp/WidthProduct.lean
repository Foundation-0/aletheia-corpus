import HarnessLisp.WidthDriver

/-! Synchronize two copies without requiring their current requests to
    agree. The two children of a single enumerated tree independently
    select the two requests. -/
namespace HarnessLisp.Width
open Unmarked RichTree RichTree.X TreeOrder DataFlow Product

private def together (u v : Query T) : Query D :=
  ⟨(u.s, v.s), (u.p, v.p), (u.x, v.x)⟩

private theorem both {a b c d : X} {u v : Query T}
    (f : Loads T a b u) (g : Loads T c d v) :
    Loads D (a, c) (b, d) (together u v) := by
  obtain ⟨p, s, t, w, start, h, i, j⟩ := f
  obtain ⟨q, z, r, m, boot, k, l, n⟩ := g
  exact ⟨(p, q), (s, z), (t, r), (w, m), fun _ _ => ⟨start .., boot ..⟩,
    ⟨h, k⟩, ⟨i, l⟩, ⟨j, n⟩⟩

private def parallel (f : X → X) (n : Nat) :=
  together (unpack (f (l (enum n)))) (unpack (f (r (enum n))))

private theorem select {f : X → X} {q : Query D} {i j : X}
    (a : f i = triple q.s.1 q.p.1 q.x.1) (b : f j = triple q.s.2 q.p.2 q.x.2) :
    ∃ n, parallel f n = q := by
  obtain ⟨n, h⟩ := TreeOrder.covers (cell i j)
  refine ⟨n, ?_⟩
  rw [parallel, h]
  change together (unpack (f i)) (unpack (f j)) = q
  rw [a, b]
  rfl

theorem product_upper : Feasible D 3 := by
  obtain ⟨w⟩ := requests
  obtain ⟨a, b, left, nextL, fresh⟩ := driver w .fst
  obtain ⟨c, d, right, nextR, _⟩ := driver w .snd
  refine three (raw := parallel w.raw) (good := parallel w.good)
    (a := fun i => (a i, c i)) (b := fun i => (b i, d i))
    (fun i => both (left i) (right i)) (fun i => both (nextL i) (nextR i))
    (fun _ _ eq => fresh (congrArg Prod.fst eq)) ?_ ?_ ?_
  · intro q
    obtain ⟨_, l⟩ := w.expose q.s.1 q.p.1 q.x.1
    obtain ⟨_, r⟩ := w.expose q.s.2 q.p.2 q.x.2
    exact select l r
  · intro n
    obtain ⟨y, t, l⟩ := safe w (l (enum n))
    obtain ⟨v, u, r⟩ := safe w (r (enum n))
    exact ⟨(y, v), (t, u), l, r⟩
  · intro s p x y t hit
    obtain ⟨_, l⟩ := w.cover _ _ _ _ _ hit.1
    obtain ⟨_, r⟩ := w.cover _ _ _ _ _ hit.2
    exact select (q := ⟨s, p, x⟩) l r

end HarnessLisp.Width
