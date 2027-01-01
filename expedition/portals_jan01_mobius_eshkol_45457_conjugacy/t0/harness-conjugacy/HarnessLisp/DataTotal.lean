import HarnessLisp.DataRoute

/-! The routing bijections are total computations on serialized
    data, uniformly in the as yet unknown header pair. -/
namespace HarnessLisp.DataRoute
open DataFlow RichTree RichTree.X
variable (A B : Field)

def tick (z : X) :=
  let d := l z
  let a := r z
  if G A d (prev A a) = a then
    if F B d (parent A B a) = prev A a then
      cell no (cell d (parent A B a))
    else cell nil no
  else cell nil yes

theorem trace_mark (d a : X) :
    Trace (tick A B) (cell d a) (mark A B d a) := by
  generalize eq : sizeOf a = n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih =>
    subst n
    rw [mark]
    split
    · rename_i g
      split
      · rename_i f
        refine .more (a := nil) (b := nil) ?_ (ih _ (decreases A B g f) _ rfl)
        change tick A B (cell d a) = cell no _
        simp only [tick,l,r,g,f,↓reduceIte]
      · rename_i f
        exact .done (by simp only [tick,l,r,g,f,↓reduceIte])
    · rename_i g
      exact .done (by simp only [tick,l,r,g,↓reduceIte])

variable {v w : X → X}

theorem total_F (h : Total v) (k : Total w) : Total (fun x => F B (v x) (w x)) :=
  .comp (.pair (.comp h .snd) (.pair h k)) B.make

theorem total_G (h : Total v) (k : Total w) : Total (fun x => G A (v x) (w x)) :=
  .comp (.pair (.comp h .fst) (.pair h k)) A.make

theorem total_prev (h : Total v) : Total (fun x => prev A (v x)) := by
  have u := (h.comp A.get).comp .snd
  exact u

theorem total_tick : Total (tick A B) := by
  have p := total_prev A .snd
  have q : Total (fun z => parent A B (r z)) := total_prev B p
  exact .test (total_G A .fst p) .snd
    (.test (total_F B .fst q) p (.pair (.lit no) (.pair .fst q)) (.lit (cell nil no)))
    (.lit (cell nil yes))

theorem total_mark : Total (fun z => mark A B (l z) (r z)) := by
  apply Total.loop (total_tick A B)
  intro z
  cases z with
  | cell d a => exact trace_mark A B d a
  | nil =>
    have t := trace_mark A B nil nil
    cases t with
    | done h => exact .done h
    | more h rest => exact .more h rest

def Uniform (f : X → X → X) := Total (fun z => f (l z) (r z))

theorem uniform_go : Uniform (go A B) :=
  .test (total_mark A B) (.lit yes) (total_F B .fst .snd) (total_prev A .snd)

theorem uniform_back : Uniform (back A B) :=
  .test (.comp (.pair .fst (total_G A .fst .snd)) (total_mark A B))
    (.lit yes) (total_prev B .snd) (total_G A .fst .snd)

end HarnessLisp.DataRoute
