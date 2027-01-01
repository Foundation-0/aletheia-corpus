import HarnessLisp.UnaryMatch
import HarnessLisp.Flattening

/-! A divergent program can be held fixed while moving any specified
    other value. The matching uses a modified translation for arguments
    and results. Swapping the corresponding two empty program rows at
    the end makes the same translation work in all three positions. -/
namespace HarnessLisp.Unary
open DataFlow DataRoute RichTree RichTree.X
open Flattening (swap)

private def forward (B : Field) (d k x : X) :=
  swap d (go B B k d) (go B B k x)

private def reverse (B : Field) (d k x : X) :=
  back B B k (swap d (go B B k d) x)

private theorem forward_total (B : Field) (d : X) : Uniform (forward B d) := by
  have m := (Total.pair .fst (.lit d)).comp (uniform_go B B)
  have g := uniform_go B B
  exact .test g (.lit d) m (.test g m (.lit d) g)

private theorem reverse_total (B : Field) (d : X) : Uniform (reverse B d) := by
  have m := (Total.pair .fst (.lit d)).comp (uniform_go B B)
  have t := Total.test .snd (.lit d) m (.test .snd m (.lit d) .snd)
  exact (Total.pair .fst t).comp (uniform_back B B)

private theorem left_inverse (B : Field) (d k x : X) :
    reverse B d k (forward B d k x) = x := by
  simp only [forward, reverse, Flattening.twice, DataRoute.left]

private theorem right_inverse (B : Field) (d k x : X) :
    forward B d k (reverse B d k x) = x := by
  simp only [forward, reverse, DataRoute.right, Flattening.twice]

private theorem avoids (A : Field) (d w k : X) :
    let B := salted A (cell d w)
    go B B k d ≠ w := by
  intro B h
  rcases edge B B k d with f | g
  · have m := salt_size A (cell d w) (r k) (cell k d)
    rw [show B.pack (r k) (cell k d) = w from f.symm.trans h] at m
    simp only [X.cell.sizeOf_spec] at m
    omega
  · rw [h] at g
    have m := salt_size A (cell d w) (l k) (cell k w)
    rw [show B.pack (l k) (cell k w) = d from g.symm] at m
    simp only [X.cell.sizeOf_spec] at m
    omega

private theorem moved (B : Field) (d w k : X) (ne : w ≠ d) (large : go B B k d ≠ w) :
    forward B d k w ≠ w := by
  unfold forward swap
  split
  · exact large
  split
  · exact ne.symm
  intro h
  rcases edge B B k w with f | g
  · exact (Nat.ne_of_lt (larger B (r k) k w)) (congrArg sizeOf (h.symm.trans f))
  · rw [h] at g
    exact (Nat.ne_of_lt (larger B (l k) k w)) (congrArg sizeOf g)

private theorem swap_empty {U : Graph} {d b x y : X}
    (hd : ¬ U d x y) (hb : ¬ U b x y) (p : X) :
    U p x y ↔ U (swap d b p) x y := by
  unfold swap
  split
  · subst p
    exact iff_of_false hd hb
  split
  · subst p
    exact iff_of_false hb hd
  exact Iff.rfl

/-- The only value fixed by every computable automorphism fixing a
    divergent program is that program itself. -/
theorem move_other {U : Graph} (e : Effective U) {A : Field} (a : Hosts U A)
    (d w : X) (hd : ∀ x y, ¬ U d x y) (ne : w ≠ d) :
    ∃ h : Renaming U U, h.code d = d ∧ h.code w ≠ w := by
  let B := salted A (cell d w)
  have b := hosts_salted a (cell d w)
  obtain ⟨k, law⟩ := twisted e e b b (forward_total B d) (reverse_total B d)
    (left_inverse B d) (right_inverse B d)
  have empty (x y : X) : ¬ U (go B B k d) (forward B d k x) (forward B d k y) :=
    fun h => hd x y ((law d x y).mpr h)
  have calls (p x y : X) :
      U p x y ↔ U (forward B d k p) (forward B d k x) (forward B d k y) := by
    exact (law p x y).trans (swap_empty (hd _ _) (empty x y) _)
  refine ⟨⟨forward B d k, reverse B d k, DataIso.fixed (forward_total B d) k,
    DataIso.fixed (reverse_total B d) k, left_inverse B d k, right_inverse B d k, calls⟩,
    ?_, moved B d w k ne (avoids A d w k)⟩
  change forward B d k d = d
  by_cases eq : go B B k d = d <;> simp [forward, swap, eq]

end HarnessLisp.Unary
