import HarnessLisp.PartialLoop
import HarnessLisp.TreeOrder

/-! Recover pairs from any total encoding injective on pairs. There
    need be no membership test for its range. -/
namespace HarnessLisp.Relay
open DataFlow RichTree RichTree.X TreeOrder

private def tick (e : X → X) (z : X) :=
  if e (next (r z)) = l z then cell nil (next (r z))
  else cell (cell nil nil) (cell (l z) (next (r z)))

private def Seek (e : X → X) := Iterate (fun z w => tick e z = w)

variable {e : X → X}

private theorem found {x y} (h : Seek e x y) :
    ∃ a b, y = cell a b ∧ e y = l x := by
  induction h with
  | @done z y hit =>
    unfold tick at hit
    split at hit
    · rename_i eq
      cases hit
      obtain ⟨a, b, w⟩ := next_cell (r z)
      exact ⟨a, b, w, eq⟩
    · cases hit
  | more hit _ ih =>
    unfold tick at hit
    split at hit
    · cases hit
    · cases hit
      exact ih

private theorem reaches (q : X) (i n : Nat) (eq : e (next (enum (i+n))) = q) :
    ∃ y, Seek e (cell q (enum i)) y := by
  induction n generalizing i with
  | zero => exact ⟨_, .done (y := next (enum i)) (if_pos eq)⟩
  | succ n ih =>
    by_cases hit : e (next (enum i)) = q
    · exact ⟨_, .done (y := next (enum i)) (if_pos hit)⟩
    obtain ⟨y, rest⟩ := ih (i+1) (by rwa [show i+1+n = i+n.succ by omega])
    exact ⟨_, .more (a := nil) (b := nil) (if_neg hit) rest⟩

/-- The search starts at the first nonempty tree. A collision at the
    empty tree has no effect on the result. -/
theorem inverse_pairs (t : Total e)
    (inj : ∀ a b x y, e (cell a b) = e (cell x y) → cell a b = cell x y) :
    ∃ G, Program G ∧ ∀ x y z, G (e (cell x y)) z ↔ z = cell x y := by
  have forward := Total.snd.comp step
  have ok : Total (tick e) := .test (.comp forward t) .fst (.pair (.lit nil) forward)
    (.pair (.lit (cell nil nil)) (.pair .fst forward))
  have scan := Program.comp (.total (.pair .copy (.lit nil))) (Program.total ok).iterate
  refine ⟨_, scan, fun x y z => ?_⟩
  simp only [exists_eq_left']
  have sound {v} (h : Seek e (cell (e (cell x y)) nil) v) : v = cell x y := by
    obtain ⟨a, b, rfl, eq⟩ := found h
    exact inj _ _ _ _ eq
  refine ⟨sound, ?_⟩
  rintro rfl
  obtain ⟨n, w⟩ := covers (prev (cell x y))
  obtain ⟨v, h⟩ := reaches (e := e) (e (cell x y)) 0 n
    (by rw [Nat.zero_add, w, next_prev _ (by intro h; cases h)])
  exact (sound h) ▸ h

end HarnessLisp.Relay
