import HarnessLisp.Unary
import HarnessLisp.Flattening

/-! Separate program, argument and result encodings. The ranges of the
    two tuple maps need not exhaust the unary carrier. -/
namespace HarnessLisp.Unary
open DataFlow DataCriterion RichTree RichTree.X

/-- A change of program numbering and two tuple encodings. The graph
    condition only speaks about calls on represented tuples. -/
structure Coding (R : Run) (U : Graph) where
  code : X → X
  read : X → X
  left : ∀ x, read (code x) = x
  right : ∀ z, code (read z) = z
  input : X → X → X
  output : X → X → X
  calls : ∀ s p x y t, R s p x y t ↔ U (code p) (input s x) (output y t)

def paired (R : Run) (i o : Flattening.Pairing) : Coding R (Flattening.flat i o R) where
  code := id
  read := id
  left _ := rfl
  right _ := rfl
  input s x := i.encode (s, x)
  output y t := o.encode (y, t)
  calls s p x y t := by simp only [Flattening.flat, i.left, o.left, id]

variable {R S : Run} {U V : Graph}

def Coding.slice (a : Coding R U) (s z : X) := a.input s (a.read z)

/-- Use the unary witness directly, changing only the two numberings. -/
def value (a : Coding R U) (b : Coding S V) (h : Renaming U V) (x : X) :=
  b.read (h.code (a.code x))

/-- Just the forward implication on successful calls. -/
def Transports (R S : Run) (f g : X → X) : Prop :=
  ∀ s p x y t, R s p x y t → S (g s) (f p) (f x) (f y) (g t)

/-- Probe one argument with a program defined on exactly that argument.
    Transport can only send it to the corresponding input slice. -/
theorem intertwines (u : Godel U) (a : Coding R U) (b : Coding S V)
    (h : Renaming U V) {g : X → X} (hr : Transports R S (value a b h) g) (s z : X) :
    h.code (a.slice s z) = b.slice (g s) (h.code z) := by
  have test := Total.test .snd (.lit (a.slice s z)) (.lit nil) (.lit (cell nil nil))
  obtain ⟨c, _, hc⟩ := u.2 _ (.branch test (.total (.lit (a.output nil nil))) (.base .stop))
  let p := c nil
  have old : R s (a.read p) (a.read z) nil nil := by
    apply (a.calls ..).mpr
    rw [a.right]
    apply (hc nil _ _).mpr
    simp only [r, Coding.slice, if_true]
  have sent := (b.calls ..).mp (hr _ _ _ _ _ old)
  simp only [value, a.right, b.right] at sent
  let x := b.slice (g s) (h.code z)
  let y := b.output (value a b h nil) (g nil)
  have hit : U p (h.undo x) (h.undo y) := by
    apply (h.calls ..).mpr
    rw [h.right, h.right]
    exact sent
  have res := (hc nil _ _).mp hit
  by_cases e : h.undo x = a.slice s z
  · exact (congrArg h.code e.symm).trans (h.right x)
  · simp only [r, e, if_false, reduceCtorEq] at res
    cases res

/-- A single state read suffices to distinguish the input slices. -/
theorem reads_state (r : Acceptable R) : ∃ p, ∀ s x, R s p x s nil := by
  obtain ⟨u, _, spec⟩ := r.2
  obtain ⟨k, hk⟩ := spec _ (.total (.pair (Total.snd.comp .fst) (.lit nil)))
  exact ⟨u (cell k nil), fun s x => (hk s nil x s nil).mpr rfl⟩

theorem state_injective (r : Acceptable R) (q : Acceptable S)
    (a : Coding R U) (b : Coding S V) (h : Renaming U V) {g : X → X}
    (hr : Transports R S (value a b h) g) {s t : X} (eq : g s = g t) : s = t := by
  obtain ⟨p, read⟩ := reads_state r
  have hs := hr _ _ _ _ _ (read s nil)
  rw [eq] at hs
  have same := DataFresh.deterministic q.1 hs (hr _ _ _ _ _ (read t nil))
  simpa only [value, b.right, h.left, a.left] using
    congrArg (fun x => a.read (h.undo (b.code x))) same

end HarnessLisp.Unary
