import HarnessLisp.Unary
import HarnessLisp.Flattening

/-! Unary programs and stateful data transformers can share a padding
    argument. The successor operation bijects trees with nonempty trees.
    In particular the empty return of a malformed transformer must never
    be read as the first valid unary output. -/
namespace HarnessLisp.Unary
open DataFlow RichTree RichTree.X TreeOrder

private def expand (U : Graph) : Run :=
  fun s p x y t => U p (prev (cell s x)) (prev (cell y t))

private theorem expandProgram {F} (h : Program F) :
    ∃ G, Program G ∧ ∀ p s x y t, Action G p s x y t ↔
      F (cell p (prev (cell s x))) (prev (cell y t)) := by
  have prep := Total.pair .fst (.comp .snd previous)
  refine ⟨_, .comp (.comp (.total prep) h) (.total step), ?_⟩
  intro p s x y t
  have eq (z : X) : next z = cell y t ↔ z = prev (cell y t) :=
    ⟨fun e => by rw [← e, prev_next],
     fun e => by rw [e, next_prev _ (by intro h; cases h)]⟩
  simp only [Action, l, r, exists_eq_left', eq, exists_eq_right]

private theorem contractHosts {U : Graph} {A : Field} (h : DataWrap.Hosts (expand U) A) :
    Hosts U A := by
  intro F hf
  obtain ⟨G, hg, rule⟩ := expandProgram hf
  obtain ⟨k, law⟩ := h G hg
  refine ⟨k, fun p u v => ?_⟩
  obtain ⟨s, x, e⟩ := next_cell u
  obtain ⟨y, t, f⟩ := next_cell v
  simpa only [expand, ← e, ← f, prev_next] using (law s p x y t).trans (rule p s x y t)

private theorem decodeOutput : Program (fun z y => z = next y) := by
  have h := Program.branch .copy (.base .stop) (.total previous)
  suffices eq : (fun z y => if z = nil then Flow.Step .stop .stop z y else prev z = y) =
      (fun z y => z = next y) by rw [← eq]; exact h
  funext z y
  apply propext
  split
  next e =>
    obtain ⟨u, v, f⟩ := next_cell y
    rw [e, f]
    constructor <;> intro h <;> cases h
  next e =>
    exact ⟨fun h => by rw [← h, next_prev _ e], fun h => by rw [h, prev_next]⟩

/-- The predecessor of a nonempty pair, with inverse given by the
    two children of the successor. -/
def canonical : Flattening.Pairing where
  encode z := prev (cell z.1 z.2)
  decode x := (l (next x), r (next x))
  left := by
    rintro ⟨u, v⟩
    rw [next_prev _ (by intro h; cases h)]
    rfl
  right := by
    intro x
    obtain ⟨s, u, e⟩ := next_cell x
    rw [e]
    change prev (cell s u) = x
    rw [← e, prev_next]

def flatten (R : Run) := Flattening.flat canonical canonical R

private theorem expand_flatten (R : Run) : expand (flatten R) = R := by
  funext s p x y t
  have e (u v : X) := next_prev (cell u v) (by intro h; cases h)
  simp only [expand, flatten, Flattening.flat, canonical, e, l, r]

private theorem flatten_effective {R : Run} (h : DataFlow.Effective R) :
    Effective (flatten R) := by
  obtain ⟨F, hf, rule⟩ := h
  have prep := Total.pair .fst (.comp .snd step)
  refine ⟨_, .comp (.comp (.total prep) hf) decodeOutput, ?_⟩
  intro p x y
  obtain ⟨s, u, e⟩ := next_cell x
  obtain ⟨v, t, f⟩ := next_cell y
  simp only [flatten, Flattening.flat, canonical, e, f, l, r, exists_eq_left',
    exists_eq_right, rule, Action]

/-- Every padded complete relation gives a unary Gödel evaluator. -/
theorem flatten_godel {R : Run} (h : DataFlow.Complete R) : Godel (flatten R) := by
  obtain ⟨eff, A, hosts⟩ := h
  refine ⟨flatten_effective eff, ?_⟩
  have unary : Hosts (flatten R) A :=
    contractHosts (by rw [expand_flatten]; exact hosts)
  intro F hf
  obtain ⟨k, law⟩ := unary F hf
  exact ⟨_, (Total.pair (.lit k) .copy).comp A.make, law⟩

theorem inhabited : ∃ U, Godel U := ⟨_, flatten_godel DataMain.complete⟩

/-- A single compiler for the reference evaluator works for all families.
    It need not be injective. Padding the expanded machine makes the
    parameter recoverable before contracting back to unary computations. -/
theorem padding {U : Graph} (h : Godel U) : ∃ A, Hosts U A := by
  obtain ⟨⟨F, hf, eff⟩, univ⟩ := h
  obtain ⟨G, hg, rule⟩ := expandProgram hf
  have eval : DataFlow.Effective (expand U) :=
    ⟨G, hg, fun s p x y t => (eff ..).trans (rule p s x y t).symm⟩
  obtain ⟨E, he, ev⟩ := flatten_effective DataMain.effective
  obtain ⟨c, tc, comp⟩ := univ E he
  have trans (p s x y t : X) : expand U s (c p) x y t ↔ DataMain.tree.run s p x y t := by
    rw [← expand_flatten DataMain.tree.run]
    exact (comp ..).trans (ev ..).symm
  have spec : DataCriterion.Universal (expand U) := by
    refine ⟨_, DataField.field.make.comp tc, ?_⟩
    intro P hp
    obtain ⟨k, law⟩ := DataMain.universal P hp
    exact ⟨k, fun s p x y t => (trans ..).trans (law s p x y t)⟩
  obtain ⟨_, A, host⟩ := DataPad.pad ⟨eval, spec⟩
  exact ⟨A, contractHosts host⟩

end HarnessLisp.Unary
