import HarnessLisp.Pairing
import HarnessLisp.State

/-! A simultaneous renaming of a flattened evaluator can change the final
    snapshot. This concerns a particular witness, even when both decoded
    machines are complete and some other witness works. -/
namespace HarnessLisp.Flattening
open DataFlow DataCriterion RichTree RichTree.X Unmarked Recovery

/-- Transpose two codes, leaving every other code unchanged. -/
def swap {α : Type} [DecidableEq α] (a b x : α) :=
  if x = a then b else if x = b then a else x

theorem twice {α : Type} [DecidableEq α] (a b x : α) :
    swap a b (swap a b x) = x := by
  by_cases xa : x = a
  · subst x
    by_cases h : b = a <;> simp [swap, h]
  · by_cases xb : x = b
    · subst x
      simp [swap, xa]
    · simp [swap, xa, xb]

private theorem total_swap (a b : X) : Total (swap a b) :=
  .test .copy (.lit a) (.lit b) (.test .copy (.lit b) (.lit a) .copy)

/-- The induced permutation of pairs only needs the two decoded constants. -/
def move (e : Pairing) (a b : X) := swap (e.decode a) (e.decode b)

private theorem undo (e : Pairing) (a b : X) (z : X × X) :
    move e a b (move e a b z) = z := twice ..

private theorem decode_swap (e : Pairing) (a b x : X) :
    e.decode (swap a b x) = move e a b (e.decode x) := by
  have inj (u v : X) : e.decode u = e.decode v ↔ u = v :=
    ⟨fun h => by simpa only [e.right] using congrArg e.encode h, congrArg e.decode⟩
  simp only [move, swap, inj]
  split <;> first | rfl | split <;> rfl

/-- Forget the separation between values and states at the interface. -/
def flat (i o : Pairing) (R : Run) (p z w : X) : Prop :=
  R (i.decode z).1 p (i.decode z).2 (o.decode w).1 (o.decode w).2

/-- Decode the conjugated graph. The initial state stays empty. -/
def machine (i o : Pairing) (a b : X) : System where
  X := X
  S := X
  start := nil
  run s p x y t :=
    let u := move i a b (s, x)
    let v := move o a b (y, t)
    T.run u.1 (swap (α := X) a b p) u.2 v.1 v.2
  det := by
    intro s p x y t z w h k
    obtain ⟨h₁, h₂⟩ := T.det h k
    have same : move o a b (y,t) = move o a b (z,w) := Prod.ext h₁ h₂
    apply Prod.mk.inj
    simpa only [undo] using congrArg (move o a b) same

/-- One total involution acts simultaneously on all three flat positions.
    The biconditional also accounts for missing results. -/
theorem simultaneous (i o : Pairing) (a b : X) :
    Total (swap a b) ∧ (∀ x, swap a b (swap a b x) = x) ∧
    ∀ p z w, flat i o T.run p z w ↔
      flat i o (machine i o a b).run (swap a b p) (swap a b z) (swap a b w) := by
  refine ⟨total_swap .., twice a b, ?_⟩
  intro p z w
  simp only [flat, machine, decode_swap, Prod.eta, undo, twice, T]

private def tree (z : X × X) := cell z.1 z.2

private theorem on_pairs (e : Pairing) (a b : X) (z : X × X) :
    swap (tree (e.decode a)) (tree (e.decode b)) (tree z) = tree (move e a b z) := by
  have inj (u v : X × X) : tree u = tree v ↔ u = v :=
    ⟨fun h => Prod.ext (X.cell.inj h).1 (X.cell.inj h).2, congrArg tree⟩
  simp only [move, swap, inj]
  split <;> first | rfl | split <;> rfl

private theorem swap_eq (a b u v : X) : swap a b u = v ↔ u = swap a b v :=
  ⟨fun h => (twice a b u).symm.trans (congrArg (swap a b) h),
    fun h => (congrArg (swap a b) h).trans (twice a b v)⟩

/-- Precompose the parameter and input, then postcompose the output.
    Swapping two nonempty trees leaves a malformed empty result empty. -/
private theorem transform (i o : Pairing) (a b : X) {g : X → X} (hg : Total g)
    {F : X → X → Prop} (hf : Program F) :
    ∃ G, Program G ∧ ∀ p u v, G (cell p (tree u)) (tree v) ↔
      F (cell (g p) (tree (move i a b u))) (tree (move o a b v)) := by
  have input := total_swap (tree (i.decode a)) (tree (i.decode b))
  have output := total_swap (tree (o.decode a)) (tree (o.decode b))
  have prep := Total.pair (Total.fst.comp hg) (Total.snd.comp input)
  refine ⟨_, .comp (.comp (.total prep) hf) (.total output), ?_⟩
  intro p u v
  simp only [l, r, exists_eq_left', swap_eq, exists_eq_right, on_pairs]

/-- The pairings need not be computable. Evaluation and specialization
    only use finite swaps on values and on the trees representing pairs. -/
theorem acceptable (i o : Pairing) (a b : X) :
    Acceptable (machine i o a b).run := by
  obtain ⟨⟨E, ep, ev⟩, u, ut, spec⟩ := UniversalIso.acceptable_T
  constructor
  · obtain ⟨G, gp, rule⟩ := transform i o a b (total_swap a b) ep
    refine ⟨G, gp, ?_⟩
    intro s p x y t
    exact (ev _ _ _ _ _).trans (rule p (s,x) (y,t)).symm
  · refine ⟨_, ut.comp (total_swap a b), ?_⟩
    intro F hf
    obtain ⟨G, gp, rule⟩ := transform i o a b .copy hf
    obtain ⟨k, hk⟩ := spec G gp
    refine ⟨k, ?_⟩
    intro s p x y t
    let z := move i a b (s,x)
    let w := move o a b (y,t)
    change DataMain.tree.run z.1 (swap a b (swap a b (u (cell k p)))) z.2 w.1 w.2 ↔ _
    rw [twice, hk]
    simpa only [z, w, undo, tree, Action] using rule p z w

/-- The decoded machine is complete. Some isomorphism even fixes all
    snapshots, regardless of which two codes were exchanged. -/
theorem complete (i o : Pairing) (a b : X) :
    UniversalHarness.Complete (machine i o a b) ∧
    ∃ f : Iso T (machine i o a b), ∀ s, f.toHom.state s = s := by
  let fmt : DataModel.Format (machine i o a b) :=
    ⟨id, id, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  obtain ⟨f, _, _, state⟩ := DataMain.effective_iso fmt (DataPad.pad (acceptable i o a b))
  let g : Iso T (machine i o a b) :=
    ⟨f.invHom, f.toHom, f.rightX, f.leftX, f.rightS, f.leftS⟩
  refine ⟨UniversalIso.invariant f UniversalIso.reference, g, fun s => ?_⟩
  exact (state (f.invHom.state s)).symm.trans (f.rightS s)

/-- The image of a constant program changes its final snapshot on every
    call, independently of the permutation of the input pairs. -/
theorem constant_output (i o : Pairing) (y t : X) :
    let a := o.encode (y, nil)
    let b := o.encode (y, t)
    let h := swap a b
    ∃ p, (∀ s x, T.run s p x y nil) ∧
      ∀ s x, (machine i o a b).run s (h p) x y t := by
  intro a b h
  obtain ⟨p, run⟩ := State.overwrite DataMain.tree
    (UniversalIso.covers UniversalIso.acceptable_T.2) y nil
  refine ⟨p, run, fun s x => ?_⟩
  let z := move i a b (s, x)
  change T.run z.1 (swap (α := X) a b (swap a b p)) z.2
    (move o a b (y,t)).1 (move o a b (y,t)).2
  have out : move o a b (y,t) = (y,nil) := by
    by_cases ht : t = nil <;> simp [move, a, b, o.left, swap, ht]
  rw [twice, out]
  exact run _ _

/-- No initial-state-preserving homomorphism can use the chosen code map. -/
theorem obstruction (i o : Pairing) (y t : X) (ht : t ≠ nil) :
    let a := o.encode (y, nil)
    let b := o.encode (y, t)
    ∀ f : Hom T (machine i o a b), f.code ≠ swap a b := by
  intro a b f same
  obtain ⟨p, run, changed⟩ := constant_output i o y t
  have sent := f.run (run nil nil)
  have initial : f.state nil = nil := f.start
  change (machine i o a b).run (f.state nil) (f.code p) (f.code nil) (f.code y) (f.state nil) at sent
  rw [initial, same] at sent
  exact ht ((machine i o a b).det (changed _ _) sent).2

/-- For any fixed input and output pairings, the flattened call graphs
    admit a computable simultaneous renaming that cannot be the value
    component of any isomorphism between the two complete machines. -/
theorem counterexample (i o : Pairing) (y t : X) (ht : t ≠ nil) :
    let a := o.encode (y, nil)
    let b := o.encode (y, t)
    let H := machine i o a b
    let h := swap a b
    UniversalHarness.Complete T ∧ UniversalHarness.Complete H ∧
    Total h ∧ (∀ x, h (h x) = x) ∧
    (∀ p z w, flat i o T.run p z w ↔ flat i o H.run (h p) (h z) (h w)) ∧
    (∃ f : Iso T H, ∀ s, f.toHom.state s = s) ∧
    (∀ f : Iso T H, f.toHom.code ≠ h) := by
  intro a b H h
  obtain ⟨total, inv, graph⟩ := simultaneous i o a b
  obtain ⟨good, iso⟩ := complete i o a b
  exact ⟨UniversalIso.reference, good, total, inv, graph, iso,
    fun f => obstruction i o y t ht f.toHom⟩

end HarnessLisp.Flattening
