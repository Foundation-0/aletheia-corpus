import HarnessLisp.UnaryProtocolRows
import HarnessLisp.UnaryStreamIso

/-! An exact finite protocol presentation for a single machine.
    Construction of the unary evaluator precedes any comparison of
    machines and requires no isomorphism theorem. -/
namespace HarnessLisp.Unary.Protocol
open DataFlow DataCriterion RichTree RichTree.X Unmarked Recovery

variable {R S : Run} {U V : Graph}

/-- The first reply and the reserved rows together recover exactly
    the original operational graph on the given numberings. -/
theorem presentation (r : Acceptable R) : ∃ U, Godel U ∧ run U = R :=
  Reserve.represent r family_effective (emits r.1)

/-- For any two serialized evaluators, every simultaneous renaming of
    their presentations transports all calls, including divergence. -/
theorem reduction (vs : Theorem30) (r : Acceptable R) (q : Acceptable S) :
    ∃ U V, Godel U ∧ Godel V ∧ Nonempty (Renaming U V) ∧
      ∀ h : Renaming U V, ∀ s p x y t, R s p x y t ↔
        S (state h.code s) (h.code p) (h.code x) (h.code y) (state h.code t) := by
  obtain ⟨U, u, rfl⟩ := presentation r
  obtain ⟨V, v, rfl⟩ := presentation q
  exact ⟨U, V, u, v, vs.witness u v, lift_calls⟩

/-- Recover the original, unnumbered system. The isomorphism uses
    exactly the two numberings that witness completeness. -/
theorem present_system {H : System} (c : UniversalHarness.Complete H) :
    ∃ (a : DataModel.Format H) (U : Graph) (u : Godel U),
      run U = a.run ∧ ∃ f : Iso H (system u),
        f.toHom.code = a.val ∧ f.toHom.state = a.put := by
  obtain ⟨a, e, k⟩ := c
  obtain ⟨U, u, eq⟩ := presentation ((UniversalIso.conditions e).mp k)
  let b : DataModel.Format (system u) :=
    ⟨id, id, id, id, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, rfl⟩
  let m : DataIso.Match a.run b.run := {
    code := id
    undo := id
    encode := .copy
    decode := .copy
    left _ := rfl
    right _ := rfl
    calls s p x y t := by
      change a.run s p x y t ↔ run U s p x y t
      rw [eq]
  }
  exact ⟨a, U, u, eq, DataModel.toIso a b m, rfl, rfl⟩

/-- Fixed presentations suffice to transport every unary witness. -/
theorem via_presentations (a : DataIso.Match R (run U)) (b : DataIso.Match S (run V))
    (h : Renaming U V) (s p x y t : X) :
    let f := fun z => b.undo (h.code (a.code z))
    let g := state h.code
    R s p x y t ↔ S (g s) (f p) (f x) (f y) (g t) := by
  dsimp only
  rw [a.calls, b.calls, b.right, b.right, b.right]
  exact lift_calls h ..

/-- Even preassigned target evaluators work up to effective changes of
    value numbering, by applying the stream reduction on each side. -/
theorem presentations (vs : Theorem30) (r : Acceptable R) (q : Acceptable S) (u : Godel U) (v : Godel V) :
    ∃ (a : DataIso.Match R (run U)) (b : DataIso.Match S (run V)),
      ∀ h : Renaming U V, ∀ s p x y t,
        let f := fun z => b.undo (h.code (a.code z))
        let g := state h.code
        R s p x y t ↔ S (g s) (f p) (f x) (f y) (g t) := by
  obtain ⟨a⟩ := Stream.reduction vs r (acceptable u)
  obtain ⟨b⟩ := Stream.reduction vs q (acceptable v)
  exact ⟨a, b, via_presentations a b⟩

end HarnessLisp.Unary.Protocol
