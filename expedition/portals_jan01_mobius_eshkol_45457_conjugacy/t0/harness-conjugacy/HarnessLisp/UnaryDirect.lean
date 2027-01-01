import HarnessLisp.UnaryCentralizer
import HarnessLisp.UnaryEncoding
import HarnessLisp.UniversalIso

/-! A simultaneous unary renaming need not lift, even with separate
    encodings chosen after the two stateful machines are known. -/
namespace HarnessLisp.Unary
open DataFlow DataCriterion RichTree RichTree.X

variable {R S : Run} {U V W : Graph}

def Renaming.comp (k : Renaming V W) (h : Renaming U V) : Renaming U W where
  code x := k.code (h.code x)
  undo x := h.undo (k.undo x)
  encode := h.encode.comp k.encode
  decode := k.decode.comp h.decode
  left x := by rw [k.left, h.left]
  right y := by rw [h.right, k.right]
  calls p x y := (h.calls ..).trans (k.calls ..)

/-- If every witness intertwines the same pair of maps, the second
    map commutes with all automorphisms of the target. -/
private theorem commutes (u : Godel U) (v : Godel V) {c q : X → X}
    (all : ∀ h : Renaming U V, ∀ x, h.code (c x) = q (h.code x))
    (k : Renaming V V) (z : X) : k.code (q z) = q (k.code z) := by
  obtain ⟨h⟩ := simultaneous u v
  have e := all (k.comp h) (h.undo z)
  simpa only [Renaming.comp, all h, h.right] using e

/-- The test only constrains represented inputs. Its behavior on
    other inputs can be arbitrary. -/
private theorem state_test (q : Acceptable S) (v : Godel V) (b : Coding S V) :
    ∃ P, Semidecidable P ∧ ∀ s x, P (b.input s x) ↔ s = nil := by
  obtain ⟨p, read⟩ := reads_state q
  obtain ⟨F, hf, ev⟩ := v.1
  have probe := Program.comp (.total (.pair (.lit (b.code p)) .copy)) hf
  refine ⟨_, test_result probe (.lit (b.output nil nil)), fun s x => ?_⟩
  simp only [exists_eq_left', ← ev, ← b.calls]
  exact ⟨fun hit => DataFresh.deterministic q.1 (read s x) hit,
         fun e => by subst s; exact read nil x⟩

/-- For every pair of acceptable machines and faithful encodings as
    unary Gödel evaluators, some simultaneous renaming fails even the
    forward call law for every start-preserving choice of state map. -/
theorem no_direct_lift (r : Acceptable R) (q : Acceptable S) (u : Godel U) (v : Godel V)
    (a : Coding R U) (b : Coding S V) :
    ∃ h : Renaming U V, ¬ ∃ g : X → X, g nil = nil ∧ Transports R S (value a b h) g := by
  apply Classical.byContradiction
  intro bad
  have lifts (h : Renaming U V) : ∃ g : X → X, g nil = nil ∧ Transports R S (value a b h) g :=
    Classical.byContradiction (fun no => bad ⟨h, no⟩)
  have start (h : Renaming U V) (x : X) : h.code (a.slice nil x) = b.slice nil (h.code x) := by
    obtain ⟨g, hg, tr⟩ := lifts h
    simpa only [hg] using intertwines u a b h tr nil x
  obtain ⟨P, test, law⟩ := state_test q v b
  have dead (z : X) (hz : ∀ x y, ¬ V z x y) : P z := by
    have fixed := fixes_dead v (commutes u v start) z hz
    exact fixed ▸ (show P (b.slice nil z) from (law nil _).mpr rfl)
  let t := cell nil nil
  obtain ⟨h, hit⟩ := reach u v test dead (a.slice t nil)
  obtain ⟨g, hg, tr⟩ := lifts h
  rw [intertwines u a b h tr] at hit
  have eq := state_injective r q a b h tr (((law _ _).mp hit).trans hg.symm)
  exact (show t ≠ nil by decide) eq

/-- No choice of the two unary graphs and no pair of one-call encodings
    make every possible witness usable by changing numberings alone. -/
theorem no_direct_reduction (r : Acceptable R) (q : Acceptable S) :
    ¬ ∃ U V, Godel U ∧ Godel V ∧ ∃ (a : Coding R U) (b : Coding S V),
      ∀ h : Renaming U V, ∃ g : X → X, g nil = nil ∧ Transports R S (value a b h) g := by
  rintro ⟨_, _, u, v, a, b, lifts⟩
  obtain ⟨h, fails⟩ := no_direct_lift r q u v a b
  exact fails (lifts h)

/-- The two systems can even be identical. For arbitrary independent
    pairings, the only further premise is applicability of the unary
    theorem to the two flattened graphs. -/
theorem pair_failure (r : Acceptable R) (q : Acceptable S) (i o j w : Flattening.Pairing)
    (u : Godel (Flattening.flat i o R)) (v : Godel (Flattening.flat j w S)) :
    ∃ h : Renaming (Flattening.flat i o R) (Flattening.flat j w S),
      ¬ ∃ g : X → X, g nil = nil ∧ Transports R S h.code g :=
  no_direct_lift r q u v (paired R i o) (paired S j w)

/-- Concrete nonvacuity for every pair of acceptable evaluators. The
    stateful theorem holds and the canonical unary encoding admits
    a witness that fails to lift. -/
theorem canonical_failure (r : Acceptable R) (q : Acceptable S) :
    Nonempty (DataIso.Match R S) ∧ Godel (flatten R) ∧ Godel (flatten S) ∧
      ∃ h : Renaming (flatten R) (flatten S),
        ¬ ∃ g : X → X, g nil = nil ∧ Transports R S h.code g := by
  have u := flatten_godel (DataPad.pad r)
  have v := flatten_godel (DataPad.pad q)
  exact ⟨DataIso.unique (DataPad.pad r) (DataPad.pad q), u, v,
         pair_failure r q canonical canonical canonical canonical u v⟩

open Unmarked Recovery DataInternal UniversalHarness

/-- Apply the obstruction to the original systems and the numberings
    witnessing their completeness. No homomorphism can use this value map. -/
theorem system_failure {H K : System} (A : DataModel.Format H) (B : DataModel.Format K)
    (r : Computed A.run ∧ Covers A.run ∧ Binds A.run)
    (q : Computed B.run ∧ Covers B.run ∧ Binds B.run)
    (u : Godel U) (v : Godel V) (a : Coding A.run U) (b : Coding B.run V) :
    Nonempty (Iso H K) ∧ ∃ h : Renaming U V,
      ∀ f : Hom H K, f.code ≠ fun x => B.obj (value a b h (A.val x)) := by
  obtain ⟨h, fails⟩ := no_direct_lift ((UniversalIso.conditions r.1).mp r.2)
    ((UniversalIso.conditions q.1).mp q.2) u v a b
  refine ⟨UniversalIso.categorical ⟨A, r⟩ ⟨B, q⟩, h, ?_⟩
  intro f eq
  apply fails
  refine ⟨fun s => B.put (f.state (A.get s)), ?_, ?_⟩
  · have e : A.get nil = H.start := A.empty ▸ A.get_put H.start
    simp only [e, f.start, B.empty]
  · intro s p x y t call
    have sent := f.run (show H.run (A.get s) (A.obj p) (A.obj x) (A.obj y) (A.get t) from call)
    simpa only [DataModel.Format.run, B.get_put, eq, A.val_obj] using sent

end HarnessLisp.Unary
