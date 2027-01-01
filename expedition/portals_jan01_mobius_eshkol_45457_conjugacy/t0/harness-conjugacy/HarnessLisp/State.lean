import HarnessLisp.UniversalIso

/-! A consequence of coverage alone. An invariant of all successful calls
    cannot protect a proper, nonempty subset of the modeled snapshots. -/
namespace HarnessLisp.State
open RichTree RichTree.X Unmarked UniversalHarness

variable {H : System}

theorem overwrite (a : DataModel.Format H) (cov : Covers a.run) (y : H.X) (t : H.S) :
    ∃ p, ∀ s x, H.run s p x y t := by
  obtain ⟨p, h⟩ := cov (.lit (cell (a.val y) (a.put t))) nil
  refine ⟨a.obj p, fun s x => ?_⟩
  have run := (h (a.put s) (a.val x) (a.val y) (a.put t)).mpr .lit
  simpa only [DataModel.Format.run, a.get_put, a.obj_val] using run

theorem reachable (h : Complete H) (t : H.S) : H.Reachable t := by
  obtain ⟨a, _, c, _⟩ := h
  obtain ⟨p, run⟩ := overwrite a c (a.obj nil) t
  intro P start step
  exact step start (run H.start p)

theorem invariant (h : Complete H) (P : H.S → Prop)
    (preserve : ∀ {s p x y t}, H.run s p x y t → P s → P t) (s t : H.S) :
    P s ↔ P t := by
  obtain ⟨a, _, c, _⟩ := h
  obtain ⟨p, f⟩ := overwrite a c (a.obj nil) t
  obtain ⟨q, g⟩ := overwrite a c (a.obj nil) s
  exact ⟨preserve (f s p), preserve (g t q)⟩

end HarnessLisp.State
