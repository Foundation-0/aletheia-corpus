import HarnessLisp.RelayLift
import HarnessLisp.SerialCode

/-! Recover stateful completeness before applying any classification
    theorem. The only operations postulated on codes are the separate
    computable transformations for fixed suffixes. -/
namespace HarnessLisp.Relay
open Unmarked Recovery DataFlow RichTree RichTree.X

variable {M N : System}

theorem software_of_strong (a : DataModel.Format M) (e : DataInternal.Computed a.run)
    (h : Nonempty M.Strong) : Software M :=
  ⟨a, e, SerialCode.post (SerialCode.of_strong a e h)⟩

private theorem transport (f : Iso M N) (sw : Software N) : Software M := by
  obtain ⟨a, h⟩ := sw
  exact ⟨DataModel.pull f a, (DataModel.pull_run f a).symm ▸ h⟩

theorem software_iff (f : Iso M N) : Software M ↔ Software N :=
  ⟨transport ⟨f.invHom, f.toHom, f.rightX, f.leftX, f.rightS, f.leftS⟩, transport f⟩

private theorem serial (a : DataModel.Format M) (h : Post a.run) : M.Closed := by
  intro p q
  obtain ⟨f, _, rule⟩ := h (a.val q)
  refine ⟨a.obj (f (a.val p)), fun s x z v => ?_⟩
  have law := rule (a.val p) (a.put s) (a.val x) (a.val z) (a.put v)
  simp only [DataModel.Format.run, a.obj_val, a.get_put] at law
  rw [law]
  constructor
  · rintro ⟨y, t, left, right⟩
    exact ⟨_, _, left, right⟩
  · rintro ⟨y, t, left, right⟩
    exact ⟨a.val y, a.put t, by simpa only [a.obj_val, a.get_put] using left,
      by simpa only [a.obj_val, a.get_put] using right⟩

/-- Recover every stateful transformation and a uniform code supplier.
    No computability of the reading or of the route choices is assumed. -/
theorem acceptable (a : DataModel.Format M) (e : DataInternal.Computed a.run)
    (c : Post a.run) (one : Feasible M 1) : DataCriterion.Acceptable a.run := by
  obtain ⟨d, h, routes⟩ := one
  exact SerialCode.acceptable e (lift_full a e (serial a c) h routes) c

theorem complete (sw : Software M) (one : Feasible M 1) : UniversalHarness.Complete M := by
  obtain ⟨a, e, c⟩ := sw
  have acc := acceptable a e c one
  refine ⟨a, e, ?_, DataInternal.binds acc⟩
  intro b p
  obtain ⟨q, rule⟩ := DataInternal.full acc.2 _
    (.comp (.total (.pair (.lit p) .copy)) (.base b))
  exact ⟨q, fun s x y t => by simp only [rule, exists_eq_left', Flow.Executes]⟩

/-- Direct corollary in the previous comparison class, with an
    effective presentation but no assumption of stateful completeness. -/
theorem of_candidate (h : Width.Candidate M) (a : DataModel.Format M)
    (e : DataInternal.Computed a.run) {d} (read : Reads M d) (r : Routes M d 1) :
    UniversalHarness.Complete M :=
  complete (software_of_strong a e h.2.2) ⟨_, read, r⟩

/-- A stateful code supplier can construct each fixed postcomposition.
    Reject a malformed first reply before starting the second call. -/
private theorem post_of_universal {R : Run} (e : DataInternal.Computed R)
    (u : DataCriterion.Universal R) : Post R := by
  obtain ⟨b, law⟩ := e
  obtain ⟨make, tm, compile⟩ := u
  intro q
  have route := Total.pair (.lit q) (.pair .snd .fst)
  have second := Program.branch .copy (.base .stop) (.comp (.total route) (.base b))
  obtain ⟨key, step⟩ := compile _ (.comp (.base b) second)
  refine ⟨_, (Total.pair (.lit key) .copy).comp tm, fun p s x z v => ?_⟩
  rw [step]
  constructor
  · rintro ⟨w, left, right⟩
    cases w with
    | nil => rw [if_pos rfl] at right; cases right
    | cell y t =>
      rw [if_neg (by intro h; cases h)] at right
      obtain ⟨_, rfl, hit⟩ := right
      exact ⟨y, t, (law ..).mpr left, (law ..).mpr hit⟩
  · rintro ⟨y, t, left, right⟩
    refine ⟨cell y t, (law ..).mp left, ?_⟩
    rw [if_neg (by intro h; cases h)]
    exact ⟨_, rfl, (law ..).mp right⟩

/-- Conversely, after deriving a stateful supplier, the numbering of
    values itself works as a reading. This uses no isomorphism theorem. -/
theorem of_acceptable (a : DataModel.Format M) (e : DataInternal.Computed a.run)
    (acc : DataCriterion.Acceptable a.run) : Software M ∧ Feasible M 1 := by
  have full := DataInternal.full acc.2
  refine ⟨⟨a, e, post_of_universal e acc.2⟩, a.val, ⟨fun z => ⟨a.obj z, a.val_obj z⟩, ?_⟩, ?_⟩
  · intro b
    obtain ⟨p, run⟩ := full _ (.pair (.comp (.total .snd) (.base b)) (.total .fst))
    refine ⟨a.obj p, fun s x z => ⟨?_, ?_⟩⟩
    · intro hit
      have call := (run (a.put s) (a.val x) z (a.put s)).mpr
        ⟨z, a.put s, ⟨_, rfl, hit⟩, rfl, rfl⟩
      exact ⟨a.obj z, s, by simpa only [DataModel.Format.run, a.get_put, a.obj_val] using call,
        a.val_obj z⟩
    · rintro ⟨y, t, call, rfl⟩
      obtain ⟨_, _, ⟨_, rfl, hit⟩, _, eq⟩ :=
        (run (a.put s) (a.val x) (a.val y) (a.put t)).mp
          (by simpa only [DataModel.Format.run, a.get_put, a.obj_val] using call)
      cases eq
      exact hit
  · obtain ⟨p, put⟩ := full _ (.total (.pair .copy (.lit nil)))
    obtain ⟨q, get⟩ := full _ (.total (.pair (.comp .snd .snd) (.comp .snd .fst)))
    refine ⟨fun _ => a.obj p, fun _ => a.obj q, fun s x =>
      ⟨0, a.obj (cell (a.put s) (a.val x)), a.get nil, ?_, ?_⟩⟩
    · have call := (put (a.put s) (a.val x) (cell (a.put s) (a.val x)) nil).mpr rfl
      simpa only [DataModel.Format.run, a.get_put, a.obj_val] using call
    · intro u z same
      have call := (get (a.put u) (a.val z) (a.val x) (a.put s)).mpr (by
        rw [same, a.val_obj]; rfl)
      simpa only [DataModel.Format.run, a.get_put, a.obj_val] using call

end HarnessLisp.Relay
