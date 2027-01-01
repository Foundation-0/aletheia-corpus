import HarnessLisp.DataInternal
import HarnessLisp.RelayData
import HarnessLisp.RelaySearch
import HarnessLisp.RelayRead

/-! A single recovery route turns a computation on readable data into
    a transformation of the entire configuration. Its encoding may
    miss arbitrarily many data and have an undecidable range. -/
namespace HarnessLisp.Relay
open Unmarked DataFlow RichTree RichTree.X

variable {M : System} {d : M.X → X} {a : DataModel.Format M}

private structure Channel (a : DataModel.Format M) (d : M.X → X) where
  p : M.X
  q : M.X
  code : X → X
  total : Total code
  send : ∀ s x, ∃ y t, M.run (a.get s) p (a.obj x) y t ∧ d y = code (cell s x)
  recv : ∀ s x u z, d z = code (cell s x) → M.run u q z (a.obj x) (a.get s)

private theorem channel (e : DataInternal.Computed a.run)
    (td : Total (fun z => d (a.obj z))) (routes : Routes M d 1) :
    Nonempty (Channel a d) := by
  obtain ⟨send, recv, hit⟩ := routes
  obtain ⟨b, eval⟩ := e
  have fixed (s x : X) :
      ∃ y t, a.run s (a.val (send 0)) x y t ∧
        ∀ u z, d z = d (a.obj y) → M.run u (recv 0) z (a.obj x) (a.get s) := by
    obtain ⟨i, y, t, call, back⟩ := hit (a.get s) (a.obj x)
    have unique : i = 0 := by omega
    subst i
    refine ⟨a.val y, a.put t, ?_, ?_⟩
    · simpa only [DataModel.Format.run, a.obj_val, a.get_put] using call
    · rwa [a.obj_val]
  let y z := (fixed (l z) (r z)).choose
  let t z := (fixed (l z) (r z)).choose_spec.choose
  have get : Total (fun z => cell (y z) (t z)) :=
    .circuit b (.pair (.lit (a.val (send 0))) (.pair .fst .snd))
      (fun z => (eval ..).mp (fixed (l z) (r z)).choose_spec.choose_spec.1)
  refine ⟨⟨send 0, recv 0, _, (get.comp .fst).comp td, fun s x => ?_, fun s x =>
    (fixed s x).choose_spec.choose_spec.2⟩⟩
  have unnumber {v w} (run : a.run s (a.val (send 0)) x v w) :
      M.run (a.get s) (send 0) (a.obj x) (a.obj v) (a.get w) := by
    simpa only [DataModel.Format.run, a.obj_val] using run
  exact ⟨_, _, unnumber (fixed s x).choose_spec.choose_spec.1, rfl⟩

private theorem Channel.inj (b : Channel a d) (s x t y)
    (eq : b.code (cell s x) = b.code (cell t y)) : cell s x = cell t y := by
  obtain ⟨z, _, _, h⟩ := b.send s x
  obtain ⟨arg, state⟩ := M.det (b.recv s x M.start z h) (b.recv t y M.start z (h.trans eq))
  have hx := congrArg a.val arg
  have hs := congrArg a.put state
  rw [a.val_obj, a.val_obj] at hx
  rw [a.put_get, a.put_get] at hs
  rw [hx, hs]

/-- Reject malformed outputs before swapping the two components. -/
private theorem encode_result (b : Channel a d) :
    ∃ H, Program H ∧ ∀ z v, H z v ↔ ∃ y t, z = cell y t ∧ b.code (cell t y) = v := by
  have swap := (Total.pair .snd .fst).comp b.total
  refine ⟨_, .branch .copy (.base .stop) (.total swap), fun z v => ?_⟩
  cases z with
  | nil =>
    simp only [if_true]
    constructor
    · intro impossible
      cases impossible
    · rintro ⟨_, _, eq, _⟩
      cases eq
  | cell y t =>
    simp only [reduceCtorEq, if_false, X.cell.injEq, l, r]
    exact ⟨fun h => ⟨_, _, ⟨rfl, rfl⟩, h⟩, by rintro ⟨_, _, ⟨rfl, rfl⟩, h⟩; exact h⟩

private theorem transform (b : Channel a d) {F} (hf : Program F) :
    ∃ G, Program G ∧ ∀ s x v, G (b.code (cell s x)) v ↔
      ∃ y t, F (cell s x) (cell y t) ∧ b.code (cell t y) = v := by
  obtain ⟨inv, hi, decode⟩ := inverse_pairs b.total b.inj
  obtain ⟨out, ho, encode⟩ := encode_result b
  refine ⟨_, .comp hi (.comp hf ho), fun s x v => ?_⟩
  simp only [decode, exists_eq_left, encode]
  constructor
  · rintro ⟨_, h, y, t, rfl, eq⟩
    exact ⟨y, t, h, eq⟩
  · rintro ⟨y, t, h, eq⟩
    exact ⟨_, h, y, t, rfl, eq⟩

/-- No stateful compiler, coverage condition or internal binder is
    assumed. Both state changes made by preliminary calls are discarded. -/
theorem lift_full (a : DataModel.Format M) (e : DataInternal.Computed a.run)
    (c : M.Closed) (h : Reads M d) (routes : Routes M d 1) : DataInternal.Full a.run := by
  obtain ⟨b⟩ := channel e (read_total a e h) routes
  intro F hf
  obtain ⟨G, hg, law⟩ := transform b hf
  obtain ⟨p, action⟩ := data h c hg
  obtain ⟨q, first⟩ := c b.p p
  obtain ⟨w, last⟩ := c q b.q
  refine ⟨a.val w, fun s x y t => ?_⟩
  unfold DataModel.Format.run
  rw [a.obj_val, last]
  obtain ⟨z, u, start, eq⟩ := b.send s x
  constructor
  · rintro ⟨v, m, part, endCall⟩
    obtain ⟨z', u', beginCall, middle⟩ := (first ..).mp part
    obtain ⟨rfl, rfl⟩ := M.det start beginCall
    have worked := (action u z (d v)).mpr ⟨_, _, middle, rfl⟩
    rw [eq, law] at worked
    obtain ⟨y', t', hit, same⟩ := worked
    obtain ⟨out, post⟩ := M.det endCall (b.recv t' y' m v same.symm)
    have ey := congrArg a.val out
    have et := congrArg a.put post
    rw [a.val_obj, a.val_obj] at ey
    rw [a.put_get, a.put_get] at et
    rwa [ey, et]
  · intro hit
    have worked : G (d z) (b.code (cell t y)) := by
      rw [eq, law]
      exact ⟨_, _, hit, rfl⟩
    obtain ⟨v, m, middle, same⟩ := (action u z _).mp worked
    exact ⟨v, m, (first ..).mpr ⟨_, _, start, middle⟩, b.recv t y m v same⟩

end HarnessLisp.Relay
