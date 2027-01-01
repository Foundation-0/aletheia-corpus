import HarnessLisp.UnaryReserve
import HarnessLisp.UnaryProtocolCompile

/-! Compile the first reply of the finite protocol from any effective
    stateful graph. Both continuations use reserved unary rows, so the
    construction is uniform in the as-yet unknown evaluator header. -/
namespace HarnessLisp.Unary.Protocol
open DataFlow RichTree RichTree.X TreeOrder Reserve

variable {R : Run} {U : Graph} {j : X → X}

private def reply (j : X → X) (d y t : X) :=
  j (cell d (cell y (j (cell d (cell t (prev t))))))

private theorem decode_reply (u : Godel U) {d : X}
    (split : ∀ a b, Split U (j (cell d (cell a b))) a b) (y t y' t' : X) :
    unpack U (reply j d y t) y' t' ↔ y = y' ∧ t = t' := by
  constructor
  · rintro ⟨_, _, _, f, g, e⟩
    obtain ⟨rfl, rfl⟩ := split_unique u f (split y (j (cell d (cell t (prev t)))))
    obtain ⟨rfl, rfl⟩ := split_unique u g (split t (prev t))
    exact ⟨rfl, (restore _).symm.trans e⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, _, split _ _, split _ _, restore _⟩

/-- Compile a continuation receiving the header, program and argument
    as parameters. Filter malformed returns before encoding the reply. -/
private theorem continuation (r : DataFlow.Effective R) (L : Bank)
    (tj : Total j) {f : X → X} (tf : Total f) :
    ∃ k, ∀ {d U}, Ready L d U → ∀ p x a w,
      U (L.addr d k (cell d (cell p x))) a w ↔
        ∃ y t, R (f a) p x y t ∧ reply j d y t = w := by
  obtain ⟨F, hf, law⟩ := r
  -- Input is ((d,(p,x)),a). Save d alongside the returned (y,t).
  have px := Total.fst.comp .snd
  have prep := Total.pair (px.comp .fst) (.pair (.comp .snd tf) (px.comp .snd))
  have eval := Program.comp (.total prep) hf
  have kept := Program.pair (.total (.comp .fst .fst)) eval
  have t := Total.snd.comp .snd
  have inner := (Total.pair .fst (.pair t (t.comp previous))).comp tj
  have pack := (Total.pair .fst (.pair (.comp .snd .fst) inner)).comp tj
  obtain ⟨k, code⟩ := L.compile (.comp kept (.branch .snd (.base .stop) (.total pack)))
  refine ⟨k, fun {d U} ready p x a w => ?_⟩
  rw [code ready]
  simp only [l, DataFlow.r, exists_eq_left']
  constructor
  · rintro ⟨_, ⟨_, z, rfl, hit, rfl⟩, ok⟩
    cases z with
    | nil =>
      simp only [if_true] at ok
      cases ok
    | cell y t =>
      simp only [reduceCtorEq, if_false] at ok
      exact ⟨y, t, (law ..).mpr hit, ok⟩
  · rintro ⟨y, t, hit, rfl⟩
    refine ⟨_, ⟨_, _, rfl, (law ..).mp hit, rfl⟩, ?_⟩
    simp only [reduceCtorEq, if_false]
    rfl

/-- The emitted first reply fixes the entire stateful behavior of the
    row. No constraints are needed on unreserved rows of the evaluator. -/
theorem emits (r : DataFlow.Effective R) (L : Bank) : Emits run R L := by
  obtain ⟨j, tj, split⟩ := L.builder
  obtain ⟨k, init⟩ := continuation r L tj (.lit nil)
  obtain ⟨m, other⟩ := continuation r L tj step
  have addr (a : X) := (Total.pair .fst (.pair (.lit a) .copy)).comp L.make
  refine ⟨_, (Total.pair .fst (.pair (addr k) (addr m))).comp tj, ?_⟩
  intro d U ready p x row s y t
  let z := cell d (cell p x)
  let first := L.addr d k z
  let rest := L.addr d m z
  have dispatch (w : X) : packet U p x s w ↔
      (if s = nil then U first first w else U rest (prev s) w) := by
    constructor
    · rintro ⟨v, a, b, hit, proj, call⟩
      obtain rfl := (row v).mp hit
      obtain ⟨rfl, rfl⟩ := split_unique ready.1 proj (split ready first rest)
      exact call
    · exact fun call => ⟨_, _, _, (row _).mpr rfl, split ready first rest, call⟩
  have spec (w : X) : packet U p x s w ↔
      ∃ y t, R s p x y t ∧ reply j d y t = w := by
    rw [dispatch]
    by_cases h : s = nil
    · rw [if_pos h, h]
      exact init ready p x first w
    · rw [if_neg h]
      simpa only [next_prev s h] using other ready p x (prev s) w
  constructor
  · rintro ⟨w, got, decoded⟩
    obtain ⟨v, a, hit, rfl⟩ := (spec w).mp got
    obtain ⟨rfl, rfl⟩ := (decode_reply ready.1 (split ready) ..).mp decoded
    exact hit
  · exact fun hit => ⟨_, (spec _).mpr ⟨y, t, hit, rfl⟩,
      (decode_reply ready.1 (split ready) ..).mpr ⟨rfl, rfl⟩⟩

end HarnessLisp.Unary.Protocol
