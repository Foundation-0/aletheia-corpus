import HarnessLisp.UnaryProtocol

/-! Compile the reference evaluator into the multi-application protocol.
    One branch handles the initial snapshot. The other receives the
    predecessor of any noninitial snapshot. -/
namespace HarnessLisp.Unary.Protocol
open DataFlow RichTree RichTree.X TreeOrder

variable {U : Graph}

/-- Only the initial snapshot is its own predecessor. -/
theorem restore (t : X) : (if t = prev t then nil else next (prev t)) = t := by
  by_cases h : t = nil
  · simp [h]
  have ne : t ≠ prev t := by
    intro e
    have ht := next_prev t h
    rw [← e] at ht
    obtain ⟨n, hn⟩ := covers t
    rw [← hn] at ht
    exact Nat.succ_ne_self n (injective ht)
  rw [if_neg ne, next_prev t h]

private def pack (j : Builder U) (z : X) :=
  j.join (cell (l z) (j.join (cell (r z) (prev (r z)))))

private theorem pack_total (j : Builder U) : Total (pack j) :=
  (Total.pair .fst ((Total.pair .snd (.comp .snd previous)).comp j.total)).comp j.total

private theorem unpack_pack (u : Godel U) (j : Builder U) (y t y' t' : X) :
    unpack U (pack j (cell y t)) y' t' ↔ y = y' ∧ t = t' := by
  constructor
  · rintro ⟨d, a, b, f, g, e⟩
    obtain ⟨rfl, rfl⟩ := split_unique u f (j.split y (j.join (cell t (prev t))))
    obtain ⟨rfl, rfl⟩ := split_unique u g (j.split t (prev t))
    exact ⟨rfl, (restore _).symm.trans e⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨_, _, _, j.split _ _, j.split _ _, restore _⟩

/-- Specialize a unary program at (p,x), leaving the state input open. -/
private theorem branch_code (u : Godel U) (j : Builder U) {f : X → X} (tf : Total f) :
    ∃ c, Total c ∧ ∀ p x a w, U (c (cell p x)) a w ↔
      ∃ y t, T.run (f a) p x y t ∧ pack j (cell y t) = w := by
  have prep := Total.pair (Total.fst.comp .fst) (.pair (.comp .snd tf) (.comp .fst .snd))
  have eval := Program.comp (.total prep) (.base FlowEval.evaluator)
  obtain ⟨c, tc, code⟩ := u.2 _ (.comp eval (.total (pack_total j)))
  refine ⟨c, tc, fun p x a w => ?_⟩
  rw [code]
  simp only [l, r, exists_eq_left']
  constructor
  · rintro ⟨z, ok, eq⟩
    obtain ⟨_, _, _, y, t, e, rfl, hit⟩ := (FlowEval.exact_step ..).mp ok
    cases e
    exact ⟨y, t, hit, eq⟩
  · rintro ⟨y, t, hit, eq⟩
    exact ⟨_, (FlowEval.exact_run ..).mpr hit, eq⟩

private theorem compile (u : Godel U) (j : Builder U) :
    ∃ c, Total c ∧ ∀ p x s w, packet U (c p) x s w ↔
      ∃ y t, T.run s p x y t ∧ pack j (cell y t) = w := by
  obtain ⟨k, tk, init⟩ := branch_code u j (.lit nil)
  obtain ⟨m, tm, other⟩ := branch_code u j step
  obtain ⟨c, tc, code⟩ := u.2 _ (.total ((Total.pair tk tm).comp j.total))
  refine ⟨c, tc, fun p x s w => ?_⟩
  let z := cell p x
  have dispatch : packet U (c p) x s w ↔
      (if s = nil then U (k z) (k z) w else U (m z) (prev s) w) := by
    constructor
    · rintro ⟨v, a, b, hit, proj, call⟩
      obtain rfl := (code p x v).mp hit
      obtain ⟨rfl, rfl⟩ := split_unique u proj (j.split (k z) (m z))
      exact call
    · exact fun call => ⟨_, _, _, (code p x _).mpr rfl, j.split _ _, call⟩
  rw [dispatch]
  by_cases h : s = nil
  · rw [if_pos h, h]
    exact init ..
  · rw [if_neg h, other p x, next_prev s h]

/-- The same total compiler handles every reference index. Composing
    with the reference specializer gives a single uniform supply. -/
theorem universal (u : Godel U) (j : Builder U) : DataCriterion.Universal (run U) := by
  obtain ⟨c, tc, packet_spec⟩ := compile u j
  have law (s p x y t : X) : run U s (c p) x y t ↔ DataMain.tree.run s p x y t := by
    constructor
    · rintro ⟨w, built, decoded⟩
      obtain ⟨v, a, hit, rfl⟩ := (packet_spec ..).mp built
      obtain ⟨rfl, rfl⟩ := (unpack_pack u j ..).mp decoded
      exact hit
    · exact fun hit => ⟨_, (packet_spec ..).mpr ⟨y, t, hit, rfl⟩,
        (unpack_pack u j ..).mpr ⟨rfl, rfl⟩⟩
  refine ⟨_, DataField.field.make.comp tc, ?_⟩
  intro F hf
  obtain ⟨k, spec⟩ := DataMain.universal F hf
  exact ⟨k, fun s p x y t => (law ..).trans (spec s p x y t)⟩

end HarnessLisp.Unary.Protocol
