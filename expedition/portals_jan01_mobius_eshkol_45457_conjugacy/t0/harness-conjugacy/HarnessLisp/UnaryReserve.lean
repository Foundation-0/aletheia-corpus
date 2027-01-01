import HarnessLisp.UnaryProtocolEval

/-! Reserve a recognizable part of the stateful program space for
    arbitrary unary computations. A variable header d lets the program
    in a reserved row refer to the evaluator containing that row. -/
namespace HarnessLisp.Unary.Reserve
open DataFlow RichTree RichTree.X Protocol

structure Bank where
  A : Field
  B : Field
  base : Graph
  godel : Godel base
  host : Hosts base B

def Bank.row (L : Bank) (d v : X) := L.A.pack d (cell d v)

def Bank.addr (L : Bank) (d k p : X) := L.row d (L.B.pack k p)

theorem Bank.make (L : Bank) :
    Total (fun z => L.addr (l z) (l (r z)) (r (r z))) :=
  (Total.pair .fst (.pair .fst (.comp .snd L.B.make))).comp L.A.make

theorem Bank.inject (L : Bank) {d k p q : X} (h : L.addr d k p = L.addr d k q) : p = q := by
  simpa only [addr, row, L.A.extract, r, L.B.extract] using
    congrArg (fun z => L.B.payload (r (L.A.payload z))) h

def Ready (L : Bank) (d : X) (U : Graph) :=
  Godel U ∧ ∀ v x y, U (L.row d v) x y ↔ L.base v x y

theorem Bank.compile (L : Bank) {F : X → X → Prop} (hf : Program F) :
    ∃ k, ∀ {d U}, Ready L d U → ∀ p x y, U (L.addr d k p) x y ↔ F (cell p x) y := by
  obtain ⟨k, hk⟩ := L.host F hf
  exact ⟨k, fun u p x y => (u.2 ..).trans (hk p x y)⟩

/-- One selector header serves all pairs and all choices of d. -/
theorem Bank.selector (L : Bank) :
    ∃ k, ∀ {d U}, Ready L d U → ∀ z a b,
      let v := L.addr d k (cell z (cell a b))
      U v z a ∧ U v v b := by
  have choose := Total.test .snd (.comp .fst .fst)
    ((Total.fst.comp .snd).comp .fst) ((Total.fst.comp .snd).comp .snd)
  obtain ⟨k, rule⟩ := L.compile (.total choose)
  refine ⟨k, ?_⟩
  intro d U u z a b v
  let p := cell z (cell a b)
  have ne : v ≠ z := by
    have n := L.A.room d (cell d (L.B.pack k p))
    have m := L.B.room k p
    change sizeOf (cell d (L.B.pack k p)) ≤ sizeOf v at n
    intro e
    rw [e] at n
    simp only [p, X.cell.sizeOf_spec] at n m
    omega
  refine ⟨(rule u ..).mpr ?_, (rule u ..).mpr ?_⟩
  · simp only [l, r, if_true]
  · change (if v = z then a else b) = b
    exact if_neg ne

theorem Bank.builder (L : Bank) :
    ∃ j : X → X, Total j ∧ ∀ {d U}, Ready L d U → ∀ a b,
      Split U (j (cell d (cell a b))) a b := by
  obtain ⟨k, sel⟩ := L.selector
  have mk := (Total.pair (.comp .fst .fst) (.pair (.lit k)
    (.pair .snd (.comp .fst .snd)))).comp L.make
  obtain ⟨m, rule⟩ := L.compile (.total mk)
  have join := (Total.pair .fst (.pair (.lit m) .copy)).comp L.make
  refine ⟨_, join, ?_⟩
  intro d U u a b
  let z := L.addr d m (cell d (cell a b))
  exact ⟨_, (rule u (cell d (cell a b)) z _).mpr rfl, sel u z a b⟩

/-- The ordinary rows return one uniformly computed code. It uses
    only reserved rows in the rest of the protocol. -/
def Emits (T : Graph → Run) (R : Run) (L : Bank) :=
  ∃ f, Total f ∧ ∀ {d U}, Ready L d U → ∀ p x,
    (∀ z, U p x z ↔ f (cell d (cell p x)) = z) →
    ∀ s y t, T U s p x y t ↔ R s p x y t

/-- Recover a candidate payload and verify it by rebuilding the row.
    Any other index receives its ordinary first response. -/
private def evaluator (L : Bank) (f : X → X) (d : X) : Graph :=
  fun p x y =>
    let v := r (L.A.payload p)
    if p = L.row d v then L.base v x y else f (cell d (cell p x)) = y

private theorem family (L : Bank) {f : X → X} (tf : Total f) :
    FamilyEffective (evaluator L f) := by
  obtain ⟨F, hf, e⟩ := L.godel.1
  have p := Total.snd.comp .fst
  have v := (p.comp L.A.get).comp .snd
  have row := (Total.pair .fst (.pair .fst v)).comp L.A.make
  have check := Total.test p row (.lit nil) (.lit (cell nil nil))
  have call := Program.comp (.total (.pair v (Total.snd.comp .snd))) hf
  refine ⟨_, .branch check call (.total tf), fun d p x y => ?_⟩
  simp only [evaluator, Bank.row, l, r, exists_eq_left', e]
  split <;> simp

private theorem ready (L : Bank) {f : X → X} (tf : Total f) (d : X) :
    Ready L d (evaluator L f d) := by
  have reserved (v x y : X) : evaluator L f d (L.row d v) x y ↔ L.base v x y := by
    simp only [evaluator, Bank.row, L.A.extract, r, if_true]
  refine ⟨⟨?_, ?_⟩, reserved⟩
  · obtain ⟨_, hf, e⟩ := family L tf
    refine ⟨_, .comp (.total (.pair (.lit d) .copy)) hf, fun p x y => ?_⟩
    simp only [exists_eq_left', e]
  · intro F h
    obtain ⟨c, tc, hc⟩ := L.godel.2 F h
    have make := (Total.pair (.lit d) (.pair (.lit d) tc)).comp L.A.make
    exact ⟨_, make, fun p x y => (reserved (c p) x y).trans (hc ..)⟩

/-- Choose one header that handles its own reserved rows. All other
    rows already work by the protocol compiler. Equality is literal
    on all five arguments, including program and both snapshots. -/
theorem represent {T : Graph → Run} {R : Run} (h : DataCriterion.Acceptable R)
    (eval : ∀ {U : X → Graph}, FamilyEffective U → ∃ F, Program F ∧ ∀ d s p x y t,
      T (U d) s p x y t ↔ F (cell d (cell p (cell s x))) (cell y t))
    (emit : ∀ L, Emits T R L) :
    ∃ U, Godel U ∧ T U = R := by
  obtain ⟨_, A, host⟩ := DataPad.pad h
  obtain ⟨E, g⟩ := inhabited
  obtain ⟨B, b⟩ := padding g
  let L : Bank := ⟨A, B, E, g, b⟩
  obtain ⟨f, tf, rows⟩ := emit L
  obtain ⟨_, hf, law⟩ := eval (family L tf)
  -- The host gets ((d,v),(s,x)) and simulates the call at row(d,v).
  have d := Total.fst.comp .fst
  have prep := Total.pair d (.pair ((Total.pair d .fst).comp A.make) .snd)
  obtain ⟨k, hk⟩ := host _ (.comp (.total prep) hf)
  have u := ready L tf k
  refine ⟨_, u.1, ?_⟩
  funext s p x y t
  apply propext
  by_cases eq : p = L.row k (r (A.payload p))
  · rw [eq, law]
    simpa only [Action, l, r, exists_eq_left'] using
      (hk s (cell k (r (A.payload p))) x y t).symm
  · apply rows u p x _ s y t
    intro z
    exact (if_neg eq).to_iff

end HarnessLisp.Unary.Reserve
