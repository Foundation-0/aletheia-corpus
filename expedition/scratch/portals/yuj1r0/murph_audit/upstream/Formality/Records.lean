/-!
# Public records and finite observations

Notes I and III ask what a record determines across admissible histories.
Note IV asks what a finite, adaptive sequence of observations can establish.
The first criterion is semantic. The second models actual terminating runs,
including strategies that need not terminate on every input.
-/

namespace Formality.Records

universe u v w

section Histories

variable {World : Type u} {Record : Type v} {Certificate : Type w}

/-- The biggest set of records from which one can soundly infer the event.
Only records produced by an actual world are used below. -/
def Forces (observe : World → Record) (event : World → Prop) (r : Record) : Prop :=
  ∀ w, observe w = r → event w

/-- Note III, Proposition 2. A predicate on public records recovers the event
exactly when the event is constant on each fiber of the observation map.
This does not require that the recovering predicate be decidable. -/
theorem recovery_iff (observe : World → Record) (event : World → Prop) :
    (∃ decode : Record → Prop, ∀ w, decode (observe w) ↔ event w) ↔
    (∀ u v, observe u = observe v → (event u ↔ event v)) := by
  constructor
  · intro decodable
    obtain ⟨decode, correct⟩ := decodable
    intro u v same
    exact (correct u).symm.trans (same ▸ correct v)
  · intro invariant
    refine ⟨Forces observe event, ?_⟩
    intro w
    constructor
    · intro forced
      exact forced w rfl
    · intro occurred v same
      exact (invariant v w same).mpr occurred

/-- Soundness quantifies over *all* strings the sender might present.
Authenticity, if available, must be represented in the observations. -/
def Sound (observe : World → Record) (event : World → Prop)
    (verify : Record → Certificate → Prop) : Prop :=
  ∀ w c, verify (observe w) c → event w

/-- A free certificate can only establish what the record already forces.
Conversely the semantic verifier that ignores its input and tests the whole
fiber achieves this bound. No claim of computability is made. -/
theorem certification_iff (observe : World → Record) (event : World → Prop)
    (w : World) (c : Certificate) :
    (∃ verify, Sound observe event verify ∧ verify (observe w) c) ↔
    Forces observe event (observe w) := by
  constructor
  · intro certified
    obtain ⟨verify, sound, accepted⟩ := certified
    intro v same
    exact sound v c (same.symm ▸ accepted)
  · intro forced
    exact ⟨fun r _ => Forces observe event r, fun v _ h => h v rfl, forced⟩

/-- Note I, Proposition 4. A counterhistory with the same record defeats
every freely copyable certificate, including a complete proof transcript. -/
theorem no_certificate_of_counterhistory {observe : World → Record}
    {event : World → Prop} {verify : Record → Certificate → Prop}
    (sound : Sound observe event verify) {w v : World}
    (same : observe w = observe v) (counter : ¬ event v) (c : Certificate) :
    ¬ verify (observe w) c := by
  intro accepted
  exact counter (sound v c (same ▸ accepted))

end Histories

/-! ## Adaptive inspection of a stream -/

abbrev Stream := Nat → Bool

def AllZero (x : Stream) : Prop := ∀ i, x i = false

/-- A first red reading at time `k`, with all later readings red. -/
def turnsRed (k : Nat) : Stream := fun i => if i < k then false else true

inductive Action where
  | finish (answer : Bool)
  | read (index : Nat)

/-- A deterministic strategy sees all previous replies, newest first.
The next query can be anywhere, including a previously inspected index. -/
abbrev Strategy := List Bool → Action

/-- A finite execution with a given result, indexed by its starting history
and the exact list of subsequent queries in chronological order. -/
inductive Run (s : Strategy) (x : Stream) (result : Bool) :
    List Bool → List Nat → Prop where
  | halt {h} (step : s h = .finish result) : Run s x result h []
  | query {h i qs} (step : s h = .read i)
      (rest : Run s x result (x i :: h) qs) : Run s x result h (i :: qs)

def Accepts (s : Strategy) (x : Stream) : Prop := ∃ qs, Run s x true [] qs

/-- Replacing the unread part of the stream preserves the whole run.
In particular, the sequence of adaptive queries is unchanged. -/
theorem replay {s : Strategy} {x y : Stream} {result : Bool}
    {h : List Bool} {qs : List Nat} (run : Run s x result h qs)
    (agree : ∀ i ∈ qs, x i = y i) : Run s y result h qs := by
  induction run with
  | halt step => exact .halt step
  | @query hist i tail step _ ih =>
    apply Run.query step
    rw [← agree i (.head tail)]
    exact ih (fun j mem => agree j (.tail i mem))

/-- There is an index strictly beyond every query in a finite transcript. -/
theorem past_queries (qs : List Nat) : ∃ k, ∀ i ∈ qs, i < k := by
  induction qs with
  | nil => exact ⟨0, fun _ mem => nomatch mem⟩
  | cons j qs ih =>
    obtain ⟨k, bound⟩ := ih
    refine ⟨(j + k).succ, ?_⟩
    intro i mem
    cases mem with
    | head => exact Nat.lt_succ_of_le (Nat.le_add_right j k)
    | tail _ later =>
      exact Nat.lt_trans (bound i later) (Nat.lt_succ_of_le (Nat.le_add_left k j))

/-- Every successful finite check of an all-zero stream accepts a stream
that turns red strictly after every inspected location, with the same queries. -/
theorem splice_after_run {s : Strategy} {x : Stream} {qs : List Nat}
    (zero : AllZero x) (run : Run s x true [] qs) :
    ∃ k, (∀ i ∈ qs, i < k) ∧ Run s (turnsRed k) true [] qs ∧
      turnsRed k k = true := by
  obtain ⟨k, bound⟩ := past_queries qs
  refine ⟨k, bound, replay run ?_, if_neg (Nat.lt_irrefl k)⟩
  intro i mem
  exact (zero i).trans (if_pos (bound i mem)).symm

/-- Note IV, Proposition 1. A strategy may depend on an arbitrary untrusted
certificate. If every acceptance is sound for the all-zero property, there
are no acceptances. No running-time or query-count bound is needed. -/
theorem no_finite_all_zero_certificate {Certificate : Type w}
    (verify : Certificate → Strategy)
    (sound : ∀ c x, Accepts (verify c) x → AllZero x)
    (c : Certificate) (x : Stream) : ¬ Accepts (verify c) x := by
  intro accepted
  obtain ⟨qs, run⟩ := accepted
  obtain ⟨k, _, run', red⟩ := splice_after_run (sound c x ⟨qs, run⟩) run
  have green := sound c (turnsRed k) ⟨qs, run'⟩ k
  exact Bool.noConfusion (green.symm.trans red)

/-- Note IV, page 6. Even full access to the first stream cannot suffice
to verify equality when the second is unrestricted and only sampled.
The strategy may use the entire first stream to choose each query. -/
theorem no_finite_equality_certificate {Certificate : Type w}
    (verify : Stream → Certificate → Strategy)
    (sound : ∀ x c y, Accepts (verify x c) y → ∀ i, x i = y i)
    (x : Stream) (c : Certificate) (y : Stream) : ¬ Accepts (verify x c) y := by
  intro accepted
  obtain ⟨qs, run⟩ := accepted
  obtain ⟨k, bound⟩ := past_queries qs
  let changed : Stream := fun i => if i < k then y i else !(x i)
  have replayed : Run (verify x c) changed true [] qs := by
    apply replay run
    intro i mem
    exact (if_pos (bound i mem)).symm
  have impossible : x k = !(x k) :=
    (sound x c changed ⟨qs, replayed⟩ k).trans (if_neg (Nat.lt_irrefl k))
  cases t : x k <;> rw [t] at impossible <;> cases impossible

/-- A claimed red index is checked by a single query. -/
def checkRed (i : Nat) : Strategy
  | [] => .read i
  | answer :: _ => .finish answer

theorem checkRed_iff (i : Nat) (x : Stream) :
    Accepts (checkRed i) x ↔ x i = true := by
  constructor
  · intro accepted
    obtain ⟨qs, run⟩ := accepted
    cases run with
    | halt step => cases step
    | query step rest =>
      cases step
      cases rest with
      | halt done => exact Action.finish.inj done
      | query impossible _ => cases impossible
  · intro red
    exact ⟨[i], .query rfl (.halt (congrArg Action.finish red))⟩

end Formality.Records
