import Formality.Syntax

/-!
# Implicit certificates and the two conjecture schemas

Everything left open about concrete proof calculi, their coding and machines
is a field or a hypothesis. There is no inference from an arbitrary Lean
proposition to a proof code in an object theory.
-/
namespace Formality.Length

/-- Delimit the first bitstring by a tag before each bit and a final zero. -/
def pack : Bits → Bits → Bits
  | [], d => false :: d
  | x :: xs, d => true :: x :: pack xs d

def unpack : Bits → Option (Bits × Bits)
  | false :: d => some ([], d)
  | true :: x :: tail => (unpack tail).map fun (xs,d) => (x :: xs,d)
  | _ => none

theorem unpack_pack (c d : Bits) : unpack (pack c d) = some (c,d) := by
  induction c with
  | nil => rfl
  | cons x xs ih => simp [pack,unpack,ih]

theorem pack_length (c d : Bits) : (pack c d).length = 2*c.length + 1 + d.length := by
  induction c with
  | nil => simp [pack]; omega
  | cons x xs ih => simp only [pack,List.length_cons,ih]; omega

/-- R checks local formula proofs. Y checks the possibly large proof.
    A malformed circuit returns none. -/
structure Relay where
  r : Verifier
  y : Verifier
  compile : Formula → Bits → Option Formula

def Relay.check (s : Relay) : Verifier := fun A w =>
  match unpack w with
  | none => false
  | some (c,d) =>
    match s.compile A c with
    | none => false
    | some b => s.r b d

/-- Semantic correctness of a concrete compiler. Forward is reconstruction
    from all local tests. Backward requires only a literal table, of any size. -/
structure TableLaws (s : Relay) : Prop where
  reconstruct : ∀ A c b, s.compile A c = some b → Taut b → ∃ p, s.y A p = true
  literal : ∀ A p, s.y A p = true → ∃ c b, s.compile A c = some b ∧ Taut b

theorem encode_witness {s : Relay} (law : TableLaws s) (r : Complete s.r)
    (A : Formula) (p : Bits) (h : s.y A p = true) : ∃ w, s.check A w = true := by
  obtain ⟨c,b,t,ok⟩ := law.literal A p h
  obtain ⟨d,proof⟩ := r b ok
  exact ⟨pack c d,by simp [Relay.check,unpack_pack,t,proof]⟩

theorem relay_complete {s : Relay} (law : TableLaws s)
    (r : Complete s.r) (y : Complete s.y) : Complete s.check := by
  intro A t
  obtain ⟨p,h⟩ := y A t
  exact encode_witness law r A p h

theorem relay_sound_iff {s : Relay} (law : TableLaws s)
    (r : Complete s.r) (down : Sound s.y → Sound s.r) :
    Sound s.check ↔ Sound s.y := by
  constructor
  · intro sc A p h
    obtain ⟨w,hw⟩ := encode_witness law r A p h
    exact sc A w hw
  · intro sy A w h
    unfold Relay.check at h
    cases e : unpack w with
    | none => simp [e] at h
    | some z =>
      cases k : s.compile A z.1 with
      | none => simp [e,k] at h
      | some b =>
        have hb : s.r b z.2 = true := by simpa [e,k] using h
        obtain ⟨p,py⟩ := law.reconstruct A z.1 b k (down sy b z.2 hb)
        exact sy A p py

/-- A presentation for one foundation. Programs are indexed, so programs
    with equal extensions need not share reflection sentences. Only the
    field checkU interprets the fixed AST as a target in U. -/
structure Presentation where
  program : Nat → Verifier
  pair : Nat → Pair → Verifier
  relay : Nat → Relay
  checkU : Nat → Sentence → Bits → Bool
  contradictionY : Nat → Bits → Prop
  contradictionPair : Nat → Pair → Bits → Prop

def Presentation.instanceAt (F : Presentation) (q : Nat) : Instance :=
  ⟨F.program q,F.pair q,(F.relay q).check⟩

def JointProof (F : Presentation) (q : Nat) : Prop :=
  ∃ proof, F.checkU q (gapCode q) proof = true

def MurphConjecture (F : Presentation) : Prop :=
  ∀ q, Sound (F.program q) → Gap (F.instanceAt q) ∧ JointProof F q

structure Upgrades where
  base : Presentation
  extended : Nat → Presentation
  haltedBy : Nat → Nat → Nat → Bool

def Total (M : Upgrades) (e : Nat) : Prop :=
  ∀ x, ∃ t, M.haltedBy e x t = true

def RobustMurphConjecture (M : Upgrades) : Prop :=
  MurphConjecture M.base ∧ ∀ e, Total M e → MurphConjecture (M.extended e)

/-- The proof-size and coding obligations of the underlying presentations.
    In particular, the joint checker must itself occur in the enumeration. -/
structure Laws (F : Presentation) : Prop where
  table : ∀ q, TableLaws (F.relay q)
  completeR : ∀ q, Complete (F.relay q).r
  completeY : ∀ q, Complete (F.relay q).y
  restrictSound : ∀ q, Sound (F.relay q).y → Sound (F.relay q).r
  finiteClaims : ∀ q, Sound (F.relay q).y ↔ ¬ ∃ d, F.contradictionY q d
  includeY : ∀ q i d, F.contradictionY q d → ∃ p, F.contradictionPair q i p
  explosion : ∀ q i d, F.contradictionPair q i d → ∃ c r : Nat, 0 < r ∧
    ∀ A, ∃ p, F.pair q i A p = true ∧ size A p ≤ (A.size + c + 2)^r
  recordRun : ∀ q i, Sim (F.pair q i) (F.program q)
  enumerate : ∀ q, ∃ j, F.program j = (F.relay q).check

variable {F : Presentation}

theorem sound_iff_consistent (L : Laws F) (q : Nat) :
    Sound (F.relay q).check ↔ ¬ ∃ d, F.contradictionY q d :=
  (relay_sound_iff (L.table q) (L.completeR q) (L.restrictSound q)).trans (L.finiteClaims q)

theorem gap_forces_sound (L : Laws F) (q : Nat) (h : Gap (F.instanceAt q)) :
    Sound (F.relay q).check := by
  apply (sound_iff_consistent L q).mpr
  rintro ⟨d,hd⟩
  exact gap_excludes_contradiction _ 0 _ (L.explosion q 0) h (L.includeY q 0 d hd)

def Optimal (F : Presentation) (q : Nat) : Prop :=
  Sound (F.program q) ∧ Complete (F.program q) ∧
  ∀ j, Sound (F.program j) → Complete (F.program j) → Sim (F.program q) (F.program j)

/-- The joint proof clause is unused. -/
theorem no_optimal_of_gaps (L : Laws F)
    (g : ∀ q, Sound (F.program q) → Gap (F.instanceAt q)) :
    ¬ ∃ q, Optimal F q := by
  rintro ⟨q,s,_,opt⟩
  have h := g q s
  obtain ⟨j,hj⟩ := L.enumerate q
  have complete := relay_complete (L.table q) (L.completeR q) (L.completeY q)
  have sim := opt j (hj.symm ▸ gap_forces_sound L q h) (hj.symm ▸ complete)
  rw [hj] at sim
  exact (gap_iff_not_match _).mp h
    (match_of_sim (F.instanceAt q) 0 (sim_trans (L.recordRun q 0) sim))

/-- The bounded-witness property of TAUT in the chosen enumeration. -/
def BoundedWitnesses (F : Presentation) : Prop :=
  ∃ q, Sound (F.program q) ∧ ∃ k : Nat, 0 < k ∧
    ∀ A, Taut A → ∃ p, F.program q A p = true ∧ size A p ≤ (A.size + 2)^k

theorem bounded_gives_optimal (h : BoundedWitnesses F) : ∃ q, Optimal F q := by
  obtain ⟨q,s,k,hk,b⟩ := h
  refine ⟨q,s,?_,?_⟩
  · intro A t
    obtain ⟨p,hp,_⟩ := b A t
    exact ⟨p,hp⟩
  · intro j sj _
    refine ⟨k,hk,?_⟩
    intro A p a
    obtain ⟨r,hr,lr⟩ := b A (sj A p a)
    exact ⟨r,hr,Nat.le_trans lr (Nat.pow_le_pow_left (by unfold size; omega) k)⟩

/-- A deterministic tautology decider can use the empty proof input. -/
def Decider (F : Presentation) : Prop :=
  ∃ q, Sound (F.program q) ∧ ∀ A, Taut A → F.program q A [] = true

theorem decider_gives_bounded (h : Decider F) : BoundedWitnesses F := by
  obtain ⟨q,s,acc⟩ := h
  refine ⟨q,s,1,by decide,?_⟩
  intro A t
  exact ⟨[],acc A t,by simp [size]⟩

theorem no_bounded_witnesses (L : Laws F) (h : MurphConjecture F) : ¬ BoundedWitnesses F :=
  fun b => no_optimal_of_gaps L (fun q s => (h q s).1) (bounded_gives_optimal b)

theorem no_decider (L : Laws F) (h : MurphConjecture F) : ¬ Decider F :=
  fun d => no_bounded_witnesses L h (decider_gives_bounded d)

theorem decider_refutes_robust {M : Upgrades} (L : Laws M.base) (d : Decider M.base) :
    ¬ RobustMurphConjecture M := fun h => no_decider L h.1 d

end Formality.Length
