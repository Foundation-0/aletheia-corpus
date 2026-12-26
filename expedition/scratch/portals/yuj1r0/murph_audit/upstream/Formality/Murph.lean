import Formality.Conjecture

/-!
# Murph alone and the full team

Use `solo` for direct proofs in Murph's theory and `team` for direct proofs
in the union of all three theories. The paper's joint certificate checker
`s.joint` has its own format. The last results use a polynomial conversion
from that format to team proofs.

All lengths include the goal. The comparison concerns proof size and places
no bound on the time spent looking for a proof.
-/
namespace Formality.Length

/-- The two systems can match each other's proofs within polynomial length. -/
def PolyEquivalent (solo team : Verifier) : Prop :=
  Sim solo team ∧ Sim team solo

/-- For each power, one true goal with a team proof defeats every solo proof
of that same goal. The goal may depend on the power. -/
def SoloGap (solo team : Verifier) : Prop :=
  ∀ k : Nat, 0 < k → ∃ A w, Taut A ∧ team A w = true ∧
    ∀ p, solo A p = true → (size A w + 2) ^ k < size A p

/-- An attained minimum. No value is assigned to an unprovable goal. -/
def ShortestLength (V : Verifier) (A : Formula) (n : Nat) : Prop :=
  (∃ p, V A p = true ∧ size A p = n) ∧
    ∀ p, V A p = true → n ≤ size A p

theorem exists_shortest {V : Verifier} {A : Formula} {w : Bits} (ok : V A w = true) :
    ∃ n, ShortestLength V A n := by
  suffices ∀ m : Nat, (∃ p, V A p = true ∧ size A p = m) →
      ∃ n, ShortestLength V A n from this (size A w) ⟨w, ok, rfl⟩
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm
    by_cases smaller : ∃ p, V A p = true ∧ size A p < m
    · obtain ⟨p, hp, lt⟩ := smaller
      exact ih (size A p) lt ⟨p, hp, rfl⟩
    · exact ⟨m, hm, fun p hp => Nat.le_of_not_lt (fun lt => smaller ⟨p, hp, lt⟩)⟩

variable {solo team : Verifier}

/-- Completeness on the solo side ensures a finite minimum for every true goal.
On the team side the gap witness already supplies a proof. -/
theorem soloGap_iff_shortest (complete : Complete solo) :
    SoloGap solo team ↔
    ∀ k : Nat, 0 < k → ∃ A m t, Taut A ∧ ShortestLength solo A m ∧
      ShortestLength team A t ∧ (t + 2) ^ k < m := by
  constructor
  · intro gap k hk
    obtain ⟨A, w, taut, hw, longer⟩ := gap k hk
    obtain ⟨p, hp⟩ := complete A taut
    obtain ⟨m, hm⟩ := exists_shortest hp
    obtain ⟨t, ht⟩ := exists_shortest hw
    refine ⟨A, m, t, taut, hm, ht, ?_⟩
    obtain ⟨q, hq, rfl⟩ := hm.1
    exact Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.add_le_add_right (ht.2 w hw) 2) k)
      (longer q hq)
  · intro lengths k hk
    obtain ⟨A, m, t, taut, hm, ht, lt⟩ := lengths k hk
    obtain ⟨w, hw, rfl⟩ := ht.1
    exact ⟨A, w, taut, hw, fun p hp => Nat.lt_of_lt_of_le lt (hm.2 p hp)⟩

/-- Soundness makes the comparison on all accepted team proofs agree with
the comparison restricted to true goals. -/
theorem soloGap_iff_not_sim (sound : Sound team) :
    SoloGap solo team ↔ ¬ Sim solo team := by
  constructor
  · rintro gap ⟨k, hk, matchAll⟩
    obtain ⟨A, w, _, hw, longer⟩ := gap k hk
    obtain ⟨p, hp, small⟩ := matchAll A w hw
    exact Nat.not_le_of_gt (longer p hp) small
  · intro noSim k hk
    apply Classical.byContradiction
    intro noWitness
    apply noSim
    refine ⟨k, hk, ?_⟩
    intro A w hw
    apply Classical.byContradiction
    intro noShort
    exact noWitness ⟨A, w, sound A w hw, hw,
      fun p hp => Nat.lt_of_not_ge (fun le => noShort ⟨p, hp, le⟩)⟩

/-- When the team can reuse solo proofs, only the reverse simulation is at issue. -/
theorem soloGap_iff_not_polyEquivalent (sound : Sound team) (reuse : Sim team solo) :
    SoloGap solo team ↔ ¬ PolyEquivalent solo team := by
  rw [soloGap_iff_not_sim sound]
  exact ⟨fun h both => h both.1, fun h sim => h ⟨sim, reuse⟩⟩

/-- Choose a pair containing Murph. Its ability to use her proofs and the
team's ability to use joint certificates suffice to transfer the gap.
We absorb both polynomial overheads before requesting a common witness. -/
theorem soloGap_of_gap {s : Instance} {i : Pair} (gap : Gap s)
    (includeSolo : Sim (s.pair i) solo) (convert : Sim team s.joint) :
    SoloGap solo team := by
  obtain ⟨e, he, reuse⟩ := includeSolo
  obtain ⟨d, _, toTeam⟩ := convert
  intro k hk
  obtain ⟨A, w, taut, hw, longer⟩ := gap (((d + 2) * k + 2) * e) (Nat.mul_pos (by omega) he)
  obtain ⟨t, ht, bound⟩ := toTeam A w hw
  refine ⟨A, t, taut, ht, ?_⟩
  intro p hp
  obtain ⟨q, hq, small⟩ := reuse A p hp
  apply Nat.lt_of_not_ge
  intro le
  exact Nat.not_le_of_gt (longer i q hq) (compose_bound small (compose_bound le bound))

/-- Conditional consequence at any sound public checker. Only the length
clause of the original conjecture is used. -/
theorem MurphConjecture.soloGap {F : Presentation} (h : MurphConjecture F)
    {q : Nat} (sound : Sound (F.program q)) {i : Pair}
    (includeSolo : Sim (F.pair q i) solo) (convert : Sim team (F.relay q).check) :
    SoloGap solo team :=
  soloGap_of_gap (i := i) (h q sound).1 includeSolo convert

end Formality.Length
