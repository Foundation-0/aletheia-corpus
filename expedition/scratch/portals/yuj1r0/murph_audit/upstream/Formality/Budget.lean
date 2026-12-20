import Formality.Murph

/-!
# How much space does Murph need for a team proof of at most N bits?

The budget N includes the goal. The team and Murph must address that very
same goal. We compare lengths only. No proof search or translation algorithm
is postulated.
-/

namespace Formality.Length

/-- Relational form of F(N) ≤ L. On every true goal admitting a team proof
of at most N bits, Murph has some proof of at most L bits. -/
def FitsBudget (solo team : Verifier) (N L : Nat) : Prop :=
  ∀ A w, Taut A → team A w = true → size A w ≤ N →
    ∃ p, solo A p = true ∧ size A p ≤ L

/-- F(N) = O(N^k), with an arbitrary constant and eventual threshold. -/
def SoloBigO (solo team : Verifier) (k : Nat) : Prop :=
  ∃ c N₀ : Nat, 0 < c ∧ ∀ N, N₀ ≤ N → FitsBudget solo team N (c * N^k)

variable {solo team : Verifier}

/-- A proof in this system fits by the deadline at one bit per tick. -/
def Within (V : Verifier) (A : Formula) (b : Nat) : Prop :=
  ∃ p, V A p = true ∧ size A p ≤ b

/-- With a complete solo system, the gap is equivalent to missing every
proposed polynomial deadline on some goal, yet meeting a later deadline
on that same goal. No time limit is imposed on finding either proof. -/
theorem soloGap_iff_deadlines (complete : Complete solo) :
    SoloGap solo team ↔
      ∀ k : Nat, 0 < k → ∃ A N b, Taut A ∧ Within team A N ∧
        ¬ Within solo A ((N + 2)^k) ∧ (N + 2)^k < b ∧ Within solo A b := by
  constructor
  · intro gap k hk
    obtain ⟨A, w, taut, hw, longer⟩ := gap k hk
    obtain ⟨p, hp⟩ := complete A taut
    refine ⟨A, size A w, size A p, taut, ⟨w, hw, Nat.le_refl _⟩,
      ?_, longer p hp, ⟨p, hp, Nat.le_refl _⟩⟩
    rintro ⟨q, hq, small⟩
    exact Nat.not_le_of_gt (longer q hq) small
  · intro deadlines k hk
    obtain ⟨A, N, _, taut, ⟨w, hw, small⟩, missed, _⟩ := deadlines k hk
    refine ⟨A, w, taut, hw, fun p hp => Nat.lt_of_not_ge ?_⟩
    intro le
    exact missed ⟨p, hp, Nat.le_trans le
      (Nat.pow_le_pow_left (Nat.add_le_add_right small 2) k)⟩

/-- With finite solo proofs, the budget compares minima for the same A.
Only goals reachable within the team budget are included. -/
theorem fitsBudget_iff_shortest (complete : Complete solo) {N L : Nat} :
    FitsBudget solo team N L ↔
    ∀ A m t, Taut A → ShortestLength solo A m → ShortestLength team A t →
      t ≤ N → m ≤ L := by
  constructor
  · intro fits A m t taut hm ht small
    obtain ⟨w,hw,rfl⟩ := ht.1
    obtain ⟨p,hp,le⟩ := fits A w taut hw small
    exact Nat.le_trans (hm.2 p hp) le
  · intro bound A w taut hw small
    obtain ⟨p,hp⟩ := complete A taut
    obtain ⟨m,hm⟩ := exists_shortest hp
    obtain ⟨t,ht⟩ := exists_shortest hw
    have le := bound A m t taut hm ht (Nat.le_trans (ht.2 w hw) small)
    obtain ⟨q,hq,rfl⟩ := hm.1
    exact ⟨q,hq,le⟩

/-- Any single polynomial overhead between shortest proofs gives a Big O
bound. The quantifier on N allows budgets larger than the team proof. -/
theorem bigO_of_shifted_bound {k : Nat}
    (h : ∀ A w, Taut A → team A w = true →
      ∃ p, solo A p = true ∧ size A p ≤ (size A w + 2)^k) :
    SoloBigO solo team k := by
  refine ⟨3^k, 1, Nat.pow_pos (by decide), ?_⟩
  intro N hn A w t hw small
  obtain ⟨p,hp,le⟩ := h A w t hw
  refine ⟨p,hp,Nat.le_trans le ?_⟩
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) k

/-- The shift by two absorbs the constant c and the finite threshold N₀.
For a small team proof use the bound at max(length, N₀). -/
theorem shifted_bound_of_bigO {k : Nat} (b : SoloBigO solo team k) :
    ∃ r : Nat, 0 < r ∧ ∀ A w, Taut A → team A w = true →
      ∃ p, solo A p = true ∧ size A p ≤ (size A w + 2)^r := by
  obtain ⟨c,N₀,hc,h⟩ := b
  refine ⟨c + (N₀+1)*k, by omega, ?_⟩
  intro A w t hw
  let m := size A w
  obtain ⟨p,hp,le⟩ := h (max m N₀) (Nat.le_max_right _ _) A w t hw
    (Nat.le_max_left m N₀)
  refine ⟨p,hp,Nat.le_trans le ?_⟩
  rw [Nat.pow_add]
  apply Nat.mul_le_mul
  · exact Nat.le_of_lt (Nat.lt_pow_self (by omega))
  · have bound : max m N₀ ≤ m + N₀ + 2 := by omega
    exact Nat.le_trans (Nat.pow_le_pow_left bound k) (absorb m N₀ k)

/-- A superpolynomial solo gap is exactly the failure of every polynomial
budget bound. The gap remains an open hypothesis. -/
theorem soloGap_iff_no_bigO :
    SoloGap solo team ↔ ∀ k : Nat, 0 < k → ¬ SoloBigO solo team k := by
  constructor
  · intro gap k _ b
    obtain ⟨r,hr,h⟩ := shifted_bound_of_bigO b
    obtain ⟨A,w,t,hw,large⟩ := gap r hr
    obtain ⟨p,hp,le⟩ := h A w t hw
    exact (Nat.not_le_of_gt (large p hp)) le
  · intro noBound k hk
    apply Classical.byContradiction
    intro noWitness
    apply noBound k hk
    apply bigO_of_shifted_bound
    intro A w t hw
    apply Classical.byContradiction
    intro noProof
    apply noWitness
    exact ⟨A,w,t,hw,fun p hp => Nat.lt_of_not_ge (fun le => noProof ⟨p,hp,le⟩)⟩

end Formality.Length
