import CodingHomology.Checker.Sizes
/-
Certificates about chain complexes over the field with two elements: homology, distances, cycles, boundaries and products.
-/
namespace CodingHomology

/-- `X Zᵀ = 0`, with homology of the stated dimension. -/
structure ComplexCert where
  length : Nat
  X : List Nat
  Z : List Nat
  dimension : Nat

namespace ComplexCert
variable (c : ComplexCert)

def faults : List Tag :=
  need (orthogonal c.length c.X c.Z) .notComplex ++
  need (decide (rank c.length c.X + rank c.length c.Z + c.dimension = c.length)) .homologyMismatch

/-- The complex, the dimension of its homology and that of its cohomology. -/
def Claim : Prop :=
  IsComplex (grid c.length c.X) (grid c.length c.Z) ∧ Homology (grid c.length c.X) (grid c.length c.Z) c.dimension ∧
    Homology (grid c.length c.Z) (grid c.length c.X) c.dimension

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_nil, decide_eq_true_eq, orthogonal_iff] at h
  have h1 := (homology_iff h.1 (rank_grid _ _) (rank_grid _ _)).2 h.2
  exact ⟨h.1, h1, (cohomology_dim h.1).1 h1⟩
end ComplexCert

/-- A complex with the least weights of nontrivial cycles and cocycles, each attained by an example. -/
structure DistanceCert where
  length : Nat
  X : List Nat
  Z : List Nat
  dimension : Nat
  cycleDistance : Nat
  cocycleDistance : Nat
  cycle : Nat
  cocycle : Nat

namespace DistanceCert
variable (c : DistanceCert)

def faults : List Tag :=
  need (orthogonal c.length c.X c.Z) .notComplex ++
  (need (decide (rank c.length c.X + rank c.length c.Z + c.dimension = c.length)) .homologyMismatch ++
  (need (heavyCycles c.length c.X c.Z c.cycleDistance) .lighterCycle ++
  (need (heavyCycles c.length c.Z c.X c.cocycleDistance) .lighterCocycle ++
  (need (inKer c.length c.X c.cycle) .notCycle ++
  (need (!inSpan c.length c.Z c.cycle) .trivialCycle ++
  (need (pop c.length c.cycle == c.cycleDistance) .cycleWeight ++
  (need (inKer c.length c.Z c.cocycle) .notCocycle ++
  (need (!inSpan c.length c.X c.cocycle) .trivialCocycle ++
  need (pop c.length c.cocycle == c.cocycleDistance) .cocycleWeight))))))))

def Claim : Prop :=
  IsComplex (grid c.length c.X) (grid c.length c.Z) ∧ Homology (grid c.length c.X) (grid c.length c.Z) c.dimension ∧
    CycleDist (grid c.length c.X) (grid c.length c.Z) c.cycleDistance ∧
    CycleDist (grid c.length c.Z) (grid c.length c.X) c.cocycleDistance

theorem not_boundary {n : Nat} {Z : List Nat} {z : Nat} (h : (!inSpan n Z z) = true) : ¬ Boundary (grid n Z) (bits n z) := fun e => by
  rw [inSpan_iff.2 e] at h; cases h

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_cons, need_cons, need_cons, need_cons, need_cons, need_cons, need_cons, need_cons, need_nil,
    decide_eq_true_eq, orthogonal_iff, inKer_iff, inKer_iff, beq_iff_eq, beq_iff_eq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  exact ⟨h1, (homology_iff h1 (rank_grid _ _) (rank_grid _ _)).2 h2,
    ⟨heavyCycles_sound h3, _, ⟨h5, not_boundary h6⟩, by rw [← pop_eq_wt]; exact h7⟩,
    ⟨heavyCycles_sound h4, _, ⟨h8, not_boundary h9⟩, by rw [← pop_eq_wt]; exact h10⟩⟩

/-- With equal distances these are the parameters `[[n, k, d]]`. -/
theorem css (h : c.Claim) (e : c.cycleDistance = c.cocycleDistance) :
    IsCss (grid c.length c.X) (grid c.length c.Z) c.dimension c.cycleDistance :=
  ⟨h.1, h.2.1, h.2.2.1.1, e ▸ h.2.2.2.1, .inl h.2.2.1.2⟩
end DistanceCert

/-- A cycle that is not a boundary. -/
structure NontrivialCert where
  length : Nat
  X : List Nat
  Z : List Nat
  cycle : Nat

namespace NontrivialCert
variable (c : NontrivialCert)

def faults : List Tag :=
  need (inKer c.length c.X c.cycle) .notCycle ++ need (!inSpan c.length c.Z c.cycle) .trivialCycle

def Claim : Prop := Nontrivial (grid c.length c.X) (grid c.length c.Z) (bits c.length c.cycle)

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_nil, inKer_iff] at h
  exact ⟨h.1, DistanceCert.not_boundary h.2⟩
end NontrivialCert

/-- The sum of the rows chosen by the bits of `s`. -/
def chosen : List Nat → Nat → Nat
  | [], _ => 0
  | r :: l, s => (if s % 2 = 1 then r else 0) ^^^ chosen l (s / 2)

theorem chosen_comb {n : Nat} (rows : List Nat) (s : Nat) : Comb n rows (bits n (chosen rows s)) := by
  induction rows generalizing s with
  | nil => exact bits_zero
  | cons r l ih =>
    unfold chosen
    split
    · refine .inr ?_
      rw [bits_xor, vec_add_comm (bits n r), f2_add_add]; exact ih _
    · refine .inl ?_
      rw [Nat.zero_xor]; exact ih _

/-- A vector with a list of rows whose sum it is. -/
structure FillingCert where
  length : Nat
  Z : List Nat
  vector : Nat
  filling : Nat

namespace FillingCert
variable (c : FillingCert)

def faults : List Tag := need (chosen c.Z c.filling == c.vector) .fillingMismatch

/-- The vector is a boundary, so it is not a nontrivial cycle for any `X`. -/
def Claim : Prop :=
  Boundary (grid c.length c.Z) (bits c.length c.vector) ∧
    ∀ m (X : Mat F2 m c.length), ¬ Nontrivial X (grid c.length c.Z) (bits c.length c.vector)

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_nil, beq_iff_eq] at h
  have h1 := comb_iff.1 (chosen_comb (n := c.length) c.Z c.filling)
  rw [h] at h1
  exact ⟨h1, fun _ _ hn => hn.2 h1⟩
end FillingCert

/-! ### Bases of the homology -/

/-- The rows of `B` are cycles, independent modulo boundaries, and generate all cycles modulo boundaries. -/
def HomologyBasis {a b k n : Nat} (Hx : Mat F2 a n) (Hz : Mat F2 b n) (B : Mat F2 k n) : Prop :=
  (∀ i, Cycle Hx (B i)) ∧ (∀ x, Boundary Hz (mv (tr B) x) → x = 0) ∧ ∀ v, Cycle Hx v → ∃ x, Boundary Hz (v - mv (tr B) x)

theorem HomologyBasis.dim {a b k n : Nat} {Hx : Mat F2 a n} {Hz : Mat F2 b n} {B : Mat F2 k n} (h : HomologyBasis Hx Hz B) :
    Homology Hx Hz k := by
  refine ⟨tr B, fun x => ?_, h.2.1, h.2.2⟩
  have h1 : mm Hx (tr B) = 0 := funext fun i => funext fun j => congrFun (h.1 j) i
  exact mm_eq_zero.1 h1 x

theorem grid_cons_mv {n : Nat} (r : Nat) (l : List Nat) (x : Vec F2 (l.length + 1)) :
    mv (tr (grid n (r :: l))) x = x 0 ∙ bits n r + mv (tr (grid n l)) fun i => x i.succ := by
  funext i
  show bits n r i * x 0 + _ = x 0 * bits n r i + _
  congr 1; grind

/-- Rows that raise the rank by their number are independent modulo the other rows. -/
theorem independent_modulo {n : Nat} {L Z : List Nat} (h : rank n (L ++ Z) = L.length + rank n Z) (x : Vec F2 L.length)
    (hx : Comb n Z (mv (tr (grid n L)) x)) : x = 0 := by
  have hle : ∀ L : List Nat, rank n (L ++ Z) ≤ L.length + rank n Z := by
    intro L
    induction L with
    | nil => exact Nat.le_of_eq (Nat.zero_add _).symm
    | cons r l ih =>
      unfold rank at ih ⊢
      show (if reduce (build n (l ++ Z)) r % 2 ^ n = 0 then build n (l ++ Z)
        else ((reduce (build n (l ++ Z)) r % 2 ^ n).log2, reduce (build n (l ++ Z)) r % 2 ^ n) :: build n (l ++ Z)).length ≤ _
      rw [List.length_cons]
      split
      · omega
      · rw [List.length_cons]; omega
  have hin : ∀ (L : List Nat) (x : Vec F2 L.length) (v : Vec F2 n), Comb n Z v → Comb n (L ++ Z) (v + mv (tr (grid n L)) x) := by
    intro L
    induction L with
    | nil => intro x v hv; rw [show mv (tr (grid n [])) x = 0 from rfl, vec_add_zero]; exact hv
    | cons r l ih =>
      intro x v hv
      rw [grid_cons_mv]
      have h1 := ih (fun i => x i.succ) v hv
      rcases F2.cases (x 0) with h0 | h0
      · rw [h0, zero_scale, vec_zero_add]; exact .inl h1
      · rw [h0, one_scale, vec_add_comm (bits n r), ← vec_add_assoc]
        refine .inr ?_
        rw [f2_add_add]; exact h1
  induction L with
  | nil => funext i; exact i.elim0
  | cons r l ih =>
    have h1 := hle l
    have h2 : (if reduce (build n (l ++ Z)) r % 2 ^ n = 0 then build n (l ++ Z)
        else ((reduce (build n (l ++ Z)) r % 2 ^ n).log2, reduce (build n (l ++ Z)) r % 2 ^ n) :: build n (l ++ Z)).length
        = l.length + 1 + rank n Z := h
    rw [grid_cons_mv] at hx
    split at h2
    · unfold rank at h1; unfold rank at h2; omega
    · rename_i hy
      rw [List.length_cons] at h2
      have h3 : rank n (l ++ Z) = l.length + rank n Z := by unfold rank at h2 ⊢; omega
      have h4 : ¬ Comb n (l ++ Z) (bits n r) := fun hc => hy ((comb_mem (build_good _) r).1 ((build_comb _ _).2 hc))
      rcases F2.cases (x 0) with h0 | h0
      · rw [h0, zero_scale, vec_zero_add] at hx
        exact succ_zero h0 (ih h3 _ hx)
      · refine absurd ?_ h4
        rw [h0, one_scale] at hx
        have := hin l (fun i => x i.succ) _ hx
        rwa [f2_add_add] at this

theorem comb_append {n : Nat} {L Z : List Nat} {v : Vec F2 n} (h : Comb n (L ++ Z) v) :
    ∃ x, Comb n Z (v - mv (tr (grid n L)) x) := by
  induction L generalizing v with
  | nil => exact ⟨0, by rw [mv_zero, vec_sub_zero]; exact h⟩
  | cons r l ih =>
    rcases h with h | h
    · obtain ⟨x, hx⟩ := ih h
      refine ⟨cons 0 x, ?_⟩
      rw [grid_cons_mv]
      show Comb n Z (v - ((0 : F2) ∙ bits n r + mv (tr (grid n l)) x))
      rwa [zero_scale, vec_zero_add]
    · obtain ⟨x, hx⟩ := ih h
      refine ⟨cons 1 x, ?_⟩
      rw [grid_cons_mv]
      show Comb n Z (v - ((1 : F2) ∙ bits n r + mv (tr (grid n l)) x))
      rwa [one_scale, f2_sub, ← vec_add_assoc, ← f2_sub]

/-- Cycles that form a basis of the homology. -/
structure BasisCert where
  length : Nat
  X : List Nat
  Z : List Nat
  cycles : List Nat

namespace BasisCert
variable (c : BasisCert)

def faults : List Tag :=
  need (orthogonal c.length c.X c.Z) .notComplex ++
  (need (orthogonal c.length c.X c.cycles) .notCycle ++
  (need (decide (rank c.length (c.cycles ++ c.Z) = c.cycles.length + rank c.length c.Z)) .notIndependent ++
  need (decide (rank c.length (c.cycles ++ c.Z) + rank c.length c.X = c.length)) .notGenerating))

def Claim : Prop :=
  IsComplex (grid c.length c.X) (grid c.length c.Z) ∧
    HomologyBasis (grid c.length c.X) (grid c.length c.Z) (grid c.length c.cycles)

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_cons, need_cons, need_nil, decide_eq_true_eq, decide_eq_true_eq, orthogonal_iff, orthogonal_iff] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun i => funext fun j => congrFun (congrFun h2 j) i, fun x hx => independent_modulo h3 x (comb_iff.2 hx), ?_⟩
  -- the cycles and the boundaries together span a space of the dimension of all cycles
  have hS : ∀ v, Comb c.length (c.cycles ++ c.Z) v → Cycle (grid c.length c.X) v := by
    have key : ∀ (L : List Nat), (∀ r ∈ L, Cycle (grid c.length c.X) (bits c.length r)) → ∀ v, Comb c.length L v →
        Cycle (grid c.length c.X) v := by
      intro L
      induction L with
      | nil => intro _ v hv; rw [show v = 0 from hv]; exact (ker_subspace _).zero
      | cons r l ih =>
        intro hL v hv
        rcases hv with hv | hv
        · exact ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) v hv
        · have := (ker_subspace _).add (ih (fun r hr => hL r (List.mem_cons_of_mem _ hr)) _ hv) (hL r List.mem_cons_self)
          rwa [f2_add_add] at this
    refine key _ fun r hr => ?_
    rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      exact funext fun j => congrFun (congrFun h2 j) ⟨i, hi⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      exact funext fun j => congrFun (congrFun h1 j) ⟨i, hi⟩
  have hd : HasDim (Comb c.length (c.cycles ++ c.Z)) (rank c.length (c.cycles ++ c.Z)) :=
    (HasDim.congr fun v => comb_iff).2 (rank_tr (rank_grid _ _))
  have hk := ker_grid c.length c.X
  rw [show c.length - rank c.length c.X = rank c.length (c.cycles ++ c.Z) by omega] at hk
  intro v hv
  obtain ⟨x, hx⟩ := comb_append ((HasDim.full hd hk hS v).2 hv)
  exact ⟨x, comb_iff.1 hx⟩
end BasisCert

/-- Row `row` of `X` and row `other` of `Z` have an odd number of common ones. -/
structure ClashCert where
  length : Nat
  X : List Nat
  Z : List Nat
  row : Nat
  other : Nat

namespace ClashCert
variable (c : ClashCert)

def faults : List Tag :=
  need (decide (c.row < c.X.length ∧ c.other < c.Z.length)) .indexRange ++
  need (pop c.length (c.X.getD c.row 0 &&& c.Z.getD c.other 0) % 2 == 1) .rowsCommute

/-- The pair is not a complex: one row of `Z` is a boundary and not a cycle. -/
def Claim : Prop :=
  ¬ IsComplex (grid c.length c.X) (grid c.length c.Z) ∧
    ∃ v, Boundary (grid c.length c.Z) v ∧ ¬ Cycle (grid c.length c.X) v

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_nil, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  rw [getD_lt _ h1, getD_lt _ h2] at h3
  have := clash (Hx := grid c.length c.X) (Hz := grid c.length c.Z) ⟨c.row, h1⟩ ⟨c.other, h2⟩ (by
    rw [product_entry]
    show (if pop c.length (c.X[c.row] &&& c.Z[c.other]) % 2 = 1 then (1 : F2) else 0) ≠ 0
    rw [ite_eq_left h3]; decide)
  exact ⟨this.1, _, this.2⟩
end ClashCert

/-! ### Products -/

/-- The rows of a matrix as numbers. -/
def rowsOf {n : Nat} : {m : Nat} → Mat F2 m n → List Nat
  | 0, _ => []
  | _ + 1, A => mask (A 0) :: rowsOf fun i => A i.succ

theorem rowsOf_length {m n : Nat} (A : Mat F2 m n) : (rowsOf A).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => unfold rowsOf; rw [List.length_cons, ih]

theorem rowsOf_get {m n : Nat} (A : Mat F2 m n) (i : Fin m) (h : i.val < (rowsOf A).length) : bits n ((rowsOf A)[i.val]) = A i := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    refine Fin.cases (fun h => ?_) (fun i h => ?_) i h
    · exact bits_mask _
    · exact ih (fun i => A i.succ) i (by rw [rowsOf_length]; exact i.isLt)

/-- The product of two check matrices, written out, with the dimension of its homology. -/
structure ProductCert where
  width : Nat
  first : List Nat
  otherWidth : Nat
  second : List Nat
  X : List Nat
  Z : List Nat
  dimension : Nat

namespace ProductCert
variable (c : ProductCert)

def one : Mat F2 c.first.length c.width := grid c.width c.first
def two : Mat F2 c.second.length c.otherWidth := grid c.otherWidth c.second

/-- The dimension `k₁ k₂ + t₁ t₂` from the ranks of the factors. -/
def expected : Nat :=
  (c.width - rank c.width c.first) * (c.otherWidth - rank c.otherWidth c.second) +
    (c.first.length - rank c.width c.first) * (c.second.length - rank c.otherWidth c.second)

def faults : List Tag :=
  need (c.X == rowsOf (productX c.one c.two)) .productXMismatch ++
  (need (c.Z == rowsOf (productZ c.one c.two)) .productZMismatch ++
  need (c.dimension == c.expected) .homologyMismatch)

/-- The listed rows are those of the product, which is a complex with homology of the stated dimension. -/
def Claim : Prop :=
  c.X = rowsOf (productX c.one c.two) ∧ c.Z = rowsOf (productZ c.one c.two) ∧
    IsComplex (productX c.one c.two) (productZ c.one c.two) ∧ Homology (productX c.one c.two) (productZ c.one c.two) c.dimension

theorem sound (h : c.faults = []) : c.Claim := by
  unfold faults at h
  rw [need_cons, need_cons, need_nil, beq_iff_eq, beq_iff_eq, beq_iff_eq] at h
  refine ⟨h.1, h.2.1, product_complex _ _, ?_⟩
  rw [h.2.2]
  have h1 := rank_grid c.width c.first
  have h2 := rank_grid c.otherWidth c.second
  exact kunneth (ker_dim h1) (ker_dim h2) (ker_dim (rank_tr h1)) (ker_dim (rank_tr h2))
end ProductCert

end CodingHomology
