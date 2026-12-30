import Door29.Skew
import Door29.Trace

/-!
# Rank of a normalized three-slice tensor

Each simple tensor contributes at most two intermediate columns in the
exterior flattening. At equality the two corresponding diagonal pieces
are projectors of trace one, so the trace of every summand is forced.
-/

namespace Door25.Lower
open Lean.Grind Semiring CommSemiring Ring Field
open Door25.LA

variable {K : Type} [Field K] {n m : Nat}

theorem trace_sum (X Y : Sq K n) :
    trace (X + Y).val = trace X.val + trace Y.val := fsum_add _ _

theorem two_sum (W : Fin m → Mat K n n) (h : ∀ s, TwoPieces (W s))
    (hsum : ∀ i j, fsum (fun s => W s i j) = ident i j) :
    n ≤ m + m ∧ (n = m + m → ∀ s, trace (W s) = 2) := by
  unfold TwoPieces at h
  obtain ⟨u, hu⟩ := Classical.skolem.mp h
  obtain ⟨v, hv⟩ := Classical.skolem.mp hu
  obtain ⟨w, hw⟩ := Classical.skolem.mp hv
  obtain ⟨z, hz⟩ := Classical.skolem.mp hw
  let A := concatCols (fun i s => u s i) (fun i s => w s i)
  let D := concatRows v z
  have ad : mm A D = ident := by
    funext i j
    rw [← hsum, mm, fsum_split]
    simp only [A, D, concatCols, concatRows, Fin.addCases_left, Fin.addCases_right,
      hz, fsum_add]
  refine ⟨factor_identity_le ad, ?_⟩
  intro eq s
  subst n
  have e : W s = pairPiece A D (s.castAdd m) (s.natAdd m) := by
    funext i j
    simp only [pairPiece, piece, A, D, concatCols, concatRows,
      Fin.addCases_left, Fin.addCases_right, hz]
  rw [e, pair_trace ad]
  exact (Semiring.ofNat_add 1 1).symm

def half (M : Mat K n n) : Mat K n n := fun i j => (2 : K)⁻¹ * M i j

theorem half_mul (A B : Mat K n n) (i j : Fin n) :
    mm (half A) B i j = (2 : K)⁻¹ * mm A B i j := by
  simp only [half, mm, mul_assoc, fsum_mul_left]

variable [IsCharP K 0]

theorem halve (x : K) : (2 : K)⁻¹ * (x+x) = x := by
  have t : (2 : K) = 1 + 1 := ofNat_add 1 1
  have d : x + x = 2 * x := by rw [t, right_distrib, one_mul]
  rw [d, ← mul_assoc, inv_mul_cancel two_ne_zero, one_mul]

theorem normalize_sum (X Y Z : Fin m → Sq K n) (B C : Sq K n)
    (sx : sumSq X = 1) (sy : sumSq Y = B) (sz : sumSq Z = C)
    (bb : B * B = -1) (cc : C * C = -1) (cb : C * B = -(B*C))
    (i j : Fin (three n)) :
    fsum (fun s => mm (half (flat (inverseBlocks B C)))
      (flat (koszul (X s) (Y s) (Z s))) i j) = ident i j := by
  let H := half (flat (inverseBlocks B C))
  calc
    _ = mm H (flat (koszul (sumSq X) (sumSq Y) (sumSq Z))) i j := by
      simp only [mm, flat_sum, ← fsum_mul_left]
      exact fsum_comm (fun s k => H i k * flat (koszul (X s) (Y s) (Z s)) k j)
    _ = _ := by
      rw [sx, sy, sz, half_mul, flat_mul, (clifford_inverse B C bb cc cb).1,
        flat_double, halve]

theorem normalize_trace (B C X Y Z : Sq K n) :
    trace (mm (half (flat (inverseBlocks B C))) (flat (koszul X Y Z))) =
      trace (X + (-B) * Y + (-C) * Z).val := by
  have v (i : Fin (three n)) :=
    half_mul (flat (inverseBlocks B C)) (flat (koszul X Y Z)) i i
  calc
    _ = (2 : K)⁻¹ * trace (mm (flat (inverseBlocks B C)) (flat (koszul X Y Z))) := by
      simp only [trace, v, fsum_mul_left]
    _ = _ := by
      rw [flat_mul, flat_trace, clifford_trace, trace_sum, halve]

def SimpleTriple (X Y Z : Sq K n) : Prop :=
  ∃ (x y : Fin n → K) (a b c : K),
    X = atom x y a ∧ Y = atom x y b ∧ Z = atom x y c

/-- Rank bound and the saturation equations for every term. -/
theorem triple_price (X Y Z : Fin m → Sq K n) (B C : Sq K n)
    (simple : ∀ s, SimpleTriple (X s) (Y s) (Z s))
    (sx : sumSq X = 1) (sy : sumSq Y = B) (sz : sumSq Z = C)
    (bb : B * B = -1) (cc : C * C = -1) (cb : C * B = -(B*C)) :
    three n ≤ m + m ∧
    (three n = m + m → ∀ s, trace (X s + (-B) * Y s + (-C) * Z s).val = 2) := by
  let W := fun s => mm (half (flat (inverseBlocks B C)))
    (flat (koszul (X s) (Y s) (Z s)))
  have pieces (s) : TwoPieces (W s) := by
    obtain ⟨x,y,a,b,c,hx,hy,hz⟩ := simple s
    unfold W
    rw [hx, hy, hz]
    exact two_left (koszul_two x y a b c) _
  obtain ⟨price, sat⟩ := two_sum W pieces (normalize_sum X Y Z B C sx sy sz bb cc cb)
  exact ⟨price, fun e s => (normalize_trace B C (X s) (Y s) (Z s)).symm.trans (sat e s)⟩

end Door25.Lower
