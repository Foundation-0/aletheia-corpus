
section Final
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem gap_shift (x y : R) : ev2 x y L.Gu = ev2 (x - 2) (y - 1) L.gap := by
  rw [e_gap, e_Gx]
  have h1 : x - 2 + ((2 : Int) : R) = x := by grind
  have h2 : y - 1 + ((1 : Int) : R) = y := by grind
  rw [h1, h2]

/-- **Gap-row identity.** `G(q, y) = Σᵢⱼ gap[i][j] (q-2)^i (y-1)^j` in every commutative ring. -/
theorem famG_rows (q y : R) : famG q y = ev2 (q - 2) (y - 1) L.gap := by
  rw [G_literal, gap_shift]
end Final

/-- The certified rows: 28 rows of 19 coefficients (`deg_q = 27`, `deg_y = 18`). -/
theorem gap_shape : L.gap.length = 28 ∧ L.gap.all (fun r => r.length == 19) = true := by
  decide +kernel
/-- All 532 gap coefficients are strictly positive. -/
theorem gap_allPos : allPos2 L.gap = true := by decide +kernel
theorem gap_nonneg : nonneg2 L.gap = true := by decide +kernel
theorem gap_head : headPos L.gap = true := by decide +kernel

section Pos
variable {R : Type} [CommRing R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R] [OrderedRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem ev1_nonneg {y : R} (hy : 0 ≤ y) : ∀ p : P1, nonneg1 p = true → 0 ≤ ev1 y p
  | [], _ => by simp only [ev1]; exact Std.le_refl _
  | a :: p, h => by
    simp only [nonneg1, Bool.and_eq_true, decide_eq_true_eq] at h
    have ha := OrderedRing.nonneg_intCast_of_nonneg (R := R) a h.1
    have hp := OrderedRing.mul_nonneg hy (ev1_nonneg hy p h.2)
    simp only [ev1]; grind

theorem ev2_nonneg {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) : ∀ p : P2, nonneg2 p = true → 0 ≤ ev2 x y p
  | [], _ => by simp only [ev2]; exact Std.le_refl _
  | a :: p, h => by
    simp only [nonneg2, Bool.and_eq_true] at h
    have ha := ev1_nonneg hy a h.1
    have hp := OrderedRing.mul_nonneg hx (ev2_nonneg hx hy p h.2)
    simp only [ev2]; grind

theorem ev2_pos {x y : R} (hx : 0 ≤ x) (hy : 0 ≤ y) (p : P2) (h : nonneg2 p = true)
    (hh : headPos p = true) : 0 < ev2 x y p := by
  match p, h, hh with
  | (a :: p1) :: p, h, hh =>
    simp only [nonneg2, nonneg1, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [headPos, decide_eq_true_eq] at hh
    have ha := OrderedRing.pos_intCast_of_pos (R := R) a hh
    have h1 := OrderedRing.mul_nonneg hy (ev1_nonneg hy p1 h.1.2)
    have h2 := OrderedRing.mul_nonneg hx (ev2_nonneg hx hy p h.2)
    simp only [ev2, ev1]; grind

/-- **K-11a gap theorem.** In every ordered commutative ring, `G(q, y) > 0` for `q ≥ 2, y ≥ 1`. -/
theorem famG_pos (q y : R) (hq : 2 ≤ q) (hy : 1 ≤ y) : 0 < famG q y := by
  rw [famG_rows]
  exact ev2_pos (by grind) (by grind) L.gap gap_nonneg gap_head

/-- Equivalently, `H(q, y², c(q) y³) < 0` on `q ≥ 2, y ≥ 1`. -/
theorem famH_neg (q y : R) (hq : 2 ≤ q) (hy : 1 ≤ y) : famH q (y ^ 2) (famc q * y ^ 3) < 0 := by
  have h := famG_pos q y hq hy
  unfold famG at h
  grind
end Pos

end CoreCertV2.GapRows
