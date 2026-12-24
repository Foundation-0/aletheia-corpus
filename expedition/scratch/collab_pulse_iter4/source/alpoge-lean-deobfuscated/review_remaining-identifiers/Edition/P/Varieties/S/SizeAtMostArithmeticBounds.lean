/- Reading edition
Defines a size bound on number field elements via a row schedule and proves stability
under sums, products, inverses and determinants, then builds integral right inverses of
matrices with computable size bounds.
-/

import P.Varieties.D.DefinabilityLawsAndMainAssembly
import P.Varieties.B.BezoutCoefficientsInRingsOfIntegers
import P.Hypersurfaces.A.AlgebraicSizeArithmeticAndRoots
set_option autoImplicit false

namespace ProjectiveVarieties2.E.isEquivariant
open NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta
variable {K : Type} [Field K] [NumberField K]
def IsSizeBounded2 (H : ℝ) (k : ℕ) (x : K) : Prop := Size2 (rowSchedule k (finrank ℚ K) H) x

section
variable (degreeBounds3 : HeightScaleEstimates) {H : ℝ} (H1 : 1 ≤ H) {a b : ℕ} {x y : K}
include degreeBounds3 H1
theorem mono (h : IsSizeBounded2 H a x) (l : a ≤ b) : IsSizeBounded2 H b x := AlgebraicSize.mono h ((degreeBounds3 a b _ _ 0 H H finrank_pos H1).2.2.1 l le_rfl le_rfl)
theorem mul (h : IsSizeBounded2 H a x) (k : IsSizeBounded2 H b y) : IsSizeBounded2 H (a + b + 1) (x * y) := AlgebraicSize.mono (AlgebraicSize.mul h k) (degreeBounds3 a b _ 0 0 H H finrank_pos H1).2.2.2.1
theorem one_le_rowSchedule (a : ℕ) : 1 ≤ rowSchedule a (finrank ℚ K) H := H1.trans (degreeBounds3 a 0 _ 0 0 H H finrank_pos H1).1
theorem add (h : IsSizeBounded2 H a x) (k : IsSizeBounded2 H b y) : IsSizeBounded2 H (a + b + 4) (x + y) := by
  have p := (degreeBounds3 a b _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.1
  have q : (2 : ℝ) ≤ rowSchedule 2 (finrank ℚ K) H := by exact_mod_cast (degreeBounds3 0 0 _ 0 2 H H finrank_pos H1).2.1
  have r := (degreeBounds3 (a + b + 1) 2 _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.1
  rw [show a + b + 1 + 2 + 1 = a + b + 4 from rfl] at r
  exact AlgebraicSize.mono (AlgebraicSize.add h k) ((mul_le_mul p q zero_le_two (zero_le_one.trans (one_le_rowSchedule degreeBounds3 H1 (a + b + 1)))).trans r)
theorem size_inv_of_ne_zero (h : IsSizeBounded2 H a x) (x0 : x ≠ 0) : IsSizeBounded2 H (a + 4) x⁻¹ := by
  refine AlgebraicSize.mono (AlgebraicSize.size_inv_of_ne_zero le_rfl h x0) ((pow_le_pow_right₀ (one_le_rowSchedule degreeBounds3 H1 a) (show _ ≤ finrank ℚ K * 3 by have := finrank_pos (R := ℚ) (M := K); omega)).trans ?_)
  rw [pow_mul]
  have p := (degreeBounds3 a 0 _ 0 0 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.2.2.1
  have q := (degreeBounds3 (a + 1) 0 _ 0 3 H H (finrank_pos (R := ℚ) (M := K)) H1).2.2.2.2.1
  rw [show a + 1 + 3 = a + 4 from rfl] at q
  exact (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans (one_le_rowSchedule degreeBounds3 H1 a)) _) p 3).trans q
theorem hEvalNoneNeZero (h : IntegralSize (rowSchedule a (finrank ℚ K) H) x) : IsSizeBounded2 H a x := ⟨⟨1, one_pos, by simpa using one_le_rowSchedule degreeBounds3 H1 a, by simpa using h.1⟩, h.2⟩
theorem natCast_bounded {t : ℕ} (h : (t : ℝ) ≤ rowSchedule a (finrank ℚ K) H) : IsSizeBounded2 H a (t : K) := hEvalNoneNeZero degreeBounds3 H1 ⟨AlgebraicSize.natCast_bounded t, fun ι => by simpa using h⟩
theorem sizeBounded_zero (a : ℕ) : IsSizeBounded2 H a (0 : K) := by simpa using natCast_bounded (K := K) (t := 0) degreeBounds3 H1 (by simpa using zero_le_one.trans (one_le_rowSchedule degreeBounds3 H1 a))
theorem one2 (a : ℕ) : IsSizeBounded2 H a (1 : K) := by simpa using natCast_bounded (K := K) (t := 1) degreeBounds3 H1 (by simpa using one_le_rowSchedule degreeBounds3 H1 a)
omit degreeBounds3 H1 in
theorem neg2 (h : IsSizeBounded2 H a x) : IsSizeBounded2 H a (-x) := ⟨h.1.imp fun _ q => ⟨q.1, q.2.1, by simpa using q.2.2.neg⟩, fun ι => by simpa using h.2 ι⟩
theorem sum2 {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, IsSizeBounded2 H a (f i)) {n : ℕ} (c : Fintype.card ι ≤ n) : IsSizeBounded2 H (n * (a + 4)) (∑ i, f i) := by
  refine mono degreeBounds3 H1 (a := (Finset.univ : Finset ι).card * (a + 4)) ?_ (Nat.mul_le_mul_right _ c)
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact sizeBounded_zero degreeBounds3 H1 _
  | cons i s m k => rw [Finset.sum_cons, Finset.card_cons]; exact mono degreeBounds3 H1 (add degreeBounds3 H1 (h i) k) (le_of_eq (by ring))
theorem abelianProd {ι : Type} [Fintype ι] {f : ι → K} (h : ∀ i, IsSizeBounded2 H 0 (f i)) {n : ℕ} (c : Fintype.card ι ≤ n) : IsSizeBounded2 H n (∏ i, f i) := by
  refine mono degreeBounds3 H1 (a := (Finset.univ : Finset ι).card) ?_ c
  induction (Finset.univ : Finset ι) using Finset.cons_induction with
  | empty => exact one2 degreeBounds3 H1 _
  | cons i s m k => rw [Finset.prod_cons, Finset.card_cons]; exact mono degreeBounds3 H1 (mul degreeBounds3 H1 (h i) k) (le_of_eq (by ring))
theorem det {μ : Type} [Fintype μ] [DecidableEq μ] (A : Matrix μ μ K) (h : ∀ i j, IsSizeBounded2 H 0 (A i j)) {n : ℕ} (c : Fintype.card μ ≤ n) : IsSizeBounded2 H (n.factorial * (n + 4)) A.det := by
  rw [Matrix.det_apply]
  refine sum2 degreeBounds3 H1 (fun σ => ?_) (by rw [Fintype.card_perm]; exact Nat.factorial_le c)
  have p := abelianProd degreeBounds3 H1 (fun i => h (σ i) i) c
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> rw [e]
  · rwa [one_smul]
  · rw [Units.neg_smul, one_smul]; exact neg2 p

theorem exists_bounded_bezout_coefficients {c : ℕ} (red : ∀ D : ℕ, 0 < D → ∀ y : 𝓞 K, ∃ z : 𝓞 K, IntegralSize (D * rowSchedule c (finrank ℚ K) H) ((y - D * z : 𝓞 K) : K)) {ι : Type} [Fintype ι] (d : ι → K) {M n : ℕ} (M0 : 0 < M)
    (cn : Fintype.card ι ≤ n) (s : ∀ i, IsSizeBounded2 H a (d i)) (h : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → (∀ i, d i ∈ O) ∧ ∃ i, O.valuation (d i) = 1) :
    ∃ y : ι → K, ∑ i, y i * d i = 1 ∧ ∀ i, IsSizeBounded2 H ((n + 2) * (2 * a + c + 20)) (y i) ∧ ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → y i ∈ O := by
  classical
  obtain ⟨i₀, z⟩ := (h ⊤ (((⊤ : ValuationSubring K).valuation_eq_one_iff ⟨M, trivial⟩).1 (IsUnit.of_mul_eq_one ⟨(M : K)⁻¹, trivial⟩ (Subtype.ext (mul_inv_cancel₀ (Nat.cast_ne_zero.2 M0.ne')))))).2
  have z : d i₀ ≠ 0 := fun e => by simp [e] at z
  have hStepAux := size_inv_of_ne_zero degreeBounds3 H1 (s i₀) z
  obtain ⟨D, D_one_pos, hDBound, u⟩ := hStepAux.1
  obtain ⟨t, k, y, t0, hTLeD, ⟨t', htPrime⟩, e⟩ := exists_integral_combination_eq_divisor d i₀ D_one_pos ⟨_, u⟩ (inv_mul_cancel_right₀ z _) fun O o => (h O o).2
  choose q hq using red D D_one_pos
  have hTNeZero : (t : K) ≠ 0 := Nat.cast_ne_zero.2 t0.ne'
  have st : IsSizeBounded2 H (a + 4) (t : K) := natCast_bounded degreeBounds3 H1 ((Nat.cast_le.2 hTLeD).trans hDBound)
  let r : ι → K := fun i => ((y i - D * q (y i) : 𝓞 K) : K)
  have sr : ∀ i, IsSizeBounded2 H (a + 4 + c + 1) (r i) := fun i => hEvalNoneNeZero degreeBounds3 H1 ⟨(hq _).1, fun ι => ((hq _).2 ι).trans
    ((mul_le_mul_of_nonneg_right hDBound (zero_le_one.trans (one_le_rowSchedule degreeBounds3 H1 c))).trans (degreeBounds3 _ c _ 0 0 H H finrank_pos H1).2.2.2.1)⟩
  have hProdMem := mul degreeBounds3 H1 (add degreeBounds3 H1 st (neg2 (sum2 degreeBounds3 H1 (fun i => mul degreeBounds3 H1 (sr i) (s i)) cn))) hStepAux
  refine ⟨fun i => (t : K)⁻¹ * (r i + if i = i₀ then (t + -∑ i, r i * d i) * (d i₀)⁻¹ else 0), ?_, fun i => ⟨?_, fun O o => mul_mem ?_ (add_mem (int O _) ?_)⟩⟩
  · simp only [mul_assoc, add_mul (r _), ite_mul, zero_mul]
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    field_simp
    ring
  · refine mono degreeBounds3 H1 (mul degreeBounds3 H1 (size_inv_of_ne_zero degreeBounds3 H1 st hTNeZero) (add degreeBounds3 H1 (sr i) (b := a + 4 + n * (a + 4 + c + 1 + a + 1 + 4) + 4 + (a + 4) + 1) ?_)) (by nlinarith)
    split_ifs
    exacts [hProdMem, sizeBounded_zero degreeBounds3 H1 _]
  · have m : (t : K) * t' = M ^ k := by exact_mod_cast htPrime.symm
    rw [show (t : K)⁻¹ = t' * (M : K)⁻¹ ^ k by rw [inv_pow, ← m, mul_inv, mul_left_comm, mul_inv_cancel₀ fun e => pow_ne_zero k (Nat.cast_ne_zero.2 M0.ne') (by rw [← m, e, mul_zero]), mul_one]]
    exact mul_mem (natCast_mem O _) (pow_mem (by rw [← O.valuation_le_one_iff, map_inv₀, o, inv_one]) k)
  · split_ifs
    · rw [show (t + -∑ i, r i * d i) * (d i₀)⁻¹ = D * (d i₀)⁻¹ * ∑ i, q (y i) * d i by
        rw [← e, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by simp only [r]; push_cast; ring]
      exact mul_mem (int O ⟨_, u⟩) (sum_mem fun i _ => mul_mem (int O _) ((h O o).1 i))
    · exact zero_mem _

theorem exists_bounded_integral_solution_matrix {c σ : ℕ} (red : ∀ D : ℕ, 0 < D → ∀ y : 𝓞 K, ∃ z : 𝓞 K, IntegralSize (D * rowSchedule c (finrank ℚ K) H) ((y - D * z : 𝓞 K) : K)) {μ ν : Type} [Fintype μ] [DecidableEq μ] [Fintype ν]
    (A : Matrix μ ν K) {M : ℕ} (cs : Fintype.card μ + Fintype.card ν ≤ σ) (M0 : 0 < M) (s : ∀ i j, IsSizeBounded2 H 0 (A i j))
    (h : ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → (∀ i j, A i j ∈ O) ∧ ∃ I : μ → ν, O.valuation (A.submatrix id I).det = 1) : ∃ B : Matrix ν μ K, A * B = 1 ∧ ∀ i j,
      IsSizeBounded2 H ((σ + 1) ^ σ * (((σ + 1) ^ σ + 2) * (2 * (σ.factorial * (σ + 4)) + c + 20) + σ * (σ.factorial * (σ + 4) + 5) + 5)) (B i j) ∧ ∀ O : ValuationSubring K, O.valuation (M : K) = 1 → B i j ∈ O := by
  classical
  have cm : Fintype.card μ ≤ σ := by omega
  have cn : Fintype.card (μ → ν) ≤ (σ + 1) ^ σ := by
    rw [Fintype.card_fun]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right σ.succ_pos cm)
  obtain ⟨y, e, hy⟩ := exists_bounded_bezout_coefficients degreeBounds3 H1 red (fun I : μ → ν => (A.submatrix id I).det) M0 cn (fun I => det degreeBounds3 H1 _ (fun i j => s _ _) cm) fun O o => ⟨fun I => det_mem_valuationSubring2 O _ fun i j => (h O o).1 _ _, (h O o).2⟩
  refine ⟨∑ I, y I • ((1 : Matrix ν ν K).submatrix id I * (A.submatrix id I).adjugate), ?_, fun i j => ?_⟩
  · rw [Matrix.mul_sum, ← one_smul K (1 : Matrix μ μ K), ← e, Finset.sum_smul]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [Matrix.mul_smul, ← Matrix.mul_assoc, show A * (1 : Matrix ν ν K).submatrix id I = A.submatrix id I by ext; simp [Matrix.mul_apply, Matrix.one_apply], Matrix.mul_adjugate, mul_smul]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul, Matrix.adjugate_apply, Matrix.submatrix_apply, Matrix.one_apply]
  refine ⟨sum2 degreeBounds3 H1 (a := _ + _ + 1) (fun I => mul degreeBounds3 H1 (hy I).1 (sum2 degreeBounds3 H1 (a := _ + 1) (fun k => ?_) cm)) cn, fun O o => sum_mem fun I _ => mul_mem ((hy I).2 O o) (sum_mem fun k _ => mul_mem ?_
    (det_mem_valuationSubring2 O _ (updateRow_single_entry_mem (· ∈ O) O.zero_mem O.one_mem _ (fun _ _ => (h O o).1 _ _) _ _)))⟩
  · refine mono degreeBounds3 H1 (mul degreeBounds3 H1 (a := 0) ?_ (det degreeBounds3 H1 _ (updateRow_single_entry_mem (IsSizeBounded2 H 0) (sizeBounded_zero degreeBounds3 H1 0) (one2 degreeBounds3 H1 0) (A.submatrix id I) (fun _ _ => s _ _) j k) cm)) (by omega)
    split_ifs
    exacts [one2 degreeBounds3 H1 0, sizeBounded_zero degreeBounds3 H1 0]
  · split_ifs
    exacts [O.one_mem, O.zero_mem]
end

theorem computable_rowScheduleBound (k : ArithmeticComputability2) (c : ℕ) : Computable fun σ : ℕ => (σ + 1) ^ σ * (((σ + 1) ^ σ + 2) * (2 * (σ.factorial * (σ + 4)) + c + 20) + σ * (σ.factorial * (σ + 4) + 5) + 5) := by
  have A := fun {f g : ℕ → ℕ} a b => ((k f g).1 a b).1
  have M := fun {f g : ℕ → ℕ} a b => ((k f g).1 a b).2.1
  have p : Primrec fun σ : ℕ => (σ + 1) ^ σ := ((k _ _).1 Primrec.succ Primrec.id).2.2.1
  have f : Primrec fun σ : ℕ => σ.factorial * (σ + 4) := M ((k _ _).1 Primrec.id Primrec.id).2.2.2 (A Primrec.id (.const 4))
  exact (M p (A (A (M (A p (.const 2)) (A (A (M (.const 2) f) (.const c)) (.const 20))) (M Primrec.id (A f (.const 5)))) (.const 5))).to_comp
end ProjectiveVarieties2.E.isEquivariant

namespace ProjectiveVarieties2.E
open NumberField Module SmoothHypersurfaces2 SmoothHypersurfaces2.Vojta

theorem bounded_right_inverse_assembly : DirectionsIncluded → ArithmeticToolkit → SmallIdealGenerators → BoundedRightInverse := by
  rintro - e ⟨c, hc⟩
  refine ⟨_, isEquivariant.computable_rowScheduleBound e.addClosure c, fun σ μ ν K _ _ _ _ _ A M H cs M0 H1 s h => ?_⟩
  have d : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  have hOneLeHDisc : 1 ≤ H * |(discr K : ℝ)| := one_le_mul_of_one_le_of_one_le H1 d
  refine isEquivariant.exists_bounded_integral_solution_matrix e.heightBound19 hOneLeHDisc (fun D D_one_pos y => ((hc K D D_one_pos).2 y).imp fun z q => ⟨q.1, fun ι => (q.2 ι).trans (mul_le_mul_of_nonneg_left ?_ D.cast_nonneg)⟩) A cs M0
    (fun i j => AlgebraicSize.mono (s i j) ((le_mul_of_one_le_right (zero_le_one.trans H1) d).trans (e.heightBound19 0 0 _ 0 0 _ 0 finrank_pos hOneLeHDisc).1)) h
  exact (e.heightBound19 c c _ _ 0 _ _ finrank_pos d).2.2.1 le_rfl le_rfl (le_mul_of_one_le_left (zero_le_one.trans d) H1)
end ProjectiveVarieties2.E
