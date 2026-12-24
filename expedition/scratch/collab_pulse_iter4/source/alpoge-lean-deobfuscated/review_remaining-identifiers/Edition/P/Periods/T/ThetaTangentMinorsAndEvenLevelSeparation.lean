/- Reading edition
Derives transformation laws for maximal minors of value and derivative matrices, relates
them to theta tangents and establishes separation modulo lattice shifts at even levels.
-/

import P.Periods.T.TraceDescentAndThetaJetData
import P.Periods.L.LevelTwoThetaDifferentialCriterion

namespace PeriodLatticeRealization

open Transcendence.K MvPolynomial Matrix

variable {g k N q q' r : ℕ} {ι : Type} {X : ArithmeticThetaSystem g k ⊤} {ψ : ι → V (Fin g) → ℂ} {E : V (Fin g) → ℂ}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem differentiableAt_affine_line {t : ℝ} (h : IsHolomorphicAtIdentity Ω t E) (a v : V (Fin g)) :
    DifferentiableAt ℝ (fun s : ℝ => E (a + s • v)) 0 := by
  obtain ⟨f, hf, e⟩ := h
  have d : Differentiable ℂ fun s : ℂ =>
      ex (t * ((hcLe2 a.1 + s • hcLe2 v.1) ⬝ᵥ (remaining_condition Ω a + s • remaining_condition Ω v))) * f (remaining_condition Ω a + s • remaining_condition Ω v) :=
    (differentiable_ex.comp (by unfold dotProduct; fun_prop)).mul (hf.comp (by fun_prop))
  simpa only [e, periodMap_add, periodMap_smul, Prod.fst_add, Prod.smul_fst, complexify_add, complexify_smul] using
    (d ((0 : ℝ) : ℂ)).hasDerivAt.comp_ofReal.differentiableAt

private theorem maximal_minors_column_shear_scale {T T' : Matrix ι (Option (Fin g)) ℂ} {α β : ℂ} {γ : Fin g → ℂ}
    (h₀ : ∀ l, T' l none = α * T l none) (h₁ : ∀ l i, T' l (some i) = β * T l (some i) + γ i * T l none) :
    rowMinor T' = (α * β ^ g) • rowMinor T := by
  funext I
  have e₁ : T'.submatrix I id = of fun r j => j.elim α (fun _ => 1) *
      (of fun r j => j.elim (T (I r) none) fun i => T' (I r) (some i)) r j := by
    ext r (_ | i) <;> simp [h₀]
  have e₂ : (of fun r (j : Option (Fin g)) => j.elim (T (I r) none) fun i => T' (I r) (some i)).det =
      (of fun r (j : Option (Fin g)) => j.elim 1 (fun _ => β) * T.submatrix I id r j).det := by
    refine (det_transpose _).symm.trans
      ((det_eq_of_forall_row_eq_smul_add_const (fun j => j.elim 0 γ) none rfl ?_).trans (det_transpose _))
    rintro (_ | i) r <;> simp [h₁]
  rw [rowMinor, e₁, det_mul_row, e₂, det_mul_row]
  simp [rowMinor, mul_assoc]

theorem homogeneous_relation_deriv_sum_zero [Fintype ι] (h : ∀ l, IsHolomorphicAtIdentity Ω q (ψ l)) {Q : MvPolynomial ι ℂ} {n : ℕ} (hQ : Q.IsHomogeneous n)
    (zero : ∀ a, eval (ψ · a) Q = 0) (a j) : ∑ l, eval (ψ · a) (pderiv l Q) * firstJetMatrix ψ a l j = 0 := by
  obtain _ | i := j
  · have e := congrArg (eval (ψ · a)) hQ.sum_X_mul_pderiv
    simpa [firstJetMatrix, zero, mul_comm] using e
  · have e := hasDerivAt_eval_comp (x := fun (s : ℝ) l => ψ l (a + s • (0, Pi.single i 1)))
      (fun l => (differentiableAt_affine_line (h l) a _).hasDerivAt) Q
    simp only [zero, zero_smul, add_zero] at e
    exact e.unique (hasDerivAt_const _ _)

theorem value_deriv_matrix_weighted_sum {α : Type} [Fintype α] {φ : α → ι → V (Fin g) → ℂ} (h : ∀ u l, IsHolomorphicAtIdentity Ω q (φ u l)) (w : α → ι → ℂ)
    (a l j) : firstJetMatrix (fun l x => ∑ u, w u l * φ u l x) a l j = ∑ u, w u l * firstJetMatrix (φ u) a l j := by
  obtain _ | i := j
  · rfl
  · exact (HasDerivAt.fun_sum fun u _ => (differentiableAt_affine_line (h u l) a _).hasDerivAt.const_mul (w u l)).deriv

theorem maximal_minors_mul_common_factor (h : ∀ l, IsHolomorphicAtIdentity Ω q (ψ l)) (hE : IsHolomorphicAtIdentity Ω q' E) (a) :
    rowMinor (firstJetMatrix (fun l x => ψ l x * E x) a) = E a ^ (g + 1) • rowMinor (firstJetMatrix ψ a) := by
  rw [pow_succ']
  refine maximal_minors_column_shear_scale (γ := fun i => deriv (fun s : ℝ => E (a + s • (0, Pi.single i 1))) 0)
    (fun l => mul_comm _ _) fun l i => ?_
  refine ((differentiableAt_affine_line (h l) a _).hasDerivAt.fun_mul (differentiableAt_affine_line hE a _).hasDerivAt).deriv.trans ?_
  simp only [firstJetMatrix, of_apply, Option.elim, zero_smul, add_zero]
  ring

private theorem hasDerivAt_theta_second_coordinate (h : CellAssignment Ω) (a : V (Fin g)) (i : Fin g) (b : LayeredIndex (Fin g) N) :
    HasDerivAt (fun s : ℝ => trivialAbelianVariety N Ω (a + (0, Pi.single i s)) b) (2 * Real.pi * Complex.I * jetMatrix N Ω a b (some i) +
      -(Real.pi * Complex.I * a.1 i) * jetMatrix N Ω a b none) 0 := by
  have d := (QuasiPeriodic.hasDerivAt_ex (((hasDerivAt_id (0 : ℂ)).const_mul (-(a.1 i : ℂ))).const_add (sym (point2 b) a : ℂ))).fun_mul
    (hasDerivAt_theta_shift h (a + point2 b) i)
  rw [← Complex.ofReal_zero] at d
  convert d.comp_ofReal using 1
  · funext s
    have e : hcLe2 (Pi.single i s) = Pi.single i (s : ℂ) := funext fun u => by
      simp only [hcLe2, Pi.single_apply]
      split_ifs <;> simp
    simp only [trivialAbelianVariety, jetMatrix, of_apply, jets, Option.elim, one_mul, ← tsum_mul_left, ← ex_add2]
    refine tsum_congr fun l => congrArg ex ?_
    simp only [sym, Prod.fst_add, Prod.snd_add, add_zero, complexify_add, e, dotProduct_add, dotProduct_single,
      Pi.add_apply, id]
    push_cast
    ring
  · simp only [jetMatrix, of_apply, id, Complex.ofReal_zero, mul_zero, add_zero]
    rw [jets, jets]
    simp only [Option.elim, one_mul]
    ring

theorem exists_scale_theta_tangent_minors (h : CellAssignment Ω) (N₀ : N ≠ 0) (a) : ∃ c : ℂ, c ≠ 0 ∧
    rowMinor (firstJetMatrix (fun b x => trivialAbelianVariety N Ω ((N : ℝ) • x) b) a) = c • tangent2 N Ω ((N : ℝ) • a) := by
  refine ⟨1 * (N * (2 * Real.pi * Complex.I)) ^ g,
    mul_ne_zero one_ne_zero (pow_ne_zero _ (mul_ne_zero (Nat.cast_ne_zero.2 N₀) Complex.two_pi_I_ne_zero)),
    maximal_minors_column_shear_scale (T := jetMatrix N Ω ((N : ℝ) • a)) (γ := fun i => N * -(Real.pi * Complex.I * ((N : ℝ) • a).1 i))
      (fun b => (one_mul _).symm) fun b i => ?_⟩
  have d := HasDerivAt.scomp (0 : ℝ) (h := fun s : ℝ => (N : ℝ) * s)
    (by simpa only [mul_zero] using hasDerivAt_theta_second_coordinate h ((N : ℝ) • a) i b) ((hasDerivAt_id (0 : ℝ)).const_mul (N : ℝ))
  have e (s : ℝ) : (N : ℝ) • (a + s • (0, Pi.single i 1)) = (N : ℝ) • a + (0, Pi.single i (N * s)) := by
    ext u <;> simp [Pi.single_apply]
  simp only [firstJetMatrix, of_apply, Option.elim, e]
  refine d.deriv.trans ?_
  rw [Complex.real_smul]
  push_cast
  ring

private theorem exists_level_two_index_lift (N₀ : N ≠ 0) (hN : Even N) : ∃ e : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) N, ∀ b, point2 (e b) = point2 b := by
  obtain ⟨m, rfl⟩ := hN.two_dvd
  have m₀ : 0 < m := Nat.pos_of_ne_zero (right_ne_zero_of_mul N₀)
  have m₁ : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m₀.ne'
  refine ⟨fun b => (fun i => ⟨b.1 i * m, Nat.mul_lt_mul_of_pos_right (b.1 i).2 m₀⟩,
    fun i => ⟨b.2 i * m, Nat.mul_lt_mul_of_pos_right (b.2 i).2 m₀⟩), fun b => ?_⟩
  ext i <;> simp only [point2, Nat.cast_mul, mul_div_mul_right _ _ m₁]

theorem even_level_theta_tangent_nonzero (N₀ : N ≠ 0) (hN : Even N) : TangentDeterminantNonzero g N := by
  intro Ω h a zero
  obtain ⟨e, he⟩ := exists_level_two_index_lift (g := g) N₀ hN
  refine level_two_tangent_criterion g Ω h a (funext fun I => Eq.trans (congrArg det ?_) (congrFun zero (e ∘ I)))
  ext r j
  simp only [jetMatrix, submatrix_apply, of_apply, Function.comp_apply, he]

theorem eq_add_shift_of_proportional_theta (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : Even N) {a a' : V (Fin g)} {c : ℂ}
    (e : trivialAbelianVariety N Ω a = c • trivialAbelianVariety N Ω a') : ∃ l, a = a' + localShiftPoint l := by
  obtain ⟨f, hf⟩ := exists_level_two_index_lift (g := g) N₀ hN
  have key (x : V (Fin g)) (b) : Transcendence.K.scaledTranslatedThetaChar 2 Ω ((2 : ℝ)⁻¹ • x) b = trivialAbelianVariety N Ω x (f b) := by
    rw [theta_const_eq_translate h, hf, Transcendence.K.scaledTranslatedThetaChar, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero]
  obtain ⟨l, hl⟩ := h.exists_lattice_of_levelTwo_proportional (a := (2 : ℝ)⁻¹ • a) (a' := (2 : ℝ)⁻¹ • a') (c := c) (funext fun b => by
    rw [Pi.smul_apply, key, key, e, Pi.smul_apply])
  refine ⟨(2 : ℤ) • l, ?_⟩
  rw [PiIExponential.latticePoint_zsmul, Int.cast_ofNat, ← smul_inv_smul₀ (two_ne_zero (α := ℝ)) a, hl, smul_add, smul_inv_smul₀ two_ne_zero]

end PeriodLatticeRealization
