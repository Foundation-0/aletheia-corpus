/- Reading edition
Normalizes sheared polynomials to monic ones, tracks polynomial growth of combined bounds,
and inductively extends models one coordinate at a time to prove the model existence
hypothesis.
-/

import P.Siegel.P.PolynomialGrowthAndBoundedAlgebraicCalculus
set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusProjectiveFiltration.Height3
open MvPolynomial

theorem exists_bounded_shear_poly (h1 : hMulBound6) (hS : ShearToMonicLeadingTerm) {τ : Type} [Fintype τ] {f : MvPolynomial τ ℤ} {Y : ℕ} (hAtZero3 : f ≠ 0) (hf : productCoeff f Y) :
    ∃ (c : τ → ℕ) (N : ℤ) (Q : Polynomial (MvPolynomial τ ℤ)), N ≠ 0 ∧ (∀ i, 0 < c i ∧ c i ≤ 2 ^ Y) ∧
      Q.natDegree = f.totalDegree ∧ f.totalDegree ≤ Y ∧ Q.coeff f.totalDegree = C N ∧
      (∀ k, productCoeff (Q.coeff k) ((Y + 2) * Y + Y)) ∧ ∀ (L : Type) [Field L] (w : τ → L) (t : L),
        (Q.map (intPolyEval w)).eval t = aeval (fun i => w i + c i * t) f := by
  obtain ⟨c, N, hPos13, hc, a, b, d⟩ := hS τ f hAtZero3
  have hd := (h1 τ f _ _ hf).1
  refine ⟨c, N, _, hPos13, fun i => ⟨(hc i).1, ((hc i).2.trans (Nat.succ_le_succ hd)).trans Nat.lt_two_pow_self⟩, a, hd, b,
    fun k => (d _ _ hf k).mono (Nat.le_add_left _ _) ?_, fun L _ w t => shear_map_eval_eq_aeval w c t f⟩
  have : (Y : ℝ) + 2 ≤ 2 ^ (Y + 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := Y + 2)).le
  rw [pow_add _ _ Y, pow_mul]
  gcongr

theorem exists_monic_of_nonzero_lead {L τ : Type} [Field L] [CharZero L] {q : Polynomial (MvPolynomial τ ℤ)} {N : ℤ} {d : ℕ} (w : τ → L)
    {s : L} (hd : q.natDegree = d) (lc : q.coeff d = C N) (hPos13 : N ≠ 0) (s0 : (Polynomial.C s).coeff d = 0) :
    ∃ p : Polynomial L, p.Monic ∧ p.natDegree = d ∧
      (∀ k, p.coeff k = (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L)) ∧
      ∀ t, p.eval t = 0 ↔ (q.map (intPolyEval w)).eval t = s := by
  have n0 : (N : L) ≠ 0 := Int.cast_ne_zero.2 hPos13
  have co : ∀ k, ((q.map (intPolyEval w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).coeff k =
      (aeval w (q.coeff k) - (Polynomial.C s).coeff k) * (((N : ℚ)⁻¹ : ℚ) : L) := fun k => by
    rw [Polynomial.coeff_mul_C, Polynomial.coeff_sub, Polynomial.coeff_map, eval_hom_apply, Rat.cast_inv, Rat.cast_intCast]
  have le : ((q.map (intPolyEval w) - Polynomial.C s) * Polynomial.C (N : L)⁻¹).natDegree ≤ d := by
    refine (Polynomial.natDegree_mul_C_le _ _).trans ?_
    rw [Polynomial.natDegree_sub_C]
    exact hd ▸ Polynomial.natDegree_map_le
  have c1 := co d
  rw [s0, lc] at c1
  replace c1 := c1.trans (show _ = (1 : L) by simp [n0])
  refine ⟨_, Polynomial.monic_of_natDegree_le_of_coeff_eq_one d le c1,
    Polynomial.natDegree_eq_of_le_of_coeff_ne_zero le (c1 ▸ one_ne_zero), co, fun t => ?_⟩
  rw [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_C, mul_eq_zero, sub_eq_zero]
  exact or_iff_left (inv_ne_zero n0)

theorem val_ratCast3 {σ L F : Type} [Field L] [CharZero L] [Field F] [CharZero F] {T : σ → L} (φ : integralClosureSubring T →+* F) (q : ℚ) :
    val φ (q : L) = q := by
  have d0 : (q.den : F) ≠ 0 := Nat.cast_ne_zero.2 q.den_nz
  have e : (q : L) * q.den = q.num := by rw [Rat.cast_def]; field_simp
  have := val_mul52 φ (rat_mem_rational_hull T q) (natCast_mem _ q.den)
  rw [e, val_intCast2, val_natCast2] at this
  rw [Rat.cast_def (K := F), this]; field_simp

theorem exists_isAlgClosed_transcendenceBasis (R : Type) [Field R] (m : ℕ) : ∃ (L : Type) (_ : Field L) (_ : Algebra R L) (_ : IsAlgClosed L)
    (T : Fin m → L), IsTranscendenceBasis R T := by
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial (Fin m) R)) (nonZeroDivisors (MvPolynomial (Fin m) R))
  exact ⟨_, _, _, inferInstance, _, ((IsTranscendenceBasis.mvPolynomial (Fin m) R).algebraMap_comp
    (A := FractionRing (MvPolynomial (Fin m) R))).algebraMap_comp
    (A := AlgebraicClosure (FractionRing (MvPolynomial (Fin m) R)))⟩

theorem generic2 (h0 : GlobalSections2) {m : ℕ} {F : Type} [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) {X Z : ℕ}
    (hX : 2 ≤ X) (h : Indep S Z) : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L)
      (ev : integralClosureSubring T →+* F), ImportedModel S X Z T T ev 1 := by
  obtain ⟨L, _, _, _, T, hT⟩ : ∃ (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin m → L),
      IsTranscendenceBasis ℚ T := by
    obtain ⟨L, _, _, i, T, h⟩ := exists_isAlgClosed_transcendenceBasis ℚ m
    exact ⟨L, _, algebraRat.charZero L, i, T, by convert h; exact Subsingleton.elim _ _⟩
  obtain ⟨ev, hEv⟩ := (h0 _ L T hT F).1 S
  refine ⟨L, _, _, inferInstance, T, ev, hT, one_pos, Nat.one_le_two_pow, fun i => ?_, hEv,
    fun j => ⟨MvPolynomial.X j, permutation_expansion_mono (poly_bound_X j) (by omega), by simp⟩, (finrank_le_of_bound _ ?_).2, by simpa only [hEv] using h⟩
  · simpa using (diagonalEqualizer.coord3 (T := T) i).mono (by omega : 1 ≤ X) (one_le_two_pow_real X)
  · refine ⟨Unit, inferInstance, fun _ => 1, by simp; omega, fun x hx => ⟨fun _ => x, fun _ => ?_, by simp⟩⟩
    rw [range_algebraMap_eq]
    exact adjoin_subset_of_subfield (E := (baseKernel T).toSubfield) (fun a => a.2) (Set.range_subset_iff.2 (var_mem_adjoin T)) hx

theorem polyGrowth_combinedBound {f : ℕ → ℕ} (h : encodedChartWitness f) : encodedChartWitness fun X => scaledRootBound (f X) :=
  ((((((encodedChartWitness.const 2).mul h).mul h).add h).add (encodedChartWitness.const 1)).add (h.mul ((h.mul h).add h))).add h

theorem pow_mul_le_two_pow {ν n Y : ℕ} (h : ν ≤ 2 ^ Y) (h' : n ≤ 2 ^ Y) : ν ^ Y * n ≤ 2 ^ (Y * Y + Y) := by
  rw [pow_add, pow_mul]; exact Nat.mul_le_mul (Nat.pow_le_pow_left h Y) h'
theorem mul_le_of_factor_bounds2 {a b Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : b ≤ 2 ^ Y') : a * b ≤ 2 ^ (Y + Y') := by
  rw [pow_add]; exact Nat.mul_le_mul h h'
theorem le_two_pow_of_le_of_exponent_le {a Y Y' : ℕ} (h : a ≤ 2 ^ Y) (h' : Y ≤ Y') : a ≤ 2 ^ Y' := h.trans (Nat.pow_le_pow_right two_pos h')

theorem exists_exponent_lift_importedModel (h1 : hMulBound6) (hS : ShearToMonicLeadingTerm) (h0 : GlobalSections2) (h4 : HeightBoundStatement4) : ∃ e : ℕ, ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → productCoeff f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (baseHom2 : Fin m → L)
      (ev : integralClosureSubring T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → ImportedModel S' X Z T baseHom2 ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), ImportedModel S (X ^ e) Z T ξ ev N' := by
  have p2 := encodedChartWitness.id2.add encodedChartWitness.id2
  obtain ⟨e, he⟩ := ((polyGrowth_combinedBound p2).add (p2.mul p2)).add ((encodedChartWitness.const 8).mul encodedChartWitness.id2)
  refine ⟨e, fun m F _ _ _ S f Y hAtZero3 hf hS0 => ?_⟩
  obtain ⟨c, N₁, Q, hPos13, hc, nd, hNatDeg, lc, hQ, hQLast⟩ := exists_bounded_shear_poly h1 hS hAtZero3 hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T baseHom2 ev N X Z hXProp hZProp M => ?_⟩
  have he : scaledRootBound (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X hXProp
  refine ⟨by omega, ?_⟩
  have hCoeffLe : ∀ i, c i ≤ 2 ^ X := fun i => le_two_pow_of_le_of_exponent_le (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have hc0Ne : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, hw0, hwSucc⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = baseHom2 j :=
    ⟨Fin.cons 0 fun j => baseHom2 j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have hNCPos : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := mul_le_of_factor_bounds2 M.le (hCoeffLe 0)
  have hw : ∀ i, IsBoundedAlgebraic T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [hw0, mul_zero]; exact zero_boundedAlgebraic) fun j => by
    rw [Nat.cast_mul, mul_assoc, hwSucc]; exact boundedAlgebraic_mono (M.hs j) (Nat.le_add_right _ _)
  have hWMem : ∀ i, w i ∈ integralClosureSubring T := fun i => mem_of_natCast_mul_mem2 hNCPos (hw i).mem_adjoin
  have hValW : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [hw0, val_zero2]; field_simp; simp) fun j => by
    have := M.ev_eq_matrix_expression j
    rw [← hwSucc, val_mul52 ev (natCast_mem _ _) (hWMem _), val_natCast2] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, hpSpec⟩ := exists_monic_of_nonzero_lead w (s := 0) nd lc hPos13 (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, htFirst, ht, htLast⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aeval_mem _ hWMem _) (rat_mem_rational_hull T _)) (by
      have a := hQLast F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [hValW] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, val_mul52 ev (aeval_mem _ hWMem _) (rat_mem_rational_hull T _), val_aeval6 ev hWMem, val_ratCast3, Polynomial.coeff_map, eval_hom_apply]
      ring)
  have hQ' : ∀ k, productCoeff (Q.coeff k) (X + X) := fun k => permutation_expansion_mono (hQ k) (by omega)
  have hr := isBoundedAlgebraic_scaled_root2 h1 h4 M.basis nd (by omega) lc hPos13 hQ' hNCPos hν hw zero_boundedAlgebraic (by simp) ((hpSpec t).1 ht)
  have hA := pow_mul_le_two_pow hν (natAbs_le_of_const_polyBounded (lc ▸ hQ' _))
  have hProdPos : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos hNCPos _) (Int.natAbs_pos.2 hPos13)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA hProdPos
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos hNCPos hProdPos, le_two_pow_of_le_of_exponent_le (mul_le_of_factor_bounds2 hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (finrank_le_of_bound _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact boundedAlgebraic_mono (isBoundedAlgebraic_add2 (Y := scaledRootBound (X + X) + (X + X) * (X + X) + 4 * X) (boundedAlgebraic_mono (isBoundedAlgebraic_mul2 (natCast_boundedAlgebraic hA) (hw i)) (by omega))
      (boundedAlgebraic_mono (isBoundedAlgebraic_mul2 (natCast_boundedAlgebraic (mul_le_of_factor_bounds2 hν (hCoeffLe i))) hr) (by omega))) (by omega)
  · rw [val_add20 ev (hWMem i) (mul_mem (natCast_mem _ _) htFirst), val_mul52 ev (natCast_mem _ _) htFirst, val_natCast2, htLast, hValW]
  · obtain ⟨G, hG, hGPoly⟩ := M.poly j
    have hExpand : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, permutation_expansion_mono (polyBounded_aeval_comp hG fun i => coeffBound_linear_combo (hCoeffLe 0) (hCoeffLe i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← hGPoly]
    congr 2
    funext i
    simp [hw0, ← hwSucc]
    ring
  · have al : Algebra.IsAlgebraic (baseKernel T) L := M.basis.isAlgebraic_field
    have := finiteDimensional_adjoin_range (K := baseKernel T) baseHom2
    have hwMemAdjoin : ∀ i, w i ∈ IntermediateField.adjoin (baseKernel T) (Set.range baseHom2) :=
      Fin.cases (hw0 ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (hwSucc j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := spannedByAtMost_adjoin_root (K := IntermediateField.adjoin (baseKernel T) (Set.range baseHom2)) pm.ne_zero (fun k => by
      rw [range_algebraMap_eq, pc]; exact mul_mem (aeval_mem _ hwMemAdjoin _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [range_algebraMap_eq] at r1
    refine ((taggedMatrixRank_finrank _).trans r1).mono subset_rfl (adjoin_subset_of_subfield (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (baseKernel T) (Set.range baseHom2))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, hwMemAdjoin i⟩ : IntermediateField.adjoin (baseKernel T) (Set.range baseHom2)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))

theorem main_theorem_of_components4 (h1 : hMulBound6) (hS : ShearToMonicLeadingTerm) (h0 : GlobalSections2) (h4 : HeightBoundStatement4) : ModelExistence2 := by
  obtain ⟨e, st⟩ := exists_exponent_lift_importedModel h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, fun F _ _ _ S P BinaryPolynomial2 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := generic2 h0 S (Z := P ^ C) BinaryPolynomial2 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', ih⟩ := ih (e * C)
    have hPowPoly : encodedChartWitness fun P => P ^ C := ⟨C, fun _ _ => le_rfl⟩
    obtain ⟨a, ha⟩ := (((hPowPoly.add (encodedChartWitness.const 2)).mul hPowPoly).add hPowPoly).add encodedChartWitness.id2
    refine ⟨a * C' * e + 1, fun F _ _ _ S P BinaryPolynomial2 => ?_⟩
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := generic2 h0 S BinaryPolynomial2 h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, hAtZero3⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ hAtZero3 hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P BinaryPolynomial2
    obtain ⟨r, X, L, _, _, _, T, baseHom2, ev, N, hNBound, hNAux, hNSpec, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨stWitness, ξ, N', M'⟩ := st _ L T baseHom2 ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left hNSpec e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
end Siegel2.FrobeniusProjectiveFiltration.Height3
