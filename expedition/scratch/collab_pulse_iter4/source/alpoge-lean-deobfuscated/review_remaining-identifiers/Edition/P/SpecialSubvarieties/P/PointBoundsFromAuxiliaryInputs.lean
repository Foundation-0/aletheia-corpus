/- Reading edition
Bounds kernel-test dimensions via Lie subalgebras and solves a real inequality, then
combines these with auxiliary inputs to prove the packaged point-bound statement.
-/

import P.SpecialSubvarieties.I.InductiveHeightBoundStep

set_option autoImplicit false

noncomputable section
namespace ZilberPink3.P
open Siegel2 MixedShimura2 Matrix Complex MvPolynomial
open GrowthBounds (ScaleAtLeast65536 E slotDegree Le)
open MixedShimura2.Special2 (ComplexSubfield ht coordinateRatio projectiveHeight GlobalSections2)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
attribute [local irreducible] GrowthBounds.E
variable {g r M R : ℕ}

theorem exists_bounded_lie_cutting_out_family (G : GeometricAndArithmeticHypotheses) (l : auxiliaryForms) {𝔲 : Sub r} (D : AsympMonotone g r M 𝔲) {p : CoordinateFamily (g + r)} (hp : p ∈ siegelBlockMatrices g r) {n N : ℕ}
    (h : D.KernelTestBounds (D.toFamily2 p) n) (hn : n ≤ N) : ∃ 𝔥, MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal (0 : CoordinateFamily (0 + 0)) p) ∧ SizeAtMost2 𝔥 N ∧
      ∀ T ∈ siegelBlockMatrices g r, MixedShimura2.IsAdmissibleExtension 𝔥 (reindexedBlockDiagonal (0 : CoordinateFamily (0 + 0)) T) → T ∈ D.toFamily2 p := by
  have key : ∀ g' r' (hg : g = g') (hr : r = r') (β : CoordinateFamily (g + r) → CoordinateFamily (g' + r')), (∀ T i j,
      β T (i.cast (by rw [hg, hr])) (j.cast (by rw [hg, hr])) = T i j) → ∀ 𝔥 : Lie (g + r), ∃ hPrime7 : Lie (g' + r'),
        (∀ T, MixedShimura2.IsAdmissibleExtension hPrime7 (β T) ↔ MixedShimura2.IsAdmissibleExtension 𝔥 T) ∧ ∀ N, SizeAtMost2 𝔥 N → SizeAtMost2 hPrime7 N := by
    rintro _ _ rfl rfl β h 𝔥
    exact ⟨𝔥, fun T => by rw [show β T = T from Matrix.ext (h T)], fun _ => id⟩
  have e : ∀ i : Fin (g + r), i.cast (by simp) = blockIndexEquiv 0 0 g r (.inr i) := fun i => by
    induction i using Fin.addCases <;> ext <;> simp [blockIndexEquiv]
  obtain ⟨𝔥, T₀, hHMem, hTZero, hLe⟩ := h
  obtain ⟨γ, b1, T, b2, rfl⟩ := hLe.le (mem_orbit_hull _ (mem_own_lie_domain _ hp))
  obtain ⟨𝔨, hK⟩ := exists_conjugate_lie2 G γ 𝔥
  obtain ⟨hFirstCost, -, hFirstSize⟩ := eq_zero_of_posDef_adjoint_trace G l (fixes_low_of_mem_level_group l b1) hK
  obtain ⟨-, hSecond, hThird, -⟩ := hFirstSize T b2.1
  obtain ⟨hPrime7, c1, c2⟩ := key _ _ (zero_add g).symm (zero_add r).symm (reindexedBlockDiagonal 0) (fun T i j => by simp [e, reindexedBlockDiagonal]) 𝔨
  replace hSecond := hSecond (hHMem.mem_lie_domain_iff_admissible.1 b2)
  refine ⟨hPrime7, (c1 _).2 hSecond, c2 _ (budget_mono2 (hFirstCost _ hTZero) hn), fun T' _ h => ?_⟩
  obtain ⟨T', finiteness_branch_of_auxiliary_results, rfl⟩ := hThird.ge (hSecond.mem_lie_domain_iff_admissible.2 ((c1 _).1 h))
  exact hLe.ge ⟨γ, b1, T', hHMem.lie_domain_eq_of_admissible (hHMem.mem_lie_domain_iff_admissible.1 b2) ▸ finiteness_branch_of_auxiliary_results, rfl⟩

theorem family_dimension_lt_sq_add_one (l : auxiliaryForms) {𝔲 : Sub r} {D : AsympMonotone g r M 𝔲} (al : D.HasBoundedAnnihilatingPolynomial) {p : CoordinateFamily (g + r)} (hp : p ∈ siegelBlockMatrices g r) :
    D.complexDimension2 (D.toFamily2 p) < (g + r) ^ 2 + 1 := by
  obtain ⟨𝔭, a, b⟩ := (l.hMatrixInput g r).2.1
  have c := locus_dim_mono (show specialHull 𝔲 p ≤ 𝔭 from fun A h =>
    (a A).2 ((((l.hMatrixInput g r).2.2 p hp).2.2.2.2.2 𝔲 D.symm).1.2.1 A h)) p
  have d := AsympMonotone.fiber_dim_add_finrank_eq l al hp
  rw [(b p hp).2.2, mul_add, mul_one, ← sq] at c
  have := Nat.le_self_pow two_ne_zero (g + r)
  omega

theorem solve {n C Y U X N : ℝ} {c : ℕ} (c0 : 0 < c) (n1 : 1 ≤ n) (C0 : 0 ≤ C) (hPos13 : 0 ≤ N) (hYNonneg8 : 0 ≤ Y) (hN : N ≤ Y ^ c)
    (h : n ≤ C * N ^ (1 / ((2 * c : ℕ) : ℝ))) (hY : Y ≤ n * (U * X)) : n ≤ C ^ 2 * (U * X) := by
  have z0 : 0 ≤ N ^ (1 / ((2 * c : ℕ) : ℝ)) := Real.rpow_nonneg hPos13 _
  have hRootSqLe : (N ^ (1 / ((2 * c : ℕ) : ℝ))) ^ 2 ≤ Y := (pow_le_pow_iff_left₀ (by positivity) hYNonneg8 c0.ne').1 (by
    rwa [← pow_mul, one_div, Real.rpow_inv_natCast_pow hPos13 (by omega)])
  refine le_of_mul_le_mul_left ?_ (show 0 < n by linarith)
  nlinarith [pow_le_pow_left₀ (by linarith) h 2, mul_le_mul_of_nonneg_left (hRootSqLe.trans hY) (sq_nonneg C)]

theorem point_bounds_of_auxiliary_inputs (H : PointCountHypotheses) : PointBoundsFromAuxiliaryInputs := by
  intro hWeighted iso polynomial_cut_statement_holds hIsoAux hAux hAdmissible zilber_pink_statement_holds hPairExists g M lv r 𝔲 D R hEventually μ hμ 𝒢 h𝒢 a d t ar p hp hPower hLow
  classical
  have cl : ∀ s, heightBoundAtDim g r M s := fun s => by
    induction s with
    | zero => exact fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ s ih => exact heightBoundAtDim_succ H hWeighted iso polynomial_cut_statement_holds hAdmissible zilber_pink_statement_holds hPairExists lv ih
  obtain ⟨hLv, hLvAux⟩ := level_bound_large lv hEventually.1
  have level_seven_of_level_nine := lv.mono (show 7 ≤ 9 by norm_num) le_rfl
  have al := H.alg g M lv r 𝔲 D
  obtain ⟨a1, a2, t0⟩ := degree_height_of_input H.h0 ar
  obtain ⟨hRootSqLe, -⟩ := exists_root_of_pow_eq H.h0 (n := 2 * M ^ 2) (by have := lv.1; positivity)
  rw [show ex (1 / ((2 * M ^ 2 : ℕ) : ℂ)) = seq2 M by rw [seq2]; push_cast; rfl] at hRootSqLe
  obtain ⟨k, _, hAdjointPairs, hKAddTwo⟩ := a1.elim hRootSqLe
  have := Special2.numberField_sup_adjoin_range k hPower
  have fin := (Special2.orbit_finite_and_card_le_finrank k _ (Special2.mem_sup_adjoin_range k (coordinateRatio (D.θ p)))).1
  obtain ⟨n, hn⟩ : ∃ n, n = (Special2.HasBoundedDuplicationModel k (coordinateRatio (D.θ p))).ncard := ⟨_, rfl⟩
  have n1 : 1 ≤ n := hn ▸ (Set.ncard_pos fin).2 ⟨_, RingEquiv.refl ℂ, fun _ _ => rfl, rfl⟩
  have dg : extendedDegree (Sum.elim a (coordinateRatio (D.θ p))) (n * (d * (2 * M ^ 2))) := ⟨_, this, (Special2.finrank_sup_adjoin_le_of_orbit_bound
    (fun L c => (H.G.f.fieldTag L c).1) k hPower hn.ge).trans (Nat.mul_le_mul_left n hAdjointPairs), by
      rintro (i | i)
      exacts [le_sup_left (a := k) (hKAddTwo (.inl i)), Special2.mem_sup_adjoin_range k _ i]⟩
  have hb := cl _ 𝔲 D R hEventually μ hμ 𝒢 h𝒢 a _ t p hp t0 a2 dg hLow (family_dimension_lt_sq_add_one H.l al hp.1)
  obtain ⟨U, hU⟩ : ∃ U, U = E 45 (E (600 * ((g + r) ^ 2 + 1)) R) := ⟨_, rfl⟩
  have lR := GrowthBounds.le_E (600 * ((g + r) ^ 2 + 1)) R
  have hLeU : ∀ {x}, x ≤ E 45 R → x ≤ U := fun h => (h.trans (GrowthBounds.E_mono 45 lR)).trans_eq hU.symm
  have hE45 := hLeU (GrowthBounds.le_E 45 R)
  have hMono := hLv.mono hE45
  have hTwoLeU : (2 : ℝ) ≤ U := by exact_mod_cast le_trans (by norm_num) hMono
  have mU : ((2 * M ^ 2 : ℕ) : ℝ) ≤ U :=
    Nat.cast_le.2 (hLeU (GrowthBounds.up (GrowthBounds.le_E_one_of_Le hLv (Le.mono (j := 3) (Le.mul Le.discriminant_estimates_le_bound (Le.pow (Le.pairSub hLvAux) Le.discriminant_estimates_le_bound))))))
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (n * (d * (2 * M ^ 2)) : ℕ) + t + 2 := ⟨_, rfl⟩
  rw [← hY] at hb
  have d0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hOneLeN : (1 : ℝ) ≤ n := Nat.one_le_cast.2 n1
  have hTwoLe : (2 : ℝ) ≤ d + t + 2 := by linarith
  have hCastLe : ((n * (d * (2 * M ^ 2)) : ℕ) : ℝ) + 2 ≤ Y := by linarith
  have hTwoLeY : 2 ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) (n * (d * (2 * M ^ 2)))]
  have hYLe : Y ≤ n * (U * (d + t + 2)) := by
    have b1 : 1 ≤ (n : ℝ) * U := by nlinarith
    rw [hY, Nat.cast_mul, Nat.cast_mul]
    nlinarith [mul_le_mul_of_nonneg_left mU (mul_nonneg (by linarith : (0 : ℝ) ≤ n) d0),
      mul_le_mul_of_nonneg_right b1 (show 0 ≤ t + 2 by linarith)]
  have hGaloisConj : ∀ (σ : ℂ ≃+* ℂ), ∀ p' ∈ siegelBlockMatrices g r, (coordinateRatio (D.θ p') = fun i => σ (coordinateRatio (D.θ p) i)) →
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.KernelTestBounds (D.toFamily2 p') N := fun σ p' m e => by
    have w := scale2 hMono hTwoLeY (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (show E (600 * ((g + r) ^ 2 + 1)) R ≤ U from (GrowthBounds.le_E 45 _).trans_eq hU.symm)
    have hSolve := scale2 (y := Y) (e := 1) hMono hTwoLeY (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith))
      (le_trans (by norm_num) hMono)
    obtain ⟨N, b1, b2⟩ := hAux g M level_seven_of_level_nine r 𝔲 D R hEventually p' m _ _ (input_of_height_bound H.h0 (U := U)
      ((dg.map σ).of_dist_le2 le_rfl fun k h i => by rw [e]; exact h (.inr i))
      (fun i => by rw [e]; exact (logHeight_galois_invariant H.h0 σ _).trans_le ((hb i).trans w)) (by positivity) (by
        rw [Fintype.card_prod, Fintype.card_fin]
        exact hLeU (GrowthBounds.up (GrowthBounds.le_E_one_of_Le hLv (Le.mono (j := 1) (Le.mul (Le.pairSub hEventually.2.1) (Le.pairSub hEventually.2.1)))))))
    refine ⟨N, b1.trans ?_, b2⟩
    rw [pow_mul]
    refine (pow_le_pow_left₀ (by positivity) (discriminant_estimates_le_bound hMono hTwoLeY ?_) _).trans
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (hLeU le_rfl))
    generalize (U * Y) ^ U = W at hSolve ⊢
    have hWLe : W ≤ U * W := le_mul_of_one_le_left (by linarith) (by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hTwoLeU (show 0 ≤ U * W by linarith)]
  have ch : ∀ ξ ∈ Special2.HasBoundedDuplicationModel k (coordinateRatio (D.θ p)), ∃ p', coordinateRatio (D.θ p') = ξ ∧ D.complexDimension2 (D.toFamily2 p') = D.complexDimension2 (D.toFamily2 p) ∧
      p' ∈ StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a ∧ ¬ D.IsOptimalAt (StepFiber (siegelBlockMatrices g r) D.θ 𝒢 a) p' ∧
      ∃ N : ℕ, (N : ℝ) ≤ Y ^ (E 1 U * U) ∧ D.KernelTestBounds (D.toFamily2 p') N := by
    rintro _ ⟨σ, x, rfl⟩
    have s2 : σ (seq2 M) = seq2 M := x _ (hKAddTwo (.inr ()))
    obtain ⟨p', c, -⟩ := al.1.is_galois_of_algebraic_alg_closed σ s2 p hp.1
    obtain ⟨hFirstCond, hSum, hCubic, hLast⟩ := galois_conj_preserves_fiber H.G al h𝒢 (fun i => x _ (hKAddTwo (.inl i))) s2 c hp hLow
    exact ⟨p', hLast, hFirstCond, hSum, hCubic, hGaloisConj σ p' hSum.1 hLast⟩
  choose! f f1 f2 hCombined3 hConstraint hSpec12 using ch
  have c0 : 0 < E 1 U * U := Nat.mul_pos (lt_of_lt_of_le (by norm_num) (hMono.E 1)) (lt_of_lt_of_le (by norm_num) hMono)
  have c1 : 2 * (E 1 U * U) ≤ E 2 U :=
    GrowthBounds.le_E_succ_of_Le hMono (Le.mono (j := 2) (Le.mul Le.discriminant_estimates_le_bound (Le.mul (Le.pairSub le_rfl) (Le.pairSub (GrowthBounds.le_E 1 U)))))
  have hOneLePow : 1 ≤ Y ^ (E 1 U * U) := one_le_pow₀ (by linarith)
  have key : (n : ℝ) ≤ E 30 (E 2 U) * (⌊Y ^ (E 1 U * U)⌋₊ : ℝ) ^ (1 / ((2 * (E 1 U * U) : ℕ) : ℝ)) := by
    by_contra hc
    obtain ⟨q, m, j⟩ := hIsoAux g M level_seven_of_level_nine r 𝔲 D _ (size_params_mono hEventually (GrowthBounds.le_E_of_le 2 hE45)) 0 0 _ _ (Nat.zero_le _) (Nat.zero_le _) (by omega) c1
      (fiber_defined_by _ _ h𝒢 (GrowthBounds.le_E_of_le 2 hE45) (a := a) (K := ⊤) fun _ => trivial) 0 ⟨isSymm_zero, Subsingleton.elim (α := CoordinateFamily 0) _ _,
        (congrArg PosDef (Subsingleton.elim (α := Matrix (Fin 0) (Fin 0) ℝ) _ 1)).mpr PosDef.one⟩ (D.complexDimension2 (D.toFamily2 p))
      ⌊Y ^ (E 1 U * U)⌋₊ (fin.toFinset.image f) (Nat.le_floor (by rwa [Nat.cast_one])) (fun q m => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        replace x := fin.mem_toFinset.1 x
        obtain ⟨N, b1, b2⟩ := hSpec12 ξ x
        exact ⟨hCombined3 ξ x, f2 ξ x, exists_bounded_lie_cutting_out_family H.G H.l D (hCombined3 ξ x).1 b2 (Nat.le_floor b1)⟩) (fun q m q' m' e => by
        obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
        obtain ⟨baseHom2, x', rfl⟩ := Finset.mem_image.1 m'
        exact congrArg f ((f1 ξ (fin.mem_toFinset.1 x)).symm.trans ((ratios_eq_of_proportional e).symm.trans
          (f1 baseHom2 (fin.mem_toFinset.1 x'))))) (by
        rw [Finset.card_image_of_injOn (f := f) fun ξ x baseHom2 x' e => (f1 ξ (fin.mem_toFinset.1 x)).symm.trans
          (by rw [e]; exact f1 baseHom2 (fin.mem_toFinset.1 x')), ← Set.ncard_eq_toFinset_card _ fin, ← hn]
        exact lt_of_not_ge hc)
    obtain ⟨ξ, x, rfl⟩ := Finset.mem_image.1 m
    exact hConstraint ξ (fin.mem_toFinset.1 x) j
  have hSolution := solve c0 hOneLeN (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by linarith) (Nat.floor_le (by linarith)) key hYLe
  obtain ⟨N, b1, b2⟩ := hGaloisConj (RingEquiv.refl ℂ) p hp.1 rfl
  have hE33 := hMono.E 33
  have c2 : ((E 30 (E 2 U) : ℕ) : ℝ) * U ≤ E 33 U := by
    rw [GrowthBounds.E_comp]
    exact_mod_cast GrowthBounds.le_E_succ_of_Le hMono (Le.mono (j := 1) (Le.mul (Le.pairSub le_rfl) (Le.pairSub (GrowthBounds.le_E 32 U))))
  have finiteness_branch_of_auxiliary_results : Y ≤ (E 33 U * (d + t + 2)) ^ 2 := (hYLe.trans (mul_le_mul_of_nonneg_right hSolution (by positivity))).trans
    (le_trans (le_of_eq (by ring)) (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right c2 (show 0 ≤ d + t + 2 by linarith)) 2))
  refine ⟨N, (le_pow_of_le_scaled hE33 hTwoLe ?_).trans (pow_le_pow_right₀ (by linarith) ?_), b2⟩
  · refine ((b1.trans (pow_le_pow_left₀ (by linarith) finiteness_branch_of_auxiliary_results _)).trans ((pow_mul _ _ _).ge.trans
      (scale2 hE33 hTwoLe (by positivity) le_rfl (GrowthBounds.up c1)))).trans (le_mul_of_one_le_left (by positivity) ?_)
    exact Nat.one_le_cast.2 (le_trans (by norm_num) hE33)
  · simp only [hU, GrowthBounds.E_comp]
    exact GrowthBounds.E_mono_index (by omega) R

end ZilberPink3.P
