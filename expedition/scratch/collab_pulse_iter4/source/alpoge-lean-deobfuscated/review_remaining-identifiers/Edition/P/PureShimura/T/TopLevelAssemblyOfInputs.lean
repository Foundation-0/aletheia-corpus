/- Reading edition
Combines the full list of auxiliary statements about Galois images, torsion, uniform
bounds and finiteness to derive the final statement for the given scheme.
-/

import P.PureShimura.P.PairedTorsionTransferStep

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
open Matrix PureShimura2.L PureShimura2.E.TorsionApproximation Module Filter NumberField
open Transfer4 (RulePiece queryKey Lower2 logT)
open E (ComplexSubfield toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Place2 Condition)
open SubdataAndModularForms (hMem8)
open A (hNBoundReal norm_mulVec_le_of_norm_le_one integralAuto_iff diagonal_equalizer_stable mem_normalizer_iff4 mem_tensor_iff2 norm_sub_le_of_le_of_le norm_add_le_of_le4)
open B (mem_fixing_subgroup_iff2 binaryEquiv)
variable {l : ℕ} [Fact l.Prime] {D : Datum2} {𝔱 V : RationalSubspace D.n} {N d : ℕ} {z : Vec2 D.n ℤ} {f : Polynomial ℤ}

theorem evalRight (vanishing_of_lattice_translates : BoundedFrobeniusPrime → EffectiveBoundStatement) (hIndex2 : NumberFieldGaloisIndex) (derivation_eq_fderiv_chart : FrobeniusValuationExistence) (unipotentCriterion_holds : UnipotentCriterion) (hPrimeBound11 : GaloisTwistNormalization) (wf : WellFormed) (hIgnore : LocalAlignmentMatrices) (hNormSmul : PrimeToPTorsionGeneration) (st : BoundedDiagonalTorsion) (ta : FixesCombinedOffsets) (hDiagLaws : rankInvariant)
    (sl : BoundedSymplecticDiagonalization) (subspace_conjugation_statement : CentralizerConjugationToTorus) (hSplitBound4 : PadicLevelBounds.FieldEnlargementBound) (S : Scheme2) : FieldEnlargementReduction S := by
  intro ch ty relfinrank_bounds_of_orbit_card f₀ D
  obtain ⟨c₁, ch⟩ := vanishing_of_lattice_translates ch
  obtain ⟨c₂, relfinrank_bounds_of_orbit_card⟩ := relfinrank_bounds_of_orbit_card D
  obtain ⟨c₃, tr⟩ := tor ta D
  obtain ⟨c₄, wf⟩ := wf D.n
  obtain ⟨auxConstant, hSplitBound4⟩ := hSplitBound4 ((D.n + 1) ^ (D.n + 1))
  obtain ⟨c₆, e₆⟩ : ∃ c, c = (c₃ + 1) * auxConstant + c₃ + c₂ + 1 + 1 := ⟨_, rfl⟩
  refine ⟨((D.n + 1) ^ (D.n + 1) * f₀ + c₆ + 4 + 1) * c₁ * (c₂ + 3) * c₄, fun k y R U t B _ G e K _ p v σ E x w 𝔱 δ₀ F kf s h hFinalCondition => ?_⟩
  have hTy := (ty D U y G.map9.1).1
  obtain ⟨s1, -, hSpecialize⟩ := st D U y G.map9.1.1
  obtain ⟨hFieldCondition, -, cm, -⟩ := hSpecialize e F
  obtain ⟨le, B', z, f, d, b', T⟩ := tr h
  obtain ⟨-, hSl, -, -, -, sF⟩ := sl D U y e 𝔱 B' z f d G.map9.1.1 F T le
  obtain ⟨fd, fr, hStructure, st'⟩ := kerFixedField T
  generalize hF : IntermediateField.adjoin ℚ (f.rootSet ℂ) = F₁ at *
  haveI := binaryEquiv F₁
  have hApply := hSplitBound4 F₁ F₁ _ B' fr hF.symm le_rfl fun x m => ⟨⟨f, T.right_base_of_compatible_forms.1, Polynomial.aeval_eq_zero_of_mem_rootSet m⟩,
    fun σ => T.right_base_of_compatible_forms.2.2.2.2 _ (hStructure σ x m)⟩
  obtain ⟨d₂, 𝓑, d0, hDegBound, hLeE, relfinrank_bounds_of_orbit_card⟩ := relfinrank_bounds_of_orbit_card k y R U t B ‹_› G p v σ E x w 𝔱 δ₀ s h
  obtain ⟨nReg, nb, hGSpec⟩ := G.map9.2
  obtain ⟨⟨Ω, hOmega, hOmegaMem, hOmegaSpec⟩, -⟩ := wf D.L e _ (killing_det_ne_zero D.mem) hFieldCondition hSl
  obtain ⟨r, hr⟩ : ∃ r, r = (discr F₁).natAbs * d * d₂ * p * nReg := ⟨_, rfl⟩
  have hFirstCondition := h.1
  have hRPos : 0 < r := by have := Int.natAbs_pos.2 (discr_ne_zero F₁); have := T.evalRight.1; have := hGSpec.1; rw [hr]; positivity
  have hDiscrNatAbsPos := Int.natAbs_pos.2 (discr_ne_zero K)
  choose τ t1 t2 using fun ω : Ω => hFinalCondition _ (hOmegaMem ω.2)
  choose l u _ l1 routing_lower_bound hSpanLe11 locUnif using fun ω : Ω => ch (hgLe2 F₁ ⊓ hgLe2 K) (τ ω) (r * (discr K).natAbs) 𝓑 ⟨F₁ ⊔ K, inferInstance,
    le_inf (EffectiveLieBound.B.fixing_antitone le_sup_left) (EffectiveLieBound.B.fixing_antitone le_sup_right)⟩ (fun ρ m => ⟨mem_fixing_subgroup_iff2.2 fun a i => (congrArg (τ ω)
      (mem_fixing_subgroup_iff2.1 m.1 _ (st' (τ ω)⁻¹ a i))).trans ((τ ω).apply_symm_apply a), (hgLe2 K).mul_mem ((hgLe2 K).mul_mem (t1 ω) m.2) (inv_mem (t1 ω))⟩)
    (by positivity) fun q O ρ a b c i => ⟨(hIndex2 F₁).2 q O ρ a (fun j => b (by rw [hr]; simp only [mul_assoc]; exact j.mul_right _)) c i,
      (hIndex2 K).2 q O ρ a (fun j => b (j.mul_left _)) c i⟩
  have hLPowDvdProd : ∀ ω, l ω ^ (c₂ + 3) ∣ ∏ ω, l ω ^ (c₂ + 3) := fun ω => Finset.dvd_prod_of_mem _ (Finset.mem_univ ω)
  have ne : ∀ ω, l ω ≠ p := fun ω j => l1 ω (by rw [hr, j]; exact ((dvd_mul_left _ _).mul_right _).mul_right _)
  refine ⟨∏ ω, l ω ^ (c₂ + 3), ⟨Finset.prod_pos fun ω _ => pow_pos (u ω).hp.1.pos _, fun p' v' σ' E' x' w' torusAlt δ' s' n' cn h' => ?_⟩, ?_⟩
  · obtain ⟨le', _, z', f', d', -, T'⟩ := tr h'
    obtain ⟨-, ca', -, hCa, -⟩ := sl D U y e torusAlt _ z' f' d' G.map9.1.1 F T' le'
    have lv := logT_three_mul v.hp.1 hFirstCondition fun j : p ∣ ∏ ω, l ω ^ (c₂ + 3) => let ⟨ω, _, i⟩ := (v.hp.1.prime.dvd_finset_prod_iff fun ω => l ω ^ (c₂ + 3)).1 j
      ne ω ((Nat.prime_dvd_prime_iff_eq v.hp.1 (u ω).hp.1).1 (v.hp.1.dvd_of_dvd_pow i)).symm
    have hLog := logT_three_mul v'.hp.1 h'.1 n'
    generalize ∏ ω, l ω ^ (c₂ + 3) = N at *
    refine fin hPrimeBound11 (a := hMem8 (queryKey (w (3 * N)).1)) (a' := (hMem8 (queryKey (w' (3 * N)).1))⁻¹) hFieldCondition hSl hOmegaSpec fun ω m => ?_
    obtain ⟨ω, rfl⟩ : ∃ ω' : Ω, ω'.1 = ω := ⟨⟨ω, m⟩, rfl⟩
    haveI := Fact.mk (u ω).hp.1
    haveI := binaryEquiv (F₁ ⊔ K)
    obtain ⟨ν, ⟨τ', hTauExt, algebraicCoord⟩, -⟩ := derivation_eq_fderiv_chart _ (u ω) (F₁ ⊔ K)
    have hAgree : ∀ {A : ComplexSubfield}, A ≤ F₁ ⊔ K → (τ ω)⁻¹ * (u ω).σ ∈ hgLe2 A → ∀ a ∈ A, τ' a = τ ω a := fun i j a m =>
      (algebraicCoord a (i m)).trans ((RingEquiv.symm_apply_eq _).1 (mem_fixing_subgroup_iff2.1 j a m))
    exact exists_isTwistedConj_transfer unipotentCriterion_holds hIgnore hNormSmul st hDiagLaws subspace_conjugation_statement R G hTy F s s' h h' T T' hSl ca' hCa hGSpec (ne ω) (fun j => n' (by
      rw [← j]; exact (dvd_pow_self _ (by omega)).trans (hLPowDvdProd ω))) (fun j => l1 ω (by rw [hr]; exact (j.mul_left _).mul_right _))
      (fun j => l1 ω (by rw [hr]; exact ((((j.mul_left _).mul_right _).mul_right _).mul_right _).mul_right _)) (hLPowDvdProd ω) cn
      (fun W => relfinrank_bounds_of_orbit_card _ W (fun j => l1 ω (by rw [hr, mul_assoc _ d₂]; exact ((j.mul_left _).mul_right _).mul_right _)) (routing_lower_bound ω)) lv hLog hTauExt
      (mem_fixing_subgroup_iff2.2 fun a m => (hAgree le_sup_right (hSpanLe11 ω).2 a m).trans (mem_fixing_subgroup_iff2.1 (t1 ω) a m)) ⟨(t2 ω).1, fun b m =>
        .trans (funext fun i => hAgree le_sup_left (hSpanLe11 ω).1 _ (by rw [one_mulVec]; exact sF b m i)) ((t2 ω).2 b m)⟩
  · have hLogAbsDiscrNonneg : 0 ≤ Real.log |(discr K : ℝ)| := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero K))
    have q0 : (1 : ℝ) ≤ p + E := by exact_mod_cast (by omega : 1 ≤ p + E)
    have hLogNonneg := Real.log_nonneg q0
    have hBNonneg : (0 : ℝ) ≤ B := B.cast_nonneg
    have hLogSumBound : Real.log (B + E + p : ℕ) ≤ B + Real.log (p + E) := by
      rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add, Real.exp_log (by linarith)]
      push_cast; nlinarith [Real.add_one_le_exp (B : ℝ)]
    have y2 : r ≤ (B + E + p) ^ c₆ := by
      have : B' ≤ (B + E + p) ^ c₃ := b'.trans (Nat.pow_le_pow_left (by omega) _)
      have : 0 < (B + E + p) ^ c₃ := by positivity
      rw [hr, e₆, pow_succ, pow_succ, pow_add, pow_add, pow_mul, pow_succ]
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (hApply.trans (Nat.pow_le_pow_left (by nlinarith) _))
        (T.evalRight.2.1.trans ‹_›)) (hDegBound.trans (Nat.pow_le_pow_left (by omega) _))) (by omega)) (by omega)
    have hLogLe := Real.log_le_log (Nat.cast_pos.2 hRPos) (Nat.cast_le.2 y2)
    have hLogLeSum := Real.log_le_log (by positivity) (Nat.cast_le.2 (hLeE.trans (by omega : E ≤ B + E + p)))
    rw [Nat.cast_pow, Real.log_pow] at hLogLe hLogLeSum
    have hIndexLe : ((hgLe2 F₁ ⊓ hgLe2 K).index : ℝ) ≤ ((D.n + 1) ^ (D.n + 1) * f₀ : ℕ) := Nat.cast_le.2 (Subgroup.index_inf_le.trans
      (Nat.mul_le_mul ((hIndex2 F₁).1.trans_le fr) ((hIndex2 K).1.trans_le kf)))
    rw [Nat.cast_mul r, Real.log_mul (by positivity) (by positivity), Nat.cast_natAbs, Int.cast_abs] at locUnif
    generalize (D.n + 1) ^ (D.n + 1) * f₀ = I at *
    obtain ⟨X, hX⟩ : ∃ X, X = B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2 := ⟨_, rfl⟩
    have hTwoLeX : 2 ≤ X := by linarith
    rw [← hX, Nat.cast_prod, pow_mul]
    refine le_trans (Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun ω _ => ?_) ((Finset.prod_const _).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by linarith)) (by simpa using hOmega)))
    rw [Nat.cast_pow, pow_mul, pow_mul, pow_succ X]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ((locUnif ω).trans (pow_le_pow_left₀ (by have := Real.log_natCast_nonneg r; positivity)
      (le_trans ?_ (mul_le_mul_of_nonneg_right (EffectiveLieBound.B.natCast_le_pow_self3 hTwoLeX _) (by linarith))) _)) _
    push_cast at hLogLeSum hLogLe hLogSumBound ⊢
    nlinarith [mul_le_mul_of_nonneg_left (show Real.log (B + E + p) ≤ X by linarith) (Nat.cast_nonneg c₆), Real.log_two_gt_d9,
      (Nat.cast_nonneg 𝓑.card : (0 : ℝ) ≤ _), (Nat.cast_nonneg I : (0 : ℝ) ≤ _)]

end PureShimura2.EffectiveLieBound.PrimePowerGaloisDescent
