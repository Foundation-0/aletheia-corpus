/- Reading edition
Defines matrices over a field that become entrywise integral after scaling by a power of
Q, proving closure under products, descent to ℚ, and basic eigenvector and embedding
lemmas.
-/

import P.PureShimura.S.ScalarDescentTransferMatrices
import P.PureShimura.T.TotallyRealEndomorphismFields
import P.Siegel.R.RiemannThetaSeriesConvergence

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.ScalarDescent
open Matrix Finset SubmoduleModel PureShimura2.L PureShimura2.Top.U Polynomial NumberField Filter
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum AdmissibleExtension Pair hasBoundedDenominator)
open SubdataAndModularForms (hPolar GaussianFiltrationData boundedUnitGenerators)
open E.Estimates31 (adCentralizer mem_centralizer_iff3 AuxVar2 optionExtend)
variable {F : Type} [Field F] [NumberField F] {b c d m Q i j : ℕ} {A : Matrix (Fin b) (Fin c) F}
variable (Q i A) in
def IsPowScaledIntegral : Prop := ∀ u v, (Q : F) ^ i * A u v ∈ integralClosure ℤ F
theorem IsPowScaledIntegral.mul {B : Matrix (Fin c) (Fin d) F} (h : IsPowScaledIntegral Q i A) (k : IsPowScaledIntegral Q j B) : IsPowScaledIntegral Q (i + j) (A * B) := fun u v => by
  rw [mul_apply, mul_sum]
  exact sum_mem fun l _ => by rw [pow_add, mul_mul_mul_comm]; exact mul_mem (h u l) (k l v)
theorem IsPowScaledIntegral.linearCombo2 {ρ : Fin b → SquareMatrix m ℚ} (h : IsPowScaledIntegral Q i A) (k : ∀ l, IsPowScaledIntegral Q j (hqMem3 F (ρ l))) (l) : IsPowScaledIntegral Q (i + j) (linearCombo2 F ρ (Aᵀ l)) := fun u v => by
  rw [repCombination_apply, Matrix.sum_apply, mul_sum]
  exact sum_mem fun l' _ => by rw [pow_add, Matrix.smul_apply, smul_eq_mul, mul_mul_mul_comm]; exact mul_mem (h l' l) (k l' u v)
theorem of_den_dvd_pow {A : Matrix (Fin b) (Fin c) ℚ} (h : ∀ u v, (A u v).den ∣ Q ^ i) : IsPowScaledIntegral Q i (hqMem3 F A) := fun u v => by
  obtain ⟨k, e⟩ := h u v
  rw [← Nat.cast_pow, e, mul_comm _ k, Nat.cast_mul, mul_assoc, show (_ : F) * hqMem3 F A u v = ((A u v).num : ℤ) by
    rw [← Rat.cast_intCast, ← Rat.den_mul_eq_num, Rat.cast_mul, Rat.cast_natCast]; rfl]
  exact mul_mem (natCast_mem _ _) (intCast_mem _ _)
theorem IsPowScaledIntegral.translateWitt (h : IsPowScaledIntegral Q i A) (u v) : ((Q ^ i : ℕ) : ℚ) * A.map (rationalTrace F) u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨z, e⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_trace (L := ℚ) (h u v))
  exact Subring.mem_bot.2 ⟨z, e.trans (by rw [← Nat.cast_pow, ← Rat.cast_natCast]; exact pm _ _ _)⟩
theorem IsPowScaledIntegral.down2 {L : LieLattice2 b} {η : SquareMatrix b F} {P : Matrix (Fin b) (Fin m) F} (l : AuxVar2 L η P) (h : IsPowScaledIntegral Q i A) {B : Matrix (Fin m) (Fin c) ℚ}
    (e : P * hqMem3 F B = η * A) (u v) :
    ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := by
  obtain ⟨Z, k⟩ := l.exists_int_matrix (of fun u v => ⟨_, h u v⟩)
  exact Subring.mem_bot.2 ⟨Z u v, congrFun₂ (l.eq_of_proj_mul_ratCastMatrix_eq (B := ((Q ^ i : ℕ) : ℚ) • B) (k.trans (by
    rw [show hqMem3 F (_ • B) = (Q : F) ^ i • hqMem3 F B from Matrix.ext fun _ _ => by simp [hqMem3], Matrix.mul_smul, e, ← Matrix.mul_smul]; rfl))) u v⟩
theorem eventually_den_dvd_factorial2 (A : Matrix (Fin b) (Fin c) ℚ) : ∀ᶠ N : ℕ in atTop, ∀ u v, (A u v).den ∣ N.factorial :=
  eventually_all.2 fun u => eventually_all.2 fun v => (eventually_ge_atTop _).mono fun _ => Nat.dvd_factorial (A u v).den_pos
theorem exists_eigenvector_of_left_mul {A : SquareMatrix b ℝ} {S : Matrix (Fin c) (Fin b) ℝ} {x : ℝ} (h : S * A = x • S) (n : S ≠ 0) : ∃ v ≠ 0, A *ᵥ v = x • v := by
  obtain ⟨u, hu⟩ := Function.ne_iff.1 n
  obtain ⟨v, a, e⟩ := exists_mulVec_eq_zero_iff.2 (exists_vecMul_eq_zero_iff.1 ⟨S u, hu, (congrFun (show S * (A - x • (1 : SquareMatrix b ℝ)) = 0 by
    rw [Matrix.mul_sub, h, Matrix.mul_smul, Matrix.mul_one, sub_self]) u :)⟩)
  exact ⟨v, a, by rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at e⟩
theorem integral_of_monic_relation {ω : F →+* SquareMatrix b ℚ} (i : Function.Injective ω) {w : F} {Z : SquareMatrix b ℤ} (e : Transfer4.queryKey Z = ω w) : IsIntegral ℤ w :=
  ⟨Z.charpoly, Z.charpoly_monic, i (by
    rw [map_zero, ← map_zero (Int.castRingHom ℚ).mapMatrix, ← Z.aeval_self_charpoly]
    exact (aeval_algHom_apply ω.toIntAlgHom w _).symm.trans ((congrArg (aeval · Z.charpoly) e.symm).trans
      (aeval_algHom_apply (Int.castRingHom ℚ).mapMatrix.toIntAlgHom Z _)))⟩
theorem map_ne_zero_of_ne_zero (τ : F →+* ℝ) (h : A ≠ 0) : A.map τ ≠ 0 := fun e => h (Matrix.ext fun u v => (map_eq_zero τ).1 (congrFun₂ e u v))
theorem map_smul_matrix (τ : F →+* ℝ) (f : F) : (f • A).map τ = τ f • A.map τ := Matrix.ext fun _ _ => map_mul τ _ _

theorem channelSide (exists_level_separating_family : boundedUnitGenerators) (reduction_framework_holds : BoundedCenterConfiguration) : linearGrowth := fun D₀ m₀ ρ₀ auxParam a₀ z₀ y₀ t₀ e₀ chartData2 pos n => by
  have p := chartData2.pair.1
  obtain ⟨s₀, -, -, h₀⟩ := chartData2.cut.chartData2
  have f₀ := fun i => (chartData2.cut.inv i).2.2.2
  have hInvProp := fun i => (p.inv i).2.2.2.2.2.1
  obtain ⟨q, q0, hq⟩ := exists_pos_rat_trace_eq_killing p h₀ f₀
  obtain ⟨B, hB⟩ := exists_partition_of_unity p pos chartData2.hCommutant2 s₀.1
  obtain ⟨Z₀, hAeval⟩ := Algebra.adjoin_mem_exists_aeval _ _ p.cm.2.2.2.2.2.1
  obtain ⟨N, ⟨⟨n1, hDecompRho⟩, hDecompB, hPeriod⟩, hPeriodN, hMonoLeft, hSmall⟩ := ((((eventually_all.2 fun k => eventually_den_dvd_factorial2 (ρ₀ k)).and (eventually_all.2 fun k => eventually_den_dvd_factorial2 (B k))).and
    ((eventually_all.2 fun k => eventually_den_dvd_factorial2 (e₀ k)).and (eventually_den_dvd_factorial2 auxParam))).and ((eventually_den_dvd_factorial2 auxParam⁻¹).and ((eventually_den_dvd_factorial2 a₀).and (eventually_den_dvd_factorial2 (killingMatrix2 D₀.L ℚ)⁻¹)))).exists
  have hFactPos := N.factorial_pos
  generalize N.factorial = N at *
  obtain ⟨C₁, c1⟩ := exists_biadditive_polarization (Siegel2.GaloisActionOnDomainPoints.posDef_quadratic_lower_bound (PrimeFiltrationFamily.twisted_killing_posDef h₀)) (of fun k l => (realSquareMatrix (ρ₀ k) * realSquareMatrix (ρ₀ l)).trace)
  obtain ⟨C₂, c2⟩ := exists_biadditive_polarization (Q := 1) (Siegel2.GaloisActionOnDomainPoints.posDef_quadratic_lower_bound .one) (realSquareMatrix a₀ * realSquareMatrix a₀)
  obtain ⟨seqWitness, exists_level_separating_family⟩ := exists_level_separating_family n
  obtain ⟨_, _, -, reduction_framework_holds⟩ := reduction_framework_holds D₀ y₀ t₀ chartData2.cut n
  obtain ⟨admWitness, hAdmissibleIdx⟩ := admissible_of_index (n * n)
  choose height_bound_of_offdiag hct using fun i => GaloisTransferData.ext s₀ (chartData2.cut.inv i).2.2.1
  generalize hK : N + 1 + (seqWitness + 1) * admWitness = K
  refine ⟨K * 20 + (height_bound_of_offdiag 0 + height_bound_of_offdiag 1 + C₁ + n * n * N ^ 2 * C₂ * m₀), q, fun D ι X t s₁ down2 b ex => ?_⟩
  generalize hc : K * 20 + (height_bound_of_offdiag 0 + height_bound_of_offdiag 1 + C₁ + n * n * N ^ 2 * C₂ * m₀) = c
  have hPowMono : ∀ {i j}, i ≤ j → (X + 2) ^ i ≤ (X + 2) ^ j := Nat.pow_le_pow_right (by omega)
  obtain ⟨liftData, -, hLiftSpec, integerLift⟩ := reduction_framework_holds D ι X t s₁ down2 b ex
  obtain ⟨-, S, hSFinite, hSSpec⟩ := exists_level_separating_family D X down2 s₁ b.2.2.2.2.1
  obtain ⟨F, _, _, _, ω, -, hω⟩ := SubdataAndModularForms.SpecialPointAlgebraicity.exists_totally_real_commutant_field s₁ liftData
  obtain ⟨ε, G, g⟩ := exists_control_assignment s₀ b hω
  have h₁ := b.2.2.2.1 _ h₀
  obtain ⟨τ, hTauEq⟩ : ∃ τ : (F →ₐ[ℚ] ℂ) → F →+* ℝ, ∀ φ x, φ x = τ φ x := ⟨fun φ => (IsTotallyReal.complexEmbedding_isReal φ.toRingHom).embedding,
    fun φ x => (ComplexEmbedding.IsReal.coe_embedding_apply _ x).symm⟩
  have hτ : ∀ x, (rationalTrace F x : ℝ) = ∑ φ, τ φ x := fun x => Complex.ofReal_injective (by
    simp only [Complex.ofReal_sum, ← hTauEq, Complex.ofReal_ratCast]; exact trace_eq_sum_embeddings ℂ (K := ℚ) (L := F) (x := x))
  obtain ⟨pt, baseIndicator, hWidthBound, hDistBound⟩ := hat (R := F) p
  obtain ⟨η, a2, hη⟩ := hDistBound ε g.c
  obtain ⟨j, -, hj⟩ := g.exists_scalar b s₀ baseIndicator
  have hEtaEigen2 : hqMem3 F a₀ * hqMem3 F a₀ * η = j • η := (commute_of_mem_adjoin rfl a2).trans (lie_statement_of_inputs hB fun u =>
    (mul_le_pow_add5 hη hWidthBound u).symm.trans ((congrArg (linearCombo2 F ρ₀ <| · *ᵥ u) hj).trans (smul_mem9 hη j u)))
  have hEtaIdem : η * η = η := lie_statement_of_inputs hB fun u => (mul_le_pow_add5 hη hη u).symm.trans ((congrArg (linearCombo2 F ρ₀ <| · *ᵥ u) g.g.id2).trans (hη u))
  have hEtaMulRho : ∀ k, η * hqMem3 F (ρ₀ k) = linearCombo2 F ρ₀ (εᵀ k) := fun k => by rw [← repCombination_single, ← hη, mulVec_single_one]; rfl
  have hScaledMap : (D₀.n : ℚ) • η.map (rationalTrace F) = (D.n : ℚ) • 1 := by
    rw [← mul_one (η.map _), ← hB, mul_sum, smul_sum, smul_sum]
    refine sum_congr rfl fun k _ => ?_
    have := fun l => congrFun₂ (g.lie_mem_range b s₀ s₁) l k
    rw [← mul_assoc, ← map_real_mul_rat, hEtaMulRho, map_functional_repCombination, ← smul_mul_assoc, ← smul_mul_assoc, smul_sum]
    simp only [Matrix.smul_apply, map_apply, smul_eq_mul, one_apply] at this
    simp [smul_smul, this]
  have := nontrivial_of_ne _ _ chartData2.pair.2
  have n0 := Nat.cast_ne_zero (R := ℚ).2 (GaloisTransferData.hNormLeR s₀).ne'
  have hEtaNeZero : η ≠ 0 := fun e => smul_ne_zero (Nat.cast_ne_zero.2 (GaloisTransferData.hNormLeR s₁).ne') one_ne_zero (hScaledMap.symm.trans (by simp [e]))
  have hGNeZero : G ≠ 0 := fun e => hEtaNeZero (lie_statement_of_inputs hB fun u => (hη u).symm.trans (by simp [← g.i, e]))
  have hEtaEigenReal : ∀ σ : F →+* ℝ, realSquareMatrix a₀ * realSquareMatrix a₀ * η.map σ = σ j • η.map σ := fun σ => by
    rw [← map_smul_matrix, ← hEtaEigen2, Matrix.map_mul, Matrix.map_mul, ratMatrix_map_ringHom]; rfl
  have hPairBound := fun σ => neg2 p pos chartData2.pair.2 (hEtaEigenReal σ) (map_ne_zero_of_ne_zero σ hEtaNeZero)
  have φ₀ : F →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have : Nonempty (Fin D.n) := ⟨⟨0, GaloisTransferData.hNormLeR s₁⟩⟩
  have fr : Module.finrank ℚ F ≤ n * n := (LinearMap.finrank_le_finrank_of_injective (f := ω.toRatAlgHom.toLinearMap) ω.injective).trans (by
    simpa [Module.finrank_matrix] using Nat.mul_le_mul down2 down2)
  obtain ⟨Δ, s, d0, d1, cod, s0, hDeltaSpec, hSubset, pr⟩ := hAdmissibleIdx F (ω.toRatAlgHom.toLinearMap ⁻¹' (Transfer4.queryKey '' S)) ((X + 2) ^ (seqWitness + 1) : ℕ) (N ^ 2 * j) fr
    (by exact_mod_cast (show 2 ≤ (X + 2) ^ 1 by simp).trans (hPowMono (by omega)))
    (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hFactPos.ne')) fun e => (hPairBound (τ φ₀)).ne (by rw [e, map_zero])) (fun f _ => by
      rw [← Submodule.apply_mem_span_image_iff_mem_span (f := ω.toRatAlgHom.toLinearMap) ω.injective, Set.image_preimage_eq_of_subset
        (f := ω.toRatAlgHom.toLinearMap)
        fun w m => (hω w).1 (hSFinite.le (Submodule.subset_span m))]
      exact hSFinite.ge ((hω _).2 ⟨f, rfl⟩)) fun w ⟨A, m, e⟩ => ⟨integral_of_monic_relation ω.injective e, fun φ => by
      obtain ⟨v, v0, k⟩ := exists_eigenvector_of_left_mul ((embedding_intertwines (τ φ) (g.logDeriv2 w)).trans (by rw [← Matrix.map_mul, Matrix.smul_mul, Matrix.one_mul, map_smul_matrix])) (map_ne_zero_of_ne_zero _ hGNeZero)
      have := hSSpec A m _ h₁ v
      rw [show A.map Int.cast = realSquareMatrix (ω w) from (Matrix.ext fun _ _ => (Rat.cast_intCast _).symm).trans (congrArg realSquareMatrix e), k, hPolar, mulVec_smul,
        smul_dotProduct, dotProduct_smul, smul_smul] at this
      have := le_of_mul_le_mul_right this ((PrimeFiltrationFamily.twisted_killing_posDef h₁).dotProduct_mulVec_pos v0)
      rw [hTauEq, Complex.norm_real]
      exact abs_le_of_sq_le_sq ((pow_two _).trans_le (this.trans (by rw [← Nat.cast_pow, ← pow_mul]; exact_mod_cast hPowMono (by omega)))) (by positivity)⟩
  obtain ⟨m, P, -, lt⟩ := E.Estimates31.localShiftPoint (L := ⟨0, by simp, by simp⟩) (mem_centralizer_iff3.2 fun x => by simp [ad]) hEtaIdem
  have lq : EmbeddingData η P := ⟨lt.perm_apply_eq_of_fixes_torsion, lt.inj, lt.exists_rat_mulVec_eq_proj⟩
  have hCommEta := fun A (h : Commute A (hqMem3 F a₀)) => show Commute A η from commute_of_mem_adjoin h (mem_adjoin_of_mem_adjoin_mul_self a2)
  choose ρ hρ using fun k => lq.ex (hCommEta _ (repCombination_commute_center p (Gᵀ k)))
  obtain ⟨a, ha⟩ := lq.ex (hCommEta _ ((Commute.refl _).smul_left (s * N)))
  have V : SquareAdjoinWitness ε G ρ₀ a₀ η P (s * N) j ρ a := ⟨lq, a2, hη, hEtaEigen2, hρ, ha, mul_ne_zero s0 (Nat.cast_ne_zero.2 hFactPos.ne'), hEtaNeZero, by
    rwa [mul_pow, mul_assoc]⟩
  choose e he using fun i => lq.ex (V.countable_algebraicClosure_rat (hInvProp i))
  obtain ⟨a', A_comp_add, ha'⟩ := V.up (Algebra.self_mem_adjoin_singleton _ _)
  have hz := fun Z φ => mem_intertwiner_iff.1 (aeval_pair_mem3 (mem_intertwiner_iff.2 ((embedding_intertwines (τ φ) ha').trans (congrArg (· * _) (ratMatrix_map_ringHom _ _))) :) Z :)
  have hz₀ := fun φ => (hz Z₀ φ).trans (congrArg (· * P.map (τ φ)) hAeval)
  have ht := fun i => g.slotDegree b (ex i).1 (ex i).2 (chartData2.cut.inv i).2.2.1
  have hTraceRel : ∀ x y, (hqMem3 F x, y) ∈ UniformPowerComparison P → D₀.n * y.trace = D.n * x.trace := fun x y h => by
    rw [lq.translateWitt h, AddMonoidHom.map_trace (rationalTrace F), map_rat_mul_real, ← smul_eq_mul, ← trace_smul, ← mul_smul_comm, hScaledMap, mul_smul_comm, mul_one, trace_smul,
      smul_eq_mul]
  have pp := V.pair2 hτ p g he ht f₀ (hPairBound (τ φ₀)) hz₀ (Algebra.adjoin_le (Set.singleton_subset_iff.2 (ratMatrix_mem_adjoin A_comp_add)) (aeval_mem_adjoin_singleton _ _))
    h₀ h₁ (fun i => ⟨(integerLift i).1, (integerLift i).2.1, (ex i).2, (integerLift i).2.2.1⟩) hLiftSpec (mul_left_cancel₀ n0 (by
      rw [hTraceRel _ _ (he 0), hTraceRel _ _ (he 1), trace_eq_rank_of_idempotent4 (p.inv 0).2.2.2.1, trace_eq_rank_of_idempotent4 (p.inv 1).2.2.2.1, p.cross.1]))
  have d := V.det p
  obtain ⟨r, hrPos, r1, r2⟩ := b.1
  generalize hQ : N * r * Δ = Q
  have fin : ∀ i ≤ 20, ∀ A : SquareMatrix m ℚ, (∀ u v, ((Q ^ i : ℕ) : ℚ) * A u v ∈ (⊥ : Subring ℚ)) → hasBoundedDenominator ((X + 2) ^ c) A := fun i l A h =>
    GaloisTransferData.den_dvd_iff_mul_mem_range.2 ⟨_, by rw [← hQ]; positivity, (Nat.pow_le_pow_left (show Q ≤ (X + 2) ^ K by
      rw [← hQ, ← hK, pow_add, pow_succ, pow_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul (GaloisTransferData.scale_le_level_bound _ _) (by omega)) (by exact_mod_cast d1)) _).trans
      ((pow_mul _ _ _).symm.trans_le (hPowMono ((Nat.mul_le_mul_left _ l).trans (by omega)))), h⟩
  have iN : ∀ {b} {A : SquareMatrix b ℚ}, (∀ u v, (A u v).den ∣ N) → IsPowScaledIntegral Q 1 (hqMem3 F A) := fun h => of_den_dvd_pow fun u v =>
    (h u v).trans ⟨r * Δ, by rw [← hQ, pow_one, mul_assoc]⟩
  have hIntegral : ∀ {b c} {A : Matrix (Fin b) (Fin c) F}, (∀ w, ∀ Z ∈ S, Transfer4.queryKey Z = ω w → ∀ u v, (r : ℚ) * (w • A).map (rationalTrace F) u v ∈ (⊥ : Subring ℚ)) →
      IsPowScaledIntegral Q 1 A := fun {_ _ A} h u v => by
    have := cod (r * A u v) fun w ⟨Z, m, e⟩ => (Subring.mem_bot.1 (h w Z m e u v)).imp fun z e => by
      rw [e, mul_left_comm, ← Rat.cast_natCast]; exact pm _ _ _
    convert mul_mem (natCast_mem _ N) (show _ ∈ integralClosure ℤ F from this) using 1
    rw [← hQ]; push_cast; ring
  have cl : ∀ {b c} {ψ : SquareMatrix b ℚ} (A : Matrix (Fin b) (Fin c) F), ψ.det ≠ 0 → hqMem3 F ψ⁻¹ * (hqMem3 F ψ * A) = A := fun A h => by
    rw [← Matrix.mul_assoc, ← castMatrix_mul6, nonsing_inv_mul _ h.isUnit, castMatrix_one4, Matrix.one_mul]
  have hIntMul := (iN hSmall).mul (hIntegral (A := hqMem3 F (killingMatrix2 D₀.L ℚ) * G) fun w Z _ e u v => by
    have k : hqMem3 F (killingMatrix2 D₀.L ℚ) = killingMatrix2 D₀.L F := Matrix.ext fun _ _ => Rat.cast_intCast _
    rw [g.g.dualValuation (k ▸ scaleFactor5.SpanProjection.IsAdCompatible.killingMatrix2 fun x => (mem_centralizer_iff3.1 g.c x).symm) (C := ω w * ι) (by
      rw [castMatrix_mul6, ← Matrix.mul_assoc, g.o, Matrix.smul_mul, g.i]), ← g.killingMatrix2, ← e]
    simp only [mul_apply, transpose_apply, mul_sum, sum_mul, ← mul_assoc, mul_right_comm (r : ℚ)]
    refine sum_mem fun _ _ => sum_mem fun l _ => mul_mem (mul_mem ?_ (intCast_mem _ _)) (intCast_mem _ _)
    obtain ⟨k, e⟩ := r2 l u
    rw [e, mul_comm _ k, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num]
    exact mul_mem (natCast_mem _ _) (intCast_mem _ _))
  rw [cl _ (killing_det_ne_zero D₀.mem)] at hIntMul
  have hEtaDenom : IsPowScaledIntegral Q 5 η := fun u v => by
    rw [← mul_one η, ← castMatrix_one4, ← hB, ratCastMatrix_sum, mul_sum, Matrix.sum_apply, mul_sum]
    refine sum_mem fun k _ => ?_
    rw [castMatrix_mul6, ← mul_assoc η, hEtaMulRho, ← g.i]
    exact (((hIntMul.mul (of_den_dvd_pow (i := 1) fun u v => (r2 u v).trans ⟨N * Δ, by rw [← hQ]; ring⟩)).linearCombo2 (fun l => iN (n1 l)) k).mul (iN (hDecompRho k))) u v
  obtain ⟨O, hO⟩ := lt.int
  have hODenom : IsPowScaledIntegral Q 0 (O.map (optionExtend F)) := fun u v => by rw [pow_zero, one_mul]; exact (O u v).2
  have hPDenom : IsPowScaledIntegral Q 5 P := hO ▸ hEtaDenom.mul hODenom
  have down2 : ∀ i A B, (A, B) ∈ UniformPowerComparison P → Commute A η → IsPowScaledIntegral Q i A → ∀ u v, ((Q ^ i : ℕ) : ℚ) * B u v ∈ (⊥ : Subring ℚ) := fun i A B h c k =>
    (k.mul hODenom).down2 lt ((progression2.1 h).trans (by rw [hO, ← Matrix.mul_assoc, c.eq, Matrix.mul_assoc]))
  have hAZeroComm : ∀ x : Algebra.adjoin ℚ (insert a₀ (Set.range ρ₀)), a₀ * x = x * a₀ := fun x => Algebra.commute_of_mem_adjoin_of_forall_mem_commute x.2
    (by rintro _ (rfl | ⟨k, rfl⟩); exacts [rfl, (p.lie k k).2.2])
  choose κ hκ using fun x => lq.ex (V.countable_algebraicClosure_rat (hAZeroComm x))
  refine ⟨m, ρ, coordForm P auxParam, a, _, e, ⟨⟨s₁, h₁, b.2.2.2.2.1.trans (by exact_mod_cast (show X ≤ (X + 2) ^ 1 by simp).trans (hPowMono (by omega))),
    fun i => (integerLift i).2.2.1⟩, ⟨pp, (V.scaleParameter p (hPairBound (τ φ₀))).1, ?_⟩, fun x h k => ?_, fun i x h k => ?_, ⟨fun k => fin 3 (by omega) _
      (down2 _ _ _ (hρ k) (hCommEta _ (repCombination_commute_center p _)) (hIntMul.linearCombo2 (fun l => iN (n1 l)) k)), fin 11 (by omega) _
      (((show IsPowScaledIntegral Q 5 Pᵀ from fun u v => hPDenom v u).mul (iN hPeriod)).mul hPDenom).translateWitt, fin 2 (by omega) _ ?_, GaloisTransferData.den_dvd_iff_mul_mem_range.2 ⟨_, one_pos, le_rfl,
      down2 0 _ _ ha (hCommEta _ ((Commute.refl _).smul_left _)) fun u v => ?_⟩, ?_, fun i => ⟨?_, fin 1 (by omega) _
      (down2 _ _ _ (he i) (V.countable_algebraicClosure_rat (hInvProp i)) (iN (hDecompB i)))⟩⟩, q0, fun i v h f => ?_, fun v => ?_⟩,
    ⟨⟨⟨⟨κ, lq.huSpec3 (hκ 1) one_pair_mem castMatrix_one4⟩, fun x y => lq.huSpec3 (hκ _) (mul_le_pow_add5 (hκ x) (hκ y)) (castMatrix_mul6 _ _)⟩, lq.huSpec3 (hκ 0) zero_mem4 ratCastMatrix_zero,
      fun x y => lq.huSpec3 (hκ _) (add_bound (hκ x) (hκ y)) (map_add (ratMatrixAlgHom F) _ _)⟩, fun r => lq.huSpec3 (A' := algebraMap ℚ _ r) (hκ _) (algebraMap_mem (UniformPowerComparison P) r)
      ((ratMatrixAlgHom F).commutes r)⟩, fun x => ⟨lq.stabilizer_proj_eq_of_cond_indep (hκ x) ha ((Commute.map (hAZeroComm x).symm (ratMatrixAlgHom F)).smul_right _), fun ⟨k, hkLe, k1_2, h⟩ => fin 0 (by omega) _
      (down2 _ _ _ (hκ x) (V.countable_algebraicClosure_rat (hAZeroComm x)) (of_den_dvd_pow fun u v => (h u v).trans (le_antisymm k1_2 hkLe).dvd)), fun k h => lq.huSpec3 (hκ x) (V.rep_basis_mem_pairs p g k) (congrArg _ h),
      fun i h => lq.huSpec3 (hκ x) (he i) (congrArg _ h), fun y h => adjoin_eq_ev (hκ x) (hκ y) ((castMatrix_mul6 _ᵀ _).symm.trans ((congrArg _ h).trans (castMatrix_mul6 _ _))),
      fun h => ?_⟩, ?_⟩
  · have J := fun φ => mem_intertwiner_iff.1 (exp_pair_mem (smul_mem9 (mem_intertwiner_iff.2 (V.J (y := reindexRat ι y₀) (y₀ := y₀) p (τ φ) (hz₀ φ)) :) (Real.pi / 2)) :)
    simp only [g.exists_point5] at J
    exact .of_dotProduct_mulVec_pos ((descended_form_mul_eq_sum hτ J).symm ▸ isSelfAdjoint_sum _ fun φ _ => isHermitian_conjTranspose_mul_mul _ pos.1 :
      IsHermitian (_ * expPeriod ρ _ _)) fun v n => dotProduct_pos_of_forall_components hτ d J n fun φ => pos.dotProduct_mulVec_pos
  · obtain ⟨C, u, w, l⟩ := V.exists_compatible_lift3 h
    obtain ⟨B, m, h⟩ := V.up (matrix_mem_of_rat_functionals (Algebra.adjoin F {hqMem3 F a₀}).toSubmodule fun φ => ratMatrix_mem_adjoin (chartData2.hCommutant2 _ (map_commute_of_commute_cast φ w) fun i =>
      l _ _ (V.rep_basis_mem_pairs p g i) (p.lie i i).2.2 (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (k i) _) φ))
    exact lq.huSpec3 h u rfl ▸ m
  · obtain ⟨C, u, w, l⟩ := V.exists_compatible_lift3 h
    exact lq.stabilizer_proj_eq_of_cond_indep u (he i) (matrix_mem_of_rat_functionals (LinearMap.eqLocus (.mulRight F (hqMem3 F (e₀ i))) (.mulLeft F (hqMem3 F (e₀ i)))) fun φ => Commute.map
      (chartData2.lieCenter i _ (map_commute_of_commute_cast φ w) fun y f => l _ _ (V.relIndex_ne_zero3 p g y) (Commute.sum_right _ _ _ fun i _ => Commute.smul_right (p.lie i i).2.2 _)
        (k _ (by rw [mulVec_mulVec, (ex i).1, ← mulVec_mulVec, f])) φ) (ratMatrixAlgHom F))
  · have := (iN hPeriodN).mul (hIntegral (A := hqMem3 F auxParam * (P * hqMem3 F (coordForm P auxParam)⁻¹)) fun w Z m e u v => by
      obtain ⟨C, k⟩ := lq.exists_uniform_period_probe (w • 1 : SquareMatrix m₀ F)
      have := IsPowScaledIntegral.down2 (Q := 1) (i := 0) lt (fun u v => by
        rw [pow_zero, one_mul, Matrix.smul_apply, one_apply]; split_ifs
        exacts [mul_mem (integral_of_monic_relation ω.injective e) (one_mem _), mul_mem (integral_of_monic_relation ω.injective e) (zero_mem _)]) k v u
      rw [← Matrix.mul_assoc, ← Matrix.smul_mul, map_real_mul_rat, lq.dualValuation (V.haStep p) (k.trans (by rw [mul_smul_comm, mul_one])),
        mul_nonsing_inv_cancel_right _ _ d.isUnit]
      exact mul_mem (natCast_mem _ _) (by simpa using this))
    rw [cl _ p.cm.2.1] at this
    exact this.down2 lt (by rw [← Matrix.mul_assoc, lq.fix])
  · rw [pow_zero, one_mul, Matrix.smul_apply, smul_eq_mul, mul_assoc]
    exact mul_mem hDeltaSpec (by simpa using of_den_dvd_pow (F := F) (Q := N) (i := 1) (by simpa using hMonoLeft) u v)
  · rw [lq.translateWitt V.A_comp_add, smul_mul_assoc, one_mul, trace_smul, trace_eq_rank_of_idempotent4 hEtaIdem, ← Rat.cast_le (K := ℝ), Rat.cast_neg, hτ, ← sum_neg_distrib]
    refine (sum_le_card_nsmul _ _ (((X + 2) ^ (K * 2) * (N ^ 2 * C₂ * m₀) : ℕ) : ℝ) fun φ _ => ?_).trans ?_
    · obtain ⟨v, hvNe⟩ := not_forall.1 (mt ext_iff_mulVec.2 (map_ne_zero_of_ne_zero (τ φ) hEtaNeZero))
      have k := c2 (η.map (τ φ) *ᵥ v)
      have l := PosDef.one.dotProduct_mulVec_pos (zero_mulVec v ▸ hvNe)
      rw [star_trivial, one_mulVec] at l
      rw [mulVec_mulVec, hEtaEigenReal, smul_mulVec, dotProduct_smul, smul_eq_mul, abs_mul, one_mulVec, abs_of_pos l, abs_of_neg (hPairBound _)] at k
      have k1_2 := hSubset φ
      rw [hTauEq, Complex.norm_real, Real.norm_eq_abs, ← Nat.cast_pow, ← pow_mul] at k1_2
      have hSqLe := pow_le_pow_left₀ (abs_nonneg _) (k1_2.trans (Nat.cast_le.2 (hPowMono (show _ ≤ K by omega)))) 2
      have hRankLe : (η.rank : ℝ) ≤ m₀ := Nat.cast_le.2 η.rank_le_width
      have := (hPairBound (τ φ)).le
      rw [smul_eq_mul, map_mul, map_mul, map_pow, map_mul, map_natCast, map_natCast, mul_pow, ← sq_abs (τ φ s), mul_assoc, mul_assoc, ← mul_neg,
        ← mul_neg, ← neg_mul, pow_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow N, mul_assoc]
      exact mul_le_mul hSqLe (mul_le_mul_of_nonneg_left (mul_le_mul (le_of_mul_le_mul_right k l) hRankLe (by positivity) (by positivity)) (by positivity))
        (mul_nonneg (by positivity) (mul_nonneg (by linarith) (by positivity))) (by positivity)
    · rw [nsmul_eq_mul, Rat.cast_natCast, ← Nat.cast_mul, Nat.cast_le, card_univ, AlgHom.card, mul_left_comm]
      refine (Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ fr).trans (GaloisTransferData.scale_le_level_bound _ X))).trans ((pow_add _ _ _).symm.trans_le (hPowMono ?_))
      rw [← mul_assoc, ← mul_assoc]; omega
  · obtain ⟨t', u, w, l⟩ := hct i D ι X X b
    exact GaloisTransferData.unique_of_compatible b w (ex i).2 (u.trans (ex i).1.symm) ▸ GaloisTransferData.denomBound_mono l (hPowMono (by fin_cases i <;> simp <;> omega))
  · rw [hPolar, twisted_killing_eq_of_weight ((mem_pp_iff_weight h₁).1 h)]
    exact V.boundedCoannihilator hτ p g he ht f₀ (fun k => by rw [g.exists_point5]; exact hq i) h f
  · have := V.trace_power_relation hτ p g (b := 1) (B := 1) (castMatrix_one4 (R := F) ▸ one_pair_mem) (Commute.one_right _) v
    simp only [realSquareMatrix_eq_cast, map_one, mul_one] at this
    rw [this, (g.hPolar hτ).2, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun φ _ => ((congrArg _ ?_).trans_le (c1 _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((GaloisTransferData.scale_le_level_bound _ X).trans (hPowMono (by omega)))) (GaloisTransferData.domainPairMatrix_nonneg h₀ _)))
    generalize G.map (τ φ) *ᵥ v = u
    rw [rhoCombination, pow_two, sum_mul_sum]
    simp only [smul_mul_smul_comm, trace_sum, trace_smul, dotProduct, mulVec, of_apply, mul_sum, smul_eq_mul, mul_assoc, mul_comm (trace _)]
  · obtain rfl : κ x = a' := lq.huSpec3 (hκ x) ha' (congrArg _ h)
    exact ⟨A_comp_add, fun Z k => eq_of_forall_map_mul_eq hτ d fun φ => (hz₀ φ).trans (k ▸ (hz Z φ).symm)⟩
  · have := hTraceRel 1 1 (castMatrix_one4 (R := F) ▸ one_pair_mem)
    rw [trace_one, trace_one, Fintype.card_fin, Fintype.card_fin, mul_comm, mul_comm (D.n : ℚ)] at this
    exact_mod_cast this

end PureShimura2.ModularFunctionBounds.ScalarDescent
