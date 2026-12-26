/- Reading edition
Produces algebra projection witnesses for irreducible data with exponent 2n²+1, and
indexed projection witnesses whose constant is bounded via the Killing determinant and the
dimension.
-/

import P.SpecialPoints.E.EffectiveStabilizerBoundFramework
import P.PureShimura.R.RegularAutomorphismRootDecomp
import P.PureShimura.R.ReductionExistenceFinal

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix PureShimura2.L LieModule LieAlgebra
open PureShimura2 Polynomial
theorem projection_witness_of_irreducible (D : Datum2) (hS : W.isIrreducibleDatum D) : PureShimuraBounds2.EffectiveStabilizerBounds.algebraProjectionWitness D (2 * D.n ^ 2 + 1) := by
  intro y U t E x 𝔱 δ hT
  obtain ⟨⟨hadm, hInvariant, hAdmissibleAux⟩, ⟨hhom, ⟨N, hNoCurve, hSumBound⟩, hsep, hreg⟩, -⟩ := hT
  have hn : 0 < D.n := Nat.pos_of_ne_zero fun h => hS.1 (funext fun i => absurd i.2 (by omega))
  have hk : (killingMatrix2 D.L ℚ).det ≠ 0 := killing_det_ne_zero D.mem
  have hKillingDetNeZero2 : (killingMatrix2 D.L ℂ).det ≠ 0 := killing_det_ne_zero D.mem
  obtain ⟨hNBound, hDetAux, A, -, hA, -⟩ := hSumBound
  have hs : TaggedMatrixRank.HasLocalProductExpansion D.L δ 𝔱 := ⟨hk, hhom.1, hDetAux, hAdmissibleAux, hInvariant, hsep, hreg, hn⟩
  have hxp : x ∈ periodPoints2 D.L := connectedComponentIn_subset _ _ hadm.1
  have hfix := TaggedMatrixRank.perm_apply_eq_of_fixes_torsion hAdmissibleAux hadm.2.2
  have hu : ∀ l ∈ TaggedMatrixRank.toFamily2 δ, ‖l‖ = 1 := fun l hl => by
    obtain ⟨v, hVectorCondition, hV⟩ := TaggedMatrixRank.exists_eigenvector δ hl
    exact TaggedMatrixRank.norm_eigenvalue_eq_one_of_period hs x hxp hfix hVectorCondition hV
  have hy : TaggedMatrixRank.PointCountHypotheses D.L δ 𝔱 := ⟨hs, hKillingDetNeZero2, hu⟩
  obtain ⟨r, hr0, hRBound, hRProperty⟩ := TaggedMatrixRank.upper_companion hA hNBound hsep hn hu
  have hMinpolyDegreeLe : (minpoly ℚ δ).natDegree ≤ D.n := by
    have hd := minpoly.dvd ℚ δ (Matrix.aeval_self_charpoly δ)
    have := natDegree_le_of_dvd hd (Matrix.charpoly_monic δ).ne_zero
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  have hK : ∀ μ ∈ TaggedMatrixRank.toFamily2 δ, μ ∈ (IntermediateField.adjoin ℚ ((minpoly ℚ δ).rootSet ℂ)).toSubfield :=
    fun μ h => TaggedMatrixRank.mem_splittingSubfield_of_mem_roots μ h
  have hst : ∀ i, (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map star =
      TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ (TaggedMatrixRank.conjIndex2 δ i)) := by
    intro i
    rw [show (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map star =
      (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map (starRingAut : ℂ ≃+* ℂ) from rfl, TaggedMatrixRank.spectralProj_map_equiv hs _ (TaggedMatrixRank.lam_mem_roots i),
      TaggedMatrixRank.lam_conjIdx hy]
    rfl
  refine ⟨TaggedMatrixRank.R hy, N * r, ?_, ⟨⟨hadm, Nat.mul_pos hNBound hr0, TaggedMatrixRank.genericFiberMap hy D.mem⟩, fun i => ?_, ?_⟩, hMinpolyDegreeLe, ?_⟩
  · have hr' : r ≤ (2 * N) ^ ((TaggedMatrixRank.toFamily2 δ).card * (TaggedMatrixRank.toFamily2 δ).card) := by exact_mod_cast hRBound
    have hd : (TaggedMatrixRank.toFamily2 δ).card ≤ D.n := by rw [TaggedMatrixRank.card_roots_eq_natDegree2 δ hsep]; exact     hMinpolyDegreeLe
    have h2 : 2 * N ≤ (E + 2) ^ 2 := by nlinarith
    have h3 : (2 * N) ^ ((TaggedMatrixRank.toFamily2 δ).card * (TaggedMatrixRank.toFamily2 δ).card) ≤ ((E + 2) ^ 2) ^ (D.n * D.n) :=
      le_trans (Nat.pow_le_pow_left h2 _) (Nat.pow_le_pow_right (by positivity)           (Nat.mul_le_mul hd hd))
    calc N * r ≤ (E + 2) * ((E + 2) ^ 2) ^ (D.n * D.n) := Nat.mul_le_mul                  (by omega) (hr'.trans h3)
      _ = (E + 2) ^ (2 * D.n ^ 2 + 1) := by rw [← pow_mul, pow_succ'];                    ring_nf
  · refine ⟨TaggedMatrixRank.spectralProj_mem_adjoin _, fun p j => ?_, fun p j => TaggedMatrixRank.spectralProj_entry_mem_subfield _ hK (TaggedMatrixRank.lam_mem_roots i) p j, fun j => TaggedMatrixRank.scaledRootVec_entry_mem_subfield _ hK i j, hst i,
      fun σ => ?_⟩
    · show IsIntegral ℤ ((((N * r : ℕ) : ℂ) • TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)) p j)
      rw [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_assoc]
      have hCastNIntegral : IsIntegral ℤ (N : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (N : ℤ)))
      exact hCastNIntegral.mul (hRProperty _ (TaggedMatrixRank.lam_mem_roots i) p j)
    · have hσ : σ (TaggedMatrixRank.lam δ i) ∈ TaggedMatrixRank.WeightedSlTwoNormEstimate δ := by
        refine Finset.mem_erase.2 ⟨fun h => TaggedMatrixRank.lam_ne_one i (σ.injective (h.trans (map_one σ).symm)), ?_⟩
        exact TaggedMatrixRank.galois_mem_roots σ.toRingHom (TaggedMatrixRank.lam_mem_roots i)
      obtain ⟨j, hj⟩ := TaggedMatrixRank.exists_lam_eq hσ
      refine ⟨j, ?_⟩
      show (TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ i)).map σ = TaggedMatrixRank.blockProjectionMatrix (TaggedMatrixRank.complexifiedMatrix δ) (TaggedMatrixRank.toFamily2 δ) (TaggedMatrixRank.lam δ j)
      rw [TaggedMatrixRank.spectralProj_map_equiv hs σ (TaggedMatrixRank.lam_mem_roots i), ← hj]
  · intro c a ha hz
    exact TaggedMatrixRank.inducedMap (TaggedMatrixRank.R hy) D.mem (fun i => TaggedMatrixRank.conjIdx_conjIdx hy i) hst _ (fun i p j => TaggedMatrixRank.spectralProj_entry_mem_subfield _ hK (TaggedMatrixRank.lam_mem_roots i) p j) c a ha hz
  · intro χ hχ
    rw [TaggedMatrixRank.minpoly_rootSet_eq_coe_roots, Finset.mem_coe] at hχ
    refine ⟨?_, hu χ hχ⟩
    rw [Nat.cast_mul, mul_comm (N : ℂ), mul_assoc]
    have hri : IsIntegral ℤ (r : ℂ) := by simpa using (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := (r : ℤ)))
    exact hri.mul (TaggedMatrixRank.isIntegral_natCast_mul_root hA hχ)
end PureShimura2.PadicLevelBounds
namespace PureShimura2.PadicLevelBounds.CellAssignment
open Matrix NumberField
open E (ComplexSubfield)
open W (isIrreducibleDatum AdmissibleExtension)
open SubdataAndModularForms (hMem8)
theorem exists_indexed_projection_witness (hA : Siegel2.F.domainAutomorphismProperties) (hB : totallyRealDescentStatement) : ∀ D, isIrreducibleDatum D → ∀ f, ∃ c ≤ ((killingMatrix2 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), PureShimuraBounds2.EffectiveStabilizerBounds.indexedProjectionWitness D f c := by
  classical
  refine fun D hDBound f => ⟨((killingMatrix2 D.L ℤ).det.natAbs + 1) * (D.n * f + 1), le_rfl, fun F _ ε tr hf hFieldCondition id ε0 hε sc => ?_⟩
  choose x hx using fun φ : F →+* ℂ => (hA F.toSubfield (Module.finBasis ℚ F).equivFun.injective.countable).1 φ
  haveI : IsTotallyReal F := ⟨fun v => InfinitePlace.isReal_iff.2 (ComplexEmbedding.isReal_iff.2 (RingHom.ext fun z =>
    (tr.2 _ (hx v.embedding z ▸ (tr.2 z z.2 _).1) (.refl ℂ)).2))⟩
  obtain ⟨ε, rfl⟩ : ∃ ε₀ : SquareMatrix D.n F, ε₀.map (algebraMap F ℂ) = ε := ⟨of fun i j => ⟨_, hFieldCondition i j⟩, rfl⟩
  obtain ⟨D₁, P, ι, m, O, X, ⟨s1, n1, hStructureCondition, dt, ci⟩, one, e1, e2, hIntertwining, om, kl, hModelCondition⟩ := hB F D ε hDBound
    (fun y => matrix_map_injective (algebraMap F ℂ) (by rw [mul_supported, mul_supported, scaleFilter, hε])) (matrix_map_injective (algebraMap F ℂ) (by rw [mul_supported, id])) (fun z => ε0 (by rw [z, inverse_matching_holds]))
    fun Y y => by
      obtain ⟨z, e⟩ := sc _ (lie_center_map_aut (algebraMap F ℂ) y)
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ε0
      obtain ⟨j, hj⟩ := Function.ne_iff.1 hi
      rw [← mul_supported] at e
      have : algebraMap F ℂ ((ε * Y) i j / ε i j) = z := by
        rw [map_div₀]; exact (div_eq_iff hj).2 (congrFun (congrFun e i) j)
      exact ⟨(ε * Y) i j / ε i j, matrix_map_injective (algebraMap F ℂ) (e.trans (Matrix.ext fun a b => by
        rw [← this]; exact (map_mul (algebraMap F ℂ) _ _).symm))⟩
  have hKillingDetNeZero : (killingMatrix2 D₁.L ℂ).det ≠ 0 := PureShimura2.L.killing_det_ne_zero D₁.mem
  obtain ⟨J, hJEntriesInF, hKillingMulJEq⟩ : ∃ J, entriesInField F J ∧ killingMatrix2 D₁.L ℂ * J = (P.map (algebraMap F ℂ))ᵀ * killingMatrix2 D.L ℂ :=
    ⟨((killingMatrix2 D₁.L F)⁻¹ * (Pᵀ * killingMatrix2 D.L F)).map (algebraMap F ℂ), fun i j => Subtype.prop _, by
      rw [← killingMatrix_map (algebraMap F ℂ), ← mul_supported, mul_nonsing_inv_cancel_left _ _ (PureShimura2.L.killing_det_ne_zero D₁.mem).isUnit, mul_supported, killingMatrix_map]; rfl⟩
  have hPEntriesInF : entriesInField F (P.map (algebraMap F ℂ)) := fun i j => Subtype.prop _
  have S : ∑ σ ∈ Finset.univ.image x, (J * P.map (algebraMap F ℂ)).map σ = 1 := cancel_left_of_det_ne_zero2 hKillingDetNeZero <| by
    rw [Finset.sum_image fun a _ b _ e => RingHom.ext fun z => by rw [← hx, ← hx, e], mul_one, Finset.mul_sum]
    refine Eq.trans (Finset.sum_congr rfl fun τ _ => ?_) kl.symm
    rw [← killingMatrix_map (x τ), ← mul_supported, ← Matrix.mul_assoc, hKillingMulJEq, ← killingMatrix_map (algebraMap F ℂ), ← transpose_map, ← mul_supported, ← mul_supported]
    exact Matrix.ext fun i j => hx τ _
  have U (σ : IsIntegralAutomorph) : ∃! τ, τ ∈ Finset.univ.image x ∧ IsRelated2 F σ τ := ⟨x ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)),
    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), fun z m => (hx ((σ : ℂ →+* ℂ).comp (algebraMap F ℂ)) ⟨z, m⟩).symm⟩, fun τ ⟨p, r⟩ => by
      obtain ⟨φ, -, rfl⟩ := Finset.mem_image.1 p
      exact congrArg x (RingHom.ext fun z => (hx φ z).symm.trans (r z z.2).symm)⟩
  have hDiscrMulEntryIntegral : ∀ i k, IsIntegral ℤ ((discr F : ℂ) * (killingMatrix2 D.L ℂ * P.map (algebraMap F ℂ)) i k) := fun i k => by
    rw [← killingMatrix_map (algebraMap F ℂ), ← mul_supported, ← map_intCast (algebraMap F ℂ), map_apply, ← map_mul]
    exact (hModelCondition i k).map (algebraMap F ℂ).toIntAlgHom
  have hScalarLift (z) (m : z ∈ F) : ∃ ω ∈ lieCenter D₁.L ℚ, P.map (algebraMap F ℂ) * hMem8 ω = z • P.map (algebraMap F ℂ) :=
    (om ⟨z, m⟩).imp fun ω h => ⟨h.1, by
      rw [show hMem8 ω = (ω.map (Rat.cast : ℚ → F)).map (algebraMap F ℂ) from Matrix.ext fun _ _ => (map_ratCast (algebraMap F ℂ) _).symm, ← mul_supported, h.2]; rfl⟩
  replace hIntertwining := map_ad_intertwine (algebraMap F ℂ) hIntertwining
  replace e1 := (mul_supported (algebraMap F ℂ) _ _).symm.trans (congrArg (Matrix.map · (algebraMap F ℂ)) e1)
  replace e2 : P.map (algebraMap F ℂ) * height_mul2 ℂ ι = ε.map (algebraMap F ℂ) := by
    rw [← e2, mul_supported]; exact congrArg _ (Matrix.ext fun _ _ => (map_intCast (algebraMap F ℂ) _).symm)
  generalize P.map (algebraMap F ℂ) = J' at *
  generalize ε.map (algebraMap F ℂ) = ε' at *
  have hJMulEpsilonEq : J * ε' = J := (adjoint_intertwine3 hKillingDetNeZero hKillingMulJEq (A := 1) (A' := 1) (by rw [e1, Matrix.mul_one]) (by simp) (lieCenter_transpose_killing hε)).symm.trans J.one_mul
  have ja (y) : ad D₁.L ℂ y * J = J * ad D.L ℂ (J' *ᵥ y) := by
    simpa using adjoint_intertwine3 hKillingDetNeZero hKillingMulJEq (hIntertwining y) ((PureShimura2.L.ad_transpose_killing y).trans (mul_neg _ _).symm) ((PureShimura2.L.ad_transpose_killing _).trans (mul_neg _ _).symm)
  have or (σ : IsIntegralAutomorph) (n : ¬ IsRelated2 F σ (.refl ℂ)) : J' * J.map σ = 0 := by
    obtain ⟨z, n⟩ := not_forall.1 n
    obtain ⟨m, n⟩ := Classical.not_imp.1 n
    obtain ⟨ω, c, e⟩ := hScalarLift z m
    have p : hMem8 ω * J = z • J := by
      simpa using adjoint_intertwine3 hKillingDetNeZero hKillingMulJEq (A := hMem8 ω) (A' := hMem8 ω) (B := z • 1) (B' := z • 1) (by simpa using e) (lieCenter_transpose_killing (lie_center_map_aut (Rat.castHom ℂ) c)) (by simp)
    have p' : hMem8 ω * J.map σ = σ z • J.map σ := by
      rw [← ratMatrix_map_aut σ, ← mul_supported, p]; exact Matrix.ext fun _ _ => map_mul σ _ _
    refine (smul_eq_zero_iff_right (sub_ne_zero.2 n)).1 ?_
    rw [sub_smul, ← Matrix.mul_smul, ← p', ← Matrix.mul_assoc, e, Matrix.smul_mul]; exact sub_self _
  have hJPrimeMulJEq : J' * J = ε' := by
    obtain ⟨τ, ⟨p, r⟩, u⟩ := U (.refl ℂ)
    have := congrArg (J' * · * height_mul2 ℂ ι) S
    simp only [Matrix.mul_sum, Matrix.mul_one] at this
    rw [Finset.sum_eq_single_of_mem τ p fun μ p' n => by
      rw [mul_supported, ← Matrix.mul_assoc, or μ fun e => n (u μ ⟨p', charactersAgreeOn_symm e⟩), Matrix.zero_mul], ← map_eq_of_agree_on_entries (definedOver_mul hJEntriesInF hPEntriesInF) r] at this
    change J' * (J * J') * _ = _ at this
    rwa [Matrix.mul_assoc, Matrix.mul_assoc, e2, hJMulEpsilonEq] at this
  have hJMulJPrimeMem : J * J' ∈ lieCenter D₁.L ℂ := fun y => by rw [Matrix.mul_assoc, hIntertwining, ← Matrix.mul_assoc, ← ja, Matrix.mul_assoc]
  have hJMulJPrimeMulJ : J * J' * J = J := by rw [Matrix.mul_assoc, hJPrimeMulJEq, hJMulEpsilonEq]
  have a1 (y) : J' * ad D₁.L ℂ (J *ᵥ y) = ad D.L ℂ y * J' := by rw [hIntertwining, mulVec_mulVec, hJPrimeMulJEq, ad_mulVec_center_eq_mul hε, hε, Matrix.mul_assoc, e1]
  have a2 (y) : ad D₁.L ℂ (J *ᵥ y) * J = J * ad D.L ℂ y := by rw [ja, mulVec_mulVec, hJPrimeMulJEq, ad_mulVec_center_eq_mul hε, ← Matrix.mul_assoc, hJMulEpsilonEq]
  have z0 (D : Datum2) : 0 < (killingMatrix2 D.L ℤ).det.natAbs := Int.natAbs_pos.2 fun z => PureShimura2.L.killing_det_ne_zero (R := ℚ) D.mem
    ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
  have p0 : 0 < (discr F).natAbs * (killingMatrix2 D.L ℤ).det.natAbs := Nat.mul_pos (Int.natAbs_pos.2 (discr_ne_zero F)) (z0 D)
  replace n1 : D₁.n + 1 ≤ D.n * f + 1 := Nat.succ_le_succ (n1.trans (Nat.mul_le_mul_left _ (by convert hf)))
  refine ⟨D₁, (killingMatrix2 D₁.L ℤ).det.natAbs * ((discr F).natAbs * (killingMatrix2 D.L ℤ).det.natAbs),
    (Nat.le_succ _).trans (n1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))), (Nat.mul_le_mul_right _ dt).trans ?_,
    ⟨⟨ι, J, J', m, O, X, _, ⟨s1, Nat.mul_pos (z0 D₁) p0, ⟨hStructureCondition.1, hStructureCondition.2.1, hStructureCondition.2.2.1, hStructureCondition.2.2.2.1, hStructureCondition.2.2.2.2.1.trans
      (Int.ofNat_le.2 (Nat.le_mul_of_pos_right _ p0)), hStructureCondition.2.2.2.2.2⟩, Int.natAbs_dvd_natAbs.1 (dvd_mul_right _ _), ci⟩, one,
      ⟨hJPrimeMulJEq, hJMulEpsilonEq, e1, by rw [Matrix.mul_assoc, e2, hJMulEpsilonEq], hJMulJPrimeMem, fun ω c => ?_, fun y => ?_⟩, hJEntriesInF, hPEntriesInF,
      denom_of_dvd ?_ (denom_of_killing_integral (L := D₁.L) (d := discr F) fun i j => ?_), denom_of_dvd ?_ (denom_of_killing_integral hDiscrMulEntryIntegral), fun σ => ⟨or σ, U σ⟩, S⟩⟩⟩
  · rw [← pow_succ, pow_mul, pow_succ' _ (killingMatrix2 D.L ℤ).det.natAbs]
    exact (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.le_add_right _ 2) (Nat.lt_pow_self (by omega)).le) _).trans
      (Nat.pow_le_pow_right (by positivity) n1)
  · obtain ⟨z, e⟩ := sc (J' * ω * J) fun y => by
      rw [Matrix.mul_assoc, ← a2, ← Matrix.mul_assoc, Matrix.mul_assoc J', c, ← Matrix.mul_assoc, a1]
      simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e1] at e
    refine ⟨z, ?_⟩
    conv_lhs => rw [← hJMulJPrimeMulJ, ← Matrix.mul_assoc, center_commute D₁ c hJMulJPrimeMem, Matrix.mul_assoc J, Matrix.mul_assoc J, e, Matrix.mul_smul, hJMulEpsilonEq]
  · rw [Matrix.mul_assoc, ← a1, ← Matrix.mul_assoc, ← ad_mulVec_center_eq_mul hJMulJPrimeMem, mulVec_mulVec, hJMulJPrimeMulJ]
  · rw [Int.natAbs_mul, ← mul_assoc]; exact dvd_mul_right _ _
  · rw [hKillingMulJEq, ← PureShimura2.L.killing_matrix_transpose, ← transpose_mul]; exact hDiscrMulEntryIntegral j i
  · rw [Int.natAbs_mul, mul_comm]; exact dvd_mul_left _ _
end PureShimura2.PadicLevelBounds.CellAssignment
