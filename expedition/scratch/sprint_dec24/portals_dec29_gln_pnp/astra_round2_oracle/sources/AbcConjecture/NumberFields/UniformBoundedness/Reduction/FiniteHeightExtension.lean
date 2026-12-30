module
public import AbcConjecture.NumberFields.UniformBoundedness.Reduction.Statements.RestrictionToSubfield

@[expose] public section

noncomputable section

namespace AbcNumberFields.UniformBound

open NumberField IsDedekindDomain Module Real

namespace NonarchHeightMap

variable {K L : Type*} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]

theorem iSup_pow_of_nonneg {ι : Type*} [Finite ι] [Nonempty ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (n : ℕ) :
    ⨆ i, a i ^ n = (⨆ i, a i) ^ n := by
  obtain ⟨j, hj⟩ := exists_eq_ciSup_of_finite (f := a)
  rw [← hj]
  refine le_antisymm (ciSup_le fun i => pow_le_pow_left₀ (ha i) ?_ n) ?_
  · exact (le_ciSup (Finite.bddAbove_range a) i).trans hj.ge
  · exact le_ciSup (Finite.bddAbove_range (fun i => a i ^ n)) j

theorem finite_under_eq (P : HeightOneSpectrum (𝓞 K)) :
    {Q : HeightOneSpectrum (𝓞 L) | Q.under (𝓞 K) = P}.Finite := by
  refine (Set.Finite.preimage (fun Q _ Q' _ h => HeightOneSpectrum.ext_iff.mpr h)
    (IsDedekindDomain.primesOver_finite P.asIdeal (𝓞 L))).subset ?_
  rintro Q (rfl : Q.under (𝓞 K) = P)
  exact ⟨Q.isPrime, ⟨rfl⟩⟩

theorem sum_ramificationIdx_mul_inertiaDeg (P : HeightOneSpectrum (𝓞 K)) :
    ∑ Q ∈ (finite_under_eq (L := L) P).toFinset,
      Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K) = finrank K L := by
  have : Module.Finite (𝓞 K) (𝓞 L) := IsNoetherian.finite (𝓞 K) (𝓞 L)
  rw [IsFractionRing.finrank_eq (𝓞 K) K (𝓞 L) L,
    ← Ideal.sum_ramification_inertia_eq_finrank P.asIdeal (𝓞 L)]
  refine Finset.sum_bij' (fun Q hQ => ⟨Q.asIdeal, Q.isPrime,
      ⟨(congrArg HeightOneSpectrum.asIdeal ((finite_under_eq (L := L) P).mem_toFinset.1 hQ)).symm⟩⟩)
    (fun q _ => ⟨q.1, q.2.1, Ideal.ne_bot_of_mem_primesOver P.ne_bot q.2⟩)
    (fun _ _ => Finset.mem_univ _) (fun q _ => ?_) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  exact (finite_under_eq (L := L) P).mem_toFinset.2 (HeightOneSpectrum.ext_iff.mpr q.2.2.over.symm)

theorem log_iSup_algebraMap {ι : Type*} [Finite ι] [Nonempty ι] (x : ι → K) (Q : HeightOneSpectrum (𝓞 L)) :
    log (⨆ i, FinitePlace.equivHeightOneSpectrum.symm Q (algebraMap K L (x i))) =
      ((Q.asIdeal.ramificationIdx (𝓞 K) * Q.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ) *
        log (⨆ i, FinitePlace.equivHeightOneSpectrum.symm (Q.under (𝓞 K)) (x i)) := by
  have : Q.asIdeal.LiesOver (Q.under (𝓞 K)).asIdeal := ⟨rfl⟩
  simp_rw [FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap (Q.under (𝓞 K)) Q]
  rw [iSup_pow_of_nonneg (fun i => apply_nonneg _ _), Real.log_pow]

theorem finite_support {ι : Type*} [Finite ι] (x : ι → K) (hx : x ≠ 0) :
    (Function.support fun P : HeightOneSpectrum (𝓞 K) =>
      log (⨆ i, FinitePlace.equivHeightOneSpectrum.symm P (x i))).Finite := by
  refine (Set.finite_iUnion fun i => ?_ :
    (⋃ i, {P : HeightOneSpectrum (𝓞 K) | x i ≠ 0 ∧
      FinitePlace.equivHeightOneSpectrum.symm P (x i) ≠ 1}).Finite).subset ?_
  · by_cases h : x i = 0
    · simp [h]
    · exact (Set.Finite.preimage FinitePlace.equivHeightOneSpectrum.symm.injective.injOn
        (FinitePlace.hasFiniteMulSupport h)).subset fun P hP => hP.2
  · intro P hP
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
    have hne : (⨆ i, FinitePlace.equivHeightOneSpectrum.symm P (x i)) ≠ 1 := fun h =>
      hP (by simp only [h, Real.log_one])
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    rcases hne.lt_or_gt with hlt | hgt
    · exact ⟨j, hj, ((le_ciSup (Finite.bddAbove_range _) j).trans_lt hlt).ne⟩
    · have : Nonempty _ := ⟨j⟩
      obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun i => FinitePlace.equivHeightOneSpectrum.symm P (x i))
      refine ⟨k, fun h0 => ?_, ?_⟩
      · simp only [h0, map_zero] at hk
        linarith
      · rw [hk]
        exact hgt.ne'

theorem finsum_log_iSup {ι : Type*} [Finite ι] (x : ι → K) (hx : x ≠ 0) :
    ∑ᶠ v : FinitePlace L, log (⨆ i, v.val (algebraMap K L (x i))) =
      finrank K L * ∑ᶠ w : FinitePlace K, log (⨆ i, w.val (x i)) := by
  classical
  obtain ⟨j, -⟩ : ∃ j, x j ≠ 0 := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨j⟩
  simp only [← FinitePlace.coe_apply]
  rw [← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := L)).symm,
    ← finsum_comp_equiv (FinitePlace.equivHeightOneSpectrum (K := K)).symm]
  have hfin := finite_support x hx
  rw [finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) (by simp),
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset.biUnion fun P => (finite_under_eq (L := L) P).toFinset) ?_,
    Finset.sum_biUnion ?_, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_congr rfl fun Q hQ => by
      rw [log_iSup_algebraMap x Q, (Set.Finite.mem_toFinset _).1 hQ]]
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_ramificationIdx_mul_inertiaDeg]
  · intro P _ P' _ hne
    exact Finset.disjoint_left.2 fun Q h1 h2 =>
      hne (((finite_under_eq (L := L) P).mem_toFinset.1 h1).symm.trans
        ((finite_under_eq (L := L) P').mem_toFinset.1 h2))
  · intro Q hQ
    rw [Function.mem_support, log_iSup_algebraMap x Q] at hQ
    simp only [Finset.coe_biUnion, Set.Finite.coe_toFinset, Set.mem_iUnion, Set.mem_ofPred_eq,
      exists_prop]
    exact ⟨_, right_ne_zero_of_mul hQ, rfl⟩

end NonarchHeightMap

theorem nonarchHeightMap : NonarchHeightMap := fun _ _ _ _ _ _ x hx =>
  NonarchHeightMap.finsum_log_iSup x hx

end AbcNumberFields.UniformBound
