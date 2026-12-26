/- Reading edition
For a coprime adapted point, produces weights bounding growth minus truncated pairing for
each node and controls their ℓ-adic and archimedean weighted sums by local defect and
torsion.
-/

module

public import P.Auxiliary.C.ConeDegreeAndLocalHeightEstimatesPart2
public import P.Auxiliary.L.LocalMapDefectsAndReduction
public import P.Auxiliary.S.SectionFiltrationFromData
public import P.Auxiliary.S.SaturatedFiltrationInvariants
public import P.Auxiliary.P.PrimeValuationLogBounds
public import P.Auxiliary.S.SymmetricPowerGenericFiber
public import P.Zeta.S.SingleNodeFormSpanDimensions
public import P.Zeta.F.FormSpanRelativeIndexLowerBound

@[expose] public section

noncomputable section

namespace ZetaTheory.Probabilistic

open AuxiliaryTheory AuxiliaryTheory.ArithmeticModel AuxiliaryTheory.LocalModels Matrix Polynomial MetricCone ZetaTheory.Probabilistic.FormSpanRelative

theorem exists_weights_local_bounds {A : ArithmeticModel} (d : DegreeTheory A) {k : ℕ} (E : IntegralSupportData A k) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hoff : E.IsAdapted (intPairToRat p)) {e : ℕ} (he₁ : 1 ≤ e) (he : e ≤ 2 * E.degree2) :
    ∃ c : Fin k → ℝ,
      (∀ v, (E.R v : ℝ) * (E.generatedFamily e).growthRate - (E.generatedFamily e).truncatedLocalPairing (E.g v) (E.z v) (E.R v) ≤ c v) ∧
      (∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        A.localMapDefect ℓ (evalRow p e) (E.sectionSubmodule e)) ∧
      ∑ v, Real.log |(E.u v p : ℝ)| * c v ≤ A.tau2 (evalRow p e) (E.sectionSubmodule e) := by
  classical
  obtain ⟨d', rfl⟩ : ∃ d', e = d' + 1 := ⟨e - 1, by omega⟩
  set D := E.toData2 with hD
  set F : Multiset (Fin k) → A.M.Sub (Fin (d' + 1)) := fun m => ZeroEstimates.formSpan2 D (d' + 1) m (d' + 1) with hF
  set rep : Fin k → Multiset (Fin k) := fun w => Multiset.replicate (2 * D.R w) w with hrep
  set pre : ℕ → Multiset (Fin k) := fun n =>
    ∑ w ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n), rep w with hpre
  set c : Fin k → ℝ := fun v => FiniteRankModel.size2 (F (pre v + rep v)) - FiniteRankModel.size2 (F (pre v)) with hc
  have hFilterEq : ∀ v : Fin k, Finset.univ.filter (fun w : Fin k => (w : ℕ) < (v : ℕ) + 1) =
      insert v (Finset.univ.filter (fun w : Fin k => (w : ℕ) < v)) := by
    intro v
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    constructor
    · intro h
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
      · exact Or.inr h'
      · exact Or.inl (Fin.ext h')
    · rintro (rfl | h)
      · omega
      · omega
  have hnot : ∀ v : Fin k, v ∉ Finset.univ.filter (fun w : Fin k => (w : ℕ) < v) := by
    intro v
    simp
  have hPreSucc : ∀ v : Fin k, pre ((v : ℕ) + 1) = pre v + rep v := by
    intro v
    simp only [hpre]
    rw [hFilterEq v, Finset.sum_insert (hnot v), add_comm]
  have hPreEq : pre k = ZeroEstimates.radiusMultiset D := by
    simp only [hpre]
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt)]
    rw [Finset.sum_eq_multiset_sum]
    rfl
  have hsub : ∀ v : Fin k, pre v + rep v ≤ ZeroEstimates.radiusMultiset D := by
    intro v
    rw [← hPreSucc v, ← hPreEq]
    simp only [hpre]
    exact Finset.sum_le_sum_of_subset (fun w hw => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      omega)
  have hCostLe : ∀ v, (E.R v : ℝ) * (E.generatedFamily (d' + 1)).growthRate - (E.generatedFamily (d' + 1)).truncatedLocalPairing (E.g v) (E.z v) (E.R v) ≤ c v :=
    fun v => dim_formSpan_replicate_ge E he₁ he v (pre v) (hsub v)
  have hchain : ∀ ℓ : Nat.Primes, ∀ n : ℕ, E.sectionSubmodule (d' + 1) ≤ F (pre n) ∧
      ENNReal.ofReal (∑ v ∈ Finset.univ.filter (fun w : Fin k => (w : ℕ) < n),
          (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
        (A.pl ℓ).T.rel ((A.placeImage ℓ (F (pre n))).map (evalRow p (d' + 1)))
          ((A.placeImage ℓ (E.sectionSubmodule (d' + 1))).map (evalRow p (d' + 1))) := by
    intro ℓ n
    induction n with
    | zero =>
      have h0 : pre 0 = 0 := by simp [hpre]
      have hF0 : F (pre 0) = E.sectionSubmodule (d' + 1) := by
        rw [h0]
        exact ZeroEstimates.formSpan_zero D (d' + 1)
      refine ⟨hF0.ge, ?_⟩
      have hemp : Finset.univ.filter (fun w : Fin k => (w : ℕ) < 0) = ∅ := by
        ext w
        simp
      rw [hemp, Finset.sum_empty, ENNReal.ofReal_zero]
      exact zero_le
    | succ n ih =>
      obtain ⟨hle, hrel⟩ := ih
      by_cases hn : n < k
      · set v : Fin k := ⟨n, hn⟩ with hWitness
        have hvEq : (v : ℕ) = n := rfl
        have hps := hPreSucc v
        rw [hvEq] at hps
        have hFilterEq2 := hFilterEq v
        rw [hvEq] at hFilterEq2
        obtain ⟨hBoundPart, hEvalAux6⟩ := formSpan_mono_and_rel_lower E hp hoff ℓ d' v (pre n) (2 * D.R v)
        refine ⟨?_, ?_⟩
        · rw [hps]; exact hle.trans hBoundPart
        · rw [hFilterEq2, Finset.sum_insert (by rw [← hvEq]; exact hnot v), hps]
          rw [rel_map_eq ℓ (evalRow p (d' + 1)) hle hBoundPart]
          have hcEq : c v = FiniteRankModel.size2 (F (pre n + rep v)) - FiniteRankModel.size2 (F (pre n)) := by
            simp only [hc, hvEq]
          rw [hcEq]
          refine ENNReal.ofReal_add_le.trans (add_le_add hEvalAux6 hrel)
      · have hFilterEq2 : Finset.univ.filter (fun w : Fin k => (w : ℕ) < n + 1) =
            Finset.univ.filter (fun w : Fin k => (w : ℕ) < n) := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor <;> intro _ <;> omega
        have hps : pre (n + 1) = pre n := by simp only [hpre]; rw [hFilterEq2]
        rw [hFilterEq2, hps]
        exact ⟨hle, hrel⟩
  have hc0 : ∀ v, 0 ≤ c v := by
    intro v
    obtain ⟨hBoundPart, -⟩ := formSpan_mono_and_rel_lower E hp hoff ⟨2, Nat.prime_two⟩ d' v (pre v) (2 * D.R v)
    have := FiniteRankModel.dim_mono hBoundPart
    simp only [hc]
    linarith
  have hτ : ∀ ℓ : Nat.Primes, ENNReal.ofReal (∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v) ≤
      A.localMapDefect ℓ (evalRow p (d' + 1)) (E.sectionSubmodule (d' + 1)) := by
    intro ℓ
    obtain ⟨-, hrel⟩ := hchain ℓ k
    rw [Finset.filter_true_of_mem (fun w _ => w.isLt), hPreEq] at hrel
    have hF' : F (ZeroEstimates.radiusMultiset D) = E.shiftPreimageFamily (d' + 1) (d' + 1) :=
      ZeroEstimates.formSpan_radiusMultiset D (by omega)
    rw [hF'] at hrel
    refine hrel.trans ?_
    unfold ArithmeticModel.localMapDefect
    apply MeasuredSystem.rel_mono_left (A.pl ℓ).T.toMeasuredSystem
    calc (A.placeImage ℓ (E.shiftPreimageFamily (d' + 1) (d' + 1))).map (evalRow p (d' + 1))
        ≤ A.placeImage ℓ ((E.shiftPreimageFamily (d' + 1) (d' + 1)).map (intMatrixCast ℚ (evalRow p (d' + 1)))) := A.map_frobenius_lift2 ℓ _ _
      _ = A.placeImage ℓ ((E.sectionSubmodule (d' + 1)).map (intMatrixCast ℚ (evalRow p (d' + 1)))) := by
        rw [IntegralEvaluation.cast_evalRow_rat, ← E.eval_generatedFamily_eq_diagonal (d' + 1) hoff.1, E.eval_generatedFamily_off_support (d' + 1) hoff]
  refine ⟨c, hCostLe, hτ, ?_⟩
  set s : Finset Nat.Primes := Finset.univ.biUnion fun v =>
    (IntegralEvaluation.finite_prime_divisors (IntegralEvaluation.u_ne_zero_of_adapted E hoff v)).toFinset with hs
  have hw : A.Generated (E.sectionSubmodule (d' + 1)) := ArithmeticModel.generated_sections_of_finite_basic E.toData2 E.fin (d' + 1)
  have hfin : ∀ ℓ : Nat.Primes, A.localMapDefect ℓ (evalRow p (d' + 1)) (E.sectionSubmodule (d' + 1)) ≠ ⊤ :=
    fun ℓ => ArithmeticModel.extendedLocalDefect_ne_top ℓ (d.summable _ _ hw)
  have h1 : ∀ ℓ : Nat.Primes, ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v ≤
      A.localDefect ℓ (evalRow p (d' + 1)) (E.sectionSubmodule (d' + 1)) := fun ℓ => by
    rw [ArithmeticModel.localDefect_eq_toReal]
    exact (ENNReal.ofReal_le_iff_le_toReal (hfin ℓ)).1 (hτ ℓ)
  have hPrimeLogNonneg : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ := fun ℓ =>
    Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le)
  have h2 : ∀ v, Real.log |(E.u v p : ℝ)| =
      ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
    intro v
    rw [IntegralEvaluation.factor_log_sum_eq (s := s) (u := E.u v p) (fun ℓ hℓ => by
      rw [hs, Finset.mem_biUnion]
      exact ⟨v, Finset.mem_univ _, (Set.Finite.mem_toFinset _).2 hℓ⟩)]
  have hsum := summable_log_mul_localDefect (A := A) (t := evalRow p (d' + 1)) (S := E.sectionSubmodule (d' + 1)) (d.summable _ _ hw)
  have hnn : ∀ ℓ : Nat.Primes, 0 ≤ Real.log ℓ * A.localDefect ℓ (evalRow p (d' + 1)) (E.sectionSubmodule (d' + 1)) := fun ℓ =>
    mul_nonneg (hPrimeLogNonneg ℓ) (by rw [ArithmeticModel.localDefect_eq_toReal]; exact ENNReal.toReal_nonneg)
  calc ∑ v, Real.log |(E.u v p : ℝ)| * c v
      = ∑ v, c v * ∑ ℓ ∈ s, (padicValInt ℓ (E.u v p) : ℝ) * Real.log ℓ := by
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [h2 v, mul_comm]
    _ = ∑ ℓ ∈ s, Real.log ℓ * ∑ v, (padicValInt ℓ (E.u v p) : ℝ) * c v := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ℓ _ => Finset.sum_congr rfl fun v _ => by ring
    _ ≤ ∑ ℓ ∈ s, Real.log ℓ * A.localDefect ℓ (evalRow p (d' + 1)) (E.sectionSubmodule (d' + 1)) :=
        Finset.sum_le_sum fun ℓ _ => mul_le_mul_of_nonneg_left (h1 ℓ) (hPrimeLogNonneg ℓ)
    _ ≤ A.tau2 (evalRow p (d' + 1)) (E.sectionSubmodule (d' + 1)) := by
        unfold ArithmeticModel.tau2
        exact hsum.sum_le_tsum s (fun ℓ _ => hnn ℓ)

end ZetaTheory.Probabilistic
