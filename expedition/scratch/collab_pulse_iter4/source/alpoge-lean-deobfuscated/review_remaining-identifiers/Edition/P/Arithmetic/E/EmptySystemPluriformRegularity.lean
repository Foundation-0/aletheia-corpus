/- Reading edition
Combines local ring inclusions and adapted coordinate representations to relate pluriform
regularity to the conditions imposed by an empty weighted equation system.
-/

import P.Arithmetic.R.ReductionStepInterfaces

noncomputable section

namespace ArithmeticCore.imports

open ArithmeticCore.PluriformRegularity

namespace empty_system_regularity_reduction

open ArithmeticCore.V.SchemeSetting2

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem is_regular_on_mono3 {p m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriForm2 L K p m}
    (hω : IsRegularOn2 L p m S ω) : IsRegularOn2 L p m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

theorem scaled_tensor_power_smul_wedge (m p : ℕ) (a f : K) (τ : Fin p → K) :
    scaledTensorPower m (a • wedgeD2 L p τ) f = scaledWedgePower L m τ (f * a ^ m) := by
  simp only [scaledTensorPower, scaledWedgePower]
  have h := (PiTensorProduct.tprod K (s := fun _ : Fin m => ⋀[K]^p Ω[K⁄L])).map_smul_univ
    (fun _ => a) (fun _ => wedgeD2 L p τ)
  rw [h, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem chart_subset_local_ring (X : ImportedModel L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chart2 b)) :
    (X.chart2 b : Set K) ⊆ X.localRing2 b q := fun y hy =>
  ⟨1, (Ideal.ne_top_iff_one _).mp q.isPrime.ne_top, by simpa using hy⟩

theorem local_ring_antitone2 (X : ImportedModel L K) (b : Fin (X.M + 1)) {q q' : PrimeSpectrum (X.chart2 b)}
    (hle : q.asIdeal ≤ q'.asIdeal) : X.localRing2 b q' ⊆ X.localRing2 b q := by
  rintro y ⟨s, hs, h⟩
  exact ⟨s, fun h' => hs (hle h'), h⟩

theorem coordinate_mem_local_ring_of_span_eq {n : ℕ} (X : ImportedModel L K) (b : Fin (X.M + 1)) (q : PrimeSpectrum (X.chart2 b))
    (z : Fin n → K) (hz : spanOver (X.localRing2 b q) z = localMaximalIdeal X b q) (i : Fin n) :
    z i ∈ X.localRing2 b q := by
  have hmem : z i ∈ spanOver (X.localRing2 b q) z := by
    refine ⟨fun j => if j = i then 1 else 0, fun j => ?_, ?_⟩
    · dsimp only
      split_ifs
      · exact chart_subset_local_ring X b q (one_mem _)
      · exact chart_subset_local_ring X b q (zero_mem _)
    · simp
  rw [hz] at hmem
  obtain ⟨s, a, hs, -, h⟩ := hmem
  exact ⟨s, hs, h ▸ a.2⟩

theorem empty_regular_coeff_of_regular {p m : ℕ} (X : ImportedModel L K) (O : ValuationSubring K)
    {ω : PluriForm2 L K p m} (hω : IsRegularOn2 L p m (O : Set K) ω) :
    (WeightedEquationSystem.empty X).IsAdaptedPluriForm O ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  set z' : Fin t → Fin m → Fin p → K := fun a e i =>
    if O.valuation (z a e i) = 1 then z a e i else z a e i + 1 with hzPrimeDef
  have hz' : ∀ a e i, O.valuation (z' a e i) = 1 := by
    intro a e i
    simp only [hzPrimeDef]
    split_ifs with h
    · exact h
    · have hle : O.valuation (z a e i) ≤ 1 := (O.valuation_le_one_iff _).mpr (hz a e i)
      have hlt : O.valuation (z a e i) < O.valuation (1 : K) := by
        rw [map_one]; exact lt_of_le_of_ne hle h
      rw [Valuation.map_add_eq_of_lt_right _ hlt, map_one]
  have hw : ∀ a e, wedgeD2 L p (z' a e) = wedgeD2 L p (z a e) := by
    intro a e
    simp only [wedgeD2]
    congr 1
    funext i
    simp only [hzPrimeDef]
    split_ifs
    · rfl
    · simp
  have hNonzero : ∀ a, (∏ e, ∏ i, z' a e i) ≠ 0 := by
    intro a
    refine Finset.prod_ne_zero_iff.mpr fun e _ => Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    intro h0
    have := hz' a e i
    rw [h0, map_zero] at this
    exact zero_ne_one this
  refine ⟨t, fun a => c a * ∏ e, ∏ i, z' a e i, z', fun _ _ _ => none, ?_, ?_, ?_⟩
  · intro a e i
    exact hz' a e i
  · intro a
    have h1 : O.valuation (c a) ≤ 1 := (O.valuation_le_one_iff _).mpr (hc a)
    simp only [Option.elim, pow_zero, Finset.prod_const_one]
    show O.valuation (c a * ∏ e, ∏ i, z' a e i) ^ 1 ≤ 1
    rw [pow_one, map_mul, map_prod]
    simp only [map_prod, hz', Finset.prod_const_one, mul_one]
    exact h1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_div_cancel_right₀ _ (hNonzero a)]
    congr 2
    funext e
    exact (hw a e).symm

theorem regular_of_empty_adapted_expression {n p m : ℕ} (X : ImportedModel L K) (b : Fin (X.M + 1))
    (q : PrimeSpectrum (X.chart2 b)) (z : Fin n → K)
    (ι : Fin (WeightedEquationSystem.empty X).count → Option (Fin n))
    (ω : PluriForm2 L K p m) (hValid18 : IsNormalCrossingsChart (WeightedEquationSystem.empty X) b q z ι)
    (ht : HasWeightedExpansion (WeightedEquationSystem.empty X) (X.localRing2 b q) z ι ω) :
    IsRegularOn2 L p m (X.localRing2 b q) ω := by
  obtain ⟨c, hc, rfl⟩ := ht
  have h1 : ∀ g : Fin (WeightedEquationSystem.empty X).count → K, ∏ j, g j = 1 :=
    fun g => Fin.prod_univ_zero g
  let e := Fintype.equivFin (Fin m → Fin p → Fin n)
  refine ⟨Fintype.card (Fin m → Fin p → Fin n), fun k => c (e.symm k),
    fun k f i => z (e.symm k f i), fun k => hc _,
    fun k f i => coordinate_mem_local_ring_of_span_eq X b q z hValid18.parameters _, ?_⟩
  refine (e.symm.sum_comp _).symm.trans ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h1, div_one]
  rfl

end empty_system_regularity_reduction

theorem empty_system_regularity_reduction : smoothCriterionStep := by
  intro hReduction hTRpow hCover trace_free_iff_fiber_sum hGInput hFiniteFibre hLog L K _ _ _ _ X hX
  have : CharZero L := (algebraMap L ℂ).charZero
  have hNonzero : Nonempty (ArithmeticCore.V.SchemeSetting2.ImportedModel L K) := ⟨X⟩
  obtain ⟨n, hn⟩ := hTRpow L K hNonzero
  rw [(hGInput L K hNonzero).1]
  constructor
  · rintro hno ⟨p, m, ω, f, hp, hind, hreg⟩
    apply hno
    have hValuationMem : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        isLogPluriForm O (scaledTensorPower m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, -, hsub⟩ := hCover L K X O hO
      exact (hLog L K p m O _).1 (empty_system_regularity_reduction.is_regular_on_mono3 hsub (hreg i b q))
    obtain ⟨a, rfl⟩ := hFiniteFibre L K p m ω f hNonzero hind hValuationMem
    refine ⟨p, m, fun i => f i.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · simpa only [empty_system_regularity_reduction.scaled_tensor_power_smul_wedge] using hind
    · intro i O hO
      obtain ⟨b, q, -, hsub⟩ := hCover L K X O hO
      rw [← empty_system_regularity_reduction.scaled_tensor_power_smul_wedge]
      exact empty_system_regularity_reduction.is_regular_on_mono3 hsub (hreg i b q)
  · rintro hno ⟨p, m, τ, f, hp, hind, hreg⟩
    apply hno
    have hEmptyProp : (WeightedEquationSystem.empty X).HasIndependentRegularPowers m τ f :=
      ⟨hp, hind, fun i O hO => empty_system_regularity_reduction.empty_regular_coeff_of_regular X O (hreg i O hO)⟩
    have htf := (trace_free_iff_fiber_sum L K X (WeightedEquationSystem.empty X) n p m τ f (empty_system_admissible hReduction hn hX)).2 hEmptyProp
    refine ⟨p, m, ArithmeticCore.V.SchemeSetting2.wedgeD2 L p τ, f, hp, hind, fun i b q => ?_⟩
    obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
    obtain ⟨z, ι, hValid18, ht⟩ := htf.2.2 i b ⟨M, hM.isPrime⟩ hM
    exact empty_system_regularity_reduction.is_regular_on_mono3
      (empty_system_regularity_reduction.local_ring_antitone2 X b (q' := ⟨M, hM.isPrime⟩) hle)
      (empty_system_regularity_reduction.regular_of_empty_adapted_expression X b _ z ι _ hValid18 ht)

end ArithmeticCore.imports
