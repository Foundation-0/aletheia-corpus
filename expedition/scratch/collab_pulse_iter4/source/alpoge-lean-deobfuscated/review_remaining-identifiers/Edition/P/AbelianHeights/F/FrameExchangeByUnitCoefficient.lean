/- Reading edition
Proves that replacing a frame element by an integral element whose differential has a unit
coefficient in that direction yields a frame, then combines residue statements for the
exchange theorem.
-/

module
public import P.AbelianHeights.R.ResidueReductionStatements

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange
open Module
open scoped NNReal

variable {F : Type} [Field F]

theorem residue_eq_zero_iff_valuation_lt_one6 (v : Valuation F ℝ≥0) (x : F) (hx : v x ≤ 1) :
    residueEmbed2 v x hx = 0 ↔ v x < 1 := by
  rw [residueEmbed2, IsLocalRing.residue_eq_zero_iff, ValuationSubring.valuation_lt_one_iff,
    ← (Valuation.isEquiv_valuation_valuationSubring v).lt_one_iff_lt_one]

variable [Algebra AlgebraicNumbers3 F] {g : ℕ}

theorem frame_update_of_unit_coefficient (hLevel29 : TopFormCoordinates) {v : Valuation F ℝ≥0} {T : Fin g → F} {u : F}
    (hT : IsBoundedDifferentialFrame v T) (hu : v u ≤ 1) {a : Fin g → F} (ha : ∀ j, v (a j) ≤ 1)
    (hdu : KaehlerDifferential.D AlgebraicNumbers3 F u = ∑ j, a j • KaehlerDifferential.D AlgebraicNumbers3 F (T j)) {i : Fin g}
    (hi : v (a i) = 1) : IsBoundedDifferentialFrame v (Function.update T i u) := by
  classical
  have hAiNe : a i ≠ 0 := by
    intro h
    rw [h, map_zero] at hi
    exact zero_ne_one hi
  have hPartition := hLevel29 AlgebraicNumbers3 F g
  refine ⟨?_, fun j => ?_, fun f hf => ?_⟩
  · have hind : AlgebraicIndependent AlgebraicNumbers3 (Function.update T i u) := by
      rw [(hPartition (Function.update T i u)).2.1]
      have hDiffUpdate : ∀ j, KaehlerDifferential.D AlgebraicNumbers3 F (Function.update T i u j) =
          ∑ k, ((1 : Matrix (Fin g) (Fin g) F).updateRow i a) j k • KaehlerDifferential.D AlgebraicNumbers3 F (T k) := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp [hdu, Matrix.updateRow_self]
        · simp [Function.update_of_ne hj, Matrix.updateRow_ne hj, Matrix.one_apply]
      rw [(hPartition T).1 1 _ _ hDiffUpdate, one_mul]
      have hDetUpdate : ((1 : Matrix (Fin g) (Fin g) F).updateRow i a).det = a i := by
        have h := Matrix.det_updateRow_sum (1 : Matrix (Fin g) (Fin g) F) i a
        rw [Matrix.det_one, smul_eq_mul, mul_one] at h
        rw [← h]
        congr 2
        ext k
        simp [Matrix.one_apply]
      rw [hDetUpdate]
      have h1 : tripleForm AlgebraicNumbers3 (1 : F) T ≠ 0 := (hPartition T).2.1.1 hT.basis.1
      have e : tripleForm AlgebraicNumbers3 (a i) T = a i • tripleForm AlgebraicNumbers3 1 T := by simp [tripleForm, smul_smul]
      rw [e]
      exact smul_ne_zero hAiNe h1
    exact ((hPartition T).2.2 hT.basis).2.1 _ hind
  · by_cases hj : j = i
    · subst hj
      simpa using hu
    · simpa [Function.update_of_ne hj] using hT.mem j
  · obtain ⟨b, hb, hbSpan⟩ := hT.span f hf
    refine ⟨fun j => if j = i then b i / a i else b j - b i / a i * a j, fun j => ?_, ?_⟩
    · have hValLe : v (b i / a i) ≤ 1 := by rw [map_div₀, hi, div_one]; exact hb i
      by_cases hj : j = i
      · simpa [hj] using hValLe
      · simp only [hj, if_false]
        refine (Valuation.map_sub v _ _).trans (max_le (hb j) ?_)
        rw [map_mul]
        exact mul_le_one' hValLe (ha j)
    · have hSmulSum : ∀ j, (if j = i then b i / a i else b j - b i / a i * a j) •
          KaehlerDifferential.D AlgebraicNumbers3 F (Function.update T i u j) =
          Function.update (fun j => (b j - b i / a i * a j) • KaehlerDifferential.D AlgebraicNumbers3 F (T j)) i
            ((b i / a i) • KaehlerDifferential.D AlgebraicNumbers3 F u) j := by
        intro j
        by_cases hj : j = i
        · subst hj
          simp
        · simp [hj]
      rw [Finset.sum_congr rfl fun j _ => hSmulSum j, Finset.sum_update_of_mem (Finset.mem_univ i), hbSpan, hdu,
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => b j • _),
        Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i) (fun j => a j • _)]
      simp only [smul_add, Finset.smul_sum, smul_smul, div_mul_cancel₀ _ hAiNe, sub_smul,
        Finset.sum_sub_distrib]
      abel

theorem differential_frame_exchange_criterion (hA : derivationKernelIsPthPowers) (hB : residueFrameGenerates) (hC : residueDerivationsExist) : DifferentialFrameExchangeReduction := by
  intro hLevel29 hSecond F _ _ s v g T u hT hu hBound
  classical
  obtain ⟨a, ha, hdu⟩ := hT.frame.span u hu
  suffices h : ∃ i, v (a i) = 1 by
    obtain ⟨i, hi⟩ := h
    exact ⟨i, frame_update_of_unit_coefficient hLevel29 hT.frame hu ha hdu hi⟩
  by_contra hno
  push_neg at hno
  have hlt : ∀ j, v (a j) < 1 := fun j => lt_of_le_of_ne (ha j) (hno j)
  obtain ⟨D, hDSpec, hDf⟩ := hC hLevel29 F s v g T hT.frame hT.place
  have hpValLt : v (s.p : F) < 1 := by
    have h := hT.place.const (s.p : AlgebraicNumbers3)
    rw [map_natCast] at h
    rw [h]
    exact s.lt
  have hp : ((s.p : ℕ) : ValuationResidueField v) = 0 := by
    have e : ((s.p : ℕ) : ValuationResidueField v) = residueEmbed2 v (s.p : F) hpValLt.le := by
      rw [residueEmbed2, ← map_natCast (IsLocalRing.residue v.valuationSubring)]
      congr 1
    rw [e, residue_eq_zero_iff_valuation_lt_one6]
    exact hpValLt
  haveI : Fact s.p.Prime := ⟨s.prime⟩
  haveI : CharP (ValuationResidueField v) s.p := (CharP.charP_iff_prime_eq_zero s.prime).2 hp
  obtain ⟨y, hy⟩ := hA (ValuationResidueField v) s.p g (fun i => residueEmbed2 v (T i) (hT.frame.mem i)) D hDSpec
    (hB hSecond F s v g T hT) (residueEmbed2 v u hu) fun j =>
      (hDf u hu a ha hdu j).trans ((residue_eq_zero_iff_valuation_lt_one6 v _ _).2 (hlt j))
  obtain ⟨⟨t, ht⟩, rfl⟩ := IsLocalRing.residue_surjective y
  have ht' : v t ≤ 1 := ht
  have h1 : v (u - t ^ s.p) ≤ 1 :=
    (Valuation.map_sub v _ _).trans (max_le hu (by rw [map_pow]; exact pow_le_one' ht' _))
  have e : residueEmbed2 v (u - t ^ s.p) h1 = 0 := by
    have hs : (⟨u - t ^ s.p, (v.mem_valuationSubring_iff _).2 h1⟩ : v.valuationSubring) =
        ⟨u, (v.mem_valuationSubring_iff _).2 hu⟩ - ⟨t, ht⟩ ^ s.p := Subtype.ext (by simp)
    rw [residueEmbed2, hs, map_sub, map_pow, hy, residueEmbed2, sub_self]
  exact absurd ((residue_eq_zero_iff_valuation_lt_one6 v _ h1).1 e) (not_lt.2 (hBound t))

end ArithmeticCore.AbelianHeights2.Dual.DifferentialFrameExchange
