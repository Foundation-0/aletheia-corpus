module
public import AbcConjecture.NumberFields.Vojta.Charts.Statement

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Charts
open AbcVojtaHyperbolicity NumberField IsDedekindDomain Real Module MvPolynomial

variable {F : Type} [Field F] [NumberField F]

private theorem finitePlace_nonneg (w : FinitePlace F) (x : F) : 0 ≤ w x := by
  conv_rhs => rw [← FinitePlace.mk_maximalIdeal w]
  rw [FinitePlace.mk_apply]
  exact norm_nonneg _

private theorem finitePlace_mk_pow (v : HeightOneSpectrum (𝓞 F)) (c : F) (d : ℕ) :
    FinitePlace.mk v c ^ d = FinitePlace.mk v (c ^ d) := by
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, map_pow, norm_pow]

private theorem finitePlace_mk_lt_mk_iff (v : HeightOneSpectrum (𝓞 F)) (a c : F) :
    FinitePlace.mk v a < FinitePlace.mk v c ↔ v.valuation F a < v.valuation F c := by
  have hN : (1 : NNReal) < Ideal.absNorm v.asIdeal := by
    have h0 : Ideal.absNorm v.asIdeal ≠ 0 := fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
    have h1 : Ideal.absNorm v.asIdeal ≠ 1 := fun h => v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    exact_mod_cast (by omega : 1 < Ideal.absNorm v.asIdeal)
  rw [FinitePlace.mk_apply, FinitePlace.mk_apply, FinitePlace.norm_embedding', FinitePlace.norm_embedding',
    NNReal.coe_lt_coe]
  exact (WithZeroMulInt.toNNReal_strictMono hN).lt_iff_lt

theorem meetsAt_mk_iff (P : Pair) (y : Fin (P.M + 1) → F) (v : HeightOneSpectrum (𝓞 F)) :
    MeetsAt P y (FinitePlace.mk v) ↔
      ∀ j, ∃ b, v.valuation F (aeval y (P.g j)) < v.valuation F (y b) ^ P.deg j := by
  unfold MeetsAt
  refine forall_congr' fun j => exists_congr fun b => ?_
  rw [finitePlace_mk_pow, finitePlace_mk_lt_mk_iff, map_pow]

theorem truncCount_eq_finsum (P : Pair) (y : Fin (P.M + 1) → F) :
    P.truncCount y = (∑ᶠ (w) (_ : MeetsAt P y w), logNorm w) / finrank ℚ F := by
  let e : FinitePlace F ≃ HeightOneSpectrum (𝓞 F) :=
    ⟨FinitePlace.maximalIdeal, FinitePlace.mk, FinitePlace.mk_maximalIdeal, FinitePlace.maximalIdeal_mk⟩
  unfold Pair.truncCount
  congr 1
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun w => ?_
  have hw : FinitePlace.mk (e w) = w := FinitePlace.mk_maximalIdeal w
  have hm := meetsAt_mk_iff P y (e w)
  rw [hw] at hm
  simp only [← hm]
  rfl

theorem finite_setOf_meetsAt (P : Pair) (y : Fin (P.M + 1) → F) (h : ∃ j, aeval y (P.g j) ≠ 0) :
    {w : FinitePlace F | MeetsAt P y w}.Finite := by
  obtain ⟨j, hj⟩ := h
  have hy : ∀ b, {w : FinitePlace F | 1 < w (y b)}.Finite := by
    intro b
    by_cases hb : y b = 0
    · refine Set.finite_empty.subset fun w hw => ?_
      have hlt : (1 : ℝ) < w (y b) := hw
      rw [hb, map_zero] at hlt
      exact absurd hlt (by norm_num)
    · exact (FinitePlace.hasFiniteMulSupport hb).subset fun w hw => ne_of_gt hw
  refine ((FinitePlace.hasFiniteMulSupport hj).union (Set.finite_iUnion hy)).subset fun w hw => ?_
  have hmeet : MeetsAt P y w := hw
  by_contra hn
  simp only [Set.mem_union, Function.mem_mulSupport, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists,
    not_lt, not_not] at hn
  obtain ⟨b, hb⟩ := hmeet j
  rw [hn.1] at hb
  exact hb.not_ge (pow_le_one₀ (finitePlace_nonneg w (y b)) (hn.2 b))

theorem countOverPlaces : CountOverPlaces := by
  intro P F _ _ y
  refine ⟨truncCount_eq_finsum P y, ?_, finite_setOf_meetsAt P y⟩
  rw [truncCount_eq_finsum]
  refine div_nonneg (finsum_nonneg fun w => finsum_nonneg fun _ => ?_) (Nat.cast_nonneg _)
  unfold logNorm
  exact Real.log_natCast_nonneg _

end AbcNumberFields.V.Charts
