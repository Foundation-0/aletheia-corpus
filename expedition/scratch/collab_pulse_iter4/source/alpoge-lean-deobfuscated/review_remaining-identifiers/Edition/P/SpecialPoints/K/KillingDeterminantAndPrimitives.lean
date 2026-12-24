/- Reading edition
Bounds the number of primitive idempotent matrices by dimension, shows the Killing
determinant is nonzero with a factorial bound, and bounds degree and discriminant of
algebraic numbers with bounded data.
-/

import P.PureShimura.S.SemiconjugacyAndSpectrumBounds
import P.PureShimura.L.LocalChartRetractionCompat
import P.PureShimura.D.DiscriminantBoundFromHeights

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Setup6
open PureShimura2 Matrix Module NumberField L EffectiveLieBound GeometricPointStabilizers.R
open GeometricPointStabilizers (HasExactLevel)
open scoped IntermediateField
variable {D : Datum2} {ε : SquareMatrix D.n ℂ} {R : ℕ} {z : ℂ}
theorem height_bound_of_offdiag (a : Vec2 D.n ℂ) : a ∈ degreeBlock ⊤ := mem_rationalSpan_iff_forall_functional.2 fun _ => trivial
theorem topDegreeBlock_admissible (D : Datum2) : hasBoundedSpanningSet D.L (degreeBlock ⊤) := ⟨fun _ _ _ _ => height_bound_of_offdiag _, fun x h a _ => by
  rw [bounded_generated_field_properties, killing_eq_trace_ad_mul, (ext_iff_mulVec.2 fun b => by rw [ad_mul_vec_antisymm, zero_mulVec]; exact neg_eq_zero.2 (h b (height_bound_of_offdiag b)) : PureShimura2.ad D.L ℂ x = 0), zero_mul,
    trace_zero], (semisimple_complexSpan (PrimeFiltrationFamily.bot_compatible (mem_connectedComponentIn D.mem)) bot_le).inv.imp fun _ h => ⟨h.1, fun _ _ => height_bound_of_offdiag _, h.2.2⟩⟩
theorem topDegreeBlock_primitive (h : HasExactLevel D ε) : RestIndex D.L (degreeBlock ⊤) ε := by
  have i : ∀ a b, ε *ᵥ b = b → ε *ᵥ monoElt D.L a b = monoElt D.L a b := fun a b u => by rw [monoElt, mulVec_mulVec, h.2.1, ← mulVec_mulVec, u]
  refine ⟨h.1, transpose_killing_comm_iff.1 (PadicLevelBounds.AdelicCongruence.central_killing_symmetric h.2.1), fun z => h.2.2.prop.1 (by rw [z]; simp), fun _ => height_bound_of_offdiag _, fun a _ => i a, fun W w x m u z b =>
    (h.2.2.le_of_le (y := W ⊓ LinearMap.range ε.mulVecLin) ⟨(Submodule.ne_bot_iff _).2 ⟨x, ⟨m, x, u⟩, z⟩, eq_top_iff.2 fun a _ =>
      B.mem_normalizer_iff4.2 ?_⟩ inf_le_right ⟨b, rfl⟩).1⟩
  rintro _ ⟨v, c, rfl⟩
  have : ε *ᵥ ε *ᵥ c = ε *ᵥ c := by rw [mulVec_mulVec, h.1]
  exact ⟨w a (height_bound_of_offdiag a) _ v this, _, i a _ this⟩
theorem card_primitive_le_dim {s : Finset (SquareMatrix D.n ℂ)} (h : ∀ ε, ε ∈ s ↔ HasExactLevel D ε) : s.card ≤ D.n :=
  let ⟨_, a, b, _⟩ := (topDegreeBlock_admissible D).exists_scaled_trace_projection
  (Finset.card_le_card fun ε m => (b ε).2 (topDegreeBlock_primitive ((h ε).1 m))).trans a
theorem primitive_bounded_by_killing_det (h : HasExactLevel D ε) : PadicLevelBounds.IsIntegralWithDenom (killingMatrix2 D.L ℤ).det.natAbs ε := by
  simpa using PadicLevelBounds.exponentialTransportMatrix.idempotent_integral_of_compat (q := 1) (q' := 1) (N := 1) (PadicLevelBounds.exponentialTransportMatrix.compat_refl (PadicLevelBounds.exponentialTransportMatrix.block_statements_of_torsion_inputs (topDegreeBlock_primitive h) (topDegreeBlock_admissible D))) (topDegreeBlock_primitive h) (topDegreeBlock_admissible D)
    ⟨one_pos, fun a => ⟨a, trivial, fun x _ => by simp⟩⟩ (fun a b => by
      rw [killing_eq_trace_ad_mul, mul_assoc (PureShimura2.ad _ _ _), PadicLevelBounds.AdelicCongruence.ad_mulVec_of_central h.2.1 b, mul_assoc ε, ← h.2.1, ← mul_assoc ε, h.1]) (one_mul _).dvd
theorem killing_det_natAbs_pos (D : Datum2) : 0 < (killingMatrix2 D.L ℤ).det.natAbs :=
  Int.natAbs_pos.2 fun z => killing_det_ne_zero (R := ℚ) D.mem ((Int.cast_det (killingMatrix2 D.L ℤ)).symm.trans (by rw [z, Int.cast_zero]))
theorem killing_det_natAbs_le (h : ∀ i j k, (D.L.c i j k).natAbs ≤ R) :
    (killingMatrix2 D.L ℤ).det.natAbs ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n := by
  have c : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => (Int.natCast_natAbs _).symm.trans_le (by exact_mod_cast h i j k)
  have s : ∀ (f : Fin D.n → ℤ) (x : ℕ), (∀ i, |f i| ≤ x) → |∑ i, f i| ≤ (D.n * x : ℕ) := fun f x p =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => p i).trans_eq (by simp))
  have := det_le (A := killingMatrix2 D.L ℤ) (abv := AbsoluteValue.abs) fun i j => s _ _ fun a => s _ (R * R) fun b =>
    (abs_mul _ _).trans_le ((mul_le_mul (c ..) (c ..) (abs_nonneg _) (by positivity)).trans_eq (by simp))
  rw [AbsoluteValue.abs_apply, ← Int.natCast_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  exact_mod_cast this
variable (h : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ R ∧ (∀ i, |P.coeff i| ≤ R) ∧ Polynomial.aeval z P = 0)
include h
theorem exists_int_multiple_bounded : ∃ m : ℤ, ∃ c ≤ R * (R + 1), m ≠ 0 ∧ W.IsBoundedAlgebraic c (m * z) := by
  obtain ⟨P, p0, -, pc, hBoxOrth⟩ := h
  have b : ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ R + 1 := fun σ => by
    have := Polynomial.IsRoot.norm_lt_cauchyBound (a := σ z) ((Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℂ) Int.cast_injective).2 p0)
      ((Polynomial.eval_map_algebraMap P _).trans ((Polynomial.aeval_algHom_apply σ.toRingHom.toIntAlgHom z P).trans (by rw [hBoxOrth, map_zero])))
    exact_mod_cast this.le.trans (add_le_add_left (b := _) (c := (R : NNReal)) ((div_le_self zero_le (by
      rw [Polynomial.leadingCoeff_map_of_injective Int.cast_injective, ← NNReal.coe_le_coe]
      simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (Int.one_le_abs (Polynomial.leadingCoeff_ne_zero.2 p0)))).trans (Finset.sup_le fun i _ => by
        rw [Polynomial.coeff_map, ← NNReal.coe_le_coe]
        simpa [Int.norm_eq_abs] using Int.cast_le (R := ℝ).2 (pc i))) 1)
  refine ⟨P.leadingCoeff, _, le_rfl, Polynomial.leadingCoeff_ne_zero.2 p0, zsmul_eq_mul z _ ▸ isIntegral_leadingCoeff_smul P z hBoxOrth, fun σ => ?_⟩
  rw [map_mul, map_intCast, norm_mul, Complex.norm_intCast]
  refine (mul_le_mul (b := (R : ℝ)) (by exact_mod_cast pc _) (b σ) (norm_nonneg _) (by positivity)).trans (le_trans ?_ (Real.add_one_le_exp _))
  push_cast
  linarith
theorem algebraic_bounded_degree_discriminant (hIndex2 : NumberFieldGaloisIndex) : IsAlgebraic ℚ z ∧ finrank ℚ ℚ⟮z⟯ ≤ R ∧
    ∃ r : ℕ, 0 < r ∧ IsFixedByInertia r (EffectiveLieBound.hgLe2 ℚ⟮z⟯) ∧ Real.log r ≤ (2 * (R * (R * (R * (R + 1)) + R)) : ℕ) := by
  obtain ⟨m, c, cl, m0, hm⟩ := exists_int_multiple_bounded h
  obtain ⟨P, p0, pd, -, hBoxOrth⟩ := h
  have q0 := (Polynomial.map_ne_zero_iff (f := algebraMap ℤ ℚ) Int.cast_injective).2 p0
  have hAevalZ := (Polynomial.aeval_map_algebraMap ℚ z P).trans hBoxOrth
  have a : IsAlgebraic ℚ z := ⟨_, q0, hAevalZ⟩
  have f := (IntermediateField.adjoin.finrank a.isIntegral).trans_le ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z hAevalZ) q0).trans
    (Polynomial.natDegree_map_le.trans pd))
  have := IntermediateField.adjoin.finiteDimensional a.isIntegral
  have := IntermediateField.adjoin.finiteDimensional (K := ℚ) hm.1.tower_top
  have := B.binaryEquiv ℚ⟮m * z⟯
  have f' : (finrank ℚ ℚ⟮m * z⟯ : ℝ) ≤ R := by
    exact_mod_cast (IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem (intCast_mem _ m) (IntermediateField.mem_adjoin_simple_self ℚ z)))).trans f
  refine ⟨a, f, _, Int.natAbs_pos.2 (discr_ne_zero ℚ⟮m * z⟯), fun q O σ p n v i => B.fixing_antitone (IntermediateField.adjoin_simple_le_iff.2 ?_)
    ((hIndex2 _).2 q O σ p n v i), ?_⟩
  · simpa [m0] using mul_mem (inv_mem (intCast_mem ℚ⟮m * z⟯ m)) (IntermediateField.mem_adjoin_simple_self ℚ (m * z))
  rw [Nat.cast_natAbs, Int.cast_abs]
  refine (E.galoisDescent2.log_discr_le_of_bounded_span (E.galoisDescent2.span_bounded_algebraic_eq_top (G := {m * z}) c.cast_nonneg fun x u => Set.mem_singleton_iff.1 u ▸ hm)).trans ?_
  have : (c : ℝ) ≤ R * (R + 1) := by exact_mod_cast cl
  push_cast
  gcongr
end PureShimuraBounds2.Setup6
