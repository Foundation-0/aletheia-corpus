/- Reading edition
Relates certificate conditions to inertia fixing torsion at unit places and derives
enumeration soundness and completeness from suitable certificate hypotheses.
-/

import P.ExplicitBounds.N.NumberFieldBasisCoordinateBounds
import P.Periods.P.PadicEmbeddingEqualityAndInertiaDetection
import P.Periods.Q.QuadraticThetaJetsAndFrameFactorization
import P.Periods.C.CertificateCoordinatesAndInertia
import P.Periods.P.PartialPeriodSearchAndDecoding
import P.Periods.P.PeriodCompatibilityAndHeightComputation
import P.Periods.U.UniformBoundsFromPeriodRepresentatives

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.Embedding6
namespace Reduction24.PeriodEncodingEnumeration

open NumberField Module Finset Presentation3

variable {n : ℕ} {K : AlgebraicIntermediateField2} [NumberField K] {β : Basis (Fin n) ℚ K} {T : Fin n →
    Matrix (Fin n) (Fin n) ℤ}
  {δ : Fin n → ℚ} {b k H ν : ℕ} {out : Finset (RawEncoding n)}

omit [NumberField K] in
private theorem exists_ringOfIntegers_eq2 (int : IsIntegral ℤ (encodingCode β δ)) :
    ∃ x : 𝓞 K, (x : K) = ∑ i, δ i • β i :=
  ⟨⟨_, (isIntegral_algHom_iff (K.val.toRingHom.toIntAlgHom) Subtype.val_injective).1 int⟩, rfl⟩

theorem certificate_iff_inertia_fixes_torsion (int : IsIntegral ℤ (encodingCode β δ)) {g m : ℕ} {c : ThetaCertificate2 g k m}
    (v : c.IsValidCertificate3 K ν) (nine : 9 ∣ k)
    {A : AbelianVariety5 K} (d : c.PresentsVariety2 A) :
      c.HasGoodReductionAwayFrom K (2 * encodingCode β δ) ∧ c.CertificateRationality K (3 * encodingCode β δ) ↔
      ∀ (w : Place4 K) (E : PadicEmbeddingAtPlace w), ‖E.e (encodingCode β δ)‖ = 1 → InertiaFixesTorsion2 A w := by
  obtain ⟨x, hx⟩ := exists_ringOfIntegers_eq2 int
  rw [encodingCode, ← hx]
  exact (and_congr (v.certificate_iff_goodReduction d x) (v.realizes_iff_goodReduction nine (fun B _ _ => holds_for_abelianVariety B) d x)).trans
    (inertia_at_units_iff_two_and_three x).symm

variable (table : ∀ i j, β i * β j = ∑ k, T i k j • β k)
include table

theorem discr_natAbs_le : (discr K).natAbs ≤ discriminantBound3 T δ b := by
  refine le_trans ?_ (le_self_add.trans (le_self_add.trans le_self_add))
  generalize hM : ∑ i, ∑ j, ∑ k, (T i j k).natAbs = M
  let c := (RingOfIntegers.basis K).reindex ((integralBasis K).indexEquiv β)
  let a (i) : 𝓞 K := ⟨β i, PeriodAndCoordinateBounds.is_integral_basis_element table i⟩
  have t (i j) : (Algebra.traceMatrix ℤ a i j : ℚ) = Algebra.trace ℚ K (β i * β j) :=
    Algebra.coe_trace_int _
  have e := Algebra.discr_of_matrix_vecMul c (c.toMatrix a)
  rw [c.toMatrix_map_vecMul, discr_eq_discr] at e
  have z : Algebra.discr ℤ a ≠ 0 := Int.cast_ne_zero.1 ((((Int.castRingHom ℚ).map_det _).trans
    (congrArg Matrix.det (Matrix.ext t))).trans_ne (Algebra.discr_not_zero_of_basis ℚ β))
  have u := Matrix.det_le (abv := AbsoluteValue.abs) (A := Algebra.traceMatrix ℤ a)
    (x := n * M ^ 2) fun i j => by
    have := norm_sum_le_of_le univ (f := fun σ : K →ₐ[ℚ] ℂ => σ (β i * β j)) (n := fun _ =>
      (M ^ 2 : ℝ))
      fun σ _ => by
        rw [map_mul, norm_mul, sq]
        exact mul_le_mul (PeriodAndCoordinateBounds.basis_embedding_norm_le_tensor_sum table hM σ i)
          (PeriodAndCoordinateBounds.basis_embedding_norm_le_tensor_sum table hM σ j) (norm_nonneg _) (by positivity)
    rw [← trace_eq_sum_embeddings, ← t, sum_const, card_univ, AlgHom.card,
      finrank_eq_card_basis β] at this
    simp only [map_intCast, Complex.norm_intCast, Fintype.card_fin, nsmul_eq_mul] at this
    change |_| ≤ _
    exact_mod_cast this
  have := (Int.le_of_dvd (abs_pos.2 z) ((abs_dvd_abs _ _).2 (Dvd.intro_left _ e.symm))).trans u
  rw [Fintype.card_fin, nsmul_eq_mul, ← Int.natCast_natAbs] at this
  exact_mod_cast this

theorem inertia_fixes_above_modulus : ∀ z ∈ K, InertiaFixesTorsionAbove (discriminantBound3 T δ b) z :=
  (inertia_discriminant_criterion K _).2 fun _ _ lt q =>
    lt.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K))
    (Int.natCast_dvd.1 q)).trans (discr_natAbs_le table))

variable (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encodingCode β δ))
include δ₀ int

theorem norm_padic_eq_one_of_large_prime (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p)
    (hp : discriminantBound3 T δ b < p) :
    ‖ι (encodingCode β δ)‖ = 1 ∧ ‖ι (2 * encodingCode β δ)‖ = 1 := by
  obtain ⟨x, hx⟩ := exists_ringOfIntegers_eq2 int
  have x₀ : x ≠ 0 :=
    fun o => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ (by simp [← hx, o])))
  rw [discriminantBound3, PeriodAndCoordinateBounds.power_matrix_eq_left_mul_matrix table, ← Algebra.norm_eq_matrix_det, ← hx,
    ← Algebra.coe_norm_int, Rat.num_intCast] at hp
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton.1 (Ideal.absNorm_mem (Ideal.span {x}))
  rw [Ideal.absNorm_span_singleton] at hy
  have pos := Int.natAbs_pos.2 (Algebra.norm_ne_zero_iff.2 x₀ : Algebra.norm ℤ x ≠ 0)
  have unit {a : ℕ} (a₀ : 0 < a) (lt : a < p) : 1 ≤ ‖(a : PadicAlgCl p)‖ :=
    not_lt.1 fun o => (Nat.le_of_dvd a₀ (torsionInput.norm_natCast_lt_one_iff_dvd.1 o)).not_gt
      lt
  have one : ‖ι (encodingCode β δ)‖ = 1 := by
    have e := congrArg (fun z : 𝓞 K => ‖ι.comp (algebraMap K AlgebraicClosureRat) (algebraMap _ K z)‖) hy
    simp only [map_natCast, map_mul, norm_mul] at e
    rw [encodingCode, ← hx]
    exact le_antisymm (IndexSet.norm_integer_le_one2 (ι.comp (algebraMap K AlgebraicClosureRat)) x)
      (((unit pos (by omega)).trans_eq e).trans
      (mul_le_of_le_one_right (norm_nonneg _) (IndexSet.norm_integer_le_one2 _ y)))
  rw [map_mul, norm_mul, one, mul_one, map_ofNat]
  exact ⟨rfl, le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 2) (unit (a := 2) (by decide) (by
    omega))⟩

omit table δ₀ in
theorem goodReduction_of_certificates (nine : 9 ∣ k) (h : ∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : ThetaCertificate2 g k m,
    c.IsValidCertificate3 K ν ∧
    c.HasGoodReductionAwayFrom K (2 * encodingCode β δ) ∧ c.CertificateRationality K (3 * encodingCode β δ) ∧
      ∀ A : AbelianVariety5 K, c.PresentsVariety2 A → EncodesVariety (x.toVarietyEncoding2 β) A) :
    ∀ x ∈ out, ∃ A : AbelianVariety5 K, HasGoodReductionAwayFrom b (encodingCode β δ) A ∧ EncodesVariety (x.toVarietyEncoding2 β) A :=
      fun x hx =>
  have ⟨_, hg, _, _, valid, two, three, hDimBound10⟩ := h x hx
  have ⟨A, dim, d, _⟩ := valid.exists_abelianVariety
  ⟨A, ⟨dim.trans_le hg, (certificate_iff_inertia_fixes_torsion int valid nine d).1 ⟨two, three⟩⟩, hDimBound10 A d⟩

theorem exists_encoding_of_goodReduction {S : ℕ} (bound : Bounded2 (b + n) (discriminantBound3 T δ b) S)
    (hk : (dimensionAdjustedFactorialBound (b + n) S).factorial = k)
    (hH : presentationCoefficientBound (b + n) (discriminantBound3 T δ b) S + 2 * certificateDenominator b k ^ 2 = H)
    (h : ∀ g ≤ b, ∀ m (c : ThetaCertificate2 g k m), c.IsValidCertificate3 K (discriminantBound3 T δ b) →
      c.HasGoodReductionAwayFrom K (2 * encodingCode β δ) →
      c.CertificateRationality K (3 * encodingCode β δ) → c.Small2 H → 2 * certificateDenominator g k ^ 2 ≤ H →
        ∃ x ∈ out, ∀ A : AbelianVariety5 K, c.PresentsVariety2 A → EncodesVariety (x.toVarietyEncoding2 β) A)
    (A : AbelianVariety5 K) (good : HasGoodReductionAwayFrom b (encodingCode β δ) A) : ∃ x ∈ out, EncodesVariety (x.toVarietyEncoding2 β) A := by
  have := bound.boundSpec K A (Nat.le_add_left 2 _) (by
    rw [finrank_eq_card_basis β, Fintype.card_fin, discriminantBound3]
    omega) (discr_natAbs_le table)
    ⟨good.1.trans le_self_add, fun w E l => good.2 w E (norm_padic_eq_one_of_large_prime table δ₀ int _ E.e l).1⟩
  rw [hk] at this
  obtain ⟨m, c, valid, small, d⟩ := this
  have le := le_self_add.trans hH.le
  obtain ⟨two, three⟩ := (certificate_iff_inertia_fixes_torsion int valid (hk ▸ nine_dvd_adjusted_factorial _ _) d).2 good.2
  exact (h _ good.1 m c valid two three ⟨small.1.trans le, fun z hz => (small.2 z hz).imp fun P q =>
    ⟨q.1, q.2.1.trans le, fun i => (q.2.2.1 i).trans le,
      q.2.2.2⟩⟩ ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left
      (Nat.mul_le_mul_left _ (theta_dimension_bound_mono (mul_ne_zero (by
        decide) valid.ne_zero) good.1)) 2)).trans
        (le_add_self.trans hH.le))).imp fun x q => ⟨q.1, q.2 A d⟩

end Reduction24.PeriodEncodingEnumeration
