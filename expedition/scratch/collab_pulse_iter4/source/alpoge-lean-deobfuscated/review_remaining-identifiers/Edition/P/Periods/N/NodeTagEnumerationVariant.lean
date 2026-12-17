/- Reading edition
Shows combined node tags correspond to certificates with standard, reduction and torsion
conditions, and that suitable Galois realizations make minimal encodings agree with
candidate selections.
-/

import P.Periods.E.EncodedCertificateComparison
import P.Periods.E.EncodingCertificateSoundnessVariant

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

variable {s n g k q R H B ν : ℕ} {f : Fin (s + 1) → ℤ} {φ : CompanionAlgebra f →+* AlgebraicClosureRat} {K : AlgebraicIntermediateField2}
    [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ} {κ : Fin n →
    CompanionAlgebra f}
  {ζ : CompanionAlgebra f}

theorem isThetaValueTable_iff [DecidableEq AlgebraicClosureRat] {N M t : ℕ} (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M)
    (hN : N ∣ M) (ht : M ≤ t)
    {ξ : AlgebraicClosureRat} {w : BoundedCoordinatePair (Fin g) t → BoundedCoordinatePair (Fin g) N → AlgebraicClosureRat} :
      (RealizesTorsionThetaValues ξ (M := M) w → ∃ y : BoundedCoordinatePair (Fin g) M → AlgebraicClosureRat,
      (∀ r, ∃ l b, y r = w l b) ∧ ThetaInterpolationCriterion ξ y ∧ ∀ l b,
        w l b = twistedThetaSum2 ξ y (integerRepresentatives l) ((M / N) • integerRepresentatives b)) ∧
        ∀ y : BoundedCoordinatePair (Fin g) M → AlgebraicClosureRat, ThetaInterpolationCriterion ξ y →
          (∀ l b, w l b = twistedThetaSum2 ξ y (integerRepresentatives l) ((M / N) • integerRepresentatives b)) →
          RealizesTorsionThetaValues ξ (M := M) w := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  refine ⟨fun ⟨e, Ω, c, he, hPeriod12, c₀, h⟩ => ?_, fun y h hw => ?_⟩
  · let y (r : BoundedCoordinatePair (Fin g) M) : AlgebraicClosureRat :=
      w (fun i => (r.1 i).castLE ht, fun i => (r.2 i).castLE ht) 0
    have hy : thetaNullValue M Ω = c • (e ∘ y) := funext fun r => by
      refine Eq.trans ?_ (h _ 0)
      rw [theta_coord_eq_translate hPeriod12, show boundedToRealPair (0 : BoundedCoordinatePair (Fin g) N) = 0 by
        ext <;> simp [boundedToRealPair], twisted_translate_zero, thetaNullValue,
          torsion_point_eq_inv_smul_lattice]
      rfl
    refine ⟨y, fun r => ⟨_, _, rfl⟩, (thetaNull_iff_exists_periodMatrix hL h₄ e.injective he).2 ⟨Ω, hPeriod12, c, c₀, hy⟩,
      fun l b => e.injective (mul_left_cancel₀ c₀ ?_)⟩
    rw [← h, torsionValue_eq_twistedThetaSum hM hN hPeriod12, hy, twistedThetaSum_smul2, map_twistedThetaSum2, he]
  · obtain ⟨e, he⟩ := isPrimitiveRoot_iff_exists_embedding2.1 (h.isPrimitiveRoot hM)
    obtain ⟨Ω, hPeriod12, c, c₀, hc⟩ := (thetaNull_iff_exists_periodMatrix hL h₄ e.injective he).1 h
    exact ⟨e, Ω, c, he, hPeriod12, c₀, fun l b => by
      rw [torsionValue_eq_twistedThetaSum hM hN hPeriod12, hc, twistedThetaSum_smul2, hw, map_twistedThetaSum2, he]⟩

theorem exists_certificate_candidate (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0)
    (int : IsIntegral ℤ (encodingCode β δ))
    (k₀ : k ≠ 0) (nine : 9 ∣ k) (dvd : q * q * R.factorial ∣ k) (hBounded33 : ∀ z ∈ K,
      InertiaFixesTorsionAbove ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p), ν < p → ‖ι (2 * encodingCode β δ)‖ = 1)
    (real : IsGaloisEmbedding2 (boundedRoots f B) φ) (hκ : ∀ i, φ (κ i) = β i)
    (short : ∀ z, IsHeightBounded2 H z → ∃ x ∈ powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B), φ x = z) :
    (∀ x ∈ certificateCandidates2 g k κ q T δ H B ζ, ∃ c, x.RepresentsCertificate2 φ β c ∧ c.IsValidCertificate3 K ν ∧
      c.HasGoodReductionAwayFrom K (2 * encodingCode β δ) ∧
      c.CertificateRationality K (3 * encodingCode β δ) ∧ c.TableCompatibility3 (φ ζ) q R) ∧
      ∀ m (c : ThetaCertificate2 g k m), c.IsValidCertificate3 K ν → c.HasGoodReductionAwayFrom K (2 * encodingCode β δ) →
        c.CertificateRationality K (3 * encodingCode β δ) →
        c.TableCompatibility3 (φ ζ) q R → c.Small2 H →
          ∃ x ∈ certificateCandidates2 g k κ q T δ H B ζ, ∀ A : AbelianVariety5 K, c.PresentsVariety2 A →
            EncodesVariety (x.2.2.toVarietyEncoding2 β) A := by
  classical
  have num (v) : φ (∑ i, v i • κ i) = encodingCode β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [encodingCode, Algebra.smul_def, hκ, this]
  have ne : ∑ i, δ i • κ i ≠ 0 :=
    fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num δ).symm.trans (by rw [e, map_zero]; rfl)))))
  have hApprox {w} := isThetaValueTable_iff (ξ := φ ζ) (w := w) (N := 16 * k) (t := 16 * k * certificateDenominator g k)
    (theta_level_le_certificate_denom g (by omega)) (Dvd.dvd.mul_right (by omega) _) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [certificateCandidates2, HasBoundedPeriodWitness, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
    Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset, congr_iff_exists_smul_shift, zero_add]
  refine ⟨?_, fun m c valid two three hFourth small => ?_⟩
  · rintro _ ⟨⟨m, j⟩, -, ⟨⟨o, F⟩, v⟩, ⟨-, c, deep, y, -, a⟩, rfl⟩
    have := a.valid real hκ ne (num δ ▸ int) k₀ nine ⟨fun _ => num _ ▸ Subtype.mem _,
      fun _ _ => num _ ▸ Subtype.mem _⟩ hBounded33 (num δ ▸ unit)
    rw [num] at this
    exact ⟨_, ⟨rfl, fun _ => rfl, isEncoding_encodeOriginAndForms (funext fun _ => num _)
      (congrArg List.ofFn (funext₂ fun _ _ => num _))⟩, this.1, this.2.1, this.2.2, dvd, deep,
      hApprox.2 _ ((theta_criterion_map_injective_iff real.injective).2 a.1.2) fun _ _ => map_twistedThetaSum2 ..⟩
  have : NeZero (16 * k * certificateDenominator g k) := ⟨by simp [certificateDenominator, relationDegree2, k₀]⟩
  obtain ⟨y', hy, null, hSmall⟩ := hApprox.1 hFourth.table
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ =>
    Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : IsHeightBounded2 H z) :
    ∃ u ∈ PeriodAndCoordinateBounds.boundedRationalCoordinates T ((H + 1) ^ (3 * n)), encodingCode β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, coords_mem_bounded_of_height table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o normExponent e₃ using fun i => coord (valid.hLattice15.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.hLattice15.2 _ (c.forms2.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.forms2.get_mem i, μ, rfl⟩)))
  have forms2 : c.forms2 = List.ofFn fun i => encodingCode β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have hTable : toCertificate2 φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i,
    F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (ThetaCertificate2.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a =>
      (map_twistedThetaSum2 ..).trans (hSmall l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num _)) forms2.symm⟩
    obtain ⟨a', u⟩ :
      ∃ a' : BoundedCoordinatePair (Fin g) (16 * k), integerRepresentatives a' = (2 * k) • integerRepresentatives a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by
        simp [integerRepresentatives, funext_iff]⟩
    rw [← z₂ a a' u, hSmall, u, smul_smul, thetaValue2, map_twistedThetaSum2,
      show certificateDenominator g k / 8 = certificateDenominator g k / (16 * k) * (2 * k) by
      rw [certificateDenominator, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(m, c.forms2.length), ⟨le_add_self.trans (le_self_add.trans size),
    le_add_self.trans size⟩, ((o, F), v),
    ⟨⟨⟨normExponent, mF⟩, mv⟩, _, fun a ha => Set.mem_toFinset.2 (hFourth.exponent a ha), y, my,
      tests_of_valid_certificate real hκ ne (num δ ▸ int) ((theta_criterion_map_injective_iff real.injective).1 null)
        (hTable.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, isEncoding_encodeOriginAndForms (funext e₃).symm forms2⟩
  all_goals rwa [hTable, num]

omit [NumberField K] in
theorem exists_presentation_minimal_eq (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (k₀ : k ≠ 0)
    (root : 2 * certificateDenominator g k ^ 2 ≤ H) (field : ExistsBoundedPresentation2 T H B fun _ => True) (d : ℕ) :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (κ : Fin n → CompanionAlgebra f) (ζ : CompanionAlgebra f)
      (φ : CompanionAlgebra f →+* AlgebraicClosureRat),
      IsGaloisEmbedding2 (boundedRoots f B) φ ∧ (∀ i, φ (κ i) = β i) ∧
        (∀ z, IsHeightBounded2 H z → ∃ x ∈ powerBasisCombinations f (PeriodAndCoordinateBounds.boundedRationals3 B), φ x = z) ∧
        IsPrimitiveRoot (φ ζ) (2 * certificateDenominator g k ^ 2) ∧
          minimalCodeUnion (candidateEncodingSets T δ g k q d H B) = minimalRelatedEncodings (boundedRoots f B) κ q d
            (certificateCandidates2 g k κ q T δ H B ζ) := by
  have pos : 0 < 2 * certificateDenominator g k ^ 2 := by
    unfold certificateDenominator relationDegree2
    positivity
  have mem := initial_subset_mem (S := candidateEncodingSets T δ g k q d H B) (by
    obtain ⟨s, hs, f, hf, κ, hKappa, split, -⟩ := field
    obtain ⟨φ, real, -, short⟩ := split.exists_galoisEmbedding table
    have := NeZero.mk pos.ne'
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgebraicClosureRat (2 * certificateDenominator g k ^ 2)
    obtain ⟨ζ, hZetaRoot, rfl⟩ := short ξ ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
      Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> omega, by simp [hξ.pow_eq_one]⟩
    replace hξ := hξ.of_map_of_injective real.injective
    exact ⟨_, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨f, hf,
      Finset.mem_image_of_mem _ (a := (κ, ζ))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hKappa, hZetaRoot⟩, split, hξ.pow_eq_one, fun j hj =>
        hξ.pow_ne_one_of_pos_of_lt (Finset.mem_Ioo.1 hj).1.ne' (Finset.mem_Ioo.1 hj).2⟩)⟩⟩⟩)
  obtain ⟨s, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨f, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨⟨κ, ζ⟩, mem, e⟩ := Finset.mem_image.1 mem
  obtain ⟨-, split, one, ne⟩ := Finset.mem_filter.1 mem
  obtain ⟨φ, real, hκ, short⟩ := split.exists_galoisEmbedding table
  exact ⟨s, f, κ, ζ, φ, real, hκ, short, (IsPrimitiveRoot.mk_of_lt ζ pos one fun j h₀ hj =>
    ne j (Finset.mem_Ioo.2 ⟨h₀, hj⟩)).map_of_injective real.injective, e.symm⟩

end Reduction24.PeriodEncodingEnumeration
