/- Reading edition
Shows period encodings built from certificate origins and forms are valid polynomial
encodings of abelian varieties, and that bounded encoding sets are sound and complete for
small standard certificates.
-/

import P.Periods.C.CompanionPresentationEmbedding
import P.Periods.N.NumberFieldSplittingAndHeights
import P.Periods.P.PartialPeriodSearchAndDecoding
import P.Periods.T.ThetaCertificateValidityCriteria

open ArithBounds.IsArithmeticSubgroup ArithBounds.EffectiveBounds ArithBounds.CoordinateBoundParameters
namespace Reduction24.PeriodEncodingEnumeration

variable {n : ℕ} {K : AlgebraicIntermediateField2} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n →
    Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n →
    ℚ} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (encodingCode β δ))

omit [NumberField K] in
private theorem isEncoding_of_presentation {g k m : ℕ} {c : ThetaCertificate2 g k m} {A : AbelianVariety5 K}
    (h : c.PresentsVariety2 A) {x : PeriodPolynomialCode}
    (origin : x.1 = List.ofFn c.origin) (hLattice15 : (∀ a ∈ x.1, a ∈ K) ∧ ∀ Q ∈ x.2, ∀ t ∈ Q,
      t.1 ∈ K)
    (forms2 : ∀ y : Fin m → AlgebraicClosureRat, (∀ Q ∈ c.forms2, ∑ μ, Q μ * ∏ j, y (μ j) = 0) ↔
      ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0) :
        EncodesVariety x A := by
  obtain rfl : x.1.length = m := by rw [origin, List.length_ofFn]
  obtain ⟨ch, p, q⟩ := h
  rw [← List.ofFn_injective ((List.ofFn_get _).trans origin)] at p
  exact ⟨hLattice15.1, hLattice15.2, ch, p, fun y => (q y).trans (and_congr_right' (forms2 y))⟩

omit [NumberField K] in
theorem isEncoding_encodeOriginAndForms {g k m j : ℕ} {c : ThetaCertificate2 g k m} {o : Fin m → Fin n → ℚ} {F : Fin j →
    _ → Fin n → ℚ}
    (origin : c.origin = encodingCode β ∘ o) (forms2 : c.forms2 = List.ofFn fun i =>
      encodingCode β ∘ F i) (A : AbelianVariety5 K)
    (h : c.PresentsVariety2 A) : EncodesVariety ((encodeOriginAndForms o F).toVarietyEncoding2 β) A := by
  refine isEncoding_of_presentation h (origin ▸ List.map_ofFn) ⟨List.forall_mem_map.2 fun _ _ => Subtype.mem _,
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => Subtype.mem _⟩ fun y => ?_
  simp only [forms2, RawEncoding.toVarietyEncoding2, encodeOriginAndForms, List.map_ofFn, List.forall_mem_ofFn_iff,
    Function.comp_apply, List.sum_ofFn,
    Prod.map_fst, Prod.map_snd, id, List.prod_ofFn]
  exact forall_congr' fun i => Eq.congr_left (Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by
    simp)

include table δ₀ int

theorem boundedEncodings_sound_complete {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (hBounded33 : ∀ z ∈ K,
    InertiaFixesTorsionAbove ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosureRat →+* PadicAlgCl p), ν < p → ‖ι (2 * encodingCode β δ)‖ = 1)
      (b : ℕ) {H B : ℕ}
    (field : ExistsBoundedPresentation2 T H B fun _ => True) :
    (∀ x ∈ boundedEncodings2 T δ b k H B, ∃ g ≤ b, ∃ m, ∃ c : ThetaCertificate2 g k m, c.IsValidCertificate3 K ν ∧
      c.HasGoodReductionAwayFrom K (2 * encodingCode β δ) ∧ c.CertificateRationality K (3 * encodingCode β δ) ∧
        ∀ A : AbelianVariety5 K, c.PresentsVariety2 A → EncodesVariety (x.toVarietyEncoding2 β) A) ∧
      ∀ g ≤ b, ∀ m (c : ThetaCertificate2 g k m), c.IsValidCertificate3 K ν → c.HasGoodReductionAwayFrom K (2 * encodingCode β δ) →
        c.CertificateRationality K (3 * encodingCode β δ) → c.Small2 H → 2 * certificateDenominator g k ^ 2 ≤ H →
          ∃ x ∈ boundedEncodings2 T δ b k H B, ∀ A : AbelianVariety5 K, c.PresentsVariety2 A →
            EncodesVariety (x.toVarietyEncoding2 β) A := by
  classical
  have num {s} {f : Fin (s + 1) → ℤ} {φ : CompanionAlgebra f →+* AlgebraicClosureRat} {κ : Fin n → CompanionAlgebra f} (h : ∀ i,
    φ (κ i) = β i) (v) :
      φ (∑ i, v i • κ i) = encodingCode β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [encodingCode, Algebra.smul_def, h, this]
  have ne {s} {f : Fin (s + 1) → ℤ} {φ : CompanionAlgebra f →+* AlgebraicClosureRat} {κ : Fin n → CompanionAlgebra f} (h : ∀ i,
    φ (κ i) = β i) :
      ∑ i, δ i • κ i ≠ 0 :=
        fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num h δ).symm.trans (by rw [e, map_zero]; rfl)))))
  simp only [boundedEncodings2, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product,
    Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset]
  refine ⟨?_, fun g hg m c valid two three small root => ?_⟩
  · rintro _ ⟨⟨g, m, j⟩, ⟨hg, -⟩, ⟨o, F⟩, ⟨-, s, -, f, -, κ, -, split, ζ, -, y, -, c, v, -, a⟩, rfl⟩
    obtain ⟨φ, real, hκ, -⟩ := split.exists_galoisEmbedding table
    have := a.valid real hκ (ne hκ) (num hκ δ ▸ int) k₀ nine ⟨fun _ => num hκ _ ▸ Subtype.mem _,
      fun _ _ => num hκ _ ▸ Subtype.mem _⟩ hBounded33 (num hκ δ ▸ unit)
    rw [num hκ] at this
    exact ⟨g, hg, m, _, this.1, this.2.1, this.2.2, isEncoding_encodeOriginAndForms (funext fun _ => num hκ _)
      (congrArg List.ofFn (funext₂ fun _ _ => num hκ _))⟩
  obtain ⟨s, hs, f, hf, κ, hKappa, split, -⟩ := field
  obtain ⟨φ, real, hκ, short⟩ := split.exists_galoisEmbedding table
  have M₀ : certificateDenominator g k ≠ 0 := by simp [certificateDenominator, relationDegree2, k₀]
  have : NeZero (16 * k * certificateDenominator g k) := ⟨by simp [M₀, k₀]⟩
  obtain ⟨ζ', y', one, hy, null, hShort⟩ := isThetaValueTable_of_thetaNull
    (theta_level_le_certificate_denom g (le_trans (by decide) (Nat.le_of_dvd k₀.bot_lt nine)))
    (.mul_right (.mul_right (by decide) _) _) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by
      positivity)) valid.isThetaValueTable
  have pos : 0 < 2 * certificateDenominator g k ^ 2 := by positivity
  obtain ⟨ζ, hZeta, rfl⟩ := short ζ' ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
    Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs <;> omega, by simp [one]⟩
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
      (map_twistedThetaSum2 ..).trans (hShort l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num hκ _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num hκ _)) forms2.symm⟩
    obtain ⟨a', q⟩ :
      ∃ a' : BoundedCoordinatePair (Fin g) (16 * k), integerRepresentatives a' = (2 * k) • integerRepresentatives a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by
        simp [integerRepresentatives, funext_iff]⟩
    rw [← z₂ a a' q, hShort, q, smul_smul, thetaValue2, map_twistedThetaSum2,
      show certificateDenominator g k / 8 = certificateDenominator g k / (16 * k) * (2 * k) by
      rw [certificateDenominator, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(g, m, c.forms2.length), ⟨hg, le_add_self.trans (le_self_add.trans size),
    le_add_self.trans size⟩, (o, F),
    ⟨⟨normExponent, mF⟩, s, hs, f, hf, κ, hKappa, split, ζ, hZeta, y,
    Fintype.mem_piFinset.2 my, _, v, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 (mv i),
    tests_of_valid_certificate real hκ (ne hκ) (num hκ δ ▸ int) ((theta_criterion_map_injective_iff real.injective).1 null)
      (hTable.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, isEncoding_encodeOriginAndForms (funext e₃).symm forms2⟩
  all_goals rwa [hTable, num hκ]

end Reduction24.PeriodEncodingEnumeration
