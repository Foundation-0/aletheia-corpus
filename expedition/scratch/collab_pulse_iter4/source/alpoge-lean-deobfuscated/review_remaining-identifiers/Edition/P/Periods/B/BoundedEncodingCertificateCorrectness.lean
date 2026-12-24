/- Reading edition
Combines certificate data with polynomial form translations to show every bounded period
encoding comes from a standard certificate of an abelian variety, and every small
certificate is matched by some listed encoding.
-/

import P.Periods.E.EmbeddedThetaCertificateConditions
import P.Periods.B.BoundedSplittingPresentationExistence
import P.Periods.R.RealizingBoundedSplittingPresentations
import P.Periods.T.ThetaInterpolationAndTorsionTables

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AbelianVarietyGalois Transcendence.K

variable {n : ℕ} {K : ComplexSubfield} [NumberField K] {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ}
  (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) {δ : Fin n → ℚ} (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (basisCombination2 β δ))

omit [NumberField K] in
private theorem isPeriodEncoding_of_forms_match {g k m : ℕ} {c : ThetaCertificate g k m} {A : AbelianVariety3 K} (h : c.PresentsVariety A) {x : VarietyEncoding}
    (origin : x.1 = List.ofFn c.origin) (hLattice10 : (∀ a ∈ x.1, a ∈ K) ∧ ∀ Q ∈ x.2, ∀ t ∈ Q, t.1 ∈ K)
    (equations3 : ∀ y : Fin m → AlgNumbers, (∀ Q ∈ c.equations3, ∑ μ, Q μ * ∏ j, y (μ j) = 0) ↔
      ∀ Q ∈ x.2, (Q.map fun t => t.1 * (t.2.map ((List.ofFn y).getD · 0)).prod).sum = 0) : QuotientRepresentation x A := by
  obtain rfl : x.1.length = m := by rw [origin, List.length_ofFn]
  obtain ⟨ch, p, q⟩ := h
  rw [← List.ofFn_injective ((List.ofFn_get _).trans origin)] at p
  exact ⟨hLattice10.1, hLattice10.2, ch, p, fun y => (q y).trans (and_congr_right' (equations3 y))⟩

omit [NumberField K] in
private theorem isPeriodEncoding_joinAt_of_certificate {g k m j : ℕ} {c : ThetaCertificate g k m} {o : Fin m → Fin n → ℚ} {F : Fin j → _ → Fin n → ℚ}
    (origin : c.origin = basisCombination2 β ∘ o) (equations3 : c.equations3 = List.ofFn fun i => basisCombination2 β ∘ F i) (A : AbelianVariety3 K)
    (h : c.PresentsVariety A) : QuotientRepresentation ((encodeOriginAndForms o F).realize2 β) A := by
  refine isPeriodEncoding_of_forms_match h (origin ▸ List.map_ofFn) ⟨List.forall_mem_map.2 fun _ _ => Subtype.mem _,
    List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => Subtype.mem _⟩ fun y => ?_
  simp only [equations3, RawEncoding.realize2, encodeOriginAndForms, List.map_ofFn, List.forall_mem_ofFn_iff, Function.comp_apply, List.sum_ofFn,
    Prod.map_fst, Prod.map_snd, id, List.prod_ofFn]
  exact forall_congr' fun i => Eq.congr_left (Fintype.sum_equiv finFunctionFinEquiv _ _ fun μ => by simp)

include table δ₀ int

theorem bounded_encodings_sound_and_complete {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (exists_exceptional_primes_of_discr : ∀ z ∈ K, IsFixedByLargePrimeInertia ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p), ν < p → ‖ι (2 * basisCombination2 β δ)‖ = 1) (b : ℕ) {H B : ℕ}
    (field : existsBoundedSplitPresentation T H B fun _ => True) :
    (∀ x ∈ boundedEncodings T δ b k H B, ∃ g ≤ b, ∃ m, ∃ c : ThetaCertificate g k m, c.IsValidCertificate2 K ν ∧
      c.GoodReductionAwayFrom K (2 * basisCombination2 β δ) ∧ c.ThreeTorsionConditions K (3 * basisCombination2 β δ) ∧
        ∀ A : AbelianVariety3 K, c.PresentsVariety A → QuotientRepresentation (x.realize2 β) A) ∧
      ∀ g ≤ b, ∀ m (c : ThetaCertificate g k m), c.IsValidCertificate2 K ν → c.GoodReductionAwayFrom K (2 * basisCombination2 β δ) →
        c.ThreeTorsionConditions K (3 * basisCombination2 β δ) → c.Small2 H → 2 * certificateDenominator g k ^ 2 ≤ H →
          ∃ x ∈ boundedEncodings T δ b k H B, ∀ A : AbelianVariety3 K, c.PresentsVariety A → QuotientRepresentation (x.realize2 β) A := by
  classical
  have num {s} {f : Fin (s + 1) → ℤ} {φ : CompanionAlgebra f →+* AlgNumbers} {κ : Fin n → CompanionAlgebra f} (h : ∀ i, φ (κ i) = β i) (v) :
      φ (∑ i, v i • κ i) = basisCombination2 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [basisCombination2, Algebra.smul_def, h, this]
  have ne {s} {f : Fin (s + 1) → ℤ} {φ : CompanionAlgebra f →+* AlgNumbers} {κ : Fin n → CompanionAlgebra f} (h : ∀ i, φ (κ i) = β i) :
      ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num h δ).symm.trans (by rw [e, map_zero]; rfl)))))
  simp only [boundedEncodings, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset]
  refine ⟨?_, fun g hg m c valid two three small root => ?_⟩
  · rintro _ ⟨⟨g, m, j⟩, ⟨hg, -⟩, ⟨o, F⟩, ⟨-, s, -, f, -, κ, -, split, ζ, -, y, -, c, v, -, a⟩, rfl⟩
    obtain ⟨φ, real, hκ, -⟩ := split.exists_realization_of_split table
    have := a.valid real hκ (ne hκ) (num hκ δ ▸ int) k₀ nine ⟨fun _ => num hκ _ ▸ Subtype.mem _,
      fun _ _ => num hκ _ ▸ Subtype.mem _⟩ exists_exceptional_primes_of_discr (num hκ δ ▸ unit)
    rw [num hκ] at this
    exact ⟨g, hg, m, _, this.1, this.2.1, this.2.2, isPeriodEncoding_joinAt_of_certificate (funext fun _ => num hκ _)
      (congrArg List.ofFn (funext₂ fun _ _ => num hκ _))⟩
  obtain ⟨s, hs, f, hf, κ, hKappa, split, -⟩ := field
  obtain ⟨φ, real, hκ, short⟩ := split.exists_realization_of_split table
  have M₀ : certificateDenominator g k ≠ 0 := by simp [certificateDenominator, relationDegree2, k₀]
  have : NeZero (16 * k * certificateDenominator g k) := ⟨by simp [M₀, k₀]⟩
  obtain ⟨ζ', y', one, hy, null, hShort⟩ := consequence_of_theta_value_table
    (theta_level_le_certificate_denom g (le_trans (by decide) (Nat.le_of_dvd k₀.bot_lt nine)))
    (.mul_right (.mul_right (by decide) _) _) (dvd_mul_right _ _) (Nat.le_mul_of_pos_left _ (by positivity)) valid.is_theta_value_table
  have pos : 0 < 2 * certificateDenominator g k ^ 2 := by positivity
  obtain ⟨ζ, hZeta, rfl⟩ := short ζ' ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
    Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
      rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      split_ifs <;> omega, by simp [one]⟩
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : IsHeightBounded H z) : ∃ u ∈ BoundedHeightSearch.box T ((H + 1) ^ (3 * n)), basisCombination2 β u = z := by
    have e := congrArg Subtype.val (β.sum_repr ⟨z, m⟩)
    exact ⟨_, mem_box_of_bounded_poly_root table (by rwa [e]), e⟩
  obtain ⟨z₁, z₂⟩ := valid.zero 0 rfl
  choose o normExponent e₃ using fun i => coord (valid.hLattice10.1 i) (small.2 _ (.inr (.inl ⟨i, 0, z₁ i⟩)))
  choose F mF e₄ using fun i μ => coord (valid.hLattice10.2 _ (c.equations3.get_mem i) μ)
    (small.2 _ (.inr (.inr ⟨_, c.equations3.get_mem i, μ, rfl⟩)))
  have equations3 : c.equations3 = List.ofFn fun i => basisCombination2 β ∘ F i :=
    (List.ofFn_get _).symm.trans (congrArg _ (funext fun i => funext fun μ => (e₄ i μ).symm))
  have hClasses : certificateOfLists φ ζ y c.classes.toFinset v (fun a => ∑ i, o a i • κ i) (fun a μ => ∑ i, F a μ i • κ i) = c := by
    have lt {i : Fin 8} : 2 * k * i < 16 * k := by nlinarith [i.2, k₀.bot_lt]
    refine (ThetaCertificate.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a => (map_twistedThetaSum ..).trans (hShort l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num hκ _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num hκ _)) equations3.symm⟩
    obtain ⟨a', q⟩ : ∃ a' : LayeredIndex (Fin g) (16 * k), PiIExponential.up a' = (2 * k) • PiIExponential.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [PiIExponential.up, funext_iff]⟩
    rw [← z₂ a a' q, hShort, q, smul_smul, certificateTableEntry, map_twistedThetaSum,
      show certificateDenominator g k / 8 = certificateDenominator g k / (16 * k) * (2 * k) by
      rw [certificateDenominator, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(g, m, c.equations3.length), ⟨hg, le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, (o, F),
    ⟨⟨normExponent, mF⟩, s, hs, f, hf, κ, hKappa, split, ζ, hZeta, y,
    Fintype.mem_piFinset.2 my, _, v, Fintype.mem_piFinset.2 fun i => Fintype.mem_piFinset.2 (mv i),
    conditions_of_valid_certificate real hκ (ne hκ) (num hκ δ ▸ int) ((theta_criterion_map_injective_iff real.injective).1 null) (hClasses.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, isPeriodEncoding_joinAt_of_certificate (funext e₃).symm equations3⟩
  all_goals rwa [hClasses, num hκ]

theorem exists_complete_encoding_list {k ν : ℕ} (k₀ : k ≠ 0) (nine : 9 ∣ k) (exists_exceptional_primes_of_discr : ∀ z ∈ K, IsFixedByLargePrimeInertia ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p), ν < p → ‖ι (2 * basisCombination2 β δ)‖ = 1) (b H : ℕ) :
    ∃ out ∈ searchPeriodEncodings T δ b k H, (∀ x ∈ out, ∃ g ≤ b, ∃ m, ∃ c : ThetaCertificate g k m, c.IsValidCertificate2 K ν ∧
      c.GoodReductionAwayFrom K (2 * basisCombination2 β δ) ∧ c.ThreeTorsionConditions K (3 * basisCombination2 β δ) ∧
        ∀ A : AbelianVariety3 K, c.PresentsVariety A → QuotientRepresentation (x.realize2 β) A) ∧
      ∀ g ≤ b, ∀ m (c : ThetaCertificate g k m), c.IsValidCertificate2 K ν → c.GoodReductionAwayFrom K (2 * basisCombination2 β δ) →
        c.ThreeTorsionConditions K (3 * basisCombination2 β δ) → c.Small2 H → 2 * certificateDenominator g k ^ 2 ≤ H →
          ∃ x ∈ out, ∀ A : AbelianVariety3 K, c.PresentsVariety A → QuotientRepresentation (x.realize2 β) A := by
  have ex : ∃ B, existsBoundedSplitPresentation T H B fun _ => True := (exists_admissible_presentation table H).imp fun B ⟨s, a, f, b, κ, c, d⟩ =>
    ⟨s, a, f, b, κ, c, d, trivial⟩
  exact ⟨_, Part.mem_map _ (Nat.mem_rfind.2 ⟨by simpa using Nat.find_spec ex,
    fun h => by simpa using Nat.find_min ex h⟩),
    bounded_encodings_sound_and_complete table δ₀ int k₀ nine exists_exceptional_primes_of_discr unit b (Nat.find_spec ex)⟩

end PeriodLatticeRealization.PeriodEncodingEnumeration
