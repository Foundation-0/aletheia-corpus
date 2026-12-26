/- Reading edition
Combines theta value tables, Galois realizations and certificate bounds to prove listed
node tags match certificates, and constructs realizations whose minimal encodings equal
the selected candidate sets.
-/

import P.Periods.C.CertificateComparisonAndCanonicalChoice
import P.Periods.B.BoundedEncodingCertificateCorrectness

namespace PeriodLatticeRealization.PeriodEncodingEnumeration

open AbelianVarietyGalois Transcendence.K BoundedHeightSearch

variable {s n g k q R H B ν : ℕ} {f : Fin (s + 1) → ℤ} {φ : CompanionAlgebra f →+* AlgNumbers} {K : ComplexSubfield} [NumberField K]
  {β : Module.Basis (Fin n) ℚ K} {T : Fin n → Matrix (Fin n) (Fin n) ℤ} {δ : Fin n → ℚ} {κ : Fin n → CompanionAlgebra f}
  {ζ : CompanionAlgebra f}

open private isPrimitiveRoot_iff_exists_embedding theta_value_eq_scaled_theta_sum from P.Periods.T.ThetaInterpolationAndTorsionTables
open private isPeriodEncoding_joinAt_of_certificate from P.Periods.B.BoundedEncodingCertificateCorrectness

theorem thetaValueTable_restrict_iff [DecidableEq AlgNumbers] {N M t : ℕ} (hL : reductionConstant g ≤ M) (h₄ : 4 ∣ M) (hN : N ∣ M) (ht : M ≤ t)
    {ξ : AlgNumbers} {w : LayeredIndex (Fin g) t → LayeredIndex (Fin g) N → AlgNumbers} : (IsThetaValueTable2 ξ (M := M) w → ∃ y : LayeredIndex (Fin g) M → AlgNumbers,
      (∀ r, ∃ l b, y r = w l b) ∧ IsAlgebraicThetaNull ξ y ∧ ∀ l b, w l b = twistedThetaSum ξ y (PiIExponential.up l) ((M / N) • PiIExponential.up b)) ∧
        ∀ y : LayeredIndex (Fin g) M → AlgNumbers, IsAlgebraicThetaNull ξ y → (∀ l b, w l b = twistedThetaSum ξ y (PiIExponential.up l) ((M / N) • PiIExponential.up b)) →
          IsThetaValueTable2 ξ (M := M) w := by
  have hM : M ≠ 0 := (lt_of_lt_of_le (by unfold reductionConstant; positivity) hL).ne'
  have := NeZero.mk hM
  have := NeZero.mk (ne_zero_of_dvd_ne_zero hM hN)
  refine ⟨fun ⟨e, Ω, c, he, hPos22, c₀, h⟩ => ?_, fun y h hw => ?_⟩
  · let y (r : LayeredIndex (Fin g) M) : AlgNumbers := w (fun i => (r.1 i).castLE ht, fun i => (r.2 i).castLE ht) 0
    have hy : thetaNullValue M Ω = c • (e ∘ y) := funext fun r => by
      refine Eq.trans ?_ (h _ 0)
      rw [theta_const_eq_translate hPos22, show point2 (0 : LayeredIndex (Fin g) N) = 0 by ext <;> simp [point2], PiIExponential.translate_zero2, thetaNullValue, PiIExponential.torsionPoint_eq_inv_smul]
      rfl
    refine ⟨y, fun r => ⟨_, _, rfl⟩, (theta_criterion_iff_proportional_theta hL h₄ e.injective he).2 ⟨Ω, hPos22, c, c₀, hy⟩,
      fun l b => e.injective (mul_left_cancel₀ c₀ ?_)⟩
    rw [← h, theta_value_eq_scaled_theta_sum hM hN hPos22, hy, twistedThetaSum_smul, map_twistedThetaSum, he]
  · obtain ⟨e, he⟩ := isPrimitiveRoot_iff_exists_embedding.1 (h.isPrimitiveRoot hM)
    obtain ⟨Ω, hPos22, c, c₀, hc⟩ := (theta_criterion_iff_proportional_theta hL h₄ e.injective he).1 h
    exact ⟨e, Ω, c, he, hPos22, c₀, fun l b => by rw [theta_value_eq_scaled_theta_sum hM hN hPos22, hc, twistedThetaSum_smul, hw, map_twistedThetaSum, he]⟩

theorem combined_node_tags_sound_complete (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (δ₀ : δ ≠ 0) (int : IsIntegral ℤ (basisCombination2 β δ))
    (k₀ : k ≠ 0) (nine : 9 ∣ k) (dvd : q * q * R.factorial ∣ k) (exists_exceptional_primes_of_discr : ∀ z ∈ K, IsFixedByLargePrimeInertia ν z)
    (unit : ∀ (p : ℕ) [Fact p.Prime] (ι : AlgNumbers →+* PadicAlgCl p), ν < p → ‖ι (2 * basisCombination2 β δ)‖ = 1)
    (real : IsGaloisEmbedding (commonZeros2 f B) φ) (hκ : ∀ i, φ (κ i) = β i)
    (short : ∀ z, IsHeightBounded H z → ∃ x ∈ powerBasisCombinations f (boundedRationals2 B), φ x = z) :
    (∀ x ∈ certificateCandidates g k κ q T δ H B ζ, ∃ c, x.RepresentsCertificate φ β c ∧ c.IsValidCertificate2 K ν ∧ c.GoodReductionAwayFrom K (2 * basisCombination2 β δ) ∧
      c.ThreeTorsionConditions K (3 * basisCombination2 β δ) ∧ c.TableCompatibility2 (φ ζ) q R) ∧
      ∀ m (c : ThetaCertificate g k m), c.IsValidCertificate2 K ν → c.GoodReductionAwayFrom K (2 * basisCombination2 β δ) → c.ThreeTorsionConditions K (3 * basisCombination2 β δ) →
        c.TableCompatibility2 (φ ζ) q R → c.Small2 H →
          ∃ x ∈ certificateCandidates g k κ q T δ H B ζ, ∀ A : AbelianVariety3 K, c.PresentsVariety A → QuotientRepresentation (x.2.2.realize2 β) A := by
  classical
  have num (v) : φ (∑ i, v i • κ i) = basisCombination2 β v := by
    have (q : ℚ) : φ (algebraMap ℚ _ q) = q := eq_ratCast (φ.comp (algebraMap ℚ _)) q
    simp [basisCombination2, Algebra.smul_def, hκ, this]
  have ne : ∑ i, δ i • κ i ≠ 0 := fun e => δ₀ (funext (Fintype.linearIndependent_iff.1 β.linearIndependent δ
    (Subtype.ext ((num δ).symm.trans (by rw [e, map_zero]; rfl)))))
  have hApprox {w} := thetaValueTable_restrict_iff (ξ := φ ζ) (w := w) (N := 16 * k) (t := 16 * k * certificateDenominator g k)
    (theta_level_le_certificate_denom g (by omega)) (Dvd.dvd.mul_right (by omega) _) (dvd_mul_right _ _)
    (Nat.le_mul_of_pos_left _ (by positivity))
  simp only [certificateCandidates, HasBoundedCertificate, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    Nat.lt_succ_iff, Fintype.mem_piFinset, congr_iff_exists_smul_shift, zero_add]
  refine ⟨?_, fun m c valid two three hFourth small => ?_⟩
  · rintro _ ⟨⟨m, j⟩, -, ⟨⟨o, F⟩, v⟩, ⟨-, c, deep, y, -, a⟩, rfl⟩
    have := a.valid real hκ ne (num δ ▸ int) k₀ nine ⟨fun _ => num _ ▸ Subtype.mem _,
      fun _ _ => num _ ▸ Subtype.mem _⟩ exists_exceptional_primes_of_discr (num δ ▸ unit)
    rw [num] at this
    exact ⟨_, ⟨rfl, fun _ => rfl, isPeriodEncoding_joinAt_of_certificate (funext fun _ => num _)
      (congrArg List.ofFn (funext₂ fun _ _ => num _))⟩, this.1, this.2.1, this.2.2, dvd, deep,
      hApprox.2 _ ((theta_criterion_map_injective_iff real.injective).2 a.1.2) fun _ _ => map_twistedThetaSum ..⟩
  have : NeZero (16 * k * certificateDenominator g k) := ⟨by simp [certificateDenominator, relationDegree2, k₀]⟩
  obtain ⟨y', hy, null, hyProp⟩ := hApprox.1 hFourth.table
  choose y my e₁ using fun r => short (y' r) (small.2 _ (.inl ((hy r).imp fun _ => .imp fun _ => Eq.symm)))
  obtain rfl : φ ∘ y = y' := funext e₁
  choose v mv e₂ using fun i l => short _ (small.2 _ (.inr (.inl ⟨i, l, rfl⟩)))
  have coord {z} (m : z ∈ K) (h : IsHeightBounded H z) : ∃ u ∈ box T ((H + 1) ^ (3 * n)), basisCombination2 β u = z := by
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
    refine (ThetaCertificate.mk.injEq ..).mpr ⟨Set.coe_toFinset _, funext₂ fun l a => (map_twistedThetaSum ..).trans (hyProp l a).symm,
      funext fun a => ?_, funext₂ e₂, funext fun i => (num _).trans (e₃ i),
      .trans (congrArg _ (funext₂ fun _ _ => num _)) equations3.symm⟩
    obtain ⟨a', u⟩ : ∃ a' : LayeredIndex (Fin g) (16 * k), PiIExponential.up a' = (2 * k) • PiIExponential.up a :=
      ⟨(fun i => ⟨_, lt (i := a.1 i)⟩, fun i => ⟨_, lt (i := a.2 i)⟩), by simp [PiIExponential.up, funext_iff]⟩
    rw [← z₂ a a' u, hyProp, u, smul_smul, certificateTableEntry, map_twistedThetaSum,
      show certificateDenominator g k / 8 = certificateDenominator g k / (16 * k) * (2 * k) by
      rw [certificateDenominator, Nat.mul_div_cancel_left _ (by positivity)]
      exact Nat.div_eq_of_eq_mul_left (by decide) (by ring)]
    rfl
  have size := small.1
  refine ⟨_, ⟨(m, c.equations3.length), ⟨le_add_self.trans (le_self_add.trans size), le_add_self.trans size⟩, ((o, F), v),
    ⟨⟨⟨normExponent, mF⟩, mv⟩, _, fun a ha => Set.mem_toFinset.2 (hFourth.exponent a ha), y, my,
      conditions_of_valid_certificate real hκ ne (num δ ▸ int) ((theta_criterion_map_injective_iff real.injective).1 null) (hClasses.symm ▸ valid) ?_ ?_⟩,
    rfl⟩, isPeriodEncoding_joinAt_of_certificate (funext e₃).symm equations3⟩
  all_goals rwa [hClasses, num]

omit [NumberField K] in
theorem exists_realization_minimal_encodings (table : ∀ i j, β i * β j = ∑ k, T i k j • β k) (k₀ : k ≠ 0)
    (root : 2 * certificateDenominator g k ^ 2 ≤ H) (field : existsBoundedSplitPresentation T H B fun _ => True) (d : ℕ) :
    ∃ (s : ℕ) (f : Fin (s + 1) → ℤ) (κ : Fin n → CompanionAlgebra f) (ζ : CompanionAlgebra f) (φ : CompanionAlgebra f →+* AlgNumbers),
      IsGaloisEmbedding (commonZeros2 f B) φ ∧ (∀ i, φ (κ i) = β i) ∧ (∀ z, IsHeightBounded H z → ∃ x ∈ powerBasisCombinations f (boundedRationals2 B), φ x = z) ∧
        IsPrimitiveRoot (φ ζ) (2 * certificateDenominator g k ^ 2) ∧
          minimalCodeUnion (candidateEncodingFamilies T δ g k q d H B) = minimalRelatedEncodings (commonZeros2 f B) κ q d (certificateCandidates g k κ q T δ H B ζ) := by
  have pos : 0 < 2 * certificateDenominator g k ^ 2 := by
    unfold certificateDenominator relationDegree2
    positivity
  have mem := initial_subset_mem (S := candidateEncodingFamilies T δ g k q d H B) (by
    obtain ⟨s, hs, f, hf, κ, hKappa, split, -⟩ := field
    obtain ⟨φ, real, -, short⟩ := split.exists_realization_of_split table
    have := NeZero.mk pos.ne'
    obtain ⟨ξ, hξ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot AlgNumbers (2 * certificateDenominator g k ^ 2)
    obtain ⟨ζ, hZetaRoot, rfl⟩ := short ξ ⟨_, Polynomial.X_pow_sub_C_ne_zero pos 1,
      Polynomial.natDegree_X_pow_sub_C.trans_le root, fun i => by
        rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        split_ifs <;> omega, by simp [hξ.pow_eq_one]⟩
    replace hξ := hξ.of_map_of_injective real.injective
    exact ⟨_, Finset.mem_biUnion.2 ⟨s, hs, Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image_of_mem _ (a := (κ, ζ))
      (Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hKappa, hZetaRoot⟩, split, hξ.pow_eq_one, fun j hj =>
        hξ.pow_ne_one_of_pos_of_lt (Finset.mem_Ioo.1 hj).1.ne' (Finset.mem_Ioo.1 hj).2⟩)⟩⟩⟩)
  obtain ⟨s, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨f, -, mem⟩ := Finset.mem_biUnion.1 mem
  obtain ⟨⟨κ, ζ⟩, mem, e⟩ := Finset.mem_image.1 mem
  obtain ⟨-, split, one, ne⟩ := Finset.mem_filter.1 mem
  obtain ⟨φ, real, hκ, short⟩ := split.exists_realization_of_split table
  exact ⟨s, f, κ, ζ, φ, real, hκ, short, (IsPrimitiveRoot.mk_of_lt ζ pos one fun j h₀ hj =>
    ne j (Finset.mem_Ioo.2 ⟨h₀, hj⟩)).map_of_injective real.injective, e.symm⟩

end PeriodLatticeRealization.PeriodEncodingEnumeration
