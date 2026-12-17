/- Reading edition
Combines affine covers, torsion value bounds, theta reduction, and lattice section
spanning to obtain computable uniform bounds for theta presentation data.
-/

import P.Periods.T.ThetaCertificateCorrespondences
import P.Periods.E.EffectiveThetaCertificateConstruction
import P.Periods.E.EncodedThetaValueTableRelations

namespace PeriodLatticeRealization

open Transcendence.K Matrix Module NumberField Height AbelianVarietyGalois MvPolynomial

variable {K : ComplexSubfield} [NumberField K] {A : AbelianVariety3 K} {e : AlgNumbers →+* ℂ} {g k m n B : ℕ} {F : UniformizationData A e g}
  {X : ThetaCoverData g k (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (AbelianVarietyGalois.Invariant2 (e '' K))} {ω c : ℂ}

theorem exists_class_table_of_cover (frames : AdelicRepresentationExists) (linear : TateIsogenyStatement) (thetaReduction : ThetaReductionCriterion)
    (thetaSpanning : LatticeThetaSpanning) (cover : F.IsUniformizedBy X) {b D H : ℕ} (hg : g ≤ b) (hn : 2 ≤ n) (hK : finrank ℚ K ≤ n)
    (exists_two_power_torsion_fixed : ∀ z ∈ K, IsFixedByLargePrimeInertia n z) (good : HasGoodReductionAbove g n A) (c₀ : c ≠ 0) (h : X.IsAdmissible15 (presentationTorsionLevel g k) B ω)
    (low : ∀ b, X.AlgebraicBounded (presentationTorsionLevel g k) B (c • X.val_translate b) ∧ ∀ σ : RingAut ℂ, σ ω = ω →
      ∀ x, X.map (presentationTorsionLevel g k • x) = 0 → σ (c * X.val_translate b x) = c * X.val_translate b x)
    (hD : degreeHeightBound2 b n k B + n * B * (2 * presentationTorsionLevel b k ^ 2) + B = D) (hH : 3 ^ (D * D) = H) :
    ∃ m, ∃ C : ThetaCertificate g k m, C.IsValidCertificate2 K n ∧ C.Small2 ((H * H) ^ H * 2 ^ H * H ^ H + H + (k + D + D)) ∧
      C.PresentsVariety A ∧ (∀ a, X.map (localShiftPoint (PiIExponential.up a)) = 0 → a ∈ C.classes) ∧
        ∀ l a, trivialAbelianVariety (16 * k) X.Ω (scaledShiftPoint (certificateDenominator g k) (PiIExponential.up l)) a = c⁻¹ * e (C.table l a) := by
  have k₀ := X.ne_zero
  have M₀ : presentationTorsionLevel g k ≠ 0 := by
    unfold presentationTorsionLevel relationDegree2
    positivity
  obtain ⟨m, hm, ψ, s, hψ⟩ := ThetaCoverData.exists_bounded_invariant_system M₀ (Nat.mul_dvd_mul_right (dvd_mul_right _ _) k) h c₀
    (fun b => (low b).1) fun b σ => (low b).2 σ.1
  obtain ⟨f, Λ, model⟩ := s.exists_importedModel
  obtain ⟨A', ch, iso, origin, points⟩ := exists_model_of_compatible_data frames linear cover s model fun i => (hψ i).hTorsionAlg
  have zero : X.map (presentationTorsionLevel g k • 0) = 0 := by simp
  choose o ho using fun i => mem_embedding_range_of_fixed (K := K) e ((hψ i).low 0 zero).isAlgebraic2 fun σ => by
    simpa using s.galois_one σ i 1 0 0 one_ne_zero (by simp) (by simp)
  replace hm : m ≤ (16 * k) ^ (2 * b) * B :=
    hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have hr := theta_dimension_bound_mono (N := 16 * k) (by omega) hg
  have T₀ : certificateDenominator g k ≠ 0 := left_ne_zero_of_mul M₀
  have tor (l) : X.map (presentationTorsionLevel g k • scaledShiftPoint (certificateDenominator g k) l) = 0 := by
    rw [scaledShiftPoint, show presentationTorsionLevel g k = k * certificateDenominator g k from mul_comm _ _, mul_smul,
      ← Nat.cast_smul_eq_nsmul ℝ (certificateDenominator g k), smul_inv_smul₀ (Nat.cast_ne_zero.2 T₀), X.exponent]
  obtain ⟨L₀, _, -, hLowBound, mem⟩ := exists_numberField_containing_fixed e h.low.isAlgebraic2 h.orbit
  obtain ⟨L, _, le, deg, table⟩ := X.exists_extension_containing_torsion_values (B := B) (c := c) T₀ (dvd_mul_right _ _) L₀ fun a x hx =>
    (mem _ ((low a).1.low x hx).isAlgebraic2 fun σ q => (low a).2 σ.1 q x hx).imp fun y q =>
      ⟨q.1, q.2, by rw [q.2]; exact (low a).1.low x hx⟩
  choose w w₁ w₂ w₃ using table
  choose v v₁ v₂ using fun i l => mem _ ((hψ i).low _ (tor l)).isAlgebraic2 fun σ q =>
    ((s.galois_one σ i).eval_eq_of_fixed_torsion M₀ (h.fixed σ q) (tor l)).symm
  obtain ⟨S, len, rat, ker⟩ := s.exists_bounded_witnesses M₀ dvd_rfl h hψ
  have t0 : scaledShiftPoint (ν := Fin g) (certificateDenominator g k) 0 = 0 := by ext <;> simp [scaledShiftPoint, localShiftPoint]
  have hEvalEq (a : LayeredIndex (Fin g) 8) (a') (q : PiIExponential.up a' = (2 * k) • PiIExponential.up a) : e (w 0 a') = c * thetaNullValue 8 X.Ω a := by
    have : point2 a' = point2 a := by
      rw [PiIExponential.torsionPoint_eq_inv_smul, PiIExponential.torsionPoint_eq_inv_smul, q, ← natCast_zsmul, PiIExponential.latticePoint_zsmul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    simp [w₂, t0, theta_const_eq_translate X.siegelProof, translateWitt, sym, PiIExponential.ex_zero, thetaNullValue, this]
  have lt (a : Fin 8) : 2 * k * a < 16 * k := by nlinarith [a.2, k₀.bot_lt]
  choose y hy using fun a : LayeredIndex (Fin g) 8 => (⟨_, hEvalEq a (fun i => ⟨_, lt (a.1 i)⟩, fun i => ⟨_, lt (a.2 i)⟩)
    (by ext <;> simp [PiIExponential.up])⟩ : ∃ y, e y = c * thetaNullValue 8 X.Ω a)
  let R := LinearMap.funLeft ℂ ℂ fun l : LayeredIndex (Fin g) (16 * k * certificateDenominator g k) => scaledShiftPoint (certificateDenominator g k) (PiIExponential.up l)
  have col (a) (d : IsDualLatticeVector X.map.ker ((16 : ℝ) • point2 a)) : (e ∘ fun l => w (PiIExponential.up l) a) = c • R (X.val_translate a) :=
    funext fun l => (w₂ _ _).trans (by rw [theta_const_eq_translate X.siegelProof, ThetaCoverData.val_translate, ite_eq_left d]; rfl)
  have val (i) : (e ∘ fun l => v i (PiIExponential.up l)) = R (ψ i) := funext fun l => v₂ _ _
  have form (u : (Fin (relationDegree2 g (16 * k)) → Fin m) → AlgNumbers) (z : Fin m → AlgNumbers) :
      e (∑ μ, u μ * ∏ j, z (μ j)) = ∑ μ, e (u μ) * ∏ j, (e ∘ z) (μ j) := by simp
  have := NeZero.mk k₀
  have rep : LatticeDescription e y (thetaNullValue 8 X.Ω) := ⟨c⁻¹, inv_ne_zero c₀, funext fun a => by simp [hy, c₀]⟩
  have fix (l : LayeredIndex (Fin g) (16 * k * certificateDenominator g k)) (a : LayeredIndex (Fin g) k) (ha : X.map (localShiftPoint (PiIExponential.up a)) = 0) (t)
      (q : PiIExponential.up l = (4 * certificateDenominator g k) • (PiIExponential.up a + k • t)) (i j) (γ : absoluteGaloisGroup K)
      (p : ∀ P : GeometricPoint2 A, 4 ^ 2 • P = 0 → γ • P = P) :
      γ.1 (v i (PiIExponential.up l) / v j (PiIExponential.up l)) = v i (PiIExponential.up l) / v j (PiIExponential.up l) := by
    have z (i) := cover.fix_target_keys (s.galois_one · i) (x := localShiftPoint (PiIExponential.up a + k • t)) (by
      rw [PiIExponential.latticePoint_add, ← natCast_zsmul, PiIExponential.latticePoint_zsmul, Int.cast_natCast, Nat.cast_smul_eq_nsmul, map_add, X.exponent,
        add_zero]
      exact ha) ((v₂ i (PiIExponential.up l)).trans (congrArg _ (by
        rw [q, scaledShiftPoint, ← natCast_zsmul, PiIExponential.latticePoint_zsmul, smul_smul, ← Nat.cast_smul_eq_nsmul ℝ 4]
        congr 1
        push_cast
        field_simp))) γ p
    rw [map_div₀, z, z]
  refine ⟨m, ⟨{a | X.map (localShiftPoint (PiIExponential.up a)) = 0}, fun l => w (PiIExponential.up l), y, fun i l => v i (PiIExponential.up l), fun i => o i, S⟩,
    ⟨k₀, ⟨0, (congrArg _ (by ext <;> simp [localShiftPoint, PiIExponential.up])).trans (map_zero _), rfl⟩,
      ⟨e, _, c⁻¹, X.siegelProof, inv_ne_zero c₀, fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩,
      le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), fun u => .trans ⟨fun z x => ?_, fun z l => ?_⟩ (ker u),
      ⟨fun i => (o i).2, fun Q q μ => (rat Q q μ).elim fun x p => p.1 ▸ x.2⟩, fun l q => ?_,
      ((thetaReduction K A e g F _ k n y hn k₀ cover.exp_ker_compatible rep).1 good).1, fun l a ha t q i j =>
        inertiaFixes_of_torsion_fixed hn exists_two_power_torsion_fixed good.2 (fix l a ha t q i j)⟩, ?_, ?_, fun _ ha => ha,
      fun l a => by rw [w₂, inv_mul_cancel_left₀ c₀]⟩
  · rintro _ ⟨i, rfl⟩
    refine mem_span_of_map_mem_span2 e (val i ▸ Submodule.mem_comap.1 (Submodule.span_le.2 ?_
      (thetaSpanning _ _ _ _ X _ (s.isTheta i))))
    rintro _ ⟨a, rfl⟩
    by_cases d : IsDualLatticeVector X.map.ker ((16 : ℝ) • point2 a)
    · exact Submodule.mem_comap.2 ((Submodule.smul_mem_iff _ c₀).1
        (Submodule.subset_span ⟨_, ⟨a, (X.dual_mem_iff_pairing_dvd a).1 d, rfl⟩, col a d⟩))
    · rw [ThetaCoverData.val_translate, ite_eq_right d]
      exact zero_mem _
  · rintro _ ⟨a, d, rfl⟩
    refine mem_span_of_map_mem_span2 e (col a ((X.dual_mem_iff_pairing_dvd a).2 d) ▸ Submodule.smul_mem _ _
      (Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (s.hSpan35 a))))
    rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨_, ⟨i, rfl⟩, val i⟩
  · have hom : (∑ μ, C (e (u μ)) * ∏ j, MvPolynomial.X (μ j) : MvPolynomial _ ℂ).IsHomogeneous _ :=
      IsHomogeneous.sum _ _ _ fun μ _ => IsHomogeneous.C_mul
        (IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun j _ => isHomogeneous_X ℂ (μ j)) _
    have sec := IsWeightedAutomorphic.eval (w := 1) (x := fun x i => ψ i x) (fun i => (s.isTheta i).isSection2) hom
    simp only [map_sum, map_mul, eval_C, map_prod, eval_X] at sec
    refine congrFun (sec.eq_zero_of_vanishing_torsion X.siegelProof (.mul_right (by decide) _) T₀ (by simp [certificateDenominator]) fun l => ?_) x
    simpa [v₂] using congrArg e (z l)
  · exact e.injective (by simpa [v₂] using z _)
  · exact ⟨fun i => e.injective (by simpa [v₂, q, t0] using (ho i).symm),
      fun a a' p => e.injective (((congrArg (e <| w · a') q).trans (hEvalEq a a' p)).trans (hy a).symm)⟩
  · have n₁ : 1 ≤ finrank ℚ K := finrank_pos
    have hDegreeBound : (m ^ relationDegree2 g (16 * k)) ^ 2 * (nestedBound3 B (relationDegree2 g (16 * k) * nestedBound3 B B) + 1) *
        finrank ℚ K ≤ degreeHeightBound2 b n k B := by
      rw [degreeHeightBound2, add_assoc, add_assoc, add_assoc]
      refine le_trans (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ?_ 2) ?_) hK) le_self_add
      · exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (Nat.succ_pos _) hr)
      · unfold nestedBound3
        gcongr
    have small : m ≤ degreeHeightBound2 b n k B ∧ n ≤ degreeHeightBound2 b n k B ∧ nestedBound3 B B ≤ degreeHeightBound2 b n k B := by
      have := Nat.le_mul_of_pos_right (nestedBound3 B B) (two_pos.trans_le hn)
      unfold degreeHeightBound2
      omega
    have hDegreeLe : certificateDenominator g k ≤ presentationTorsionLevel b k :=
      (Nat.mul_le_mul_left _ hr).trans (Nat.le_mul_of_pos_right _ k₀.bot_lt)
    replace deg : finrank ℚ L ≤ D := (deg.trans (Nat.mul_le_mul (hLowBound.trans (Nat.mul_le_mul_right _ hK))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hDegreeLe _)))).trans (hD ▸ le_add_right le_add_self)
    replace len := len.trans ((Nat.le_self_pow two_ne_zero _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ n₁).trans hDegreeBound)))
    have hB : degreeHeightBound2 b n k B ≤ D ∧ B ≤ D := hD ▸ ⟨le_add_right le_self_add, le_add_self⟩
    have short {z} (p : z ∈ L) (q : LowHeight D (e z)) := exists_bounded_witness (algebraMap L AlgNumbers) ⟨z, p⟩ deg
      ((LowHeight.logHeight_le2 (i := e.comp (algebraMap L AlgNumbers)) q).trans (by push_cast; gcongr)) hH
    refine ⟨le_add_left (add_le_add (add_le_add le_rfl (small.1.trans hB.1)) (len.trans hB.1)), fun z hz =>
      Exists.imp (fun P q => ⟨q.1, le_add_right (le_add_left q.2.1), fun i => le_add_right (le_add_right (q.2.2.1 i)),
        q.2.2.2⟩) (?_ : ∃ P : Polynomial ℤ, P ≠ 0 ∧ P.natDegree ≤ H ∧
          (∀ i, (P.coeff i).natAbs ≤ (H * H) ^ H * 2 ^ H * H ^ H) ∧ Polynomial.aeval z P = 0)⟩
    rcases hz with ⟨l, a, rfl⟩ | ⟨i, l, rfl⟩ | ⟨Q, q, μ, rfl⟩
    · exact short (w₁ _ _) ((w₃ _ _).mono (Nat.cast_le.2 hB.2))
    · exact short (le (v₁ _ _)) (v₂ _ _ ▸ ((hψ i).low _ (tor _)).mono (Nat.cast_le.2 (small.2.2.trans hB.1)))
    · obtain ⟨x, p, r⟩ := rat Q q μ
      exact p ▸ exists_bounded_witness (algebraMap K AlgNumbers) x (hK.trans (small.2.1.trans hB.1))
        (r.trans (Nat.cast_le.2 ((hDegreeBound.trans hB.1).trans (Nat.le_mul_self D)))) hH
  refine ThetaCertificate.PresentsVariety.of_isomorphic ⟨ch, origin _ (funext ho), fun z => (points z).trans
    (and_congr_right fun z₀ => ⟨?_, fun hz => by_contra fun off => ?_⟩)⟩ iso
  · rintro ⟨x, a, hz⟩ u hu
    obtain ⟨P, hP⟩ := X.siegelProof.exists_differential_equiv_rat
    obtain ⟨x, rfl⟩ := P.surjective x
    obtain ⟨d, -, hd⟩ := model.value x
    rw [hP, hd, smul_smul] at hz
    generalize a * d = t at hz
    refine e.injective ((form u z).trans ?_)
    simp only [hz, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, mul_left_comm _ (∏ _j, t), map_zero,
      ← Finset.mul_sum, (ker u).2 (Submodule.subset_span hu), mul_zero]
  · obtain ⟨Q, hQ, Q₀, Q₁⟩ := model.exists_homogeneous_chart_numerator s (y := e ∘ z)
      (fun h0 => z₀ (funext fun i => e.injective ((congrFun h0 i).trans (map_zero e).symm))) fun x a q => off ⟨x, a, q⟩
    obtain ⟨u, u₀, u₁, -⟩ := s.exists_bounded_height_relation M₀ dvd_rfl h hψ (e.comp (algebraMap K AlgNumbers))
      (fun _ => mem_embedding_range_of_fixed e) hQ Q₀ Q₁
    exact u₁ ((form (fun μ => u μ) z).symm.trans ((map_eq_zero e).2 ((Submodule.span_le (p := LinearMap.ker
      (Fintype.linearCombination AlgNumbers fun μ : Fin _ → Fin m => ∏ j, z (μ j)))).2 (fun Q q => hz Q q) ((ker _).1 u₀))))

attribute [local irreducible] Computable in
theorem exists_computable_presentation_bounds {β : ℕ → ℕ} (hβ : Computable β) (frames : AdelicRepresentationExists) (linear : TateIsogenyStatement)
    (covers : UniformTorsionCoverBound β) (exists_bounded_split_torsion_values : ComputableThetaValueHeights β) (thetaReduction : ThetaReductionCriterion) (exists_exceptional_primes_of_discr : InertiaDiscriminantCriterion)
    (thetaSpanning : LatticeThetaSpanning) : ∃ q H, Computable q ∧ Computable₂ H ∧ (∀ n, q n ≠ 0) ∧ StandardCertificateExistence β q H := by
  obtain ⟨r, hr, covers⟩ := covers
  obtain ⟨B, hB, exists_bounded_split_torsion_values⟩ := exists_bounded_split_torsion_values
  have h₀ : Computable fun x : ℕ × ℕ => β x.1 := hβ.comp .fst
  have h₁ : Computable fun x : ℕ × ℕ => presentationTorsionLevel (β x.1) x.2 := by
    unfold presentationTorsionLevel relationDegree2
    fun_prop
  have h₂ : Computable fun x : ℕ × ℕ => B x.1 (presentationTorsionLevel (β x.1) x.2) := hB.comp .fst h₁
  have h₃ : Computable fun x : ℕ × ℕ => degreeHeightBound2 (β x.1) x.1 x.2 (B x.1 (presentationTorsionLevel (β x.1) x.2)) := by
    obtain ⟨s, hs, e⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = relationDegree2 (β x.1) (16 * x.2) :=
      ⟨_, by unfold relationDegree2; fun_prop, fun _ => rfl⟩
    obtain ⟨u, hu, e'⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = B x.1 (presentationTorsionLevel (β x.1) x.2) :=
      ⟨_, h₂, fun _ => rfl⟩
    obtain ⟨t, ht, e''⟩ : ∃ t : ℕ × ℕ → ℕ, Computable t ∧ ∀ x, t x = nestedBound3 (u x) (u x) :=
      ⟨_, by unfold nestedBound3; fun_prop, fun _ => rfl⟩
    simp only [degreeHeightBound2, ← e, ← e', ← e'']
    unfold nestedBound3
    fun_prop
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ × ℕ → ℕ, Computable D ∧ ∀ n k, degreeHeightBound2 (β n) n k (B n (presentationTorsionLevel (β n) k)) +
      n * B n (presentationTorsionLevel (β n) k) * (2 * presentationTorsionLevel (β n) k ^ 2) + B n (presentationTorsionLevel (β n) k) = D (n, k) :=
    ⟨_, AbelianVarietyArithmetic.tailComplementSum.add (AbelianVarietyArithmetic.tailComplementSum.add h₃ (AbelianVarietyArithmetic.tailComplementSum.mul (AbelianVarietyArithmetic.tailComplementSum.mul .fst h₂)
      (AbelianVarietyArithmetic.tailComplementSum.mul (.const 2) (AbelianVarietyArithmetic.tailComplementSum.pow h₁ (.const 2))))) h₂, fun _ _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ × ℕ → ℕ, Computable H ∧ ∀ x, 3 ^ (D x * D x) = H x := ⟨_, by fun_prop, fun _ => rfl⟩
  have h₄ : Computable fun x : ℕ × ℕ => (H x * H x) ^ H x * 2 ^ H x * H x ^ H x + H x + (x.2 + D x + D x) := by
    fun_prop
  refine ⟨fun n => (r n).factorial, fun n k => (H (n, k) * H (n, k)) ^ H (n, k) * 2 ^ H (n, k) *
    H (n, k) ^ H (n, k) + H (n, k) + (k + D (n, k) + D (n, k)), by fun_prop, h₄, fun _ => Nat.factorial_ne_zero _,
    fun K _ n A k R ζ hn hd hDegreePos ⟨d₂, good⟩ k₀ dvd root => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) hDegreePos
  have : NeZero (certificateDenominator (dim A) k) := ⟨by unfold certificateDenominator relationDegree2; positivity⟩
  obtain ⟨e, he⟩ := primitive_root_iff_exists_embedding.1 root
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨Y, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  obtain ⟨j, hj⟩ : (r n).factorial ∣ k := ((dvd_mul_right _ _).mul_right _).trans dvd
  let X : ThetaCoverData (dim A) k (CoordinateFamily A (e.comp (algebraMap K AlgNumbers))) (AbelianVarietyGalois.Invariant2 (e '' K)) :=
    { Y with
      ne_zero := k₀
      exponent := fun l => by rw [hj, mul_nsmul, map_nsmul, Y.exponent, nsmul_zero] }
  obtain ⟨c, ω, c₀, h, low⟩ := exists_bounded_split_torsion_values n (presentationTorsionLevel (β n) k) K A e _ F d₁ d₂ hK good _
    (presentationTorsionLevel (dim A) k) X (by unfold presentationTorsionLevel relationDegree2; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (theta_dimension_bound_mono (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, valid, small, hClassBound, classes, table⟩ := exists_class_table_of_cover (X := X) frames linear
    thetaReduction thetaSpanning cover d₂ hn hK.1 ((exists_exceptional_primes_of_discr K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans hDegreePos))
    ⟨le_rfl, good⟩ c₀ h low (eq n k) (eq' (n, k))
  refine ⟨m, C, valid, small, hClassBound, dvd, fun a ⟨t, ht⟩ => classes a ?_, e, X.Ω, c⁻¹, he, X.siegelProof,
    inv_ne_zero c₀, table⟩
  rw [ht, ← natCast_zsmul, PiIExponential.latticePoint_zsmul, Int.cast_natCast, Nat.cast_smul_eq_nsmul]
  exact Y.exponent t

end PeriodLatticeRealization
