/- Reading edition
Constructs integral Galois-invariant spanning families of lattice sections and uses
vanishing on power torsion to establish a divisibility criterion for section values.
-/

import P.Periods.G.GoodReductionAndThetaIntegrality
import P.Periods.I.InertiaFixedIntegralityMatrices
import P.Periods.T.ThetaCertificatesAndGaloisDescent

namespace PeriodLatticeRealization

open AbelianVarietyGalois NumberField Transcendence.K Torsion5 Matrix

variable {g k q n r s : ℕ} {F F' : V (Fin g) → ℂ}

section
variable {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ : Γ} {a a' : RatCharSpace (Fin g)}

private theorem galois_section_rational_value (hq : Even q) (h' : IsLatticeSection X.Ω X.lattice q F')
    (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F') (n₀ : n ≠ 0) (ha : n • a ∈ X.lattice) (h : HasLabelSymmetry (X.action σ) n a a') :
    σ.1 (F (withTensor a)) = F' (withTensor a') := by
  have n₁ : 2 * n ≠ 0 := by positivity
  obtain ⟨x, hx⟩ := X.exists_labelSymmetry σ n₁ a
  obtain ⟨l, hl, rfl⟩ := h.exists_eq_add_nsmul (hx.mono n₁ (dvd_mul_left _ _)) n₀
  obtain ⟨z, hz⟩ := X.exists_int_symp hl (h.smul_mem_of_mem_integral_lattice n₀ ha)
  obtain ⟨q, rfl⟩ := hq
  rw [X.conj_eval_of_section h' c n₀ ha hx, ← congrFun (h'.2 _ (nsmul_mem hl n)) (withTensor a'), translateWitt, withTensor_add2, sym_withTensor_eq_ratSymp, ratSymp_nsmul_left,
    ← ratSymp_nsmul_right, hz, PiIExponential.ex_eq_of_sub_even (t := 0) (q * z) (by push_cast; ring), PiIExponential.ex_zero, one_mul]

private theorem eq_zero_of_vanish_on_scaled_lattice (hr : 2 ≤ r) (h : Continuous F)
    (z : ∀ (j : ℕ) a, r ^ j • a ∈ X.lattice → F (withTensor a) = 0) : F = 0 := by
  refine h.ext_on (s := {x | F x = 0}) (Metric.dense_iff.2 fun x ε ε₀ => ?_) continuous_zero fun _ => id
  have k₀ : (0 : ℝ) < k := Nat.cast_pos.2 X.ne_zero.bot_lt
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (k / ε) (Nat.one_lt_cast.2 hr : (1 : ℝ) < r)
  have m₀ : (0 : ℝ) < r ^ j := by positivity
  have key (y : ℝ) : dist ((r ^ j : ℝ)⁻¹ * (k * ⌊r ^ j / k * y⌋)) y < ε := by
    rw [dist_comm, Real.dist_eq, show y - _ = k / r ^ j * Int.fract (r ^ j / k * y) by rw [Int.fract]; field_simp,
      abs_of_nonneg (mul_nonneg (by positivity) (Int.fract_nonneg _))]
    exact (mul_lt_of_lt_one_right (by positivity) (Int.fract_lt_one _)).trans ((div_lt_comm₀ ε₀ m₀).1 hj)
  refine ⟨_, ?_, z j (((r ^ j : ℕ) : ℚ)⁻¹ • k • ofIntPair2 (fun i => ⌊r ^ j / k * x.1 i⌋, fun i => ⌊r ^ j / k * x.2 i⌋))
    (by rw [nsmul_inv_smul (by positivity)]; exact X.exponent _ (ofIntPair_mem_intLattice _))⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  constructor <;> exact (dist_pi_lt_iff ε₀).2 fun i => by simpa [withTensor, ofIntPair2] using key _

end

variable {K : ComplexSubfield} [NumberField K] {e : AlgNumbers →+* ℂ} {X : ArithmeticThetaSystem g k (AbelianVarietyGalois.Invariant2 (e '' K))} {p : ℕ} [Fact p.Prime]
  {ι : AlgNumbers →+* PadicAlgCl p}

private theorem exists_galois_invariant_spanning_sections (s₀ : s ≠ 0) (hs : Even s) (cont : X.TorsionFixedByFiniteSet e) {κ : ℂ} (hKappaNe6 : κ ≠ 0)
    (hκ : ∀ a, κ * thetaChar X.Ω (withTensor a) ∈ (padicValuationSubring ι).toSubring.map e) : ∃ (n : ℕ) (Φ : Fin n → V (Fin g) → ℂ),
      (∀ i, IsLatticeSection X.Ω X.lattice (s ^ 2) (Φ i) ∧ (∀ σ, ConjugateOnRationalClasses σ.1 (X.action σ) (Φ i) (Φ i)) ∧
        ∀ a, Φ i (withTensor a) ∈ (padicValuationSubring ι).toSubring.map e) ∧
      latticeSectionSpace X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range Φ) := by
  classical
  obtain ⟨ρ, conj, hRhoSpec⟩ := X.exists_galois_action s₀ hs
  obtain ⟨ε, hε⟩ := diagonalEqualizer.K.exists_rational_exponential_lift e
  let G (b : {b : LayeredIndex (Fin g) (s * k) // IsScaledDualVector X.lattice s (hpq2 b)}) : latticeSectionSpace X.Ω X.lattice (s ^ 2) :=
    κ • ⟨_, X.scaled_theta_is_lattice_section hs b.2⟩
  have span : latticeSectionSpace X.Ω X.lattice (s ^ 2) ≤ Submodule.span ℂ (Set.range fun b => (G b).1) := fun F h => by
    obtain ⟨c, c₀, rfl, -⟩ := X.exists_coord_expansion s₀ hs h
    refine sum_mem fun b _ => ?_
    by_cases d : IsScaledDualVector X.lattice s (hpq2 b)
    · exact Submodule.smul_mem _ _ ((Submodule.smul_mem_iff _ hKappaNe6).1 (Submodule.subset_span ⟨⟨b, d⟩, rfl⟩))
    · rw [c₀ b d, zero_smul]
      exact zero_mem _
  have root (t : ℚ) : ε t ∈ padicValuationSubring ι := ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * t.den) (by
    positivity)).1 (by
      rw [← norm_pow, ← map_pow, show ε t ^ _ = 1 from e.injective (by
        rw [map_pow, hε, map_one, ← zpow_natCast, ← ex_int_mul, PiIExponential.ex_eq_of_sub_even (t := 0) t.num (by
          push_cast
          rw [Rat.cast_def]
          field_simp
          ring), PiIExponential.ex_zero]), map_one, norm_one])).le
  choose y y₁ y₂ using fun b a => show (G b).1 (withTensor a) ∈ (padicValuationSubring ι).toSubring.map e by
    convert mul_mem (show _ ∈ Subring.map e _ from ⟨_, root (hyPolar (hpq2 b.1) (s • a)), rfl⟩) (hκ (s • a + hpq2 b.1)) using 1
    rw [hε, mul_left_comm, withTensor_add2, ← Complex.ofReal_ratCast, ← sym_withTensor_eq_ratSymp, withTensor_nsmul2]
    simp [G, scaledTranslatedTheta, translateWitt]
  have N₀ : s ^ 2 * k ^ 2 ≠ 0 := by have := X.ne_zero; positivity
  choose a a₁ a₂ using fun b => show ∃ a, (s ^ 2 * k ^ 2) • a ∈ X.lattice ∧ (G b).1 (withTensor a) ≠ 0 by
    by_contra! h
    exact smul_ne_zero hKappaNe6 (scaled_theta_translate_ne_zero X.siegelProof s₀ _) (X.section_eq_zero_of_torsion_vanishing s₀ hs (G b).2 h)
  obtain ⟨S, hS⟩ := cont (2 * (s ^ 2 * k ^ 2) ^ 2) (by positivity)
  let L := IntermediateField.adjoin ℚ (S ∪ Set.range fun b => y b (a b) : Set AlgNumbers)
  have : FiniteDimensional ℚ L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((AlgebraicClosure.isAlgebraic ℚ).1 x).isIntegral
  have : NumberField L := {}
  obtain ⟨ω, low, orbit, fix⟩ := exists_bounded_field_separator (e.comp (algebraMap L AlgNumbers)) (le_max_left _ _) (le_max_right _ _)
  obtain ⟨m, -, t, ht⟩ := exists_invariant_orbit_sums_spanning (Γ := AbelianVarietyGalois.Invariant2 (e '' K))
    ((Set.encard_le_encard (by rintro _ ⟨σ, rfl⟩; exact ⟨_, rfl⟩)).trans orbit)
  replace ht := fun b => ht _ (fun σ => ρ σ) (fun σ τ w => by rw [map_mul]; rfl) hRhoSpec (G b) fun σ h => by
    have hSigmaFix := hS σ fun z m => fix _ h ⟨z, IntermediateField.subset_adjoin _ _ (.inl m)⟩
    obtain ⟨d, -, hd⟩ := X.exists_eigenvalue_of_fixing_torsion s₀ hs hSigmaFix
    have q : ρ σ (G b) = (σ.1 κ * d / κ) • G b := Subtype.ext (X.conjugate_unique_of_section (ρ σ (G b)).2
      ((σ.1 κ * d / κ) • G b).2 (conj σ _) (by simpa [G, smul_smul, hKappaNe6] using (hd _ b.2).smul κ))
    have v := X.conj_eval_of_section (ρ σ (G b)).2 (conj σ _) N₀ (a₁ b) (hSigmaFix _ (by
      rw [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, sq (_ * _), ← mul_assoc, mul_nsmul,
        nsmul_inv_smul (by positivity)]
      exact a₁ b))
    have u : σ.1 (e (y b (a b))) = e (y b (a b)) :=
      fix _ h ⟨_, IntermediateField.subset_adjoin _ _ (.inr ⟨b, rfl⟩)⟩
    rw [y₂] at u
    rw [q, u] at v
    exact q.trans (by rw [(mul_eq_right₀ (a₂ b)).1 v.symm, one_smul])
  have scale (Ψ : latticeSectionSpace X.Ω X.lattice (s ^ 2)) (h : ∀ a, IsAlgebraic ℚ (Ψ.1 (withTensor a))) :
      ∃ N : ℕ, N ≠ 0 ∧ ∀ a, N * Ψ.1 (withTensor a) ∈ (padicValuationSubring ι).toSubring.map e := by
    choose z hz using fun a => exists_preimage_of_isAlgebraic e (h a)
    have : z ∈ Submodule.span AlgNumbers (Set.range y) := by
      refine mem_span_of_map_mem_span2 e ?_
      rw [show e ∘ z = LinearMap.funLeft ℂ ℂ withTensor Ψ.1 from funext hz]
      refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ (span Ψ.2))
      rintro _ ⟨b, rfl⟩
      exact Submodule.mem_comap.2 (Submodule.subset_span ⟨_, ⟨b, rfl⟩, funext (y₂ b)⟩)
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (∑ b, ‖ι (c b)‖) (AbelianVarietyArithmetic.ArithmeticAuxiliaries.one_lt_prime_cast2 (p := p))
    refine ⟨p ^ j, pow_ne_zero _ (Fact.out : p.Prime).ne_zero, fun a => ⟨(p ^ j : ℕ) * (∑ b, c b • y b) a, ?_, by
      rw [map_mul, map_natCast, hz]⟩⟩
    change _ ∈ padicValuationSubring ι
    rw [Finset.sum_apply, Finset.mul_sum]
    refine sum_mem fun b _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc]
    refine mul_mem (mem_padicValuationSubring_iff.2 ?_) (y₁ b a)
    rw [map_mul, map_natCast, norm_mul, Nat.cast_pow, norm_pow, AbelianVarietyArithmetic.ArithmeticAuxiliaries.norm_prime_cast, inv_pow,
      inv_mul_le_one₀ (pow_pos (one_pos.trans AbelianVarietyArithmetic.ArithmeticAuxiliaries.one_lt_prime_cast2) _)]
    exact (Finset.single_le_sum (fun b _ => norm_nonneg (ι (c b))) (Finset.mem_univ b)).trans hj.le
  choose N N₁ N₂ using fun x : _ × Fin m => scale (∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)) fun a' => by
    rw [Submodule.coe_sum, Finset.sum_apply]
    refine Finset.sum_induction _ _ (fun _ _ => IsAlgebraic.add) isAlgebraic_zero fun j _ =>
      ((low.map _).isAlgebraic2.pow _).mul ?_
    obtain ⟨n, n₀, h⟩ := X.exists_nsmul_mem a'
    obtain ⟨u, u₁, hUSpec⟩ := X.exists_labelSymmetry_preimage (t j) (n := 2 * n) (by positivity) a'
    rw [← X.conj_eval_of_section (ρ _ (G x.1)).2 (conj _ _) n₀ (hUSpec n h) u₁, ← y₂]
    exact ((AlgebraicClosure.isAlgebraic ℚ).1 _).algHom ((t j).1.toRingHom.comp e).toRatAlgHom
  refine ⟨_, (fun x => ((N x : ℂ) • ∑ j, (t j).1 ω ^ (x.2 : ℕ) • ρ (t j) (G x.1)).1) ∘ (Fintype.equivFin _).symm,
    (Fintype.equivFin _).surjective.forall.2 fun x => ?_, span.trans (Submodule.span_le.2 ?_)⟩
  · rw [Function.comp_apply, Equiv.symm_apply_apply]
    refine ⟨Subtype.prop (p := (· ∈ latticeSectionSpace X.Ω X.lattice (s ^ 2))) _, fun σ => ?_, N₂ x⟩
    convert conj σ _ using 2
    rw [hRhoSpec, map_natCast]
    exact congrArg _ ((ht x.1).1 x.2 σ).symm
  rintro _ ⟨b, rfl⟩
  rw [(Fintype.equivFin _).symm.surjective.range_comp]
  refine Submodule.mem_comap (f := Submodule.subtype _).1 (Submodule.span_le.2 ?_ (ht b).2)
  rintro _ ⟨i, rfl⟩
  exact (Submodule.smul_mem_iff _ (Nat.cast_ne_zero (R := ℂ).2 (N₁ (b, i)))).1
    (Submodule.mem_comap.2 (Submodule.subset_span ⟨(b, i), rfl⟩))

theorem integral_section_divisibility : ThetaDivisibilityCriterion := by
  rintro K _ e g k X w E r s π hr s₀ hs hSData hSCond cont ⟨κ, hKappaNe6, hκ⟩
  have r₀ (j) : r ^ j ≠ 0 := by positivity
  have lift (γ : absoluteGaloisGroup K) : ∃ σ : AbelianVarietyGalois.Invariant2 (e '' K), ∀ z, σ.1 (e z) = e (γ.1 z) :=
    (ThetaArithmetic.T.exists_places_dvd_norm_prod_le e γ.1).elim fun σ h => ⟨⟨σ, by rintro _ ⟨x, m, rfl⟩; rw [h, γ.2 x m]⟩, h⟩
  have fix {d F} (hd : Even d) (h : IsLatticeSection X.Ω X.lattice d F) (c : ∀ σ, ConjugateOnRationalClasses σ.1 (X.action σ) F F) {j a}
      (ha : r ^ j • a ∈ X.lattice) {z} (hz : F (withTensor a) = e z) (γ : absoluteGaloisGroup K) (f : ActsByResiduePower E.e 1 γ.1) : γ.1 z = z := by
    obtain ⟨σ, hσ⟩ := lift γ
    refine e.injective ((hσ z).symm.trans (hz ▸ galois_section_rational_value hd h (c σ) (r₀ j) ha (hSCond σ _ hσ f (j + j) _ ?_)))
    rwa [← QuotientAddGroup.mk_nsmul, QuotientAddGroup.eq_zero_iff, pow_add, mul_nsmul, nsmul_inv_smul (r₀ j)]
  refine ⟨?_, fun d F hd h c j a ha z hz lt => ?_⟩
  · obtain ⟨n, Φ, hΦ, span⟩ := exists_galois_invariant_spanning_sections s₀ hs cont hKappaNe6 hκ
    have ev := hs.pow_of_ne_zero two_ne_zero
    choose v v₁ v₂ using fun (t : {a // ∃ j, r ^ j • a ∈ X.lattice}) i => (hΦ i).2.2 t
    obtain ⟨m, A, B, rat, back, dual⟩ := exists_integral_basis_change E e v₁ (fun γ ⟨a, j, ha⟩ => by
      obtain ⟨σ, hσ⟩ := lift γ
      obtain ⟨a', h⟩ := X.exists_labelSymmetry σ (r₀ j) a
      exact ⟨⟨a', j, h.smul_mem_of_mem_integral_lattice (r₀ j) ha⟩, funext fun i => e.injective (by
        rw [Function.comp_apply, ← hσ, v₂, v₂, galois_section_rational_value ev (hΦ i).1 ((hΦ i).2.1 σ) (r₀ j) ha h])⟩)
      fun γ f t i => t.2.elim fun _ ha => fix ev (hΦ i).1 (hΦ i).2.1 ha (v₂ t i).symm γ f
    have form (l) : ∑ i, e (A l i) • Φ i ∈ latticeSectionSpace X.Ω X.lattice (s ^ 2) :=
      sum_mem fun i _ => Submodule.smul_mem _ _ (hΦ i).1
    have val (l t) : e ((A *ᵥ v t) l) = (∑ i, e (A l i) • Φ i) (withTensor t) := by simp [mulVec, dotProduct, v₂]
    refine ⟨m, _, ⟨form, fun l j a ha => ⟨_, (back ⟨a, j, ha⟩).2 l, val _ _⟩, fun F h => ?_⟩, fun σ l =>
      Finset.sum_induction _ (fun F => ConjugateOnRationalClasses σ.1 (X.action σ) F F) (fun _ _ => .add)
        (fun _ => ⟨1, one_ne_zero, fun _ _ => map_zero _⟩) fun i _ => ?_⟩
    · generalize hψ : (fun l => ∑ i, e (A l i) • Φ i) = ψ
      simp only [congrFun hψ] at form val ⊢
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := ψ)).1 (Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩
        refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun l => e (B i l), sub_eq_zero.1
          (eq_zero_of_vanish_on_scaled_lattice (X := X) hr (sub_mem (sum_mem fun l _ => Submodule.smul_mem _ _ (form l))
            (show _ ∈ latticeSectionSpace _ _ _ from (hΦ i).1)).1.continuous2 fun j a ha => ?_)⟩
        rw [Pi.sub_apply, ← v₂ ⟨a, j, ha⟩, ← (back _).1, mulVec, dotProduct, map_sum]
        simp [val]) (span h))
      exact ⟨c, rfl, fun q => dual c fun t => t.2.elim fun j ha => by
        simpa only [dotProduct, Function.comp, val, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using q j _ ha⟩
    · simpa only [σ.2 _ ⟨_, rat l i, rfl⟩] using ((hΦ i).2.1 σ).smul (e (A l i))
  obtain ⟨u, hu⟩ := AbelianVarietyArithmetic.ArithmeticAuxiliaries.norm_descent_of_galois_fixed K E.p E.e z (fix hd h c ha hz)
  have val {a : K} : a ∈ valuationSubringOfPlace w ↔ ‖E.e a‖ ≤ 1 := Hypotheses.PlaceValuationNormComparison.valuation_le_one_iff_norm_le_one3 ⟨E.p, E.e, E.above⟩
  obtain ⟨b, hb⟩ : (show valuationSubringOfPlace w from π) ∣ ⟨u, val.2 (hu ▸ lt.le)⟩ := by
    rw [← Ideal.mem_span_singleton, ← Irreducible.maximalIdeal_eq (R := valuationSubringOfPlace w) hSData]
    refine fun q => q.exists_right_inv.elim fun b hb => (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) lt
      (val.1 b.2)).ne ?_
    rw [hu, ← norm_mul, ← map_mul, show (u : AlgNumbers) * _ = 1 from congrArg (fun x : valuationSubringOfPlace w => ((x : K) : AlgNumbers)) hb,
      map_one, norm_one]
  refine ⟨z / (π : K), mem_padicValuationSubring_iff.2 ?_, by rw [map_div₀, hz]⟩
  rw [map_div₀, norm_div, hu, show (u : AlgNumbers) = (π : K) * (b : K) from congrArg (fun x : valuationSubringOfPlace w => ((x : K) : AlgNumbers)) hb,
    map_mul, norm_mul]
  exact div_le_one_of_le₀ (mul_le_of_le_one_right (norm_nonneg _) (val.1 b.2)) (norm_nonneg _)

end PeriodLatticeRealization
