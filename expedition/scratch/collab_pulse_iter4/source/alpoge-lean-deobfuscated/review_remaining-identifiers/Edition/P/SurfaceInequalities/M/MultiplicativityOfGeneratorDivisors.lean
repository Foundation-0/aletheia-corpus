/- Reading edition
Establishes closure of branch local rings under products, integer powers and swapped
ratios, then derives that compatible generator data behave multiplicatively under
constants, powers, products and unit changes.
-/

import P.SurfaceInequalities.V.ValuationAndCurveModelConsequences
import P.SurfaceInequalities.P.ProjectiveLineToolkitInterfaces

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness

open Module ValuedFunctionFields IntermediateField
open scoped NNReal Classical Matrix

namespace generator_divisor_multiplicative

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [IsCurveFunctionField Ω F]
  {S : NodalConfiguration L} {M : GaussianRayAgreement Ω F S}

theorem slot_optional_label_card_le (k : GaloisBasis) (i : S.ι) : Nonempty (Place5 L (S.K i)) := by
  have := k.saturated_of_lift_base.liftExt L (S.K i)
  infer_instance

theorem valuation_eq_one_of_unit4 {w : Valuation F ℝ≥0} {a : F} (ha : a ≠ 0) (h1 : w a ≤ 1)
    (h2 : w a⁻¹ ≤ 1) : w a = 1 := by
  rw [map_inv₀] at h2
  have hValNeZero : w a ≠ 0 := (Valuation.ne_zero_iff w).mpr ha
  refine le_antisymm h1 ?_
  calc (1 : ℝ≥0) = w a * (w a)⁻¹ := (mul_inv_cancel₀ hValNeZero).symm
    _ ≤ w a * 1 := by gcongr
    _ = w a := mul_one _

theorem order_eq_zero_of_unit2 (k : GaloisBasis) {β : S.ComponentPlace} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.CoordPolynomial β)
    (h2 : a⁻¹ ∈ M.CoordPolynomial β) (x : Place5 Ω F) (hx : M.Over x β) : x.order3 a = 0 := by
  have e1 := h1.1 x hx
  have e2 := h2.1 x hx
  rw [x.upperTail_iff_of_ne_zero ha] at e1
  rw [x.upperTail_iff_of_ne_zero (inv_ne_zero ha), x.valuation_order_inv k.saturated_of_lift_base.existence3 ha] at e2
  omega

theorem mul_mem5 (k : GaloisBasis) {β : S.ComponentPlace} {a a' : F} (ha : a ∈ M.CoordPolynomial β) (ha' : a' ∈ M.CoordPolynomial β) :
    a * a' ∈ M.CoordPolynomial β :=
  (M.ring k.saturated_of_lift_base β).mul_mem ha ha'

theorem ratio_swap_mem_localRing {G : S.ComponentPlace → F} (hG : CompatibleLocalGenerators M G) (β : S.ComponentPlace) :
    G β / G (S.other4 β) ∈ M.CoordPolynomial β := by
  have h := hG.other4 (S.other4 β)
  rwa [S.mapEq, M.local_ring_swap_eq] at h

theorem zpow_mem_localRing (k : GaloisBasis) {β : S.ComponentPlace} {a : F} (h1 : a ∈ M.CoordPolynomial β) (h2 : a⁻¹ ∈ M.CoordPolynomial β)
    (n : ℤ) : a ^ n ∈ M.CoordPolynomial β := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]
    exact M.pow_mem_ring k.saturated_of_lift_base β h1 m
  · rw [zpow_neg, zpow_natCast, ← inv_pow]
    exact M.pow_mem_ring k.saturated_of_lift_base β h2 m

theorem degree_eq_zero_of_unit (k : GaloisBasis) {t : Ω} (ht : FunctionFieldBase L t) {b : NormalizedPlace L t} (X : Frame Ω F)
    (hM : IsPreModel b.1 M) (hR : LocalRingProperties2) {γ : S.ComponentPlace} {a : F} (ha : a ≠ 0) (h1 : a ∈ M.CoordPolynomial γ)
    (h2 : a⁻¹ ∈ M.CoordPolynomial γ) : M.normalizedReductionOrder Ω γ a = 0 := by
  have hV := k.underlying_model_of_model ht hM
  have hWitness : M.v γ.1 a = 1 := valuation_eq_one_of_unit4 ha h1.2.1 h2.2.1
  have hr := (hR L Ω F t ht X b S M hM).2 γ
  have g1 := ((hr.1 a).mp (hr.2.2.2 a h1).1).2
  have g2 := ((hr.1 a⁻¹).mp (hr.2.2.2 a⁻¹ h2).1).2
  have hRedNeZero : M.red γ.1 a ≠ 0 := fun h0 => by
    have h3 := (hM.regularMem γ.1 a h1.2.1).mp h0
    rw [hWitness] at h3
    exact lt_irrefl _ h3
  rw [hV.inv γ.1 a hWitness] at g2
  rw [hV.reduceUnit γ a 1 (by rw [one_smul]; exact hWitness), one_smul]
  rw [γ.2.upperTail_iff_of_ne_zero hRedNeZero] at g1
  rw [γ.2.upperTail_iff_of_ne_zero (inv_ne_zero hRedNeZero), γ.2.valuation_order_inv k.saturated_of_lift_base.existence3 hRedNeZero] at g2
  omega

theorem degree_pow2 (k : GaloisBasis) {t : Ω} (ht : FunctionFieldBase L t) {b : NormalizedPlace L t} (hM : IsPreModel b.1 M)
    (β : S.ComponentPlace) {a : F} (ha : a ≠ 0) (n : ℤ) : M.normalizedReductionOrder Ω β (a ^ n) = n * M.normalizedReductionOrder Ω β a := by
  have hV := k.underlying_model_of_model ht hM
  have h1 : M.normalizedReductionOrder Ω β (1 : F) = 0 := by simpa using hV.constZero β 1 one_ne_zero
  have hPowMul : ∀ m : ℕ, M.normalizedReductionOrder Ω β (a ^ m) = m * M.normalizedReductionOrder Ω β a := by
    intro m
    induction m with
    | zero => simp [h1]
    | succ m ih =>
      rw [pow_succ, hV.addMul β _ _ (pow_ne_zero m ha) ha, ih]
      push_cast
      ring
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast, hPowMul]
  · have h := hV.addMul β (a ^ m) (a ^ m)⁻¹ (pow_ne_zero m ha) (inv_ne_zero (pow_ne_zero m ha))
    rw [mul_inv_cancel₀ (pow_ne_zero m ha), h1, hPowMul] at h
    rw [zpow_neg, zpow_natCast]
    linarith

end generator_divisor_multiplicative

theorem generator_divisor_multiplicative : MultiplicativityReduction := by
  intro k hR hO L Ω F _ _ _ _ _ _ t ht X b S M hM
  have hV := k.underlying_model_of_model ht hM
  have hC := k.saturated_of_lift_base
  have hd : ∀ G, CompatibleLocalGenerators M G → ∀ x, negativeWeightDivisor M G x = -x.order3 (G (M.sp x)) := fun G hG x =>
    (hO L Ω F t ht X b S M hM G hG).1 x _ (M.over_sp x)
  have hWitness : ∀ G, CompatibleLocalGenerators M G → ∀ i (P : Place5 L (S.K i)),
      componentDivisor M G i P = -M.normalizedReductionOrder Ω ⟨i, P⟩ (G ⟨i, P⟩) := fun G hG i P =>
    ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).1
  have hs : ∀ G, CompatibleLocalGenerators M G → ∀ i (P : Place5 L (S.K i)), componentGeneratorSize M G i = M.v i (G ⟨i, P⟩) :=
    fun G hG i P => ((hO L Ω F t ht X b S M hM G hG).2.1 ⟨i, P⟩).2.2.1
  refine ⟨fun f hf => ?_, fun G hG => ⟨fun n => ?_, fun G' hG' => ?_, fun G' hu => ?_⟩⟩
  · have hG : CompatibleLocalGenerators M (fun _ => f) := by
      refine ⟨fun _ => hf, fun β => ?_, fun _ _ _ => rfl, hC.finiteSupport2 Ω F f hf⟩
      show f / f ∈ M.CoordPolynomial β
      rw [div_self hf]
      exact (M.ring hC β).one_mem
    refine ⟨hG, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hG x, Finsupp.neg_apply, principal_divisor_apply2 hC.finiteSupport2 hf]
    · have hc : M.v i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) = 1 :=
        Classical.epsilon_spec (hV.scale i f hf)
      have hg : M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f) ≠ 0 :=
        fun h0 => by
          have h3 := (hM.regularMem i _ hc.le).mp h0
          rw [hc] at h3
          exact lt_irrefl _ h3
      have e : componentDivisor M (fun _ => f) i =
          -principalDivisor L (M.red i ((Classical.epsilon fun c : Ω => M.v i (c • f) = 1) • f)) := by
        ext P
        rw [hWitness _ hG i P, Finsupp.neg_apply, principal_divisor_apply2 hC.finiteSupport2 hg]
        rfl
      unfold componentDegree
      rw [e, Divisor2.degree_neg2, hC.gluingBound L (S.K i) _ hg, neg_zero]
  · have hCompatPow : CompatibleLocalGenerators M (G ^ n) := by
      refine ⟨fun β => ?_, fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G β ^ n ≠ 0
        exact zpow_ne_zero n (hG.ne β)
      · show G (S.other4 β) ^ n / G β ^ n ∈ M.CoordPolynomial β
        rw [← div_zpow]
        exact generator_divisor_multiplicative.zpow_mem_localRing k (hG.other4 β) (by rw [inv_div]; exact generator_divisor_multiplicative.ratio_swap_mem_localRing hG β) n
      · show M.v i (G ⟨i, P⟩ ^ n) = M.v i (G ⟨i, P'⟩ ^ n)
        rw [map_zpow₀, map_zpow₀, hG.size i P P']
      · refine hG.fin.subset fun x hx => ?_
        show x.order3 (G (M.sp x)) ≠ 0
        intro h0
        apply hx
        show x.order3 (G (M.sp x) ^ n) = 0
        rw [x.order_zpow2 hC.existence3 (hG.ne _), h0, mul_zero]
    refine ⟨hCompatPow, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hCompatPow, Finsupp.smul_apply, hd _ hG, smul_eq_mul]
      show -x.order3 (G (M.sp x) ^ n) = _
      rw [x.order_zpow2 hC.existence3 (hG.ne _)]
      ring
    · obtain ⟨P⟩ := generator_divisor_multiplicative.slot_optional_label_card_le k i
      have e : componentDivisor M (G ^ n) i = n • componentDivisor M G i := by
        ext Q
        rw [hWitness _ hCompatPow, Finsupp.smul_apply, hWitness _ hG, smul_eq_mul]
        show -M.normalizedReductionOrder Ω ⟨i, Q⟩ (G ⟨i, Q⟩ ^ n) = _
        rw [generator_divisor_multiplicative.degree_pow2 k ht hM _ (hG.ne _)]
        ring
      refine ⟨e, by unfold componentDegree; rw [e, Divisor2.degree_zsmul], ?_⟩
      rw [hs _ hCompatPow i P, hs _ hG i P]
      exact map_zpow₀ _ _ _
  · have hCompatMul : CompatibleLocalGenerators M (G * G') := by
      refine ⟨fun β => mul_ne_zero (hG.ne β) (hG'.ne β), fun β => ?_, fun i P P' => ?_, ?_⟩
      · show G (S.other4 β) * G' (S.other4 β) / (G β * G' β) ∈ M.CoordPolynomial β
        rw [mul_div_mul_comm]
        exact generator_divisor_multiplicative.mul_mem5 k (hG.other4 β) (hG'.other4 β)
      · show M.v i (G ⟨i, P⟩ * G' ⟨i, P⟩) = M.v i (G ⟨i, P'⟩ * G' ⟨i, P'⟩)
        rw [map_mul, map_mul, hG.size i P P', hG'.size i P P']
      · refine (hG.fin.union hG'.fin).subset fun x hx => ?_
        rw [Set.mem_union]
        by_cases h1 : x.order3 (G (M.sp x)) = 0
        · refine Or.inr fun h2 => hx ?_
          show x.order3 (G (M.sp x) * G' (M.sp x)) = 0
          rw [hC.existence3 Ω F x _ _ (hG.ne _) (hG'.ne _), h1, h2, add_zero]
        · exact Or.inl h1
    refine ⟨hCompatMul, ?_, fun i => ?_⟩
    · ext x
      rw [hd _ hCompatMul, Finsupp.add_apply, hd _ hG, hd _ hG']
      show -x.order3 (G (M.sp x) * G' (M.sp x)) = _
      rw [hC.existence3 Ω F x _ _ (hG.ne _) (hG'.ne _)]
      ring
    · obtain ⟨P⟩ := generator_divisor_multiplicative.slot_optional_label_card_le k i
      have e : componentDivisor M (G * G') i = componentDivisor M G i + componentDivisor M G' i := by
        ext Q
        rw [hWitness _ hCompatMul, Finsupp.add_apply, hWitness _ hG, hWitness _ hG']
        show -M.normalizedReductionOrder Ω ⟨i, Q⟩ (G ⟨i, Q⟩ * G' ⟨i, Q⟩) = _
        rw [hV.addMul _ _ _ (hG.ne _) (hG'.ne _)]
        ring
      refine ⟨e, by unfold componentDegree; rw [e, Divisor2.degree_add3], ?_⟩
      rw [hs _ hCompatMul i P, hs _ hG i P, hs _ hG' i P]
      exact map_mul _ _ _
  · have hu0 : ∀ β, G' β / G β ≠ 0 := fun β => div_ne_zero (hu β).1 (hG.ne β)
    have hu1 : ∀ β, (G' β / G β)⁻¹ ∈ M.CoordPolynomial β := fun β => by
      rw [inv_div]
      exact (hu β).2.2
    have hsplit : ∀ β, G' β = G β * (G' β / G β) := fun β =>
      (mul_div_cancel₀ _ (hG.ne β)).symm
    have hvu : ∀ β, M.v β.1 (G' β) = M.v β.1 (G β) := fun β => by
      rw [hsplit β, map_mul, generator_divisor_multiplicative.valuation_eq_one_of_unit4 (hu0 β) (hu β).2.1.2.1 (hu1 β).2.1, mul_one]
    have hJointEq : ∀ x : Place5 Ω F, x.order3 (G' (M.sp x)) = x.order3 (G (M.sp x)) := fun x => by
      rw [hsplit (M.sp x), hC.existence3 Ω F x _ _ (hG.ne _) (hu0 _),
        generator_divisor_multiplicative.order_eq_zero_of_unit2 k (hu0 _) (hu _).2.1 (hu1 _) x (M.over_sp x), add_zero]
    have hGPrimeSpec3 : CompatibleLocalGenerators M G' := by
      refine ⟨fun β => (hu β).1, fun β => ?_, fun i P P' => ?_, ?_⟩
      · have h' : G' (S.other4 β) / G (S.other4 β) ∈ M.CoordPolynomial β := by
          have := (hu (S.other4 β)).2.1
          rwa [M.local_ring_swap_eq] at this
        have hb := hG.ne β
        have hb' := (hu β).1
        have ho := hG.ne (S.other4 β)
        have e : G' (S.other4 β) / G' β =
            G (S.other4 β) / G β * (G' (S.other4 β) / G (S.other4 β)) * (G β / G' β) := by
          field_simp
        rw [e]
        exact generator_divisor_multiplicative.mul_mem5 k (generator_divisor_multiplicative.mul_mem5 k (hG.other4 β) h') (hu β).2.2
      · exact (hvu ⟨i, P⟩).trans ((hG.size i P P').trans (hvu ⟨i, P'⟩).symm)
      · simp only [hJointEq]
        exact hG.fin
    refine ⟨hGPrimeSpec3, ?_, ?_, ?_, ?_⟩
    · ext x
      rw [hd _ hGPrimeSpec3, hd _ hG, hJointEq]
    · funext i
      ext P
      rw [hWitness _ hGPrimeSpec3, hWitness _ hG, hsplit ⟨i, P⟩, hV.addMul _ _ _ (hG.ne _) (hu0 _),
        generator_divisor_multiplicative.degree_eq_zero_of_unit k ht X hM hR (hu0 _) (hu _).2.1 (hu1 _), add_zero]
    · funext i
      obtain ⟨P⟩ := generator_divisor_multiplicative.slot_optional_label_card_le k i
      rw [hs _ hGPrimeSpec3 i P, hs _ hG i P]
      exact hvu ⟨i, P⟩
    · ext φ
      show (∀ β, φ / G' β ∈ M.CoordPolynomial β) ↔ ∀ β, φ / G β ∈ M.CoordPolynomial β
      constructor
      · intro h β
        have e : φ / G β = φ / G' β * (G' β / G β) := (div_mul_div_cancel₀ (hu β).1).symm
        rw [e]
        exact generator_divisor_multiplicative.mul_mem5 k (h β) (hu β).2.1
      · intro h β
        have e : φ / G' β = φ / G β * (G β / G' β) := (div_mul_div_cancel₀ (hG.ne β)).symm
        rw [e]
        exact generator_divisor_multiplicative.mul_mem5 k (h β) (hu β).2.2

end ArithmeticCore.BogomolovMiyaokaYauTheory.ExistsParameterWitness
