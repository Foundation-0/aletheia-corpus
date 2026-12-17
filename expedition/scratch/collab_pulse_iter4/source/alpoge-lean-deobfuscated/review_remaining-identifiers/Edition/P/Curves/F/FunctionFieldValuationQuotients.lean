/- Reading edition
Uses integral closures and Dedekind domain localizations to characterize algebraic
elements by valuations and establish finite dimensionality of constant fields and
valuation quotients.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace kernel_local_data_of_standard_charts

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem mem_level_iff_valuation_le {W : ValuationSubring K} (hW : Over k W) (τ f : K) :
    f ∈ valuationBallSubmodule k W τ ↔ W.valuation f ≤ W.valuation τ := by
  refine ⟨fun hf => ?_, fun hf => Submodule.subset_span hf⟩
  induction hf using Submodule.span_induction with
  | mem x hx => exact hx
  | zero => simp
  | add x y _ _ hx hy => exact (Valuation.map_add _ _ _).trans (max_le hx hy)
  | smul c x _ hx =>
    rw [Algebra.smul_def, Valuation.map_mul]
    exact (mul_le_mul' ((W.valuation_le_one_iff _).2 (hW c)) hx).trans_eq (one_mul _)

theorem inv_not_mem_integral_closure {s : K} (hs : Transcendental k s) : s⁻¹ ∉ integralClosureAdjoin k s := by
  intro h
  let R := Algebra.adjoin k {s}
  let x : R := ⟨s, Algebra.self_mem_adjoin_singleton k s⟩
  have hx : ¬ IsUnit x := by
    intro hu
    have h2 : IsUnit ((Polynomial.algEquivOfTranscendental k s hs).symm x) := hu.map _
    rw [Polynomial.algEquivOfTranscendental_symm_gen] at h2
    exact Polynomial.not_isUnit_X h2
  obtain ⟨P, hP, hxP⟩ := Ideal.exists_le_maximal (Ideal.span {x})
    (by rwa [Ne, Ideal.span_singleton_eq_top])
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral
    (S := integralClosure R K) P (by
      intro y hy
      rw [RingHom.mem_ker] at hy
      have hy' : (y : K) = 0 := by simpa using congrArg Subtype.val hy
      have : y = 0 := Subtype.ext hy'
      rw [this]; exact P.zero_mem)
  have hxQ : algebraMap R (integralClosure R K) x ∈ Q := by
    have : x ∈ Ideal.under R Q := hQP ▸ hxP (Ideal.subset_span rfl)
    exact this
  have h1 : algebraMap R (integralClosure R K) x * ⟨s⁻¹, h⟩ = 1 := by
    apply Subtype.ext
    simp [x, hs.ne_zero]
  exact hQ.ne_top ((Ideal.eq_top_iff_one Q).2 (h1 ▸ Q.mul_mem_right _ hxQ))

theorem mem_of_is_algebraic {W : ValuationSubring K} (hW : Over k W) {f : K}
    (hf : IsAlgebraic k f) : f ∈ W := by
  obtain ⟨p, hp, hpf⟩ := hf.isIntegral
  let φ : k →+* W := (algebraMap k K).codRestrict W hW
  have hint : IsIntegral W f := ⟨p.map φ, hp.map φ, by
    rw [Polynomial.eval₂_map]; convert hpf; exact RingHom.ext fun _ => rfl⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  rw [← hy]; exact y.2

theorem exists_valuation_excluding_transcendental {f : K} (hf : Transcendental k f) :
    ∃ W : ValuationSubring K, Over k W ∧ f ∉ W := by
  have hs : Transcendental k f⁻¹ := fun h => hf (IsAlgebraic.inv_iff.1 h)
  have hn := inv_not_mem_integral_closure hs
  rw [inv_inv] at hn
  have : IsIntegrallyClosedIn (integralClosureAdjoin k f⁻¹).toSubring K :=
    inferInstanceAs (IsIntegrallyClosedIn (integralClosure (Algebra.adjoin k {f⁻¹}) K).toSubring K)
  obtain ⟨V, hV, hVSpec⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn
    (R := (integralClosureAdjoin k f⁻¹).toSubring) hn
  exact ⟨V, fun c => hV ((integralClosureAdjoin k f⁻¹).algebraMap_mem c), hVSpec⟩

theorem finite_quotient_of_nonzero_ideal {R : Subalgebra k K} (hR : IsAffineDedekindModel R) (I : Ideal R) (hI : I ≠ ⊥) :
    Module.Finite k (R ⧸ I) := by
  have := hR.isDedekind
  have := hR.finiteType
  have : Algebra.FiniteType k (R ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ k I)
      (Ideal.Quotient.mkₐ_surjective k I)
  refine (Module.finite_iff_krullDimLE_zero k (R ⧸ I)).2
    (Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.2 fun J hJMinimal => ?_)
  have hJ1 : J.IsPrime := hJMinimal.1.1
  exact Ring.DimensionLEOne.maximalOfPrime (fun h => hI (le_bot_iff.1 (h ▸ hJMinimal.1.2))) hJ1

def valuationIdealIntersection (R : Subalgebra k K) (W : ValuationSubring K) (hSub25 : (R : Set K) ⊆ W) (τ : K) :
    Ideal R where
  carrier := {r | W.valuation (r : K) ≤ W.valuation τ}
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, AddMemClass.coe_add] at *
    exact (Valuation.map_add _ _ _).trans (max_le ha hb)
  zero_mem' := by simp
  smul_mem' c x hx := by
    simp only [Set.mem_ofPred_eq, smul_eq_mul, MulMemClass.coe_mul] at *
    rw [Valuation.map_mul]
    exact (mul_le_mul' ((W.valuation_le_one_iff _).2 (hSub25 c.2)) hx).trans_eq (one_mul _)

theorem mem_valuation_ideal_iff {R : Subalgebra k K} {W : ValuationSubring K} {hSub25 : (R : Set K) ⊆ W} {τ : K}
    (r : R) : r ∈ valuationIdealIntersection R W hSub25 τ ↔ W.valuation (r : K) ≤ W.valuation τ := Iff.rfl

theorem finiteDimensional_valuation_quotient {R : Subalgebra k K} (hR : IsAffineDedekindModel R) {W : ValuationSubring K}
    (hW : Over k W) (hSub25 : (R : Set K) ⊆ W)
    (hunit : ∀ f ∈ W, ∃ s ∈ R, W.valuation s = 1 ∧ s * f ∈ R) {τ : K} (hτ : τ ≠ 0) :
    FiniteDimensional k (Quot (valuationBallSubmodule k W 1) (valuationBallSubmodule k W τ)) := by
  have := hR.isDedekind
  have := hR.fraction
  let I := valuationIdealIntersection R W hSub25 τ
  have hI : I ≠ ⊥ := by
    obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors R) τ
    have hb : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
    have hCastBNeZero : ((b : R) : K) ≠ 0 := fun h => hb (Subtype.ext h)
    have hab' : τ * ((b : R) : K) = (a : K) := hab
    intro hbot
    have ha : a ∈ I := by
      change W.valuation (a : K) ≤ W.valuation τ
      rw [← hab', Valuation.map_mul]
      exact (mul_le_mul' le_rfl ((W.valuation_le_one_iff _).2 (hSub25 (b : R).2))).trans_eq
        (mul_one _)
    rw [hbot, Ideal.mem_bot] at ha
    rw [ha] at hab'
    exact hτ ((mul_eq_zero.1 hab').resolve_right hCastBNeZero)
  have := finite_quotient_of_nonzero_ideal hR I hI
  let e : R →ₗ[k] valuationBallSubmodule k W 1 :=
    { toFun := fun r => ⟨r, (mem_level_iff_valuation_le hW 1 r).2 (by
        rw [map_one]; exact (W.valuation_le_one_iff _).2 (hSub25 r.2))⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let f : R →ₗ[k] Quot (valuationBallSubmodule k W 1) (valuationBallSubmodule k W τ) := (Submodule.mkQ _).comp e
  have hRestrictLeKer : I.restrictScalars k ≤ LinearMap.ker f := by
    intro r hr
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    change (r : K) ∈ valuationBallSubmodule k W τ
    exact (mem_level_iff_valuation_le hW τ r).2 hr
  have : Module.Finite k (R ⧸ I.restrictScalars k) :=
    Module.Finite.equiv (Submodule.Quotient.restrictScalarsEquiv k I).symm
  refine Module.Finite.of_surjective ((I.restrictScalars k).liftQ f hRestrictLeKer) ?_
  intro q
  obtain ⟨⟨g, hg⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  have hGinW : g ∈ W := (W.valuation_le_one_iff _).1 (by simpa using (mem_level_iff_valuation_le hW 1 g).1 hg)
  obtain ⟨s, hSinW, hs1, hsg⟩ := hunit g hGinW
  let m := LinearMap.mulLeft k (Ideal.Quotient.mk I ⟨s, hSinW⟩)
  have hinj : Function.Injective m := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hx' : (⟨s, hSinW⟩ * r : R) ∈ I := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]; exact hx
    rw [mem_valuation_ideal_iff, MulMemClass.coe_mul, Valuation.map_mul] at hx'
    rw [mem_valuation_ideal_iff]
    rwa [hs1, one_mul] at hx'
  obtain ⟨x, hx⟩ := (LinearMap.injective_iff_surjective.1 hinj) (Ideal.Quotient.mk I ⟨s * g, hsg⟩)
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  refine ⟨Submodule.Quotient.mk r, ?_⟩
  rw [Submodule.liftQ_apply, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  change ((r : K) - g) ∈ valuationBallSubmodule k W τ
  rw [mem_level_iff_valuation_le hW]
  have hd : (⟨s, hSinW⟩ * r - ⟨s * g, hsg⟩ : R) ∈ I := by
    rw [← Ideal.Quotient.eq, map_mul]; exact hx
  rw [mem_valuation_ideal_iff, AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at hd
  change W.valuation (s * (r : K) - s * g) ≤ _ at hd
  rwa [← mul_sub, Valuation.map_mul, hs1, one_mul] at hd

theorem finiteDimensional_algebraicClosure (hO : DedekindOverringProperties) {t : K} (ht : Transcendental k t)
    (hA : IsAffineDedekindModel (integralClosureAdjoin k t))
    (hfin : FiniteDimensional k (Quot (integralClosureAdjoin k t).toSubmodule
      ((integralClosureAdjoin k t).toSubmodule.map (LinearMap.mulLeft k t)))) :
    FiniteDimensional k (algebraicClosure k K) := by
  have hmem : ∀ x : K, IsAlgebraic k x → x ∈ integralClosureAdjoin k t := fun x hx =>
    (hO K (integralClosureAdjoin k t).toSubring hA.isDedekind hA.fraction).1 _ le_rfl x
      (fun W hW => mem_of_is_algebraic (fun c => hW ((integralClosureAdjoin k t).algebraMap_mem c)) hx)
  let e : algebraicClosure k K →ₗ[k] (integralClosureAdjoin k t).toSubmodule :=
    { toFun := fun x => ⟨x, hmem x (mem_algebraicClosure_iff.1 x.2)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : algebraicClosure k K →ₗ[k] Quot (integralClosureAdjoin k t).toSubmodule
      ((integralClosureAdjoin k t).toSubmodule.map (LinearMap.mulLeft k t)) := (Submodule.mkQ _).comp e
  refine Module.Finite.of_injective q ?_
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
  change (x : K) ∈ (integralClosureAdjoin k t).toSubmodule.map (LinearMap.mulLeft k t) at hx
  obtain ⟨a, ha, hax⟩ := hx
  rw [LinearMap.mulLeft_apply] at hax
  by_contra hx0
  have hCastXNeZero : (x : K) ≠ 0 := fun h => hx0 (Subtype.ext h)
  have ha0 : a ≠ 0 := by rintro rfl; simp at hax; exact hCastXNeZero hax.symm
  have hinv : (x : K)⁻¹ ∈ integralClosureAdjoin k t :=
    hmem _ (IsAlgebraic.inv_iff.2 (mem_algebraicClosure_iff.1 x.2))
  apply inv_not_mem_integral_closure ht
  have : t⁻¹ = a * (x : K)⁻¹ := by
    rw [← hax]; field_simp [ht.ne_zero, ha0]
  rw [this]
  exact (integralClosureAdjoin k t).mul_mem ha hinv

end kernel_local_data_of_standard_charts

theorem kernel_local_data_of_standard_charts : KernelLocalDataOfStandardCharts := by
  intro hS hO k K _ _ _ _ hK
  obtain ⟨t, ht, hfin⟩ := id hK
  obtain ⟨⟨hA, hB, hcov⟩, -, -, -, hrank⟩ := hS k K hK t ht
  have hClosureT := hO K (integralClosureAdjoin k t).toSubring hA.isDedekind hA.fraction
  have hClosureInvT := hO K (integralClosureAdjoin k t⁻¹).toSubring hB.isDedekind hB.fraction
  have hQ : FiniteDimensional k (Quot (integralClosureAdjoin k t).toSubmodule
      ((integralClosureAdjoin k t).toSubmodule.map (LinearMap.mulLeft k t))) := by
    apply Module.finite_of_finrank_pos
    rw [hrank]
    exact Module.finrank_pos
  refine ⟨fun f => ?_, fun f => ⟨fun h => ?_, fun h W hW => kernel_local_data_of_standard_charts.mem_of_is_algebraic hW h⟩,
    kernel_local_data_of_standard_charts.finiteDimensional_algebraicClosure hO ht hA hQ, fun W hW => ?_⟩
  · refine ((hClosureT.2.1 f).union (hClosureInvT.2.1 f)).subset ?_
    rintro W ⟨hW, hNot5⟩
    rcases hcov W hW with h | h
    exacts [Or.inl ⟨h, hNot5⟩, Or.inr ⟨h, hNot5⟩]
  · by_contra hna
    obtain ⟨W, hW, hNot5⟩ := kernel_local_data_of_standard_charts.exists_valuation_excluding_transcendental (k := k) (f := f) hna
    exact hNot5 (h W hW)
  · have key : ∀ R : Subalgebra k K, IsAffineDedekindModel R → (R : Set K) ⊆ W →
        (∀ C, R.toSubring ≤ C → ∀ f, (∀ W : ValuationSubring K, (C : Set K) ⊆ W → f ∈ W) →
          f ∈ C) ∧ (∀ f, {W : ValuationSubring K | (R : Set K) ⊆ W ∧ f ∉ W}.Finite) ∧
          (∀ W : ValuationSubring K, (R : Set K) ⊆ W → (∀ f ∈ W, ∃ s ∈ R.toSubring,
            W.valuation s = 1 ∧ s * f ∈ R.toSubring) ∧
            (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W)) →
        (W ≠ ⊤ → IsDiscreteValuationRing W ∧ IsCoatom W) ∧
          ∀ τ : K, (∀ f, f ∈ valuationBallSubmodule k W τ ↔ W.valuation f ≤ W.valuation τ) ∧
            (τ ≠ 0 → FiniteDimensional k (Quot (valuationBallSubmodule k W 1) (valuationBallSubmodule k W τ))) := by
      intro R hR hSub25 hValuationData
      exact ⟨(hValuationData.2.2 W hSub25).2, fun τ => ⟨kernel_local_data_of_standard_charts.mem_level_iff_valuation_le hW τ,
        fun hτ => kernel_local_data_of_standard_charts.finiteDimensional_valuation_quotient hR hW hSub25 (hValuationData.2.2 W hSub25).1 hτ⟩⟩
    rcases hcov W hW with h | h
    exacts [key _ hA h hClosureT, key _ hB h hClosureInvT]

end ArithmeticCore.SmoothCurveData
