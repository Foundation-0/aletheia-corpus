/- Reading edition
Identifies divisor spaces with valuation-defined submodules and uses finite-dimensional
local quotients to control their dimensions as the divisor multiplicity increases.
-/

import P.Curves.C.CurveArithmeticDependencyAssembly

noncomputable section

namespace ArithmeticCore.SmoothCurveData

open MilnorWood2

namespace divisor_dimension_bounds

open Module IntermediateField

variable {k K : Type} [Field k] [Field K] [Algebra k K]

def divisorSpace2 (τ : ValuationSubring K → K) (m : ℕ) : Submodule k K where
  carrier := {y | ∀ Q : ValuationSubring K, Over k Q → τ Q ^ m * y ∈ Q}
  add_mem' := fun {a b} ha hb Q hQ => by
    rw [mul_add]; exact add_mem (ha Q hQ) (hb Q hQ)
  zero_mem' := fun Q _ => by simp
  smul_mem' := fun c a ha Q hQ => by
    show τ Q ^ m * (c • a) ∈ Q
    rw [Algebra.smul_def, mul_left_comm]; exact mul_mem (hQ c) (ha Q hQ)

theorem mem_divisor_space_iff {τ : ValuationSubring K → K} {m : ℕ} {y : K} :
    y ∈ divisorSpace2 (k := k) τ m ↔ ∀ Q : ValuationSubring K, Over k Q → τ Q ^ m * y ∈ Q := Iff.rfl

theorem divisor_space_eq_valuation_submodule (τ : ValuationSubring K → K) (m : ℕ) : weightedPoleSpace k τ m = divisorSpace2 τ m :=
  Submodule.span_eq (divisorSpace2 τ m)

theorem mem_of_valuation_mul_le (Q : ValuationSubring K) {t a : K} (ht : t ≠ 0)
    (h : Q.valuation (t * a) ≤ Q.valuation t) : a ∈ Q := by
  rw [← Q.valuation_le_one_iff]
  rw [map_mul] at h
  have h0 : Q.valuation t ≠ 0 := (Valuation.ne_zero_iff _).2 ht
  calc Q.valuation a = (Q.valuation t)⁻¹ * (Q.valuation t * Q.valuation a) := by
        rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    _ ≤ (Q.valuation t)⁻¹ * Q.valuation t := by gcongr
    _ = 1 := inv_mul_cancel₀ h0

theorem scaleParameter (Q : ValuationSubring K) {t y : K} (n : ℕ) (ht : t ∈ Q)
    (hn : ¬ Q.valuation t < 1) (h : t ^ (n + 1) * y ∈ Q) : t ^ n * y ∈ Q := by
  have h1 : Q.valuation t = 1 := le_antisymm ((Q.valuation_le_one_iff _).2 ht) (not_lt.1 hn)
  rw [← Q.valuation_le_one_iff] at h ⊢
  simpa [map_mul, map_pow, h1] using h

theorem base_field_compatibility (halg : ∀ f : K, (∀ W : ValuationSubring K, Over k W → f ∈ W) → IsAlgebraic k f)
    [FiniteDimensional k (algebraicClosure k K)] (τ : ValuationSubring K → K) :
    FiniteDimensional k (divisorSpace2 (k := k) τ 0) ∧
      finrank k (divisorSpace2 (k := k) τ 0) ≤ finrank k (algebraicClosure k K) := by
  let g : divisorSpace2 (k := k) τ 0 →ₗ[k] algebraicClosure k K :=
    { toFun := fun y => ⟨y.1, mem_algebraicClosure_iff.2 (halg _ fun W hW => by
        simpa using mem_divisor_space_iff.1 y.2 W hW)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hg : Function.Injective g := fun a b h =>
    Subtype.ext (congrArg (fun z : algebraicClosure k K => (z : K)) h)
  exact ⟨Module.Finite.of_injective g hg, LinearMap.finrank_le_finrank_of_injective hg⟩

theorem finiteDimensional_and_finrank_divisorSpace_succ_le
    (hball : ∀ W : ValuationSubring K, Over k W → ∀ t f : K,
      f ∈ valuationBallSubmodule k W t ↔ W.valuation f ≤ W.valuation t)
    (hfd : ∀ W : ValuationSubring K, Over k W → ∀ t : K, t ≠ 0 →
      FiniteDimensional k (Quot (valuationBallSubmodule k W 1) (valuationBallSubmodule k W t)))
    (τ : ValuationSubring K → K) (S : Finset (ValuationSubring K)) (hτ : IsLocalParameterChoice k τ S)
    (m : ℕ) [FiniteDimensional k (divisorSpace2 (k := k) τ m)] :
    FiniteDimensional k (divisorSpace2 (k := k) τ (m + 1)) ∧
      finrank k (divisorSpace2 (k := k) τ (m + 1)) ≤
        finrank k (divisorSpace2 (k := k) τ m) + ∑ Q ∈ S, valuationQuotientDimension k Q (τ Q) := by
  classical
  have hS : ∀ Q ∈ S, Over k Q := hτ.1
  have hOverStep : ∀ Q : ValuationSubring K, Over k Q → ∀ y ∈ divisorSpace2 (k := k) τ (m + 1),
      τ Q ^ (m + 1) * y ∈ valuationBallSubmodule k Q 1 := by
    intro Q hQ y hy
    rw [hball Q hQ, map_one, Q.valuation_le_one_iff]
    exact mem_divisor_space_iff.1 hy Q hQ
  let g : ∀ Q : S, divisorSpace2 (k := k) τ (m + 1) →ₗ[k] Quot (valuationBallSubmodule k Q.1 1) (valuationBallSubmodule k Q.1 (τ Q.1)) :=
    fun Q => ((valuationBallSubmodule k Q.1 (τ Q.1)).submoduleOf (valuationBallSubmodule k Q.1 1)).mkQ ∘ₗ
      LinearMap.codRestrict (valuationBallSubmodule k Q.1 1)
        (LinearMap.mulLeft k (τ Q.1 ^ (m + 1)) ∘ₗ (divisorSpace2 (k := k) τ (m + 1)).subtype)
        (fun y => hOverStep Q.1 (hS Q.1 Q.2) y.1 y.2)
  let f := LinearMap.pi g
  have : ∀ Q : S, FiniteDimensional k (Quot (valuationBallSubmodule k Q.1 1) (valuationBallSubmodule k Q.1 (τ Q.1))) :=
    fun Q => hfd Q.1 (hS Q.1 Q.2) _ (hτ.2 Q.1 (hS Q.1 Q.2)).1
  have hKerMem : ∀ y ∈ LinearMap.ker f, (y : K) ∈ divisorSpace2 (k := k) τ m := by
    intro y hy
    rw [mem_divisor_space_iff]
    intro Q hQ
    by_cases hQNot : Q ∈ S
    · have h1 : g ⟨Q, hQNot⟩ y = 0 := congrFun (LinearMap.mem_ker.1 hy) ⟨Q, hQNot⟩
      have h2 : τ Q ^ (m + 1) * (y : K) ∈ valuationBallSubmodule k Q (τ Q) := by
        simp only [g, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero] at h1
        exact h1
      rw [hball Q hQ, pow_succ', mul_assoc] at h2
      exact mem_of_valuation_mul_le Q (hτ.2 Q hQ).1 h2
    · exact scaleParameter Q m (hτ.2 Q hQ).2.1 (fun h => hQNot ((hτ.2 Q hQ).2.2.1 h)) (mem_divisor_space_iff.1 y.2 Q hQ)
  let e : LinearMap.ker f →ₗ[k] divisorSpace2 (k := k) τ m :=
    { toFun := fun y => ⟨y.1.1, hKerMem y.1 y.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have he : Function.Injective e := fun a b h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : divisorSpace2 (k := k) τ m => (z : K)) h))
  have : FiniteDimensional k (LinearMap.ker f) := Module.Finite.of_injective e he
  have : FiniteDimensional k (divisorSpace2 (k := k) τ (m + 1)) := by
    refine Module.finite_def.2
      (Submodule.fg_of_fg_map_of_fg_inf_ker f (IsNoetherian.noetherian _) ?_)
    rw [top_inf_eq]
    exact Module.Finite.iff_fg.1 inferInstance
  refine ⟨inferInstance, ?_⟩
  have hr := LinearMap.finrank_range_add_finrank_ker f
  have h1 : finrank k (LinearMap.range f) ≤ ∑ Q ∈ S, valuationQuotientDimension k Q (τ Q) := by
    calc finrank k (LinearMap.range f)
        ≤ finrank k (∀ Q : S, Quot (valuationBallSubmodule k Q.1 1) (valuationBallSubmodule k Q.1 (τ Q.1))) :=
          Submodule.finrank_le _
      _ = ∑ Q : S, finrank k (Quot (valuationBallSubmodule k Q.1 1) (valuationBallSubmodule k Q.1 (τ Q.1))) :=
          Module.finrank_pi_fintype k
      _ = ∑ Q ∈ S, valuationQuotientDimension k Q (τ Q) := Finset.sum_coe_sort S (fun Q => valuationQuotientDimension k Q (τ Q))
  have h2 : finrank k (LinearMap.ker f) ≤ finrank k (divisorSpace2 (k := k) τ m) :=
    LinearMap.finrank_le_finrank_of_injective he
  omega

end divisor_dimension_bounds

theorem divisor_dimension_bounds : PoleSpaceBoundsOfKernelData := by
  intro hCriterion k K _ _ _ _ hK
  obtain ⟨-, halg, hScheme, hW⟩ := hCriterion k K hK
  have := hScheme
  refine ⟨Module.finrank k (algebraicClosure k K), fun τ S m hτ => ?_⟩
  rw [divisor_dimension_bounds.divisor_space_eq_valuation_submodule]
  have hball : ∀ W : ValuationSubring K, Over k W → ∀ t f : K,
      f ∈ valuationBallSubmodule k W t ↔ W.valuation f ≤ W.valuation t := fun W hW' t f => ((hW W hW').2 t).1 f
  have hfd : ∀ W : ValuationSubring K, Over k W → ∀ t : K, t ≠ 0 →
      FiniteDimensional k (Quot (valuationBallSubmodule k W 1) (valuationBallSubmodule k W t)) := fun W hW' t ht =>
    ((hW W hW').2 t).2 ht
  induction m with
  | zero =>
    have h0 := divisor_dimension_bounds.base_field_compatibility (fun f h => (halg f).1 h) τ
    exact ⟨h0.1, by simpa using h0.2⟩
  | succ n ih =>
    have := ih.1
    obtain ⟨h1, h2⟩ := divisor_dimension_bounds.finiteDimensional_and_finrank_divisorSpace_succ_le hball hfd τ S hτ n
    refine ⟨h1, ?_⟩
    rw [add_mul, one_mul]
    have := ih.2
    omega

end ArithmeticCore.SmoothCurveData
