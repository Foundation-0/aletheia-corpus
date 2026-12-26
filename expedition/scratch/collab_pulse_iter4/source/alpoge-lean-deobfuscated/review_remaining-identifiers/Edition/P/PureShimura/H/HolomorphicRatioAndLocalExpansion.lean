/- Reading edition
Establishes algebra closure for holomorphic and weighted functions, constructs a global
holomorphic ratio between proportional nonvanishing vector maps, and proves the local
expansion assembly theorem.
-/

import Mathlib
import P.PureShimura.M.ModelValuationInterfaceStatements
import P.PureShimura.C.CramerKernelSpanAndIntegralBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights
open Matrix MvPolynomial
open W hiding hasBoundedRepresentationData positiveRepresentationTraceBounds ApproxStatement ModelProjectiveEmbeddingBounds pairReduction boundedQuotientFamily HasCompatibleGaloisLift existsGradedFamily modularFormSpanningBound boundedHeightBasis embeddingFactorizationBound boundedSectionSpan mainOfInputs boundedIntegralityClosure logDerivFinrankIntegral threeProjectionNormBound wellConditionedMonomialSampling LocalLogApproximationAndSeparation heightBound24 isGaussValued logDerivIntegral logDerivIntegralityExtends boundedIntegralFromGaloisBound

section
variable (D : Datum2)

theorem isHolomorphic_const (c : ℂ) : D.IsHolomorphicAtIdentity (fun _ => c) :=
  ⟨fun _ => c, differentiableOn_const c, fun _ _ => rfl⟩

theorem isHolomorphic_add3 {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (fun y => f y + g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z + ψ Z, hφ.add hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem isHolomorphic_sub3 {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (fun y => f y - g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z - ψ Z, hφ.sub hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

theorem isHolomorphic_mul3 {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsHolomorphicAtIdentity f) (hg : D.IsHolomorphicAtIdentity g) : D.IsHolomorphicAtIdentity (fun y => f y * g y) := by
  obtain ⟨φ, hφ, e⟩ := hf
  obtain ⟨ψ, hψ, e'⟩ := hg
  exact ⟨fun Z => φ Z * ψ Z, hφ.mul hψ, fun y hy => by dsimp only; rw [e y hy, e' y hy]⟩

variable {D}

theorem weighted_form_zero (M k : ℕ) : D.IsAutomorphicForm M k (fun _ => 0) :=
  ⟨⟨isHolomorphic_const D 0, 0, 0, fun y _ => by simp⟩, fun γ _ y _ => by simp⟩

theorem weighted_form_add {M k : ℕ} {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsAutomorphicForm M k f) (hg : D.IsAutomorphicForm M k g) :
    D.IsAutomorphicForm M k (fun y => f y + g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨isHolomorphic_add3 D hf1 hg1, |C| + |C'|, a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · have h1 : (1 : ℝ) ≤ 1 + ‖y‖ := by linarith [norm_nonneg y]
    have p1 : (1 + ‖y‖) ^ a ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have p2 : (1 + ‖y‖) ^ a' ≤ (1 + ‖y‖) ^ (a + a') := pow_le_pow_right₀ h1 (by omega)
    have q0 : (0 : ℝ) ≤ (1 + ‖y‖) ^ a := by positivity
    have hNormPowNonneg : (0 : ℝ) ≤ (1 + ‖y‖) ^ a' := by positivity
    calc ‖f y + g y‖ ≤ ‖f y‖ + ‖g y‖ := norm_add_le _ _
      _ ≤ C * (1 + ‖y‖) ^ a + C' * (1 + ‖y‖) ^ a' := add_le_add (hC y hy) (hC' y hy)
      _ ≤ |C| * (1 + ‖y‖) ^ (a + a') + |C'| * (1 + ‖y‖) ^ (a + a') := add_le_add
          ((mul_le_mul_of_nonneg_right (le_abs_self C) q0).trans (mul_le_mul_of_nonneg_left p1 (abs_nonneg C)))
          ((mul_le_mul_of_nonneg_right (le_abs_self C') hNormPowNonneg).trans (mul_le_mul_of_nonneg_left p2 (abs_nonneg C')))
      _ = (|C| + |C'|) * (1 + ‖y‖) ^ (a + a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy]; ring

theorem weighted_form_const_mul {M k : ℕ} {f : Vec2 D.n ℝ → ℂ} (c : ℂ) (hf : D.IsAutomorphicForm M k f) :
    D.IsAutomorphicForm M k (fun y => c * f y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  refine ⟨⟨isHolomorphic_mul3 D (isHolomorphic_const D c) hf1, ‖c‖ * C, a, fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC y hy) (norm_nonneg c)
  · dsimp only
    rw [hf2 γ hγ y hy]; ring

theorem weighted_form_mul {M k k' : ℕ} {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsAutomorphicForm M k f) (hg : D.IsAutomorphicForm M k' g) :
    D.IsAutomorphicForm M (k + k') (fun y => f y * g y) := by
  obtain ⟨⟨hf1, C, a, hC⟩, hf2⟩ := hf
  obtain ⟨⟨hg1, C', a', hC'⟩, hg2⟩ := hg
  refine ⟨⟨isHolomorphic_mul3 D hf1 hg1, C * C', a + a', fun y hy => ?_⟩, fun γ hγ y hy => ?_⟩
  · rw [norm_mul, pow_add]
    calc ‖f y‖ * ‖g y‖ ≤ (C * (1 + ‖y‖) ^ a) * (C' * (1 + ‖y‖) ^ a') :=
          mul_le_mul (hC y hy) (hC' y hy) (norm_nonneg _) ((norm_nonneg _).trans (hC y hy))
      _ = C * C' * ((1 + ‖y‖) ^ a * (1 + ‖y‖) ^ a') := by ring
  · dsimp only
    rw [hf2 γ hγ y hy, hg2 γ hγ y hy, pow_add]; ring

theorem weighted_form_sub {M k : ℕ} {f g : Vec2 D.n ℝ → ℂ} (hf : D.IsAutomorphicForm M k f) (hg : D.IsAutomorphicForm M k g) :
    D.IsAutomorphicForm M k (fun y => f y - g y) := by
  have e : (fun y => f y - g y) = fun y => f y + (-1) * g y := funext fun y => by ring
  rw [e]; exact weighted_form_add hf (weighted_form_const_mul (-1) hg)

theorem weighted_form_sum {M k : ℕ} {ι : Type} (s : Finset ι) (f : ι → Vec2 D.n ℝ → ℂ) (hf : ∀ i, D.IsAutomorphicForm M k (f i)) :
    D.IsAutomorphicForm M k (fun y => ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using weighted_form_zero (D := D) M k
  | insert i s hi ih =>
    have e : (fun y => ∑ j ∈ insert i s, f j y) = fun y => f i y + ∑ j ∈ s, f j y :=
      funext fun y => Finset.sum_insert hi
    rw [e]; exact weighted_form_add (hf i) ih

theorem weighted_form_dotProduct {M k r : ℕ} {u : Vec2 D.n ℝ → Fin r → ℂ} (hu : ∀ l, D.IsAutomorphicForm M k (u · l)) (x : Fin r → ℂ) :
    D.IsAutomorphicForm M k (fun y => x ⬝ᵥ u y) := by
  show D.IsAutomorphicForm M k (fun y => ∑ l, x l * u y l)
  exact weighted_form_sum Finset.univ (fun l y => x l * u y l) (fun l => weighted_form_const_mul (x l) (hu l))
end

theorem proportional_ratio_eq_inner_div {n : ℕ} (A V : Fin n → ℂ) (hp : ∀ i j, A i * V j = A j * V i) (j₀ : Fin n)
    (hj : A j₀ ≠ 0) :
    (∑ j, V j * starRingEnd ℂ (A j)) / (∑ j, A j * starRingEnd ℂ (A j)) = V j₀ / A j₀ := by
  have hV : ∀ j, V j = V j₀ / A j₀ * A j := fun j => by
    rw [div_mul_eq_mul_div, eq_div_iff hj]; linear_combination hp j₀ j
  have hs : (∑ j, A j * starRingEnd ℂ (A j)) ≠ 0 := by
    simp_rw [Complex.mul_conj]
    rw [← Complex.ofReal_sum]
    exact_mod_cast (ne_of_gt (lt_of_lt_of_le (Complex.normSq_pos.2 hj)
      (Finset.single_le_sum (f := fun j => Complex.normSq (A j)) (fun j _ => Complex.normSq_nonneg _)
        (Finset.mem_univ j₀))))
  rw [div_eq_iff hs]
  calc ∑ j, V j * starRingEnd ℂ (A j) = ∑ j, V j₀ / A j₀ * (A j * starRingEnd ℂ (A j)) :=
        Finset.sum_congr rfl fun j _ => by rw [hV j]; ring
    _ = V j₀ / A j₀ * ∑ j, A j * starRingEnd ℂ (A j) := by rw [Finset.mul_sum]

theorem exists_holomorphic_ratio (D : Datum2) {n : ℕ} (H V : Vec2 D.n ℝ → Fin n → ℂ) (hH : ∀ j, D.IsHolomorphicAtIdentity (H · j))
    (hV : ∀ j, D.IsHolomorphicAtIdentity (V · j)) (hNonzero : ∀ y ∈ D.X, H y ≠ 0)
    (hp : ∀ y ∈ D.X, ∀ i j, H y i * V y j = H y j * V y i) :
    ∃ ψ : Vec2 D.n ℝ → ℂ, D.IsHolomorphicAtIdentity ψ ∧ ∀ y ∈ D.X, ∀ j, V y j = ψ y * H y j := by
  choose φ hφ hHEq4 using hH
  choose χ hχ hVEq5 using hV
  replace hHEq4 : ∀ j, ∀ y ∈ D.X, H y j = φ j (D.co D.y₀ y) := hHEq4
  replace hVEq5 : ∀ j, ∀ y ∈ D.X, V y j = χ j (D.co D.y₀ y) := hVEq5
  let Φ : Vec2 D.n ℂ → ℂ := fun Z =>
    (∑ j, χ j Z * starRingEnd ℂ (φ j Z)) / (∑ j, φ j Z * starRingEnd ℂ (φ j Z))
  have key : ∀ y ∈ D.X, ∀ j₀, H y j₀ ≠ 0 → Φ (D.co D.y₀ y) = V y j₀ / H y j₀ := by
    intro y hy j₀ hj
    show (∑ j, χ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) /
      (∑ j, φ j (D.co D.y₀ y) * starRingEnd ℂ (φ j (D.co D.y₀ y))) = V y j₀ / H y j₀
    simp only [← hHEq4 _ y hy, ← hVEq5 _ y hy]
    exact proportional_ratio_eq_inner_div (H y) (V y) (hp y hy) j₀ hj
  have hex : ∀ y ∈ D.X, ∃ j, H y j ≠ 0 := fun y hy => by
    by_contra hc
    push Not at hc
    exact hNonzero y hy (funext hc)
  refine ⟨fun y => Φ (D.co D.y₀ y), ⟨Φ, ?_, fun y _ => rfl⟩, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j₀, hj⟩ := hex y hy
    have hj' : φ j₀ (D.co D.y₀ y) ≠ 0 := by rw [← hHEq4 j₀ y hy]; exact hj
    have hcont : ContinuousWithinAt (φ j₀) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hφ j₀) _ ⟨y, hy, rfl⟩).continuousWithinAt
    have hd : DifferentiableWithinAt ℂ (fun Z => χ j₀ Z * (φ j₀ Z)⁻¹) (D.co D.y₀ '' D.X) (D.co D.y₀ y) :=
      ((hχ j₀) _ ⟨y, hy, rfl⟩).mul (((hφ j₀) _ ⟨y, hy, rfl⟩).inv hj')
    refine hd.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hcont.eventually_ne hj', self_mem_nhdsWithin] with Z hDataZ hSizeBound19
      obtain ⟨y', hy', rfl⟩ := hSizeBound19
      have hHCoordNeZero : H y' j₀ ≠ 0 := by rw [hHEq4 j₀ y' hy']; exact hDataZ
      rw [key y' hy' j₀ hHCoordNeZero, div_eq_mul_inv, hHEq4 j₀ y' hy', hVEq5 j₀ y' hy']
    · rw [key y hy j₀ hj, div_eq_mul_inv, hHEq4 j₀ y hy, hVEq5 j₀ y hy]
  · intro y hy j
    obtain ⟨j₀, hj⟩ := hex y hy
    show V y j = Φ (D.co D.y₀ y) * H y j
    rw [key y hy j₀ hj, div_mul_eq_mul_div, eq_div_iff hj]
    linear_combination hp y hy j₀ j

theorem rank_product_bound_le_pow (n₀ N degreeExponent Δ M k n r' : ℕ) (B : ℝ) (hB : 0 ≤ B) (hN : N ≤ n₀) (hde : degreeExponent ≤ n₀)
    (hHeightBound7 : M ≤ Δ) (hr' : r' ≤ Δ * M ^ N ^ 2 * (k + 1) ^ degreeExponent) :
    ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤
      ((Δ : ℝ) + k + n + B + 2) ^ (2 * (2 + n₀ ^ 2 + n₀) + 2) := by
  set T : ℝ := (Δ : ℝ) + k + n + B + 2 with hT
  have c1 : (0 : ℝ) ≤ Δ := Nat.cast_nonneg Δ
  have c2 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hCastNNonneg : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hTwoLeT : (2 : ℝ) ≤ T := by rw [hT]; linarith
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hTNonneg : (0 : ℝ) ≤ T := by linarith
  have hΔ : (Δ : ℝ) ≤ T := by rw [hT]; linarith
  have hM : (M : ℝ) ≤ T := le_trans (by exact_mod_cast hHeightBound7) hΔ
  have hk : (k : ℝ) + 1 ≤ T := by rw [hT]; linarith
  have hn : (n : ℝ) ≤ T := by rw [hT]; linarith
  have hBLeT : B ≤ T := by rw [hT]; linarith
  have h1 : (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ degreeExponent := by exact_mod_cast hr'
  have hRLeTPow : (r' : ℝ) ≤ T ^ (1 + n₀ ^ 2 + n₀) := by
    calc (r' : ℝ) ≤ (Δ : ℝ) * (M : ℝ) ^ N ^ 2 * ((k : ℝ) + 1) ^ degreeExponent := h1
      _ ≤ T * T ^ N ^ 2 * T ^ degreeExponent := by gcongr
      _ ≤ T * T ^ (n₀ ^ 2) * T ^ n₀ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeT (Nat.pow_le_pow_left hN 2)) hTNonneg)
            (pow_le_pow_right₀ hOneLeT hde) (by positivity) (by positivity)
      _ = T ^ (1 + n₀ ^ 2 + n₀) := by ring
  set e := 2 + n₀ ^ 2 + n₀ with he
  have hρ : ((n * r' : ℕ) : ℝ) ≤ T ^ e := by
    push_cast
    calc (n : ℝ) * r' ≤ T * T ^ (1 + n₀ ^ 2 + n₀) := mul_le_mul hn hRLeTPow (by positivity) hTNonneg
      _ = T ^ e := by rw [he]; ring
  have hTLePow : T ≤ T ^ e := by
    calc T = T ^ 1 := (pow_one T).symm
      _ ≤ T ^ e := pow_le_pow_right₀ hOneLeT (by rw [he]; omega)
  have hCastProductNonneg : (0 : ℝ) ≤ ((n * r' : ℕ) : ℝ) := by positivity
  have hFourLeTSq : (4 : ℝ) ≤ T ^ 2 := by nlinarith
  have hTPowNonneg : (0 : ℝ) ≤ T ^ e := by positivity
  calc ((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ)) ≤ T ^ e * (T ^ 2 * T ^ e) := by
        apply mul_le_mul hρ _ (by linarith) hTPowNonneg
        nlinarith
    _ = T ^ (2 * e + 2) := by ring

theorem local_expansion_assembly3 : LocalExpansionAssembly := by
  intro dimension n₀
  refine ⟨2 * (2 + n₀ ^ 2 + n₀) + 2, ?_⟩
  intro D r M w z Δ hDelta hHeightBound7 hE k r' n u h g k' S B hB0 hS hu hli hg hPointwise hgne hH
  have hM : 0 < M := hE.pos.2.1
  have hde : domainComplexDimension D ≤ D.n := by
    obtain ⟨β, hβ⟩ := (dimension D).1
    simpa using hβ.1.fintype_card_le_finrank
  have hr' : r' ≤ Δ * M ^ D.n ^ 2 * (k + 1) ^ domainComplexDimension D := hE.dim M k r' (fun i y => u y i) hM hu hli
  have hGHomogeneous : ∀ j, D.IsAutomorphicForm M k' (g · j) := fun j => (hg j).1
  choose coeffVector4 hCoeffSpec14 using fun j => (hg j).2
  let H : Vec2 D.n ℝ → Fin n → ℂ := fun y j => coeffVector4 j ⬝ᵥ u y
  have hHHomogeneous : ∀ j, D.IsAutomorphicForm M k (H · j) := fun j => weighted_form_dotProduct hu (coeffVector4 j)
  have hHEqOnX : ∀ y ∈ D.X, h y = H y := fun y hy => funext fun j => hCoeffSpec14 j y hy
  have hHNeZeroOnX : ∀ y ∈ D.X, H y ≠ 0 := fun y hy => hHEqOnX y hy ▸ (hPointwise y hy).1
  have hgs : ∀ y ∈ D.X, ∃ t : ℂ, ∀ i, g y i = t * H y i := fun y hy => by
    obtain ⟨t, ht⟩ := (hPointwise y hy).2
    exact ⟨t, fun i => by rw [ht, hHEqOnX y hy]; rfl⟩
  have hUScaleExists : ∀ y : S, ∃ t : ℂ, t ≠ 0 ∧ ∀ l, IsBoundedAlgebraic B (t * u y l) := fun y => (hH y y.2).1.2
  have hGScaleExists : ∀ y : S, ∃ t : ℂ, (g y ≠ 0 → t ≠ 0) ∧ ∀ j, IsBoundedAlgebraic B (t * g y j) := by
    intro y
    by_cases hy : g y = 0
    · exact ⟨0, fun h' => absurd hy h', fun j => by simpa using (CramerKernelSpan.topPath : IsBoundedAlgebraic B 0)⟩
    · obtain ⟨_, t, ht, ht'⟩ := (hH y y.2).2 hy
      exact ⟨t, fun _ => ht, ht'⟩
  choose gaugeWeight hValueNonneg3 hUScaleExists using hUScaleExists
  choose tg hFactorNeZero2 hGScaleExists using hGScaleExists
  let R : (S × Fin n × Fin n) → (Fin n × Fin r') → ℂ := fun p q =>
    (if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (gaugeWeight p.1 * u p.1 q.2) -
    (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (gaugeWeight p.1 * u p.1 q.2)
  have hREntryBound : ∀ p q, IsBoundedAlgebraic (B + B) (R p q) := by
    intro p q
    show IsBoundedAlgebraic (B + B) ((if q.1 = p.2.2 then tg p.1 * g p.1 p.2.1 else 0) * (gaugeWeight p.1 * u p.1 q.2) -
      (if q.1 = p.2.1 then tg p.1 * g p.1 p.2.2 else 0) * (gaugeWeight p.1 * u p.1 q.2))
    by_cases h1 : q.1 = p.2.2 <;> by_cases h2 : q.1 = p.2.1
    · have e : p.2.1 = p.2.2 := h2.symm.trans h1
      rw [if_pos h1, if_pos h2, e, sub_self]; exact CramerKernelSpan.topPath
    · rw [if_pos h1, if_neg h2, zero_mul, sub_zero]; exact CramerKernelSpan.mul (hGScaleExists _ _) (hUScaleExists _ _)
    · rw [if_neg h1, if_pos h2, zero_mul, zero_sub]
      simpa using CramerKernelSpan.signOf (CramerKernelSpan.mul (hGScaleExists p.1 p.2.2) (hUScaleExists p.1 q.2)) 1
    · rw [if_neg h1, if_neg h2, zero_mul, sub_zero]; exact CramerKernelSpan.topPath
  let V : ((Fin n × Fin r') → ℂ) → Vec2 D.n ℝ → Fin n → ℂ := fun x y j => ∑ l, x (j, l) * u y l
  have hRDotEq : ∀ p x, R p ⬝ᵥ x =
      tg p.1 * gaugeWeight p.1 * (g p.1 p.2.1 * V x p.1 p.2.2 - g p.1 p.2.2 * V x p.1 p.2.1) := by
    intro p x
    simp only [R, V, dotProduct, Fintype.sum_prod_type_right, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp only [Finset.mul_sum, mul_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  let x₀ : (Fin n × Fin r') → ℂ := fun q => coeffVector4 q.1 q.2
  have hx₀ : ∀ p, R p ⬝ᵥ x₀ = 0 := by
    intro p
    rw [hRDotEq]
    obtain ⟨t, ht⟩ := hgs p.1 (hS.1 p.1.2)
    show tg p.1 * gaugeWeight p.1 * (g p.1 p.2.1 * H p.1 p.2.2 - g p.1 p.2.2 * H p.1 p.2.1) = 0
    rw [ht, ht]; ring
  have hrank : (Set.range R).finrank ℂ ≤ n * r' := by
    have := Submodule.finrank_le (Submodule.span ℂ (Set.range R))
    simpa [Set.finrank] using this
  have hKernelSpan := CramerKernelSpan.hSizeBound18 (S × Fin n × Fin n) (Fin n × Fin r') R (B + B) (n * r') (by linarith) hREntryBound hrank x₀ hx₀
  obtain ⟨v, ⟨hVKernel, hVBound⟩, y₂, hy₂, j₂, hVCoordNeZero⟩ : ∃ v : (Fin n × Fin r') → ℂ, ((∀ p, R p ⬝ᵥ v = 0) ∧
      ∀ q, IsBoundedAlgebraic (((n * r' : ℕ) : ℝ) * (B + B + ((n * r' : ℕ) : ℝ))) (v q)) ∧ ∃ y ∈ D.X, ∃ j, V v y j ≠ 0 := by
    by_contra hc
    push Not at hc
    let Z : Submodule ℂ ((Fin n × Fin r') → ℂ) :=
      { carrier := {x | ∀ y ∈ D.X, ∀ j, V x y j = 0}
        add_mem' := by
          intro a b ha hb y hy j
          have h1 : V a y j = 0 := ha y hy j
          have h2 : V b y j = 0 := hb y hy j
          show ∑ l, (a + b) (j, l) * u y l = 0
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
          exact (congrArg₂ (· + ·) h1 h2).trans (add_zero 0)
        zero_mem' := by
          intro y hy j
          show ∑ l, (0 : (Fin n × Fin r') → ℂ) (j, l) * u y l = 0
          simp
        smul_mem' := by
          intro c x hx y hy j
          have h1 : V x y j = 0 := hx y hy j
          show ∑ l, (c • x) (j, l) * u y l = 0
          simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
          rw [show ∑ l, x (j, l) * u y l = 0 from h1, mul_zero] }
    have h0 : x₀ ∈ Z := (Submodule.span_le (p := Z)).2 (fun v hVMem => show v ∈ Z from hc v hVMem) hKernelSpan
    obtain ⟨y₁, hy₁, _⟩ := hgne
    exact hHNeZeroOnX y₁ hy₁ (funext fun j => h0 y₁ hy₁ j)
  have hMinorsZeroOnS : ∀ y ∈ S, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    by_cases hg0 : g y = 0
    · rw [hg0]; simp
    · have h3 := hVKernel (⟨y, hy⟩, i, j)
      rw [hRDotEq] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd h4 (mul_ne_zero (hFactorNeZero2 ⟨y, hy⟩ hg0) (hValueNonneg3 ⟨y, hy⟩))
      · exact h4
  have hVHomogeneous : ∀ j, D.IsAutomorphicForm M k (V v · j) := fun j => weighted_form_dotProduct hu (fun l => v (j, l))
  have hMinorsZeroOnX : ∀ y ∈ D.X, ∀ i j, g y i * V v y j - g y j * V v y i = 0 := by
    intro y hy i j
    have hF : D.IsAutomorphicForm M (k' + k) (fun y => g y i * V v y j - g y j * V v y i) :=
      weighted_form_sub (weighted_form_mul (hGHomogeneous i) (hVHomogeneous j)) (weighted_form_mul (hGHomogeneous j) (hVHomogeneous i))
    exact hS.2 (k' + k) (by omega) _ hF (fun y hy => hMinorsZeroOnS y hy i j) y hy
  obtain ⟨y₁, hy₁, hg₁⟩ := hgne
  obtain ⟨l₁, hl₁⟩ : ∃ l, g y₁ l ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg₁ (funext hc)
  have hm : ∀ i j, ∀ y ∈ D.X, H y i * V v y j - H y j * V v y i = 0 := by
    intro i j
    let m : Vec2 D.n ℝ → ℂ := fun y => H y i * V v y j - H y j * V v y i
    have hMZeroOfGNe : ∀ y ∈ D.X, g y ≠ 0 → m y = 0 := by
      intro y hy hgy
      obtain ⟨t, ht⟩ := hgs y hy
      have hTNeZero : t ≠ 0 := by
        rintro rfl
        exact hgy (funext fun i => by simp [ht])
      have h5 := hMinorsZeroOnX y hy i j
      rw [ht i, ht j] at h5
      have hTMulMZero : t * m y = 0 := by
        show t * (H y i * V v y j - H y j * V v y i) = 0
        linear_combination h5
      exact (mul_eq_zero.1 hTMulMZero).resolve_left hTNeZero
    have hGCoordEq : ∀ y ∈ D.X, g y l₁ = (1 + m y) * g y l₁ := by
      intro y hy
      by_cases hgy : g y = 0
      · rw [hgy]; simp
      · rw [hMZeroOfGNe y hy hgy]; ring
    have hOneAddM : D.IsHolomorphicAtIdentity (fun y => 1 + m y) := isHolomorphic_add3 D (isHolomorphic_const D 1)
      (isHolomorphic_sub3 D (isHolomorphic_mul3 D (hHHomogeneous i).1.1 (hVHomogeneous j).1.1) (isHolomorphic_mul3 D (hHHomogeneous j).1.1 (hVHomogeneous i).1.1))
    rcases hE.modular_form_division_statement k' (g · l₁) (g · l₁) (fun y => 1 + m y) (hGHomogeneous l₁) (hGHomogeneous l₁) hOneAddM hGCoordEq with h0 | hc
    · exact absurd (h0 y₁ hy₁) hl₁
    · intro y hy
      have e1 : 1 + m y = 1 + m D.y₀ := hc y hy
      have e2 : 1 + m y₁ = 1 + m D.y₀ := hc y₁ hy₁
      have hMZeroAtWitness : m y₁ = 0 := hMZeroOfGNe y₁ hy₁ hg₁
      show m y = 0
      linear_combination e1 - e2 + hMZeroAtWitness
  obtain ⟨ψ, hψ, hPsiRelation⟩ := exists_holomorphic_ratio D H (V v) (fun j => (hHHomogeneous j).1.1) (fun j => (hVHomogeneous j).1.1) hHNeZeroOnX
    (fun y hy i j => by linear_combination hm i j y hy)
  have hH₂ : H y₂ j₂ ≠ 0 := fun h0 => hVCoordNeZero (by rw [hPsiRelation y₂ hy₂ j₂, h0, mul_zero])
  rcases hE.modular_form_division_statement k (V v · j₂) (H · j₂) ψ (hVHomogeneous j₂) (hHHomogeneous j₂) hψ (fun y hy => hPsiRelation y hy j₂) with h0 | hc
  · exact absurd (h0 y₂ hy₂) hH₂
  · refine ⟨ψ D.y₀, fun j l => v (j, l), ?_, ?_, ?_⟩
    · intro h0
      apply hVCoordNeZero
      rw [hPsiRelation y₂ hy₂ j₂, hc y₂ hy₂, h0, zero_mul]
    · intro j l
      exact CramerKernelSpan.mono (hVBound (j, l)) (rank_product_bound_le_pow n₀ D.n (domainComplexDimension D) Δ M k n r' B hB0 hDelta (hde.trans hDelta) hHeightBound7 hr')
    · intro y hy j
      rw [hCoeffSpec14 j y hy, ← hc y hy]
      exact (hPsiRelation y hy j).symm

end PureShimura2.ModelValuationsAndHeights
