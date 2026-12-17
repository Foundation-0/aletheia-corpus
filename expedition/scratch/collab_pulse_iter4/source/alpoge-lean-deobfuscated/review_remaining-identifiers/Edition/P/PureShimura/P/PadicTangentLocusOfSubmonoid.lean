/- Reading edition
Defines the tangent locus of a submonoid G of an ℓ-adic normed algebra as limits of a with
1 + ℓᵏa ∈ G, proving it is a closed conjugation-invariant submodule.
-/

import Mathlib

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E.TorsionApproximation
open Filter Topology IsUltrametricDist

variable {l : ℕ} [Fact l.Prime]
theorem relativeMass : (l : ℚ_[l]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero
theorem hrZeroCond : 0 < ‖(l : ℚ_[l])‖ := norm_pos_iff.2 relativeMass
theorem trace_duality_and_real_span : ‖(l : ℚ_[l])‖ < 1 := Padic.norm_p_lt_one
theorem mem_roots_map_of_eval_eq_zero : Tendsto (fun k : ℕ => ‖(l : ℚ_[l])‖ ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one hrZeroCond.le trace_duality_and_real_span
theorem tendsto_pow_prime_zero : Tendsto (fun k : ℕ => (l : ℚ_[l]) ^ k) atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_norm_lt_one trace_duality_and_real_span
theorem eventually_norm_pow_mul_lt (C : ℝ) {ε : ℝ} (h : 0 < ε) : ∀ᶠ k : ℕ in atTop, ‖(l : ℚ_[l])‖ ^ k * C < ε := by
  have := (mem_roots_map_of_eval_eq_zero (l := l)).mul_const C
  rw [zero_mul] at this
  exact this.eventually (gt_mem_nhds h)

variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℚ_[l] 𝔸]
variable (l) in
def IsTangentAtOne (G : Submonoid 𝔸) (X : 𝔸) : Prop :=
  ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∃ a, 1 + (l : ℚ_[l]) ^ k • a ∈ G ∧ ‖a - X‖ < ε
variable {G : Submonoid 𝔸} {X Y : 𝔸}

theorem IsTangentAtOne.topPath : IsTangentAtOne l G 0 := fun ε h => .of_forall fun k => ⟨0, by simpa using G.one_mem, by simpa using h⟩

theorem IsTangentAtOne.add (h : IsTangentAtOne l G X) (h' : IsTangentAtOne l G Y) : IsTangentAtOne l G (X + Y) := fun ε e => by
  have hEpsThirdPos : 0 < ε / 3 := by positivity
  filter_upwards [h _ hEpsThirdPos, h' _ hEpsThirdPos, eventually_norm_pow_mul_lt (l := l) ((‖X‖ + ε / 3) * (‖Y‖ + ε / 3)) hEpsThirdPos] with k ⟨a, m, d⟩ ⟨b, m', d'⟩ s
  refine ⟨a + b + (l : ℚ_[l]) ^ k • (a * b), ?_, ?_⟩
  · convert G.mul_mem m m' using 1
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
    abel
  · have a1 : ‖a‖ ≤ ‖X‖ + ε / 3 := by have := norm_sub_norm_le a X; linarith
    have hBNormLe : ‖b‖ ≤ ‖Y‖ + ε / 3 := by have := norm_sub_norm_le b Y; linarith
    have c1 : ‖(l : ℚ_[l]) ^ k • (a * b)‖ < ε / 3 := by
      rw [norm_smul, norm_pow]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ((norm_mul_le a b).trans ?_) (by positivity)) s
      exact mul_le_mul a1 hBNormLe (norm_nonneg _) (by positivity)
    have e1 : a + b + (l : ℚ_[l]) ^ k • (a * b) - (X + Y) = (a - X) + (b - Y) + (l : ℚ_[l]) ^ k • (a * b) := by abel
    rw [e1]
    have := norm_add₃_le (a := a - X) (b := b - Y) (c := (l : ℚ_[l]) ^ k • (a * b))
    linarith

theorem IsTangentAtOne.isBetweenAt_of_affine (h : IsTangentAtOne l G X) : IsTangentAtOne l G ((l : ℚ_[l])⁻¹ • X) := fun ε e => by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h _ (mul_pos (hrZeroCond (l := l)) e))
  refine eventually_atTop.2 ⟨N + 1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a, m, d⟩ := hN k (by omega)
  refine ⟨(l : ℚ_[l])⁻¹ • a, ?_, ?_⟩
  · rwa [smul_smul, pow_succ, mul_assoc, mul_inv_cancel₀ relativeMass, mul_one]
  · rw [← smul_sub, norm_smul, norm_inv, inv_mul_lt_iff₀ hrZeroCond]
    exact d

theorem IsTangentAtOne.isClosed3 : IsClosed {X | IsTangentAtOne l G X} := by
  refine isClosed_of_closure_subset fun X h ε e => ?_
  obtain ⟨Y, m, d⟩ := Metric.mem_closure_iff.1 h _ (half_pos e)
  filter_upwards [m _ (half_pos e)] with k ⟨a, m', d'⟩
  refine ⟨a, m', ?_⟩
  rw [dist_comm, dist_eq_norm] at d
  have := norm_add_le (a - Y) (Y - X)
  rw [sub_add_sub_cancel] at this
  linarith

theorem IsTangentAtOne.smul (h : IsTangentAtOne l G X) (c : ℚ_[l]) : IsTangentAtOne l G (c • X) := by
  have hz : ∀ z : ℤ_[l], IsTangentAtOne l G ((z : ℚ_[l]) • X) := fun z => by
    refine PadicInt.denseRange_natCast.induction_on z
      (IsTangentAtOne.isClosed3.preimage (f := fun z : ℤ_[l] => (z : ℚ_[l]) • X) (continuous_subtype_val.smul continuous_const)) fun m => ?_
    rw [PadicInt.coe_natCast]
    induction m with
    | zero => simpa using IsTangentAtOne.topPath
    | succ m ih => rw [Nat.cast_succ, add_smul, one_smul]; exact ih.add h
  obtain ⟨k, hk⟩ := (eventually_norm_pow_mul_lt (l := l) ‖c‖ one_pos).exists
  have h1 : IsTangentAtOne l G (((l : ℚ_[l]) ^ k * c) • X) := hz ⟨_, by rw [norm_mul, norm_pow]; exact hk.le⟩
  clear hk
  induction k with
  | zero => simpa using h1
  | succ k ih =>
    refine ih ?_
    have := h1.isBetweenAt_of_affine
    rwa [smul_smul, pow_succ', mul_assoc, inv_mul_cancel_left₀ relativeMass] at this

variable (l G) in
def tangentSubmodule : Submodule ℚ_[l] 𝔸 where
  carrier := {X | IsTangentAtOne l G X}
  add_mem' := IsTangentAtOne.add
  zero_mem' := IsTangentAtOne.topPath
  smul_mem' c _ h := IsTangentAtOne.smul h c

theorem IsTangentAtOne.of_tendsto_scaled_mem {a : ℕ → 𝔸} (m : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k ∈ G) (t : Tendsto a atTop (𝓝 X)) : IsTangentAtOne l G X := fun ε e => by
  filter_upwards [Metric.tendsto_nhds.1 t ε e] with k d
  exact ⟨a k, m k, by rwa [dist_eq_norm] at d⟩

variable (G) in
def Control : Prop := ∀ g ∈ G, ‖g‖ ≤ 1 ∧ ∃ g' ∈ G, g * g' = 1 ∧ g' * g = 1

theorem norm_mul_le_of_norm_le_one {g : 𝔸} (h : ‖g‖ ≤ 1) (x : 𝔸) : ‖g * x‖ ≤ ‖x‖ := (norm_mul_le g x).trans (mul_le_of_le_one_left (norm_nonneg _) h)
theorem hProd5 {g : 𝔸} (h : ‖g‖ ≤ 1) (x : 𝔸) : ‖x * g‖ ≤ ‖x‖ := (norm_mul_le x g).trans (mul_le_of_le_one_right (norm_nonneg _) h)

theorem IsTangentAtOne.conj (b : Control G) (h : IsTangentAtOne l G X) {g g' : 𝔸} (m : g ∈ G) (m' : g' ∈ G) (e : g * g' = 1) : IsTangentAtOne l G (g * X * g') :=
  fun ε he => by
  filter_upwards [h ε he] with k ⟨a, haMem16, d⟩
  refine ⟨g * a * g', ?_, ?_⟩
  · convert G.mul_mem (G.mul_mem m haMem16) m' using 1
    simp only [add_mul, mul_add, mul_one, smul_mul_assoc, mul_smul_comm, e]
  · rw [← sub_mul, ← mul_sub]
    exact ((hProd5 (b _ m').1 _).trans (norm_mul_le_of_norm_le_one (b _ m).1 _)).trans_lt d

variable [IsUltrametricDist 𝔸]

theorem one_add_pow_eq {x : 𝔸} (h : ‖x‖ ≤ 1) (m : ℕ) : ∃ c, ‖c‖ ≤ ‖x‖ ∧ (1 + x) ^ m = 1 + m • x + c * x := by
  induction m with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨c, d, e⟩ := ih
    refine ⟨c + m • x + c * x, ?_, ?_⟩
    · refine (norm_add_le_max _ _).trans (max_le ((norm_add_le_max _ _).trans (max_le d ?_)) ((hProd5 h c).trans d))
      exact IsUltrametricDist.norm_nsmul_le x m
    · rw [pow_succ, e]
      simp only [add_mul, mul_add, one_mul, mul_one, succ_nsmul]
      abel

theorem norm_le_norm_add_small_mul {w : 𝔸} (h : ‖w‖ < 1) (y : 𝔸) : ‖y‖ ≤ ‖y + w * y‖ := by
  have h1 := norm_add_le_max (y + w * y) (-(w * y))
  rw [add_neg_cancel_right, norm_neg] at h1
  rcases le_max_iff.1 h1 with h2 | h2
  · exact h2
  · have h3 := h2.trans (norm_mul_le w y)
    have h4 : ‖y‖ ≤ 0 := by nlinarith [norm_nonneg y]
    exact h4.trans (norm_nonneg _)

theorem size2 [CompleteSpace 𝔸] {δ : 𝔸} (h : ‖δ - 1‖ ≤ ‖(l : ℚ_[l])‖ ^ 2) : ∃ (a : ℕ → 𝔸) (X : 𝔸),
    (∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k) ∧ Tendsto a atTop (𝓝 X) ∧ ∀ b, X * b = 0 → (δ - 1) * b = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → 𝔸, ∀ k, 1 + (l : ℚ_[l]) ^ k • a k = δ ^ l ^ k :=
    ⟨fun k => ((l : ℚ_[l]) ^ k)⁻¹ • (δ ^ l ^ k - 1), fun k => by rw [smul_inv_smul₀ (pow_ne_zero _ relativeMass), add_sub_cancel]⟩
  have p0 := hrZeroCond (l := l)
  have p1 := trace_duality_and_real_span (l := l)
  have hPowNormLeOne : ∀ k : ℕ, ‖(l : ℚ_[l])‖ ^ k ≤ 1 := fun k => pow_le_one₀ p0.le p1.le
  have a0 : a 0 = δ - 1 := by
    have := ha 0
    rw [pow_zero, pow_zero, pow_one, one_smul] at this
    rw [← this, add_sub_cancel_left]
  have st : ∀ k, ‖a k‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 → ∃ w, ‖w‖ ≤ ‖(l : ℚ_[l])‖ ^ (k + 1) ∧ a (k + 1) = a k + w * a k := fun k hk => by
    have n1 : ‖(l : ℚ_[l]) ^ k • a k‖ ≤ ‖(l : ℚ_[l])‖ ^ (k + 2) := by
      rw [norm_smul, norm_pow, pow_add]
      exact mul_le_mul_of_nonneg_left hk (by positivity)
    obtain ⟨c, d, e⟩ := one_add_pow_eq (n1.trans (hPowNormLeOne _)) l
    refine ⟨(l : ℚ_[l])⁻¹ • c, ?_, ?_⟩
    · rw [norm_smul, norm_inv, inv_mul_le_iff₀ p0, ← pow_succ']
      exact d.trans n1
    · rw [ha, ← pow_mul, ← pow_succ, ← ha, add_assoc, add_right_inj] at e
      refine smul_right_injective 𝔸 (pow_ne_zero (k + 1) (relativeMass (l := l))) ?_
      simp only
      rw [e, smul_add, ← Nat.cast_smul_eq_nsmul ℚ_[l], smul_smul, ← pow_succ', smul_mul_assoc, mul_smul_comm, smul_smul, pow_succ,
        mul_assoc, mul_inv_cancel₀ relativeMass, mul_one]
  have hANormLe : ∀ k, ‖a k‖ ≤ ‖(l : ℚ_[l])‖ ^ 2 := fun k => by
    induction k with
    | zero => rwa [a0]
    | succ k ih =>
      obtain ⟨w, d, e⟩ := st k ih
      rw [e]
      exact (norm_add_le_max _ _).trans (max_le ih ((norm_mul_le_of_norm_le_one (d.trans (hPowNormLeOne _)) _).trans ih))
  have hCauchy : CauchySeq a := cauchySeq_of_le_geometric _ 1 p1 fun k => by
    obtain ⟨w, d, e⟩ := st k (hANormLe k)
    rw [dist_comm, dist_eq_norm, e, add_sub_cancel_left, one_mul]
    exact (hProd5 ((hANormLe k).trans (hPowNormLeOne _)) w).trans (d.trans (pow_le_pow_of_le_one p0.le p1.le (Nat.le_succ k)))
  obtain ⟨X, hX⟩ := cauchySeq_tendsto_of_complete hCauchy
  refine ⟨a, X, ha, hX, fun b hb => ?_⟩
  have hNormMono : ∀ k, ‖a 0 * b‖ ≤ ‖a k * b‖ := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      obtain ⟨w, d, e⟩ := st k (hANormLe k)
      rw [e, add_mul, mul_assoc]
      exact ih.trans (norm_le_norm_add_small_mul (d.trans_lt (pow_lt_one₀ p0.le p1 (Nat.succ_ne_zero k))) _)
  have := ge_of_tendsto' (hX.mul_const b).norm hNormMono
  rwa [hb, norm_zero, norm_le_zero_iff, a0] at this

variable [ProperSpace 𝔸]

theorem scale2 (b : Control G) {g : 𝔸} (m : g ∈ G) {ε : ℝ} (e : 0 < ε) : ∃ j : ℕ, 0 < j ∧ ‖g ^ j - 1‖ < ε := by
  obtain ⟨X, -, φ, hNormMono, t⟩ := (isCompact_closedBall (0 : 𝔸) 1).tendsto_subseq (x := fun k : ℕ => g ^ k)
    fun k => mem_closedBall_zero_iff.2 (b _ (G.pow_mem m k)).1
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 t.cauchySeq ε e
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt (hNormMono (Nat.lt_succ_self N))
  have d := hN (N + 1) (Nat.le_succ N)
  obtain ⟨g', m', -, e'⟩ := (b _ (G.pow_mem m (φ N))).2
  refine ⟨j + 1, j.succ_pos, lt_of_le_of_lt ?_ d⟩
  have := norm_mul_le_of_norm_le_one (b _ m').1 (g ^ φ (N + 1) - g ^ φ N)
  rw [mul_sub, e', show φ (N + 1) = φ N + (j + 1) from hj, pow_add, ← mul_assoc, e', one_mul] at this
  rw [dist_eq_norm]
  simpa only [Function.comp, show φ (N + 1) = φ N + (j + 1) from hj, pow_add] using this

theorem exists_finite_valuation_conditions (b : Control G) (A : Set 𝔸) (hA : ∀ g ∈ G, ∀ x ∈ A, g * x ∈ A)
    (hT : ∀ (X : 𝔸) (t : ℕ → ℚ_[l]) (a : ℕ → 𝔸), (∀ i, t i ≠ 0 ∧ 1 + t i • a i ∈ A) → Tendsto t atTop (𝓝 0) →
      Tendsto a atTop (𝓝 X) → IsTangentAtOne l G X) :
    ∃ ε > 0, ∀ x ∈ A, ‖x - 1‖ ≤ ε → ∀ ε' > 0, ∃ g ∈ G, ‖g - x‖ < ε' := by
  have p0 := hrZeroCond (l := l)
  have hEventually : ∀ᶠ k : ℕ in atTop, ∀ a, ‖a‖ ≤ 1 → 1 + (l : ℚ_[l]) ^ k • a ∈ A →
      ∃ a', 1 + (l : ℚ_[l]) ^ k • a' ∈ G ∧ ‖a' - a‖ ≤ ‖(l : ℚ_[l])‖ := by
    by_contra hn
    obtain ⟨φ, hPhiStrictMono, hφ⟩ := extraction_of_frequently_atTop (not_eventually.1 hn)
    push Not at hφ
    choose a a1 a2 a3 using hφ
    obtain ⟨X, -, ψ, hPsiStrictMono, t⟩ := (isCompact_closedBall (0 : 𝔸) 1).tendsto_subseq fun k => mem_closedBall_zero_iff.2 (a1 k)
    have tt := (hPhiStrictMono.comp hPsiStrictMono).tendsto_atTop
    have hX := hT X (fun i => (l : ℚ_[l]) ^ φ (ψ i)) (a ∘ ψ) (fun i => ⟨pow_ne_zero _ relativeMass, a2 _⟩) (tendsto_pow_prime_zero.comp tt) t
    obtain ⟨i, ⟨a', m, d⟩, d'⟩ := ((tt.eventually (hX _ p0)).and (Metric.tendsto_nhds.1 t _ p0)).exists
    rw [dist_comm, dist_eq_norm] at d'
    have := norm_add_le_max (a' - X) (X - a (ψ i))
    rw [sub_add_sub_cancel] at this
    exact absurd (a3 _ a' m) (not_lt.2 (this.trans (max_le d.le d'.le)))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hEventually
  refine ⟨‖(l : ℚ_[l])‖ ^ N, by positivity, fun x hx d ε' e' => ?_⟩
  have hApprox : ∀ k, N ≤ k → ∃ g ∈ G, ‖g - x‖ ≤ ‖(l : ℚ_[l])‖ ^ k := fun k hk => by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨1, G.one_mem, by rwa [norm_sub_rev]⟩
    | succ k hk ih =>
      obtain ⟨g, m, dg⟩ := ih
      obtain ⟨n1, g', m', e1, e2⟩ := b g m
      have hRescale : 1 + (l : ℚ_[l]) ^ k • (((l : ℚ_[l]) ^ k)⁻¹ • (g' * x - 1)) = g' * x := by
        rw [smul_inv_smul₀ (pow_ne_zero _ relativeMass), add_sub_cancel]
      obtain ⟨a', haMem16, hAEq⟩ := hN k hk (((l : ℚ_[l]) ^ k)⁻¹ • (g' * x - 1)) (by
        rw [norm_smul, norm_inv, norm_pow, inv_mul_le_iff₀ (by positivity), mul_one, ← e2, ← mul_sub]
        exact (norm_mul_le_of_norm_le_one (b _ m').1 _).trans (by rwa [norm_sub_rev])) (by rw [hRescale]; exact hA _ m' _ hx)
      refine ⟨_, G.mul_mem m haMem16, ?_⟩
      have ex : g * (1 + (l : ℚ_[l]) ^ k • a') - x = g * ((l : ℚ_[l]) ^ k • (a' - ((l : ℚ_[l]) ^ k)⁻¹ • (g' * x - 1))) := by
        rw [smul_sub, smul_inv_smul₀ (pow_ne_zero _ relativeMass), mul_sub, mul_sub, ← mul_assoc, e1, mul_add, one_mul]
        abel
      rw [ex]
      refine (norm_mul_le_of_norm_le_one n1 _).trans ?_
      rw [norm_smul, norm_pow, pow_succ]
      exact mul_le_mul_of_nonneg_left hAEq (by positivity)
  obtain ⟨k, h1, h2⟩ := ((eventually_norm_pow_mul_lt (l := l) 1 e').and (eventually_ge_atTop N)).exists
  obtain ⟨g, m, dg⟩ := hApprox k h2
  exact ⟨g, m, dg.trans_lt (by rwa [mul_one] at h1)⟩

end PureShimura2.E.TorsionApproximation

namespace PureShimura2.E.TorsionApproximation
variable {l : ℕ} [Fact l.Prime] {n : ℕ}
section
open scoped Matrix.Norms.Elementwise
theorem matrix_norm_mul_le (A B : Matrix (Fin n) (Fin n) ℚ_[l]) : ‖A * B‖ ≤ ‖A‖ * ‖B‖ :=
  (Matrix.norm_le_iff (by positivity)).2 fun i j => by
    rw [Matrix.mul_apply]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun k _ => ?_
    rw [norm_mul]
    exact mul_le_mul (Matrix.norm_entry_le_entrywise_sup_norm A) (Matrix.norm_entry_le_entrywise_sup_norm B) (norm_nonneg _)
      (norm_nonneg _)
end
scoped instance padicMatrixNormedRing : NormedRing (Matrix (Fin n) (Fin n) ℚ_[l]) :=
  { Matrix.normedAddCommGroup, Matrix.instRing with norm_mul_le := matrix_norm_mul_le }
scoped instance padicMatrixNormedAlgebra : NormedAlgebra ℚ_[l] (Matrix (Fin n) (Fin n) ℚ_[l]) := { Matrix.normedSpace, Matrix.instAlgebra with }
scoped instance instIsUltrametricDistMatrix : IsUltrametricDist (Matrix (Fin n) (Fin n) ℚ_[l]) := inferInstanceAs (IsUltrametricDist (Fin n → Fin n → ℚ_[l]))
scoped instance instProperSpaceMatrix : ProperSpace (Matrix (Fin n) (Fin n) ℚ_[l]) := inferInstanceAs (ProperSpace (Fin n → Fin n → ℚ_[l]))
theorem matrix_norm_le_iff {A : Matrix (Fin n) (Fin n) ℚ_[l]} {r : ℝ} (h : 0 ≤ r) : ‖A‖ ≤ r ↔ ∀ i j, ‖A i j‖ ≤ r := Matrix.norm_le_iff h
theorem norm_lt_iff_entries {A : Matrix (Fin n) (Fin n) ℚ_[l]} {r : ℝ} (h : 0 < r) : ‖A‖ < r ↔ ∀ i j, ‖A i j‖ < r := Matrix.norm_lt_iff h
end PureShimura2.E.TorsionApproximation
