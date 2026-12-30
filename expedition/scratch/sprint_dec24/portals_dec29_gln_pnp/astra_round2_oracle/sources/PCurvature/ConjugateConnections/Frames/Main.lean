import PCurvature.ConjugateConnections.Frames.ExchangeLemma
import PCurvature.ConjugateConnections.Frames.SmallIntegerVectors

namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real Module
open scoped PowerSeries
open Fintype (card)

variable {F μ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ] {e : F →+* ℂ} {q : ℂ[X]} {y : μ → ℂ⟦X⟧}

namespace Frames

theorem Thin.exists_subspace {D W : ℕ} {t A B : ℝ} {S : Set (μ → ℂ[X])} (h : Thin D t S) {u : ℂ⟦X⟧} (hu : upTo W u ≤ A) (hy : ∀ j, upTo W (y j) ≤ B) :
    ∃ E : Submodule ℂ (Fin W → ℂ), finrank ℂ E ≤ (card μ - 1) * (D + 1) ∧
      ∀ h ∈ S, ∃ z ∈ E, ∀ k : Fin W, ‖PowerSeries.coeff k (u * ∑ i, (h i : ℂ⟦X⟧) * y i) - z k‖ ≤ A * B * t := by
  obtain ⟨j, b, near⟩ := h
  let T : (μ → ℂ[X]) →ₗ[ℂ] Fin W → ℂ :=
    { toFun h k := PowerSeries.coeff k (u * ∑ i, (h i : ℂ⟦X⟧) * y i)
      map_add' _ _ := by ext; simp [add_mul, mul_add, Finset.sum_add_distrib]
      map_smul' _ _ := by ext; simp [← Finset.smul_sum] }
  refine ⟨(Submodule.span ℂ (Set.range b)).map T, ?_, fun h hh => ?_⟩
  · rw [Submodule.map_span, ← Set.range_comp]
    exact (finrank_range_le_card _).trans (by simp)
  obtain ⟨g, hg, mem⟩ := near h hh
  refine ⟨_, Submodule.mem_map_of_mem mem, fun k => ?_⟩
  have : T (Pi.single j g) k = PowerSeries.coeff k (u * y j * (g : ℂ⟦X⟧)) := by
    dsimp only [T, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_eq_single j fun i hi => by simp [hi], Pi.single_eq_same, mul_assoc, mul_comm (y j)]
  change ‖T h k - _‖ ≤ _
  rw [map_sub, Pi.sub_apply, sub_sub_cancel, this]
  exact (coeff_le_upTo _ k.2).trans (Semi.mul_le _ (Semi.mul_le _ hu (hy j)) ((upTo_coe_le _ _).trans hg))

omit [DecidableEq μ] in
theorem row_le (hq : q.eval 0 ≠ 0) (hR : Rigid y) : ∀ᶠ w : ℕ in atTop, ∀ a : ℝ, ∀ᶠ a' : ℝ in atTop, ∀ N ≥ 1, ∀ n ≤ N, ∀ h : μ → ℂ[X],
    (∀ i, (h i).natDegree ≤ 2 * N) → (∀ k < w * N, ‖PowerSeries.coeff k (((q : ℂ⟦X⟧) ^ n)⁻¹ * ∑ i, (h i : ℂ⟦X⟧) * y i)‖ ≤ exp (a * N) + 1) →
      ∀ i, Size ((q.natDegree + 2) * N) (exp (a' * N)) (q ^ (N - n) * h i) := by
  obtain ⟨w₀, C, hR⟩ := hR
  filter_upwards [eventually_ge_atTop (w₀ * 2)] with w hw a
  have : Expo fun N => (l1 q + 1) ^ N * ((↑(2 * N) + 1) * (exp (C * 2 * N) * ((l1 q + 1) ^ N * (↑(w * N) * (exp (a * N) + 1))))) := by expo
  filter_upwards [this.le] with a' ha' N hN n hn h deg le i
  have pow {n} (hn : n ≤ N) : l1 (q ^ n) ≤ (l1 q + 1) ^ N := (l1.pow_le (lt_add_one _).le n).trans (pow_le_pow_right₀ (by simp) hn)
  have := Semi.mul_le _ ((upTo_coe_le _ _).trans (pow hn)) (upTo_le le)
  rw [← mul_assoc, Polynomial.coe_pow, PowerSeries.mul_inv_cancel _ (by simp [coeff_zero_eq_eval_zero, hq]), one_mul] at this
  have := hR (2 * N) (by omega) h _ ((Semi.nonneg _ _).trans this) deg
    (.of_upTo (by rw [sub_zero]; exact (upTo_mono (by grw [← mul_assoc, hw]) _).trans this)) i
  refine .of_l1 ?_ ((l1.mul_le (pow (N.sub_le n)) (Size.l1_le ⟨deg i, by simpa [mul_assoc] using this⟩)).trans (ha' N hN))
  grw [natDegree_mul_le, natDegree_pow, deg, Nat.sub_le]; linarith

theorem le_det (hq : q ≠ 0) (d : ℕ) (L : ℝ) : ∀ᶠ a : ℝ in atTop, ∀ N ≥ 1, ∀ n ≤ N, ∀ H : Matrix μ μ ℂ[X], (∀ i j, (q ^ n * H i j).natDegree ≤ d * N) →
    exp (-L * N) ^ card μ ≤ H.det.mahlerMeasure → ∃ k, exp (-a * N) ≤ ‖(q ^ n • H).det.coeff k‖ := by
  have : Expo fun N => ↑(card μ * (d * N)) + 1 := by expo
  filter_upwards [this.absorb (card μ * (|log q.mahlerMeasure| + L))] with a ha N hN n hn H deg le
  refine exists_le_coeff (degree_det_le (M := q ^ n • H) deg) ((ha N hN).trans ?_)
  have (k : ℕ) : (q ^ k).mahlerMeasure = exp (log q.mahlerMeasure) ^ k := by
    rw [exp_log (mahlerMeasure_pos_of_ne_zero hq)]
    induction k <;> simp [pow_succ, mahlerMeasure_mul, *]
  grw [← mahler_le_l1, det_smul, mahlerMeasure_mul, ← pow_mul, this, ← le, ← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp]
  have : -log q.mahlerMeasure * n * card μ ≤ |log q.mahlerMeasure| * N * card μ := by grw [neg_le_abs, hn]
  push_cast; linarith

end Frames

open Frames in
theorem Approximable.framed (h : Approximable e q y) (hq : q.eval 0 ≠ 0) (hR : Rigid y)
    (hy : ∃ C : ℝ, ∀ i n, ‖PowerSeries.coeff n (y i)‖ ≤ C ^ n) : Framed e q y := by
  obtain ⟨⟨Y, hy⟩, Q, Q1, hQ⟩ := And.intro hy (exists_upTo_inv_pow_le q)
  have : ∀ᶠ η : ℝ in 𝓝 0, (1 + η) * (card μ - 1) * (1 + 2 * η) < card μ - η := ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) (by simp)
  obtain ⟨η, η0, hη, η1⟩ := (this.and (eventually_le_nhds one_pos)).exists_gt
  refine ⟨q.natDegree + 2, ?_⟩
  filter_upwards [h η η0, row_le hq hR] with w ⟨a, h⟩ row
  obtain ⟨L₀, rank⟩ := (rank_le e a w η0).exists
  obtain ⟨L₁, h₁⟩ := (Expo.absorb (f := fun N => 1 + Q ^ (w * N + N) * (|Y| + 2) ^ (w * N)) (by expo) L₀).exists
  obtain ⟨L₂, h₂⟩ := (Expo.absorb (f := fun N => (↑(2 * N) + 1) * 2 ^ (2 * N) * 2 ^ (card μ * (2 * N))) (by expo) L₁).exists
  obtain ⟨a', ha, row, det⟩ :=
    ((eventually_ge_atTop a).and ((row a).and (le_det (μ := μ) (q := q) (fun h => by simp [h] at hq) (q.natDegree + 2) L₂))).exists
  refine ⟨a', fun L => ?_⟩
  obtain ⟨L', hL, hL₁, L0⟩ : ∃ L', L ≤ L' ∧ L₁ ≤ L' ∧ 0 ≤ L' := ⟨max L (max L₁ 0), by simp⟩
  filter_upwards [h L', rank, eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 / η)] with N ⟨n, hn, many⟩ rank hN big
  let Fits (v : Fin (w * N) → F) (h : μ → ℂ[X]) := (∀ i, (h i).natDegree ≤ (1 + η) * N) ∧
    ∀ k, ‖e (v k) - PowerSeries.coeff k (((q : ℂ⟦X⟧) ^ n)⁻¹ * ∑ i, (h i : ℂ⟦X⟧) * y i)‖ ≤ exp (-L' * N)
  have hD : ⌊(1 + η) * N⌋₊ ≤ 2 * N := Nat.floor_le_of_le (by grw [η1]; norm_num)
  have thick : ¬Thin ⌊(1 + η) * N⌋₊ (exp (-L₁ * N)) {h | ∃ v, Hull.Low (exp (a * N)) v ∧ Fits v h} := fun thin => by
    obtain ⟨E, dim, near⟩ := thin.exists_subspace (hQ (w * N) n) fun j => upTo_le_pow (hy j) _
    have few := many.trans <| rank _ (by simp) _ E fun v ⟨low, h, fit⟩ => ⟨low, (near h ⟨v, low, fit⟩).imp fun z hz => ⟨hz.1, fun k => by
      refine ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (fit.2 k) (hz.2 k))).trans (le_trans ?_ (h₁ N hN))
      grw [← hL₁, pow_le_pow_right₀ Q1 (Nat.add_le_add_left hn _), one_add_mul]⟩⟩
    have m1 : 1 ≤ card μ := Fintype.card_pos_iff.2 thin.nonempty
    have : (⌊(1 + η) * N⌋₊ + 1 : ℕ) ≤ (1 + 2 * η) * N := by
      push_cast; linarith [Nat.floor_le (by positivity : 0 ≤ (1 + η) * N), (div_le_iff₀ η0).1 big]
    grw [dim, Nat.cast_mul, this, Nat.cast_sub m1, Nat.cast_one] at few
    linarith [mul_lt_mul_of_pos_right hη (by positivity : (0 : ℝ) < N)]
  obtain ⟨H, hH, le⟩ := exchange (by exact fun h ⟨_, _, deg, _⟩ i => Nat.le_floor (deg i)) (exp_pos (-L₂ * N))
    (le_trans (by gcongr <;> norm_num) (h₂ N hN)) thick .univ
  simp only [Finset.mem_univ, ite_true] at hH
  choose v low deg close using hH
  have size (i) := row N hN n hn (H i) (fun j => (Nat.le_floor (deg i j)).trans hD) fun k hk =>
    (norm_le_insert (e (v i ⟨k, hk⟩)) _).trans <| add_le_add ((NumberField.norm_embedding_le_house _ e).trans (low i _).2)
      ((close i ⟨k, hk⟩).trans (by grw [← L0]; simp))
  refine ⟨fun i => .mk fun k => if h : k < w * N then v i ⟨k, h⟩ else 0, q ^ (N - n) • H, fun i k => ?_, size,
    det N hN _ (N.sub_le n) H (fun i j => (size i j).1) le, fun i k hk => ?_⟩
  · simp only [PowerSeries.coeff_mk]
    split_ifs
    exacts [⟨(low i _).1, by grw [(low i _).2, ha]⟩, ⟨isIntegral_zero, by simp [NumberField.house, exp_nonneg]⟩]
  have : ((q : ℂ⟦X⟧) ^ N)⁻¹ * (q : ℂ⟦X⟧) ^ (N - n) = ((q : ℂ⟦X⟧) ^ n)⁻¹ := by
    rw [← pow_sub_mul_pow _ hn, PowerSeries.mul_inv_rev, mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [coeff_zero_eq_eval_zero, hq]), mul_one]
  simp only [Matrix.smul_apply, smul_eq_mul, Polynomial.coe_mul, Polynomial.coe_pow, mul_assoc, ← Finset.mul_sum]
  grw [← mul_assoc, this, hL]
  simpa [hk] using close i ⟨k, hk⟩

end PCurvatureTheory.Conjugate
