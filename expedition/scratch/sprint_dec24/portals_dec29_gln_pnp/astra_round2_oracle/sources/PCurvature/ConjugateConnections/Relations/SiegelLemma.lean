import PCurvature.ConjugateConnections.Frames.SmallIntegerVectors
import PCurvature.ConjugateConnections.Relations.BoundedCombinations
import Mathlib.Algebra.Polynomial.OfFn

namespace PCurvatureTheory.Conjugate.Relations
open Polynomial Matrix Filter Real Module NumberField Hull
open scoped PowerSeries

variable {F : Type} [Field F] [NumberField F]

variable (F) in
theorem siegel : ∃ c ≥ (1 : ℝ), ∀ (α β : Type) [Fintype α] [Fintype β] (u : Matrix α β F) (r : ℝ) (s : ℕ), 1 ≤ r → (∀ k, Low r (u k)) →
    u.rank < Fintype.card β → (s + 1) * u.rank ≤ s * Fintype.card β → ∃ b, b ≠ 0 ∧ u *ᵥ b = 0 ∧ Low (c * (c * Fintype.card β * r) ^ s) b := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ (α β : Type) [Fintype α] [Fintype β] (u : Matrix α β (𝓞 F)) (r : ℝ), u ≠ 0 → 0 < Fintype.card α →
      Fintype.card α < Fintype.card β → (∀ k j, house (algebraMap (𝓞 F) F (u k j)) ≤ r) → ∃ b : β → 𝓞 F, b ≠ 0 ∧ u *ᵥ b = 0 ∧
        ∀ j, house (b j).1 ≤ c * (c * Fintype.card β * r) ^ ((Fintype.card α : ℝ) / (Fintype.card β - Fintype.card α)) :=
    ⟨_, fun α β _ _ u r hu h0 h1 hr => house.exists_ne_zero_int_vec_house_le F u hu h0 h1 rfl hr rfl⟩
  obtain ⟨C, h1, hC⟩ := exists_ge_ge 1 |c|
  refine ⟨C, h1, fun α β _ _ u r s hr hu hlt hs => ?_⟩
  have hβ := pos_of_gt hlt
  have h2 : 1 ≤ C * Fintype.card β * r := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (mod_cast hβ)) hr
  obtain ⟨γ, f, hf, hsp, hli⟩ := exists_linearIndependent' F u.row
  have := Fintype.ofInjective f hf
  rw [rank_eq_finrank_span_row, ← hsp, finrank_span_eq_card hli] at hlt hs
  suffices ∃ b, b ≠ 0 ∧ (∀ k, u (f k) ⬝ᵥ b = 0) ∧ Low (C * (C * Fintype.card β * r) ^ s) b by
    obtain ⟨b, h0, h, hb⟩ := this
    have : Submodule.span F (Set.range u.row) ≤ LinearMap.ker ((dotProductBilin F F).flip b) :=
      hsp ▸ Submodule.span_le.2 (Set.range_subset_iff.2 h)
    exact ⟨b, h0, funext fun k => this (Submodule.subset_span ⟨k, rfl⟩), hb⟩
  rcases isEmpty_or_nonempty γ with h | h
  · have := Fintype.card_pos_iff.1 hβ
    exact ⟨1, one_ne_zero, h.elim, fun _ => ⟨isIntegral_one, by simpa [house] using one_le_mul_of_one_le_of_one_le h1 (one_le_pow₀ h2)⟩⟩
  obtain ⟨b, h0, hb, hle⟩ := hc γ β (.of fun k j => ⟨u (f k) j, (hu _ j).1⟩) r
    (fun e => hli.ne_zero h.some (funext fun j => congrArg (algebraMap (𝓞 F) F) (congrFun₂ e h.some j))) Fintype.card_pos hlt fun k j => (hu _ j).2
  refine ⟨fun j => b j, by simpa [funext_iff] using h0, fun k => ?_, fun j => ⟨(b j).2, (hle j).trans ((le_abs_self _).trans ?_)⟩⟩
  · exact ((algebraMap (𝓞 F) F).map_dotProduct _ b).symm.trans (congrArg (algebraMap (𝓞 F) F) (congrFun hb k))
  · rw [abs_mul]
    gcongr
    refine (abs_rpow_le_abs_rpow ..).trans ?_
    have : (0 : ℝ) < Fintype.card β - Fintype.card γ := sub_pos.2 (mod_cast hlt)
    rw [abs_mul, abs_mul, Nat.abs_cast, abs_of_nonneg (zero_le_one.trans hr), ← rpow_natCast]
    refine le_trans (by gcongr) (rpow_le_rpow_of_exponent_le h2 ((div_le_iff₀ (b := (Fintype.card γ : ℝ)) this).2 ?_))
    rify at hs
    linarith

theorem exists_relation (e : F →+* ℂ) (κ : Type) [Fintype κ] (w t : ℕ) {a : ℝ} (ha : 0 ≤ a) : ∃ L C : ℝ, ∀ᶠ N : ℕ in atTop,
    ∀ (u : κ → F⟦X⟧) (f : κ → ℂ⟦X⟧) (V : Submodule ℂ ℂ⟦X⟧), Module.Finite ℂ V → finrank ℂ V + 2 * N ≤ Fintype.card κ * (t * N) →
      (∀ j, ∀ s < t * N, PowerSeries.X ^ s * f j ∈ V) →
      (∀ j, ∀ k < w * N, (IsIntegral ℤ (PowerSeries.coeff k (u j)) ∧ house (PowerSeries.coeff k (u j)) ≤ exp (a * N)) ∧
        ‖e (PowerSeries.coeff k (u j)) - PowerSeries.coeff k (f j)‖ ≤ exp (L * N)) →
      ∃ b : κ → F[X], b ≠ 0 ∧ PowerSeries.X ^ (w * N) ∣ comb b u ∧ ∀ j, (b j).natDegree ≤ t * N ∧ Low (exp (C * N)) fun k => (b j).coeff k := by
  classical
  obtain ⟨c, h1, hc⟩ := siegel F
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card κ * t = n := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ := (rank_le e a w (ε := (n + 1)⁻¹) (by positivity)).exists
  obtain ⟨C, hC⟩ := (show Expo fun N => c * (c * (n * N) * exp (a * N)) ^ n by expo).le.exists
  refine ⟨-L, C, ?_⟩
  filter_upwards [hL, eventually_ge_atTop 1] with N hL hN u f V _ hV hf hu
  let M : Matrix (Fin (w * N)) (κ × Fin (t * N)) F := .of fun k j => PowerSeries.coeff k (PowerSeries.X ^ (j.2 : ℕ) * u j.1)
  have hM k j : (IsIntegral ℤ (M k j) ∧ house (M k j) ≤ exp (a * N)) ∧
      ‖e (M k j) - PowerSeries.coeff k (PowerSeries.X ^ (j.2 : ℕ) * f j.1)‖ ≤ exp (-L * N) := by
    simp only [M, of_apply, PowerSeries.coeff_X_pow_mul']
    split_ifs
    · exact hu _ _ (by omega)
    · simp [isIntegral_zero, house, exp_nonneg]
  let cut : ℂ⟦X⟧ →ₗ[ℂ] Fin (w * N) → ℂ := .pi fun k => PowerSeries.coeff k
  have hcard : Fintype.card (κ × Fin (t * N)) = n * N := by simp [← hn, mul_assoc]
  rw [← mul_assoc, hn] at hV
  have hr : M.rank ≤ finrank ℂ V + N := by
    have h := hL (Fin (w * N)) (by simp) (.range M.col) (V.map cut) <| Set.forall_mem_range.2 fun j =>
      ⟨fun k => (hM k j).1, _, ⟨_, hf j.1 j.2 j.2.2, rfl⟩, fun k => (hM k j).2⟩
    grw [← rank_eq_finrank_span_cols, Submodule.finrank_map_le] at h
    have : (n + 1 : ℝ)⁻¹ * finrank ℂ V ≤ N := (inv_mul_le_iff₀ (by positivity)).2 (by norm_cast; linarith)
    rify
    linarith
  obtain ⟨b, h0, hb, hle⟩ := hc _ _ M (exp (a * N)) n (one_le_exp (by positivity)) (fun k j => (hM k j).1) (by omega) (by rw [hcard]; nlinarith)
  refine ⟨fun j => ofFn (t * N) fun s => b (j, s), fun h => h0 (funext fun j => ?_), PowerSeries.X_pow_dvd_iff.2 fun k hk => ?_, fun j =>
    ⟨natDegree_le_iff_coeff_eq_zero.2 fun k hk => ofFn_coeff_eq_zero_of_ge _ hk.le, fun k => ?_⟩⟩
  · simpa using congrArg (fun p : F[X] => p.coeff j.2) (congrFun h j.1)
  · refine Eq.trans ?_ (congrFun hb ⟨k, hk⟩)
    simp only [comb, ofFn_eq_sum_monomial, coe_sum, ← C_mul_X_pow_eq_monomial, Finset.sum_mul, map_sum, mulVec, dotProduct, Fintype.sum_prod_type,
      Polynomial.coe_mul, coe_C, mul_assoc, PowerSeries.coeff_C_mul, Polynomial.coe_pow, coe_X, M, of_apply, mul_comm (b _)]
  · rcases lt_or_ge k (t * N) with hk | hk
    · simp only [ofFn_coeff_eq_val_of_lt _ hk]
      exact ⟨(hle _).1, (hle _).2.trans (by simpa only [hcard, Nat.cast_mul] using hC N hN)⟩
    · simp [ofFn_coeff_eq_zero_of_ge _ hk, isIntegral_zero, house, exp_nonneg]

end PCurvatureTheory.Conjugate.Relations
