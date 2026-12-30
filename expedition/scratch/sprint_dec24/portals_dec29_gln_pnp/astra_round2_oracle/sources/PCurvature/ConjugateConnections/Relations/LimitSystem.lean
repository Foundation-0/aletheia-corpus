import PCurvature.ConjugateConnections.Relations.LimitOfFrames

namespace PCurvatureTheory.Conjugate.Relations
open Polynomial Matrix Filter Real NumberField Hull
open scoped PowerSeries

variable {F μ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ] {T : Sol ℂ μ} (e : F →+* ℂ)

theorem Tower.free (hR : Rigid T.y) (d t : ℕ) : ∀ᶠ w in atTop, ∀ ⦃z Δ⦄, Tower T e d (w + 1) z Δ → ∀ᶠ i in atTop, Free (t * 2 ^ i) (w * 2 ^ i) z := by
  filter_upwards [independent e hR d t] with w hw z Δ h
  rw [← large_two]
  exact (hw (h.frame.mono le_rfl w.le_succ)).mono fun i h b hd hb => h b hd (by rw [comb_mul]; exact hb.mul_left _)

theorem exact_relation {f z : μ → F⟦X⟧} {s w : ℕ} (hw : s < w) (h : ∀ᶠ i in atTop, Free (3 * s * 2 ^ i) (w * 2 ^ i) z ∧
    ∃ (q : F[X]) (A : Matrix μ μ F[X]), q ≠ 0 ∧ q.natDegree ≤ s * 2 ^ i ∧ (∀ j k, (A j k).natDegree ≤ s * 2 ^ i) ∧
      ∀ j, PowerSeries.X ^ (w * 2 ^ i) ∣ (q : F⟦X⟧) * f j - comb (A j) z) :
    ∃ (q : F[X]) (A : Matrix μ μ F[X]), q ≠ 0 ∧ ∀ j, q * f j = comb (A j) z := by
  obtain ⟨i₀, h⟩ := eventually_atTop.1 h
  choose! free q A h0 hq hA h using h
  refine ⟨q i₀, A i₀, h0 _ le_rfl, fun j => PowerSeries.ext fun k => ?_⟩
  let R i := (q i : F⟦X⟧) * f j - comb (A i j) z
  have : ∀ i ≥ i₀, (q i : F⟦X⟧) * R i₀ = q i₀ * R i := Nat.le_induction rfl fun i hi ih => by
    have hi' := Nat.le_succ_of_le hi
    have e : comb (fun k => q i * A (i + 1) j k - q (i + 1) * A i j k) z = q (i + 1) * R i - q i * R (i + 1) := by
      rw [sub_comb, mul_comb, mul_comb]; ring
    have := free i hi _ (fun k => (natDegree_sub_le_of_le (natDegree_mul_le_of_le (hq i hi) (hA (i + 1) hi' j k))
      (natDegree_mul_le_of_le (hq (i + 1) hi') (hA i hi j k))).trans (max_le (le_of_eq (by ring)) (le_of_eq (by ring)))) (by
        rw [e]
        exact ((h i hi j).mul_left _).sub (((pow_dvd_pow _ (by gcongr <;> omega)).trans (h (i + 1) hi' j)).mul_left _))
    rw [funext this, show comb (fun _ => 0) z = 0 by simp [comb]] at e
    exact mul_left_cancel₀ (a := (q i : F⟦X⟧)) (by simpa using h0 i hi) (by linear_combination (q (i + 1) : F⟦X⟧) * ih - (q i₀ : F⟦X⟧) * e)
  have hi := Nat.le_add_right i₀ k
  refine dvd_sub_iff.1 (cancel_dvd (k := 2 ^ (i₀ + k)) (W := w * 2 ^ (i₀ + k)) (h0 _ hi) (hq _ hi) (by rw [← Nat.succ_mul]; gcongr; exact hw) ?_) k
    ((Nat.le_add_left ..).trans_lt Nat.lt_two_pow_self)
  exact ((h _ hi j).mul_left _).trans (this _ hi).symm.dvd

theorem Tower.solves (hR : Rigid T.y) (d : ℕ) : ∀ᶠ w in atTop, ∀ ⦃z Δ⦄, Tower T e d (w + 1) z Δ → ∃ Z : Sol F μ, Z.y = z := by
  obtain ⟨t, ht⟩ := express e hR (d + 1)
  filter_upwards [ht, free e hR d (3 * (t + d)), eventually_gt_atTop (t + d)] with w ht free hw z Δ h
  obtain ⟨δ, B, hδ, hB, h1⟩ := ht (h.frame.mono d.le_succ w.le_succ) (fun i j => mix id 2 ((Δ i : F⟦X⟧) * z j)) fun j => (h.frame.near j).mix (small_id _)
  suffices _ from
    let ⟨q, A, hq, h⟩ := exact_relation (f := fun j => PowerSeries.derivative (z j)) hw ((free h).and this)
    ⟨⟨q, A, z, hq, h⟩, rfl⟩
  rw [← large_two]
  filter_upwards [h1, h.ne.filter_mono large_two.le, hδ.deg, h.int.deg, eventually_all.2 fun j => eventually_all.2 fun k => (hB j k).deg] with i h h0 hδ hΔ hB
  rw [add_mul]
  refine ⟨δ i * Δ i, fun j k => Δ i * B i j k - δ i * derivative (Δ i) * (1 : Matrix μ μ F[X]) j k, mul_ne_zero h.1 h0, natDegree_mul_le_of_le hδ hΔ,
    fun j k => (natDegree_sub_le ..).trans (max_le ((natDegree_mul_le_of_le hΔ (hB j k)).trans (by omega)) ?_), fun j => (h.2 j).trans (dvd_of_eq ?_)⟩
  · have := natDegree_mul_le_of_le hδ (((natDegree_derivative_le _).trans (Nat.sub_le ..)).trans hΔ)
    by_cases hk : j = k <;> simp [one_apply, hk, this]
  · simp only [sub_comb, mul_comb, comb_mul, one_comb, mix_id, Derivation.leibniz, PowerSeries.derivative_coe, smul_eq_mul, Polynomial.coe_mul]
    ring

theorem Tower.galochkin (hR : Rigid T.y) (d : ℕ) :
    ∀ᶠ w in atTop, ∀ ⦃Z : Sol F μ⦄ ⦃Δ⦄, Tower T e d (w + 1) Z.y Δ → Galochkin (Z.q.map e) (Z.A.map (Polynomial.map e)) := by
  obtain ⟨t, ht⟩ := express e hR (d + 1)
  filter_upwards [ht, free e hR d (t + d + 1)] with w ht free Z Δ h
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℕ → ℕ, (∀ n, Z.deg * n + n ≤ 2 ^ s n) ∧ ∀ n ≥ 1, 2 ^ s n ≤ 2 * (Z.deg + 1) * n :=
    ⟨fun n => Nat.log 2 (Z.deg * n + n) + 1, fun n => (Nat.lt_pow_succ_log_self one_lt_two _).le, fun n hn => by
      rw [pow_succ]; linarith [Nat.pow_log_le_self 2 (x := Z.deg * n + n) (by omega)]⟩
  have hn n : n ≤ 2 ^ s n := le_of_add_le_right (hs n)
  have top := tendsto_atTop_mono hn tendsto_id
  have top' : Tendsto s atTop atTop := (tendsto_comap_iff.2 top).mono_right large_two.le
  replace free := top'.eventually (free h)
  refine galochkin_of_relations e Z.ne (fun b hb => ?_) Z.eq (fun n => Δ (s n)) fun b => ?_
  · obtain ⟨n, h, hd⟩ := (free.and (eventually_all.2 fun j => top.eventually_ge_atTop (b j).natDegree)).exists
    exact funext (h b (fun j => (hd j).trans (by simp)) (by simp [comb, hb]))
  let I := {x : ℕ × (ℕ → ℕ) // ∀ j, x.2 j ≤ exp (b * x.1)}
  have hv := h.frame.reindex fun x : I => s x.1.1
  obtain ⟨δ, B, hδ, hB, h1⟩ := ht (hv.mono d.le_succ w.le_succ) (fun x j => mix x.1.2 x.1.1 ((Δ (s x.1.1) : F⟦X⟧) * Z.y j)) fun j =>
    (hv.near j).mix (b := |b|) (.of_forall fun x => ⟨hn _, fun j _ => (x.2 j).trans (exp_le_exp.2
      (mul_le_mul (le_abs_self b) (Nat.cast_le.2 (hn _)) (Nat.cast_nonneg _) (abs_nonneg b)))⟩)
  obtain ⟨C, hC, h2, h3⟩ := ((eventually_ge_atTop 0).and (hδ.low.and h.int.low)).exists
  refine ⟨C * (2 * (Z.deg + 1)), ?_⟩
  filter_upwards [free, eventually_ge_atTop 1, top'.eventually (h.ne.and ((h3.and h.int.deg).filter_mono large_two.ge)),
    top.eventually (eventually_comap.1 (h1.and (h2.and (hδ.deg.and (eventually_all.2 fun j => eventually_all.2 fun k => (hB j k).int.and (hB j k).deg)))))]
    with n free hn ⟨h0, h3, hΔ⟩ h
  have low {c : ℕ → F} (h : Low (exp (C * (2 ^ s n : ℕ))) c) : Low (exp (C * (2 * (Z.deg + 1)) * n)) c := fun k =>
    ⟨(h k).1, (h k).2.trans (by rw [mul_assoc]; gcongr; exact_mod_cast hs' n hn)⟩
  refine ⟨h0, low h3, fun a ha j => ?_⟩
  obtain ⟨h1, h2, hδ, hB⟩ := h ⟨(n, a), ha⟩ rfl
  generalize δ ⟨(n, a), ha⟩ = δ, B ⟨(n, a), ha⟩ = B at h1 h2 hδ hB
  dsimp only at h1 h2 hδ hB
  refine ⟨δ, fun k => Δ (s n) * B j k, h1.1, low h2, fun k => (ints F).mul_mem (fun l => (h3 l).1) (hB j k).1, ?_⟩
  have : Z.y j ∈ Z.level 0 0 := ⟨(1 : Matrix μ μ F[X]) j, fun k => by by_cases hk : j = k <;> simp [one_apply, hk], by simp [one_comb]⟩
  obtain ⟨c, hc, ec⟩ := Sol.mix_mem_level (Sol.mul_mem_level hΔ this) a n
  simp only [zero_add, add_zero] at hc ec
  have e : comb (fun k => δ * c k - Z.q ^ n * (Δ (s n) * B j k)) Z.y =
      (Z.q : F⟦X⟧) ^ n * (δ * mix a n ((Δ (s n) : F⟦X⟧) * Z.y j) - comb (fun k => Δ (s n) * B j k) Z.y) := by
    rw [sub_comb, mul_comb, mul_comb, ← ec, Polynomial.coe_pow]; ring
  have := free _ (fun k => (natDegree_sub_le_of_le (natDegree_mul_le_of_le hδ (hc k)) (natDegree_mul_le_of_le (natDegree_pow_le_of_le n Z.deg_q)
    (natDegree_mul_le_of_le hΔ (hB j k).2))).trans (max_le (by linarith [hs n]) (by linarith [hs n]))) (by
      rw [e, mul_comb, ← comb_mul]
      exact (h1.2 j).mul_left _)
  rw [funext this, show comb (fun _ => 0) Z.y = 0 by simp [comb]] at e
  exact sub_eq_zero.1 ((mul_eq_zero.1 e.symm).resolve_left (by simp [Z.ne]))

end PCurvatureTheory.Conjugate.Relations
