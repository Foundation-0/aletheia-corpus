import PCurvature.ConjugateConnections.Relations.FrameBasis

namespace PCurvatureTheory.Conjugate.Relations
open Polynomial Matrix Filter Real NumberField Hull
open scoped PowerSeries

variable {F μ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ] {T : Sol ℂ μ} {e : F →+* ℂ} {d t w : ℕ}

theorem exists_mul_eq_mul_diagonal {α : Type} [Nonempty α] {P : ℕ → ℕ → α → Prop} (h : ∀ L, ∀ᶠ N in atTop, ∃ x, P L N x) :
    ∃ x : ℕ → α, ∀ L, ∀ᶠ N in large id, ∃ L' ≥ L, P L' N (x N) := by
  classical
  refine ⟨fun N => Classical.epsilon (P (Nat.findGreatest (fun L => ∃ x, P L N x) N) N), fun L => ?_⟩
  filter_upwards [(h L).comap id, large_ge id L] with N h hN
  exact ⟨_, Nat.le_findGreatest hN h, Classical.epsilon_spec (Nat.findGreatest_spec (P := fun L => ∃ x, P L N x) hN h)⟩

theorem exists_frames {q : ℂ[X]} (h : Framed e q T.y) (hq : q.eval 0 ≠ 0) (hT : q ∣ T.q) : ∃ d, ∀ᶠ w in atTop, ∃ v, Frame T e id d w v := by
  obtain ⟨d, h⟩ := h
  obtain ⟨r, hr⟩ := hT
  have h0 : q ≠ 0 := by rintro rfl; simp at hq
  have h1 (N : ℕ) : (q : ℂ⟦X⟧) ^ N * ((q : ℂ⟦X⟧) ^ N)⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [coeff_zero_eq_eval_zero, hq])
  refine ⟨d + q.natDegree + 1, h.mono fun w ⟨a, h⟩ => ?_⟩
  obtain ⟨x, hx⟩ := exists_mul_eq_mul_diagonal fun L => (h L).mono fun _ => Prod.exists'.2
  have hH j k : Poly id d fun N => (x N).2 j k := ⟨(hx 0).mono fun _ ⟨_, _, _, h, _⟩ => (h j k).1, a, (hx 0).mono fun _ ⟨_, _, _, h, _⟩ => (h j k).2⟩
  have ht j : Tiny id w fun N => PowerSeries.map e ((x N).1 j) - ((q : ℂ⟦X⟧) ^ N)⁻¹ * comb ((x N).2 j) T.y := fun b => by
    filter_upwards [hx ⌈-b⌉₊] with N ⟨L, hL, _, _, _, h⟩ k hk
    rw [map_sub]
    exact (h j k hk).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_right (neg_le.1 (Nat.ceil_le.1 hL)) N.cast_nonneg))
  refine ⟨fun N => (x N).1, fun j => ⟨(hx 0).mono fun _ ⟨_, _, h, _⟩ k _ => (h j k).1,
    fun σ => ⟨a, (hx 0).mono fun _ ⟨_, _, h, _⟩ k _ => (norm_embedding_le_house _ σ).trans (h j k).2⟩, _, ?_, ht j⟩,
    _, fun N => (x N).2, (Poly.pow h0).mono (by omega), .pow h0, fun j k => (hH j k).mono (by omega),
    .of_coeff (.det hH) ((hx 0).mono fun _ ⟨_, _, _, _, h, _⟩ => h), fun j => ((ht j).mul (Poly.pow h0).neg).congr fun N => ?_⟩
  · filter_upwards [eventually_all.2 fun k => (hH j k).deg] with N h
    refine Sol.level_mono (c := d * id N) (n := N) ⟨fun k => r ^ N * (x N).2 j k, fun k => ?_, ?_⟩ (by gcongr; omega) (by simp [add_mul])
    · exact (natDegree_mul_le_of_le (natDegree_pow_le_of_le N ((natDegree_le_of_dvd (Dvd.intro_left _ hr.symm) T.ne).trans T.deg_q)) (h k)).trans (by linarith)
    · rw [mul_comb, hr, Polynomial.coe_mul, Polynomial.coe_pow]
      linear_combination (r : ℂ⟦X⟧) ^ N * comb ((x N).2 j) T.y * h1 N
  · simp only [Polynomial.coe_neg, Polynomial.coe_pow, id]
    linear_combination comb ((x N).2 j) T.y * h1 N

theorem large_two : large (2 ^ · : ℕ → ℕ) = atTop :=
  comap_embedding_atTop (fun _ _ => Nat.pow_le_pow_iff_right one_lt_two) fun n => ⟨n, Nat.lt_two_pow_self.le⟩

theorem IntPoly.of_rec {B : ℕ → Matrix μ μ F[X]} (hB : ∀ j k, IntPoly (2 ^ ·) t (B · j k)) : ∀ᶠ i₀ in atTop, ∀ p : ℕ → μ → F[X],
    (∀ j, p i₀ j = 0 ∨ p i₀ j = 1) → (∀ i ≥ i₀, ∀ k, p (i + 1) k = ∑ j, p i j * B i j k) → ∀ j, IntPoly (2 ^ ·) t (p · j) := by
  obtain ⟨a, ha, h⟩ := ((eventually_ge_atTop 0).and (eventually_all.2 fun j : μ × μ => (hB j.1 j.2).low)).exists
  replace h := eventually_all.2 fun j : μ × μ => (hB j.1 j.2).deg.and (h j)
  rw [large_two] at h
  filter_upwards [eventually_forall_ge_atTop.2 h] with i₀ h p h0 hp j
  refine .of_low (a := Fintype.card μ + 2 * t + a) ?_
  rw [large_two]
  filter_upwards [eventually_ge_atTop i₀] with i hi
  induction i, hi using Nat.le_induction generalizing j with
  | base =>
    rcases h0 j with h0 | h0 <;> rw [h0]
    · simp [Low, isIntegral_zero, house, exp_nonneg]
    · refine ⟨by simp, fun k => ⟨one_mem (ints F) k, le_trans ?_ (one_le_exp (by positivity))⟩⟩
      by_cases hk : k = 0 <;> simp [coeff_one, hk, house]
  | succ i hi ih =>
    have hd l : (p i l * B i l j).natDegree ≤ t * 2 ^ (i + 1) := (natDegree_mul_le_of_le (ih l).1 (h i hi (l, j)).1).trans_eq (by ring)
    rw [hp i hi]
    refine ⟨natDegree_sum_le_of_forall_le _ _ fun l _ => hd l, fun k => ⟨(ints F).sum_mem (fun l _ =>
      (ints F).mul_mem (fun k => ((ih l).2 k).1) fun k => ((h i hi (l, j)).2 k).1) k, house_le fun σ => ?_⟩⟩
    simp only [← coeff_map, Polynomial.map_sum, Polynomial.map_mul]
    rw [finsetSum_coeff]
    refine (norm_sum_le_card fun l _ => poly_mul_le (n := t * 2 ^ (i + 1)) (by rw [← Polynomial.map_mul, natDegree_map]; exact hd l)
      (fun k => coeff_map σ k ▸ (norm_embedding_le_house _ σ).trans ((ih l).2 k).2)
      (fun k => coeff_map σ k ▸ (norm_embedding_le_house _ σ).trans ((h i hi (l, j)).2 k).2) k).trans ?_
    have : (Fintype.card μ : ℝ) ≤ exp (Fintype.card μ * 2 ^ i : ℕ) := by linarith [succ_le_exp (Nat.le_mul_of_pos_right (Fintype.card μ) i.two_pow_pos)]
    refine (mul_le_mul_of_nonneg_right this (exp_nonneg _)).trans_eq ?_
    rw [← exp_add]
    push_cast
    ring_nf

theorem exists_prod {M : Type} [Monoid M] (B : ℕ → M) (i₀ : ℕ) : ∃ P : ℕ → M, P i₀ = 1 ∧ ∀ i ≥ i₀, P (i + 1) = P i * B i :=
  ⟨Nat.rec 1 fun i P => if i₀ ≤ i then P * B i else 1, by cases i₀ <;> simp, fun i h => by simp [h]⟩

theorem converge {δ Δ : ℕ → F[X]} {u : ℕ → F⟦X⟧} {i₀ : ℕ} (h0 : Δ i₀ = 1) (hΔ : ∀ i ≥ i₀, Δ (i + 1) = Δ i * δ i)
    (hd : ∀ i ≥ i₀, Δ i ≠ 0 ∧ (Δ i).natDegree ≤ t * 2 ^ i) (h : ∀ i ≥ i₀, PowerSeries.X ^ ((2 * t + w) * 2 ^ i) ∣ (δ i : F⟦X⟧) * u i - u (i + 1)) :
    ∃ z, ∀ i ≥ i₀, PowerSeries.X ^ (w * 2 ^ i) ∣ (Δ i : F⟦X⟧) * z - u i := by
  have hle i : t * 2 ^ (i + 1) + w * 2 ^ i = (2 * t + w) * 2 ^ i := by ring
  have : ∀ i ≥ i₀, (Δ i : F⟦X⟧) ∣ u i := Nat.le_induction (by simp [h0]) fun i hi ih =>
    (dvd_sub_right (by rw [hΔ i hi, mul_comm, Polynomial.coe_mul]; exact mul_dvd_mul_left _ ih)).1 <|
      (coe_dvd (hd (i + 1) (by omega)).1 ((hd (i + 1) (by omega)).2.trans (Nat.le.intro (hle i)))).trans (h i hi)
  choose! z hz using this
  have h1 i (hi : i ≥ i₀) : ∀ j ≥ i, PowerSeries.X ^ (w * 2 ^ i) ∣ z i - z j := Nat.le_induction (by simp) fun j hj ih => by
    have hj' := le_trans hi hj
    rw [← sub_add_sub_cancel _ (z j)]
    refine ih.add ((pow_dvd_pow _ (by gcongr)).trans (cancel_dvd (hd (j + 1) (by omega)).1 (hd (j + 1) (by omega)).2 (hle j).le ?_))
    rw [mul_sub, ← hz _ (by omega), hΔ j hj', mul_comm (Δ j), Polynomial.coe_mul, mul_assoc, ← hz j hj']
    exact h j hj'
  refine ⟨.mk fun k => PowerSeries.coeff k (z (i₀ + k)), fun i hi => ?_⟩
  rw [hz i hi, ← mul_sub]
  refine .mul_left (dvd_sub_iff.2 fun k hk => ?_) _
  rw [PowerSeries.coeff_mk, dvd_sub_iff.1 (h1 i hi (i + k) (by omega)) k hk]
  exact dvd_sub_iff.1 (h1 _ (by omega) _ (by omega)) k <|
    ((Nat.le_add_left ..).trans_lt Nat.lt_two_pow_self).trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_lt_mul_right hk))

structure Tower (T : Sol ℂ μ) (e : F →+* ℂ) (d w : ℕ) (z : μ → F⟦X⟧) (Δ : ℕ → F[X]) : Prop where
  int : IntPoly (2 ^ ·) d Δ
  ne : ∀ᶠ i in atTop, Δ i ≠ 0
  frame : Frame T e (2 ^ ·) d w fun i j => (Δ i : F⟦X⟧) * z j

theorem exists_tower (hR : Rigid T.y) (h : ∀ᶠ w in atTop, ∃ v, Frame T e id d w v) : ∃ d, ∀ w, ∃ z Δ, Tower T e d w z Δ := by
  obtain ⟨t, ht⟩ := transition e hR (d * 2)
  refine ⟨t + d, fun w => ?_⟩
  obtain ⟨w', hw, ht, v, hv⟩ := ((eventually_ge_atTop (2 * t + w)).and (ht.and h)).exists
  have hv' : Frame T e (2 ^ · : ℕ → ℕ) d w' fun i => v (2 ^ i) := hv.reindex _
  obtain ⟨δ, B, hδ, hB, h⟩ := ht (hv'.mono (by omega) le_rfl) (hv.comp (s := 1) (φ := fun i => 2 ^ (i + 1)) fun i => pow_succ' 2 i)
  replace h := h.and hδ.deg
  rw [large_two] at h
  obtain ⟨i₀, h, h1, h2⟩ := ((eventually_forall_ge_atTop.2 h).and ((IntPoly.of_rec hB).and
    (IntPoly.of_rec (μ := Unit) (B := fun i _ _ => δ i) fun _ _ => hδ))).exists
  obtain ⟨P, hP0, hP⟩ := exists_prod B i₀
  obtain ⟨Δ, hΔ0, hΔ⟩ := exists_prod δ i₀
  have hd : ∀ i ≥ i₀, (P i).det ≠ 0 ∧ Δ i ≠ 0 ∧ (Δ i).natDegree ≤ t * 2 ^ i := Nat.le_induction (by simp [hP0, hΔ0]) fun i hi ih => by
    rw [hP i hi, hΔ i hi, det_mul]
    exact ⟨mul_ne_zero ih.1 (h i hi).1.1, mul_ne_zero ih.2.1 (h i hi).1.2.1, (natDegree_mul_le_of_le ih.2.2 (h i hi).2).trans_eq (by ring)⟩
  choose z hz using fun j => converge (w := w) (u := fun i => comb (P i j) (v (2 ^ i))) hΔ0 hΔ (fun i hi => (hd i hi).2) fun i hi => by
    have := dvd_comb (h i hi).1.2.2 (P i j)
    rw [← comb_comb] at this
    simp only [hP i hi]
    exact (pow_dvd_pow _ (by gcongr)).trans this
  refine ⟨z, Δ, (h2 (fun i _ => Δ i) (fun _ => .inr hΔ0) (by simpa using hΔ) ()).mono (by omega), eventually_atTop.2 ⟨i₀, fun i hi => (hd i hi).2.1⟩,
    ((hv'.mono le_rfl (by omega)).mul (B := P) (fun j => h1 (P · j) (fun k => ?_) fun i hi k => congrFun₂ (hP i hi) j k) ?_).of_dvd fun j => ?_⟩
  · by_cases hk : j = k <;> simp [hP0, hk]
  · exact large_two ▸ eventually_atTop.2 ⟨i₀, fun i hi => (hd i hi).1⟩
  · exact large_two ▸ eventually_atTop.2 ⟨i₀, hz j⟩

end PCurvatureTheory.Conjugate.Relations
