import PCurvature.ConjugateConnections.Relations.SizeBounds
import PCurvature.ConjugateConnections.Relations.BoundedCombinations

namespace PCurvatureTheory.Conjugate.Relations
open Polynomial Matrix Filter Real NumberField Hull
open scoped PowerSeries

variable {F ι ι' μ κ : Type} [Field F] [NumberField F] [Fintype μ] [DecidableEq μ] {T : Sol ℂ μ} {e : F →+* ℂ} {N : ι → ℕ} {N' : ι' → ℕ} {φ : ι' → ι}
  {w w' d d' s : ℕ} {p q : ι → F[X]} {u u' : ι → F⟦X⟧} {v v' : ι → μ → F⟦X⟧} {B : ι → Matrix μ μ F[X]}

variable (F) in
def ints : Subring F[X] where
  carrier := {p | ∀ k, IsIntegral ℤ (p.coeff k)}
  zero_mem' := by simp [isIntegral_zero]
  one_mem' k := by rw [coeff_one]; split_ifs; exacts [isIntegral_one, isIntegral_zero]
  add_mem' hp hq k := by simpa using (hp k).add (hq k)
  neg_mem' hp k := by rw [coeff_neg]; exact (hp k).neg
  mul_mem' hp hq k := by rw [coeff_mul]; exact .sum _ fun _ _ => (hp _).mul (hq _)

theorem house_le {x : F} {r : ℝ} (h : ∀ σ : F →+* ℂ, ‖σ x‖ ≤ r) : house x ≤ r := (canonicalEmbedding.norm_le_iff x r).2 h

structure IntPoly (N : ι → ℕ) (d : ℕ) (p : ι → F[X]) : Prop where
  int : ∀ᶠ i in large N, p i ∈ ints F
  poly : ∀ σ : F →+* ℂ, Poly N d fun i => (p i).map σ

namespace IntPoly

theorem deg (h : IntPoly N d p) : ∀ᶠ i in large N, (p i).natDegree ≤ d * N i := by simpa using (h.poly (Classical.arbitrary _)).deg

theorem low (h : IntPoly N d p) : ∀ᶠ a in atTop, ∀ᶠ i in large N, Low (exp (a * N i)) fun k => (p i).coeff k := by
  filter_upwards [eventually_all.2 fun σ => (h.poly σ).eventually] with a ha
  filter_upwards [h.int, eventually_all.2 ha] with i hi ha k using ⟨hi k, house_le fun σ => by simpa using (ha σ).2 k⟩

theorem of_low {a : ℝ} (h : ∀ᶠ i in large N, (p i).natDegree ≤ d * N i ∧ Low (exp (a * N i)) fun k => (p i).coeff k) : IntPoly N d p :=
  ⟨h.mono fun _ h k => (h.2 k).1, fun σ => ⟨h.mono fun _ h => by simpa using h.1,
    a, h.mono fun _ h k => by simpa using (norm_embedding_le_house _ σ).trans (h.2 k).2⟩⟩

theorem mono (h : IntPoly N d p) (hd : d ≤ d') : IntPoly N d' p := ⟨h.int, fun σ => (h.poly σ).mono hd⟩

theorem neg (h : IntPoly N d p) : IntPoly N d fun i => -p i := ⟨by simpa using h.int, fun σ => by simpa using (h.poly σ).neg⟩

theorem mul (hp : IntPoly N d p) (hq : IntPoly N d' q) : IntPoly N (d + d') fun i => p i * q i :=
  ⟨(hp.int.and hq.int).mono fun _ h => mul_mem h.1 h.2, fun σ => by simpa using (hp.poly σ).mul (hq.poly σ)⟩

theorem prod {p : μ → ι → F[X]} (h : ∀ j, IntPoly N d (p j)) (t : Finset μ) : IntPoly N (Fintype.card μ * d) fun i => ∏ j ∈ t, p j i :=
  ⟨(eventually_all.2 fun j => (h j).int).mono fun _ h => prod_mem fun j _ => h j, fun σ => by
    simpa [Polynomial.map_prod] using (Poly.prod (fun j => (h j).poly σ) t).mono (Nat.mul_le_mul_right d t.card_le_univ)⟩

theorem det (h : ∀ j k, IntPoly N d (B · j k)) : IntPoly N (Fintype.card μ * d) fun i => (B i).det := by
  refine ⟨?_, fun σ => ?_⟩
  · filter_upwards [eventually_all.2 fun j => eventually_all.2 fun k => (h j k).int] with i h
    rw [det_apply']
    exact sum_mem fun _ _ => mul_mem (intCast_mem ..) (prod_mem fun _ _ => h _ _)
  · convert Poly.det (P := fun i => (B i).map (Polynomial.map σ)) fun j k => (h j k).poly σ using 2
    exact (mapRingHom σ).map_det _

theorem big (h : IntPoly N d p) (h0 : ∀ᶠ i in large N, p i ≠ 0) (e : F →+* ℂ) : Big N fun i => (p i).map e := by
  obtain ⟨a, ha⟩ := h.low.exists
  refine ⟨-((Module.finrank ℚ F - 1 : ℕ) * a), ?_⟩
  filter_upwards [ha, h0] with i ha h0
  refine le_trans ?_ (leadingCoeff_le_mahlerMeasure _)
  obtain ⟨hi, ha⟩ : IsIntegral ℤ (p i).leadingCoeff ∧ house (p i).leadingCoeff ≤ _ := ha _
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 (Algebra.isIntegral_norm ℚ hi)
  have : 1 ≤ ‖Algebra.norm ℚ (p i).leadingCoeff‖ := by
    rw [← hn, eq_intCast, Int.norm_cast_rat, Int.norm_eq_abs]
    exact_mod_cast Int.one_le_abs (by rintro rfl; simp [eq_comm (a := (0 : ℚ)), h0] at hn)
  rw [leadingCoeff_map, neg_mul, mul_assoc, exp_neg, exp_nat_mul, inv_le_iff_one_le_mul₀ (by positivity)]
  exact this.trans ((norm_norm_le_norm_mul_house_pow _ e).trans (by gcongr; exact house_nonneg _))

theorem comp (h : IntPoly N d p) (hφ : ∀ i, N (φ i) = (s + 1) * N' i) : IntPoly N' (d * (s + 1)) fun i => p (φ i) :=
  ⟨pull hφ h.int, fun σ => (h.poly σ).comp hφ⟩

end IntPoly

structure Near (T : Sol ℂ μ) (e : F →+* ℂ) (N : ι → ℕ) (d w : ℕ) (u : ι → F⟦X⟧) : Prop where
  int : ∀ᶠ i in large N, ∀ k < w * N i, IsIntegral ℤ (PowerSeries.coeff k (u i))
  size : ∀ σ : F →+* ℂ, ∃ a, Rate N w a fun i => PowerSeries.map σ (u i)
  near : ∃ f : ι → ℂ⟦X⟧, (∀ᶠ i in large N, f i ∈ T.level (d * N i) (d * N i)) ∧ Tiny N w fun i => PowerSeries.map e (u i) - f i

theorem dvd_sub_iff {K : Type} [Field K] {f g : K⟦X⟧} : PowerSeries.X ^ w ∣ f - g ↔ ∀ k < w, PowerSeries.coeff k f = PowerSeries.coeff k g := by
  simp [PowerSeries.X_pow_dvd_iff, sub_eq_zero]

theorem Rate.of_dvd {a : ℝ} {f g : ι → ℂ⟦X⟧} (h : Rate N w a f) (hd : ∀ᶠ i in large N, PowerSeries.X ^ (w * N i) ∣ g i - f i) : Rate N w a g := by
  filter_upwards [h, hd] with i h hd k hk using dvd_sub_iff.1 hd k hk ▸ h k hk

namespace Near

theorem mono (h : Near T e N d w u) (hd : d ≤ d') (hw : w' ≤ w) : Near T e N d' w' u :=
  ⟨h.int.mono fun _ h k hk => h k (hk.trans_le (by gcongr)), fun σ => (h.size σ).imp fun _ h => h.mono hw le_rfl,
    h.near.imp fun _ h => ⟨h.1.mono fun _ h => Sol.level_mono h (by gcongr) (by gcongr), h.2.mono hw⟩⟩

theorem add : Near T e N d w u → Near T e N d w u' → Near T e N d w fun i => u i + u' i := fun ⟨h1, h2, f, h3, h4⟩ ⟨g1, g2, g, g3, g4⟩ =>
  ⟨(h1.and g1).mono fun _ h k hk => by simpa using (h.1 k hk).add (h.2 k hk),
    fun σ => by simp only [map_add]; exact ⟨_, (h2 σ).choose_spec.add (g2 σ).choose_spec⟩,
    fun i => f i + g i, (h3.and g3).mono fun _ h => add_mem h.1 h.2, (h4.add g4).congr fun i => by rw [map_add]; ring⟩

theorem sum {u : κ → ι → F⟦X⟧} (h : ∀ j, Near T e N d w (u j)) (t : Finset κ) : Near T e N d w fun i => ∑ j ∈ t, u j i := by
  induction t using Finset.cons_induction with
  | empty => exact ⟨by simp [isIntegral_zero], by simp [Rate.zero], 0, by simp [Tiny, Rate.zero]⟩
  | cons j t _ ih => simpa using (h j).add ih

theorem mul (h : Near T e N d w u) (hp : IntPoly N d' p) : Near T e N (d' + d) w fun i => (p i : F⟦X⟧) * u i := by
  obtain ⟨h1, h2, f, h3, h4⟩ := h
  refine ⟨?_, fun σ => ?_, fun i => ((p i).map e : ℂ[X]) * f i, ?_, (h4.mul (hp.poly e)).congr fun i => by rw [map_mul, map_coe, mul_sub]⟩
  · filter_upwards [h1, hp.int] with i h hp k hk
    rw [PowerSeries.coeff_mul]
    exact .sum _ fun j hj => .mul (by simpa using hp _) (h _ (by have := Finset.mem_antidiagonal.1 hj; omega))
  · simp only [map_mul, map_coe]
    exact ⟨_, ((hp.poly σ).rate w).choose_spec.mul (h2 σ).choose_spec⟩
  · filter_upwards [h3, (hp.poly e).deg] with i h hp using Sol.level_mono (Sol.mul_mem_level hp h) (add_mul ..).ge (by simp [add_mul])

theorem mix {c : ι → ℕ → ℕ} {n : ι → ℕ} {b : ℝ} (h : Near T e N d (w + 1) u) (hc : ∀ᶠ i in large N, n i ≤ N i ∧ ∀ j < n i, c i j ≤ exp (b * N i)) :
    Near T e N (d + 1) w fun i => mix (c i) (n i) (u i) := by
  obtain ⟨h1, h2, f, h3, h4⟩ := h
  refine ⟨?_, fun σ => ?_, fun i => Conjugate.mix (c i) (n i) (f i), ?_, (h4.mix hc).congr fun i => by ext; simp [Conjugate.mix, mul_sub]⟩
  · filter_upwards [h1, hc] with i h hc k hk
    rw [Conjugate.mix, PowerSeries.coeff_mk]
    exact .sum _ fun j hj => .mul (natCast_mem (integralClosure ℤ F) _) (h _ (by linarith [hc.1, Finset.mem_range.1 hj]))
  · simp only [map_mix]
    exact ⟨_, (h2 σ).choose_spec.mix hc⟩
  · filter_upwards [h3, hc] with i h hc using Sol.level_mono (Sol.mix_mem_level h _ _) (by simp [add_mul]) (by linarith [hc.1])

theorem comp (h : Near T e N d w u) (hφ : ∀ i, N (φ i) = (s + 1) * N' i) : Near T e N' (d * (s + 1)) w fun i => u (φ i) :=
  let ⟨h1, h2, f, h3, h4⟩ := h
  ⟨(pull hφ h1).mono fun _ h k hk => h k (hk.trans_le (by gcongr; simp [hφ, add_mul])), fun σ => ⟨_, (h2 σ).choose_spec.comp hφ⟩,
    fun i => f (φ i), by simpa only [hφ, mul_assoc] using pull hφ h3, h4.comp hφ⟩

theorem of_dvd (h : Near T e N d w u) (hd : ∀ᶠ i in large N, PowerSeries.X ^ (w * N i) ∣ u' i - u i) : Near T e N d w u' :=
  ⟨(h.int.and hd).mono fun _ h k hk => dvd_sub_iff.1 h.2 k hk ▸ h.1 k hk,
    fun σ => (h.size σ).imp fun _ h => h.of_dvd (hd.mono fun _ h => by simpa using map_dvd (PowerSeries.map σ) h),
    h.near.imp fun _ h => ⟨h.1, fun a => (h.2 a).of_dvd (hd.mono fun _ h => by simpa using map_dvd (PowerSeries.map e) h)⟩⟩

end Near

theorem Tiny.comb {h : ι → μ → ℂ[X]} {f : ι → μ → ℂ⟦X⟧} (hf : ∀ j, Tiny N w (f · j)) (hh : ∀ j, Poly N d (h · j)) :
    Tiny N w fun i => comb (h i) (f i) := .sum (fun j => (hf j).mul (hh j)) _

structure Frame (T : Sol ℂ μ) (e : F →+* ℂ) (N : ι → ℕ) (d w : ℕ) (v : ι → μ → F⟦X⟧) : Prop where
  near : ∀ j, Near T e N d w (v · j)
  full : ∃ (Q : ι → ℂ[X]) (H : ι → Matrix μ μ ℂ[X]), Poly N d Q ∧ Big N Q ∧ (∀ j k, Poly N d (H · j k)) ∧ Big N (fun i => (H i).det) ∧
    ∀ j, Tiny N w fun i => comb (H i j) T.y - (Q i : ℂ⟦X⟧) * PowerSeries.map e (v i j)

namespace Frame

theorem mono (h : Frame T e N d w v) (hd : d ≤ d') (hw : w' ≤ w) : Frame T e N d' w' v :=
  let ⟨h, Q, H, h1, h2, h3, h4, h5⟩ := h
  ⟨fun j => (h j).mono hd hw, Q, H, h1.mono hd, h2, fun j k => (h3 j k).mono hd, h4, fun j => (h5 j).mono hw⟩

theorem comp (h : Frame T e N d w v) (hφ : ∀ i, N (φ i) = (s + 1) * N' i) : Frame T e N' (d * (s + 1)) w fun i => v (φ i) :=
  let ⟨h, _, H, h1, h2, h3, h4, h5⟩ := h
  ⟨fun j => (h j).comp hφ, _, fun i => H (φ i), h1.comp hφ, h2.comp hφ, fun j k => (h3 j k).comp hφ, h4.comp hφ, fun j => (h5 j).comp hφ⟩

theorem reindex (h : Frame T e N d w v) (φ : ι' → ι) : Frame T e (fun i => N (φ i)) d w fun i => v (φ i) :=
  (h.comp (s := 0) (by simp)).mono (by simp) le_rfl

theorem of_dvd (h : Frame T e N d w v) (hd : ∀ j, ∀ᶠ i in large N, PowerSeries.X ^ (w * N i) ∣ v' i j - v i j) : Frame T e N d w v' :=
  let ⟨h, Q, H, h1, h2, h3, h4, h5⟩ := h
  ⟨fun j => (h j).of_dvd (hd j), Q, H, h1, h2, h3, h4, fun j a => (h5 j a).of_dvd ((hd j).mono fun i h => by
    simpa [mul_sub] using (map_dvd (PowerSeries.map e) (dvd_sub_comm.1 h)).mul_left (Q i : ℂ⟦X⟧))⟩

theorem mul (h : Frame T e N d w v) (hB : ∀ j k, IntPoly N d' (B · j k)) (h0 : ∀ᶠ i in large N, (B i).det ≠ 0) :
    Frame T e N (d' + d) w fun i j => comb (B i j) (v i) := by
  obtain ⟨h, Q, H, h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun j => .sum (fun k => (h k).mul (hB j k)) _, Q, fun i => (mapRingHom e).mapMatrix (B i) * H i, h1.mono (by simp), h2,
    fun j k => .sum (fun l => ((hB j l).poly e).mul (h3 l k)) _, ?_, fun j => (Tiny.comb h5 fun k => (hB j k).poly e).congr fun i => ?_⟩
  · simp only [det_mul, ← RingHom.map_det]
    exact ((IntPoly.det hB).big h0 e).mul h4
  · rw [comb_sub, comb_mul, ← comb_comb, map_comb]
    rfl

end Frame

end PCurvatureTheory.Conjugate.Relations
