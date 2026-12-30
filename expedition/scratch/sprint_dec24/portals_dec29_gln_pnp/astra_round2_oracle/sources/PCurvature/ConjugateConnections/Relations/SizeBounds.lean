import PCurvature.ConjugateConnections.GaussLemma.Main
import Mathlib.Analysis.Polynomial.MahlerMeasure

namespace PCurvatureTheory.Conjugate.Relations
open Polynomial Matrix Filter Real
open scoped PowerSeries

variable {ι ι' κ : Type} {N : ι → ℕ} {N' : ι' → ℕ} {φ : ι' → ι} {w w' d d' s : ℕ} {a b : ℝ} {f g : ι → ℂ⟦X⟧} {p q : ι → ℂ[X]}

def large (N : ι → ℕ) : Filter ι := comap N atTop

theorem large_ge (N : ι → ℕ) (n : ℕ) : ∀ᶠ i in large N, n ≤ N i := tendsto_comap.eventually (eventually_ge_atTop n)

theorem pull (hφ : ∀ i, N (φ i) = (s + 1) * N' i) {P : ι → Prop} (h : ∀ᶠ i in large N, P i) : ∀ᶠ i in large N', P (φ i) :=
  (tendsto_comap_iff.2 (tendsto_atTop_mono (f := N') (fun i => by simp [hφ, add_mul]) tendsto_comap)).eventually h

theorem two_pow_le_exp {k n : ℕ} (h : k ≤ n) : (2 : ℝ) ^ k ≤ exp n := by
  rw [← exp_one_pow]
  exact pow_le_pow_right₀ one_le_two h |>.trans (by gcongr; linarith [add_one_le_exp (1 : ℝ)])

theorem succ_le_exp {k n : ℕ} (h : k ≤ n) : (k + 1 : ℝ) ≤ exp n := (add_one_le_exp _).trans (by gcongr)

theorem choose_le_exp {k n : ℕ} (h : k ≤ n) (j : ℕ) : (k.choose j : ℝ) ≤ exp n :=
  le_trans (mod_cast Nat.choose_le_two_pow k j) (two_pow_le_exp h)

theorem norm_sum_le_card {t : Finset κ} {x : κ → ℂ} (h : ∀ j ∈ t, ‖x j‖ ≤ a) : ‖∑ j ∈ t, x j‖ ≤ t.card * a := by
  simpa using norm_sum_le_of_le t h

theorem coeff_mul_le {f g : ℂ⟦X⟧} {k n : ℕ} (hk : k ≤ n) (hf : ∀ j ≤ k, ‖PowerSeries.coeff j f‖ ≤ exp a)
    (hg : ∀ j ≤ k, ‖PowerSeries.coeff j g‖ ≤ exp b) : ‖PowerSeries.coeff k (f * g)‖ ≤ exp (n + (a + b)) := by
  rw [PowerSeries.coeff_mul, exp_add, exp_add]
  refine (norm_sum_le_card fun j hj => ?_).trans (mul_le_mul_of_nonneg_right (by simpa using succ_le_exp hk) (by positivity))
  have := Finset.mem_antidiagonal.1 hj
  exact norm_mul_le_of_le (hf _ (by omega)) (hg _ (by omega))

theorem poly_mul_le {p q : ℂ[X]} {n : ℕ} (h : (p * q).natDegree ≤ n) (hp : ∀ j, ‖p.coeff j‖ ≤ exp a) (hq : ∀ j, ‖q.coeff j‖ ≤ exp b) (k : ℕ) :
    ‖(p * q).coeff k‖ ≤ exp (n + (a + b)) := by
  rcases le_or_gt k n with hk | hk
  · rw [← coeff_coe, coe_mul]
    exact coeff_mul_le hk (by simp [hp]) (by simp [hq])
  · simp [coeff_eq_zero_of_natDegree_lt (h.trans_lt hk), exp_nonneg]

def Rate (N : ι → ℕ) (w : ℕ) (a : ℝ) (f : ι → ℂ⟦X⟧) : Prop := ∀ᶠ i in large N, ∀ k < w * N i, ‖PowerSeries.coeff k (f i)‖ ≤ exp (a * N i)

theorem mix_id {K : Type} [Field K] (f : K⟦X⟧) : mix id 2 f = PowerSeries.derivative f := by
  ext k
  simp [mix, Finset.sum_range_succ, PowerSeries.coeff_derivative, mul_comm]

namespace Rate

theorem mono (h : Rate N w a f) (hw : w' ≤ w) (ha : a ≤ b) : Rate N w' b f :=
  Eventually.mono h fun i h k hk => (h k (hk.trans_le (by gcongr))).trans (by gcongr)

theorem zero : Rate N w a fun _ => 0 := Eventually.of_forall (by simp [exp_nonneg])

theorem add (hf : Rate N w a f) (hg : Rate N w b g) : Rate N w (max a b + 1) fun i => f i + g i := by
  filter_upwards [hf.mono le_rfl (le_max_left a b), hg.mono le_rfl (le_max_right a b), large_ge N 1] with i hf hg hN k hk
  rw [map_add, add_mul, exp_add, one_mul]
  nlinarith [norm_add_le_of_le (hf k hk) (hg k hk), exp_pos (max a b * N i), two_pow_le_exp hN]

theorem mul (hf : Rate N w a f) (hg : Rate N w b g) : Rate N w (w + (a + b)) fun i => f i * g i := by
  filter_upwards [hf, hg] with i hf hg k hk
  simpa [add_mul] using coeff_mul_le hk.le (fun j hj => hf j (by omega)) fun j hj => hg j (by omega)

theorem mix {c : ι → ℕ → ℕ} {n : ι → ℕ} (hf : Rate N (w + 1) a f) (hc : ∀ᶠ i in large N, n i ≤ N i ∧ ∀ j < n i, c i j ≤ exp (b * N i)) :
    Rate N w (b + w + 2 + a) fun i => mix (c i) (n i) (f i) := by
  filter_upwards [hf, hc] with i hf hc k hk
  rw [Conjugate.mix, PowerSeries.coeff_mk, show (b + w + 2 + a) * N i = N i + (b * N i + ((w + 1) * N i : ℕ) + a * N i) by push_cast; ring, exp_add]
  refine (norm_sum_le_card fun j hj => ?_).trans (mul_le_mul_of_nonneg_right (by rw [Finset.card_range]; linarith [succ_le_exp hc.1]) (exp_nonneg _))
  rw [Finset.mem_range] at hj
  have : k + j < (w + 1) * N i := by linarith [hc.1]
  rw [exp_add, exp_add]
  refine norm_mul_le_of_le ?_ (hf _ this)
  rw [Complex.norm_natCast, Nat.cast_mul]
  gcongr
  exacts [hc.2 j hj, choose_le_exp this.le j]

theorem comp (h : Rate N w a f) (hφ : ∀ i, N (φ i) = (s + 1) * N' i) : Rate N' w (a * (s + 1)) fun i => f (φ i) :=
  (pull hφ h).mono fun i h k hk => by simpa [hφ, mul_assoc] using h k (hk.trans_le (by gcongr; simp [hφ, add_mul]))

theorem all (h : Rate N (d + 1) a fun i => p i) (hd : ∀ᶠ i in large N, (p i).natDegree ≤ d * N i) :
    ∀ᶠ i in large N, ∀ k, ‖(p i).coeff k‖ ≤ exp (a * N i) := by
  filter_upwards [h, hd, large_ge N 1] with i h hd hN k
  rcases le_or_gt k (d * N i) with hk | hk
  · simpa using h k (by linarith)
  · simp [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hk), exp_nonneg]

end Rate

theorem small_id (N : ι → ℕ) : ∀ᶠ i in large N, 2 ≤ N i ∧ ∀ j < 2, (id j : ℕ) ≤ exp (0 * N i) :=
  (large_ge N 2).mono fun i h => ⟨h, fun j hj => by simpa using Nat.le_of_lt_succ hj⟩

structure Poly (N : ι → ℕ) (d : ℕ) (p : ι → ℂ[X]) : Prop where
  deg : ∀ᶠ i in large N, (p i).natDegree ≤ d * N i
  size : ∃ a, ∀ᶠ i in large N, ∀ k, ‖(p i).coeff k‖ ≤ exp (a * N i)

theorem coeff_le_measure {p : ℂ[X]} {n : ℕ} (h : p.natDegree ≤ n) (k : ℕ) : ‖p.coeff k‖ ≤ exp n * p.mahlerMeasure :=
  (norm_coeff_le_choose_mul_mahlerMeasure k p).trans (mul_le_mul_of_nonneg_right (choose_le_exp h k) p.mahlerMeasure_nonneg)

theorem measure_pow {q : ℂ[X]} (h : q ≠ 0) (n : ℕ) : (q ^ n).mahlerMeasure = exp (log q.mahlerMeasure * n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, mahlerMeasure_mul, ih, mul_add, exp_add, exp_log (mahlerMeasure_pos_of_ne_zero h)]

namespace Poly

theorem rate (h : Poly N d p) (w : ℕ) : ∃ a, Rate N w a fun i => p i := h.size.imp fun _ h => h.mono fun i h => by simp [h]

theorem of_rate (h : Rate N (d + 1) a fun i => p i) (hd : ∀ᶠ i in large N, (p i).natDegree ≤ d * N i) : Poly N d p := ⟨hd, a, h.all hd⟩

theorem mono (h : Poly N d p) (hd : d ≤ d') : Poly N d' p := ⟨h.deg.mono fun i h => h.trans (by gcongr), h.size⟩

theorem const (N : ι → ℕ) (p : ℂ[X]) : Poly N 1 fun _ => p := by
  obtain ⟨n, hn⟩ := exists_nat_ge (exp p.natDegree * p.mahlerMeasure)
  refine ⟨by simpa using large_ge N _, 1, (large_ge N n).mono fun i h k => ?_⟩
  rw [one_mul]
  linarith [coeff_le_measure (p := p) le_rfl k, succ_le_exp h]

theorem int (n : ℤ) : Poly N d fun _ => n := ⟨by simp, (const N _).size⟩

theorem add (hp : Poly N d p) (hq : Poly N d q) : Poly N d fun i => p i + q i := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (hp.rate (d + 1)) (hq.rate (d + 1))
  exact of_rate (a := max a b + 1) (by simpa using ha.add hb) (hp.deg.mp (hq.deg.mono fun i hq hp => natDegree_add_le_of_degree_le hp hq))

theorem neg (hp : Poly N d p) : Poly N d fun i => -p i := ⟨by simpa using hp.deg, by simpa using hp.size⟩

theorem sub (hp : Poly N d p) (hq : Poly N d q) : Poly N d fun i => p i - q i := by simpa [sub_eq_add_neg] using hp.add hq.neg

theorem mul (hp : Poly N d p) (hq : Poly N d' q) : Poly N (d + d') fun i => p i * q i := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := And.intro (hp.rate (d + d' + 1)) (hq.rate (d + d' + 1))
  have := ha.mul hb
  simp only [← coe_mul] at this
  exact of_rate this (hp.deg.mp (hq.deg.mono fun i hq hp => add_mul d d' _ ▸ natDegree_mul_le_of_le hp hq))

theorem sum {p : κ → ι → ℂ[X]} (h : ∀ j, Poly N d (p j)) (t : Finset κ) : Poly N d fun i => ∑ j ∈ t, p j i := by
  induction t using Finset.cons_induction with
  | empty => simpa using int 0
  | cons j t _ ih => simpa using (h j).add ih

theorem prod {p : κ → ι → ℂ[X]} (h : ∀ j, Poly N d (p j)) (t : Finset κ) : Poly N (t.card * d) fun i => ∏ j ∈ t, p j i := by
  induction t using Finset.cons_induction with
  | empty => simpa using int 1
  | cons j t _ ih => simpa [add_mul, add_comm] using (h j).mul ih

theorem det [Fintype κ] [DecidableEq κ] {P : ι → Matrix κ κ ℂ[X]} (h : ∀ j k, Poly N d (P · j k)) :
    Poly N (Fintype.card κ * d) fun i => (P i).det := by
  simpa [det_apply'] using sum (fun σ : Equiv.Perm κ => (int (d := 0) (Equiv.Perm.sign σ)).mul (prod (fun j => h (σ j) j) .univ)) .univ

theorem derivative (h : Poly N d p) : Poly N d fun i => derivative (p i) := by
  obtain ⟨a, ha⟩ := h.rate (d + 1 + 1)
  have := ha.mix (small_id N)
  simp only [mix_id, PowerSeries.derivative_coe] at this
  exact of_rate this (h.deg.mono fun i h => (natDegree_derivative_le _).trans (by omega))

theorem pow {q : ℂ[X]} (h : q ≠ 0) : Poly N q.natDegree fun i => q ^ N i := by
  have hd i : (q ^ N i).natDegree ≤ q.natDegree * N i := by simp [mul_comm]
  exact ⟨.of_forall hd, q.natDegree + log q.mahlerMeasure, .of_forall fun i k => by
    simpa [measure_pow h, add_mul, exp_add] using coeff_le_measure (hd i) k⟩

theorem comp (h : Poly N d p) (hφ : ∀ i, N (φ i) = (s + 1) * N' i) : Poly N' (d * (s + 1)) fun i => p (φ i) :=
  let ⟨a, ha⟩ := h.size
  ⟨by simpa only [hφ, mul_assoc] using pull hφ h.deg, a * (s + 1), by simpa [hφ, mul_assoc] using pull hφ ha⟩

theorem eventually (h : Poly N d p) : ∀ᶠ a in atTop, ∀ᶠ i in large N, Size (d * N i) (exp (a * N i)) (p i) :=
  let ⟨a, ha⟩ := h.size
  (eventually_ge_atTop a).mono fun b hb => h.deg.and (ha.mono fun i h k => (h k).trans (by gcongr))

end Poly

def Tiny (N : ι → ℕ) (w : ℕ) (f : ι → ℂ⟦X⟧) : Prop := ∀ a, Rate N w a f

namespace Tiny

theorem mono (h : Tiny N w f) (hw : w' ≤ w) : Tiny N w' f := fun a => (h a).mono hw le_rfl

theorem congr (h : Tiny N w f) (e : ∀ i, f i = g i) : Tiny N w g := funext e ▸ h

theorem add (hf : Tiny N w f) (hg : Tiny N w g) : Tiny N w fun i => f i + g i := fun a => by simpa using (hf (a - 1)).add (hg (a - 1))

theorem sum {f : κ → ι → ℂ⟦X⟧} (h : ∀ j, Tiny N w (f j)) (t : Finset κ) : Tiny N w fun i => ∑ j ∈ t, f j i := by
  induction t using Finset.cons_induction with
  | empty => exact fun _ => .zero
  | cons j t _ ih => simpa using (h j).add ih

theorem mul (h : Tiny N w f) (hp : Poly N d p) : Tiny N w fun i => p i * f i := fun a =>
  let ⟨b, hb⟩ := hp.rate w
  (hb.mul (h (a - w - b))).mono le_rfl (by linarith)

theorem mix {c : ι → ℕ → ℕ} {n : ι → ℕ} (h : Tiny N (w + 1) f) (hc : ∀ᶠ i in large N, n i ≤ N i ∧ ∀ j < n i, c i j ≤ exp (b * N i)) :
    Tiny N w fun i => mix (c i) (n i) (f i) := fun a => ((h (a - (b + w + 2))).mix hc).mono le_rfl (by linarith)

theorem comp (h : Tiny N w f) (hφ : ∀ i, N (φ i) = (s + 1) * N' i) : Tiny N' w fun i => f (φ i) := fun a =>
  ((h (a / (s + 1))).comp hφ).mono le_rfl (div_mul_cancel₀ _ (by positivity)).le

end Tiny

def Big (N : ι → ℕ) (p : ι → ℂ[X]) : Prop := ∃ a, ∀ᶠ i in large N, exp (a * N i) ≤ (p i).mahlerMeasure

namespace Big

theorem mul : Big N p → Big N q → Big N fun i => p i * q i := fun ⟨a, ha⟩ ⟨b, hb⟩ => ⟨a + b, by
  filter_upwards [ha, hb] with i ha hb
  rw [add_mul, exp_add, mahlerMeasure_mul]
  exact mul_le_mul ha hb (exp_nonneg _) (mahlerMeasure_nonneg _)⟩

theorem pow {q : ℂ[X]} (h : q ≠ 0) : Big N fun i => q ^ N i := ⟨_, .of_forall fun _ => (measure_pow h _).ge⟩

theorem comp (h : Big N p) (hφ : ∀ i, N (φ i) = (s + 1) * N' i) : Big N' fun i => p (φ i) :=
  let ⟨a, ha⟩ := h
  ⟨a * (s + 1), by simpa [hφ, mul_assoc] using pull hφ ha⟩

theorem of_coeff (hp : Poly N d p) (h : ∀ᶠ i in large N, ∃ k, exp (a * N i) ≤ ‖(p i).coeff k‖) : Big N p := ⟨a - d, by
  filter_upwards [h, hp.deg] with i ⟨k, h⟩ hd
  rw [sub_mul, exp_sub, div_le_iff₀' (exp_pos _)]
  simpa using h.trans (coeff_le_measure hd k)⟩

theorem coeff (h : Big N p) (hp : Poly N d p) : ∀ᶠ a in atTop, ∀ᶠ i in large N, ∃ k, exp (-a * N i) < ‖(p i).coeff k‖ := by
  obtain ⟨b, hb⟩ := h
  filter_upwards [eventually_gt_atTop (d - b)] with a ha
  filter_upwards [hb, hp.deg, large_ge N 1] with i hb hd hN
  by_contra! h
  have h1 := hb.trans (mahlerMeasure_le_sum_norm_coeff _)
  rw [sum_over_range _ (by simp)] at h1
  have h2 := h1.trans (Finset.sum_le_sum fun k _ => h k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_right (succ_le_exp hd) (exp_nonneg _))
  rw [← exp_add, exp_le_exp, Nat.cast_mul] at h3
  nlinarith [(Nat.one_le_cast (α := ℝ)).2 hN]

theorem not_tiny (h : Big N p) (hp : Poly N d p) (ht : Tiny N (d + 1) fun i => p i) : ∀ᶠ _ in large N, False := by
  obtain ⟨a, ha⟩ := (h.coeff hp).exists
  filter_upwards [ha, (ht (-a)).all hp.deg] with i ⟨k, h⟩ h' using h.not_ge (h' k)

end Big

end PCurvatureTheory.Conjugate.Relations
