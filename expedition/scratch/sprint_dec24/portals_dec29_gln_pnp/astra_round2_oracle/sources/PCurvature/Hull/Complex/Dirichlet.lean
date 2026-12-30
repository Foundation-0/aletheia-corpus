import PCurvature.Hull.Complex.Numbers
noncomputable section
namespace PCurvatureTheory.Hull.Arch
open Filter Topology GaussianVarieties Ground NumberField Real Finset
variable {E Λ : Type} [Field E] [NumberField E] [Fintype Λ] (w : InfinitePlace E) {s t H : ℝ}
local notation "𝔪" => Fintype.card Λ

variable (Λ) in
theorem dirichlet : ∃ C : ℝ, ∀ (y : Λ → E) (Q : ℝ), 1 ≤ Q → ∃ (t : ℕ) (b : Λ → 𝓞 E), 0 < t ∧ t ≤ (C * Q) ^ (𝔪 * 2) ∧
    ∀ l, w (b l - t * y l) ≤ 2 / Q ∧ ∀ w' ≠ w, w' (b l) ≤ C := by
  classical
  obtain ⟨C, pos, h⟩ := exists_round w.embedding
  choose f near far using fun y : E => h (w.embedding y) fun r => Complex.conj_eq_iff_im.1 (RingHom.congr_fun r y)
  refine ⟨2 * C + 1, fun y Q one => ?_⟩
  let err (k : ℕ) (p : Λ × Bool) := cond p.2 Complex.re Complex.im (w.embedding (f (k * y p.1)) - w.embedding (k * y p.1))
  have le (k p) : -C ≤ err k p ∧ err k p ≤ C := abs_le.1 <| by
    obtain ⟨l, _ | _⟩ := p; exacts [(Complex.abs_im_le_norm _).trans (near _), (Complex.abs_re_le_norm _).trans (near _)]
  let n := ⌊Q * (C + C)⌋₊ + 1
  obtain ⟨j, k, ne, eq⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun (k : Fin (n ^ (𝔪 * 2) + 1)) p =>
    (⟨⌊Q * (err k p + C)⌋₊, Nat.lt_succ_of_le (by grw [(le ..).2])⟩ : Fin n)) (by simp)
  wlog lt : j < k generalizing j k
  · exact this k j ne.symm eq.symm (ne.symm.lt_of_le (not_lt.1 lt))
  have close (p) : |err k p - err j p| ≤ 1 / Q := by
    have z (k) : 0 ≤ Q * (err k p + C) := mul_nonneg (by positivity) (by linarith [(le k p).1])
    have := Int.abs_sub_lt_one_of_floor_eq_floor ((Int.natCast_floor_eq_floor (z k)).symm.trans (.trans congr((($eq p).1 : ℤ)).symm (Int.natCast_floor_eq_floor (z j))))
    rw [← mul_sub, abs_mul, abs_of_pos (by positivity)] at this
    exact (le_div_iff₀' (by positivity)).2 (by simpa using this.le)
  refine ⟨k.1 - j, fun l => f (k.1 * y l) - f (j.1 * y l), Nat.sub_pos_of_lt lt, ?_, fun l => ⟨?_, fun w' n => ?_⟩⟩
  · grw [Nat.sub_le, k.is_le]; push_cast [n]; gcongr; grw [Nat.floor_le (by positivity)]; linarith
  · rw [← w.norm_embedding_eq, show 2 / Q = 1 / Q + 1 / Q by ring]
    refine le_trans ?_ (add_le_add (close (l, true)) (close (l, false)))
    simp only [err, cond, ← Complex.sub_re, ← Complex.sub_im]
    refine le_of_eq_of_le (congrArg _ ?_) (Complex.norm_le_abs_re_add_abs_im _)
    simp [Nat.cast_sub (Fin.le_def.1 lt.le)]; ring
  · exact (w'.1.sub_le_add ..).trans ((add_le_add (far _ w' (by simpa)) (far _ w' (by simpa))).trans (by linarith))

variable [Ground] {x : Λ → τ → E} {y z : τ → E}

namespace Whole
omit [NumberField E]
theorem mono (h : Whole s y) (l : s ≤ t) : Whole t y := ⟨h.1, fun w => (h.2 w).mono (neg_le_neg l)⟩

theorem const (n : ℤ) (l : 0 ≤ s) : Whole s (n : τ → E) := .mono ⟨fun _ => isIntegral_algebraMap (x := n), fun w => (Deep.const (w n)).mono neg_zero.le⟩ l

theorem mul (h : Whole s y) (k : Whole t z) : Whole (s + t) (y * z) := ⟨fun i => (h.1 i).mul (k.1 i), fun w => ((h.2 w).mul (k.2 w)).le (by simp)⟩

theorem prod {α : Type} (S : Finset α) {x : α → τ → E} (h : ∀ l, Whole s (x l)) : Whole (#S * s) (∏ l ∈ S, x l) := by
  induction S using Finset.cons_induction with
  | empty => simpa using const (E := E) 1 le_rfl
  | cons l S _ ih => simpa [add_mul, add_comm] using (h l).mul ih

theorem det [DecidableEq Λ] {B : Matrix Λ Λ (τ → E)} (h : ∀ j l, Whole s (B j l)) : Whole (𝔪 * s) B.det := by
  have k (σ : Equiv.Perm Λ) := (const σ.sign le_rfl).mul (prod univ fun l => h (σ l) l)
  rw [B.det_apply', sum_fn]; rw [zero_add] at k
  exact ⟨fun i => .sum _ fun σ _ => (k σ).1 i, fun w => .abs_sum _ fun σ => (k σ).2 w⟩

theorem adjugate [DecidableEq Λ] {B : Matrix Λ Λ (τ → E)} (h : ∀ j l, Whole s (B j l)) (p : 0 ≤ s) (j l) : Whole (𝔪 * s) (B.adjugate j l) := by
  rw [B.adjugate_apply]; refine det fun _ _ => ?_
  rw [Matrix.updateRow_apply, Pi.single_apply]; split_ifs
  exacts [by simpa using const (E := E) 1 p, by simpa using const (E := E) 0 p, h ..]
end Whole

variable (x H) in
structure Close (t : τ → ℕ) (b : Λ → τ → E) : Prop where
  pos (i) : 0 < t i
  factor : Whole (𝔪 * 2 * H) fun i => (t i : E)
  whole (l) : Whole (𝔪 * 2 * H) (b l)
  near (l) : Deep H fun i => w (b l i - t i * x l i)
  far (l) : ∀ w' ≠ w, Deep 0 fun i => w' (b l i)

variable {w} (h : Unrelated w 0 x)
include h

theorem exists_close (pos : 0 < H) : ∃ t b, Close w H x t b := by
  obtain ⟨C, k⟩ := dirichlet Λ w
  choose t b p le near far using fun i => k (x · i) (exp (H * τ.N i)) (one_le_exp (by positivity))
  have factor : Whole (𝔪 * 2 * H) fun i => (t i : E) := ⟨fun _ => isIntegral_natCast _, fun w =>
    ((Deep.const (C ^ (𝔪 * 2))).mul (.exp (neg_neg (𝔪 * 2 * H)).ge)).le fun i => by simpa [← w.norm_embedding_eq, mul_pow, ← exp_nat_mul, mul_assoc] using le i⟩
  replace near (l) : Deep H fun i => w (b i l - t i * x l i) := ((Deep.const 2).mul (.exp (s := H) le_rfl)).le fun i => by simpa [exp_neg, div_eq_mul_inv] using near i l
  replace far (l w') (n : w' ≠ w) := (Deep.const C).le (far · l w' n)
  refine ⟨t, fun l i => b i l, p, factor, fun l => ⟨fun _ => RingOfIntegers.isIntegral_coe _, fun w' => ?_⟩, near, far⟩
  have : 0 ≤ 𝔪 * 2 * H := by positivity
  obtain rfl | n := eq_or_ne w' w
  exacts [((near l).mono (by linarith)).of_sub (((factor.2 w').mul (h.le l)).le (by simp)), (far l _ n).mono (by linarith)]

theorem exists_basis [DecidableEq Λ] (S : Finset Λ) (pos : 0 < H) : ∃ B : Matrix Λ Λ (τ → E), (∀ᶠ i in τ.𝒰, B.det i ≠ 0) ∧ (∀ j l, Whole (𝔪 * 2 * H) (B j l)) ∧
    ∀ j ∈ S, ∃ H' ∈ Set.Ioc 0 H, ∃ t, Close w H' x t (B j) := by
  induction S using Finset.cons_induction generalizing H with
  | empty =>
    exact ⟨1, by simp, fun j l => by simpa [Matrix.one_apply] using Whole.const (E := E) (s := 𝔪 * 2 * H) (if j = l then 1 else 0) (by positivity), by simp⟩
  | cons k S _ ih =>
    obtain ⟨t, b, close⟩ := exists_close h pos
    obtain ⟨δ, p, ge⟩ := h.ge (H / 3) (by positivity)
    obtain ⟨H', p', small⟩ := exists_pos_mul_lt (a := min δ (H / 3)) (by positivity) (𝔪 * 𝔪 * 2 + 1)
    obtain ⟨_, _⟩ := lt_min_iff.1 small
    have le : H' ≤ H := by linarith [show 0 ≤ 𝔪 * 𝔪 * H' by positivity]
    obtain ⟨B, ne, whole, rows⟩ := ih p'
    refine ⟨B.updateRow k b, ?_, fun j l => ?_, fun j m => ?_⟩
    · have adj (l) := Whole.adjugate whole (by positivity) l k
      have tiny := Deep.abs_sum (w := w) (s := 2 * H / 3) univ (x := fun l i => B.adjugate l k i * (b l i - t i * x l i)) fun l => (((adj l).2 w).mul (close.near l)).le (by simp)
      filter_upwards [ne, ge, eventually_all.2 fun l => (adj l).low δ (by linarith), tiny (H / 2) (by linarith)] with i ne ge low tiny zero
      replace ge := ge (B.adjugate · k i) (fun z => ne (by simp [B.det_eq_sum_mul_adjugate_row k, show ∀ l, B.adjugate l k i = 0 from congrFun z])) low
      replace zero : ∑ l, B.adjugate l k i * b l i = 0 := by
        rw [Matrix.det_eq_sum_mul_adjugate_row _ k] at zero; simpa [Matrix.adjugate_apply, mul_comm] using zero
      simp only [mul_sub, sum_sub_distrib, zero, mul_left_comm _ (t i : E), ← mul_sum] at tiny
      have := ge.trans ((le_mul_of_one_le_left (by positivity) (Nat.one_le_cast.2 (close.pos i))).trans (le_of_eq_of_le (by simp [← w.norm_embedding_eq]) tiny))
      nlinarith [exp_le_exp.1 this, Nat.cast_pos (α := ℝ).2 (τ.N_pos i)]
    · rw [Matrix.updateRow_apply]; split; exacts [close.whole l, (whole j l).mono (by gcongr)]
    · obtain rfl | n := eq_or_ne j k
      exacts [⟨H, by simpa, t, by simpa⟩, (rows j (by simpa [n] using m)).imp fun _ c => ⟨⟨c.1.1, c.1.2.trans le⟩, by simpa [n] using c.2⟩]
end PCurvatureTheory.Hull.Arch
