module

public import AbcConjecture.Foundations.Tiling.SupportFunction.CircleIntegrals

@[expose] public section

open Finset Real
noncomputable section
namespace AbcFoundations.Spectral.Polygon
open Tiling Tiling.SupportFunction
variable {V : Type} [Fintype V] [Nonempty V]

private theorem abs_sub_le_variation (g : ℕ → ℝ) {a b : ℕ} (h : a ≤ b) :
    |g b - g a| ≤ ∑ k ∈ range b, |g (k + 1) - g k| - ∑ k ∈ range a, |g (k + 1) - g k| := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b _ ih =>
    rw [sum_range_succ]
    linarith [abs_sub_le (g (b + 1)) (g b) (g a)]

theorem two_mul_sub_le_variation (g : ℕ → ℝ) {n i j : ℕ} (hn : g n = g 0) (hi : i ≤ n) (hj : j ≤ n) :
    2 * |g i - g j| ≤ ∑ k ∈ range n, |g (k + 1) - g k| := by
  wlog hij : i ≤ j generalizing i j
  · rw [abs_sub_comm]
    exact this hj hi (le_of_not_ge hij)
  have h1 := abs_sub_le_variation g (Nat.zero_le i)
  have h2 := abs_sub_le_variation g hij
  have h3 := abs_sub_le_variation g hj
  have h4 := abs_sub_le (g i) (g 0) (g j)
  rw [hn] at h3
  rw [abs_sub_comm] at h2
  rw [sum_range_zero] at h1
  linarith

def Far (y : V → E2) (θ : ℝ) (p : E2) : Prop := p ∈ Set.range y ∧ ∀ v, dirForm θ (y v) ≤ dirForm θ p

omit [Fintype V] [Nonempty V] in
theorem Far.le {y : V → E2} {θ θ' : ℝ} {p q : E2} (hp : Far y θ p) (hq : Far y θ' q) :
    dirForm θ q ≤ dirForm θ p := by
  obtain ⟨⟨v, rfl⟩, -⟩ := hq
  exact hp.2 v

theorem Far.supp_eq {y : V → E2} {θ : ℝ} {p : E2} (hp : Far y θ p) : supp (Set.range y) θ = dirForm θ p :=
  le_antisymm (supp_range_le hp.2) (le_supp (isBounded_range y) hp.1 θ)

theorem exists_far (y : V → E2) : ∃ P : ℝ → E2, (∀ θ, Far y θ (P θ)) ∧ P (2 * π) = P 0 := by
  choose pick hpick using fun g : E2 → ℝ => Finite.exists_max fun v => g (y v)
  refine ⟨fun θ => y (pick (dirForm θ)), fun θ => ⟨⟨_, rfl⟩, hpick _⟩, ?_⟩
  have : dirForm (2 * π) = dirForm 0 := by
    funext p
    simp [dirForm]
  simp only [this]

private theorem sin_mul_dirForm (φ a b : ℝ) (e : E2) :
    sin (b - a) * dirForm φ e = sin (b - φ) * dirForm a e - sin (a - φ) * dirForm b e := by
  simp only [dirForm, sin_sub]
  ring

omit [Fintype V] [Nonempty V] in
theorem Far.anti {y : V → E2} {φ a b : ℝ} {p q : E2} (hp : Far y a p) (hq : Far y b q) (ha : φ ≤ a) (hab : a < b)
    (hb : b ≤ φ + π) : dirForm φ q ≤ dirForm φ p := by
  rcases ha.eq_or_lt with rfl | ha'
  · exact hp.le hq
  have hpos : 0 < sin (b - a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h1 : 0 ≤ sin (b - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h2 : 0 ≤ sin (a - φ) := sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have h3 : dirForm a (q - p) ≤ 0 := by rw [dirForm_sub]; linarith [hp.le hq]
  have h4 : 0 ≤ dirForm b (q - p) := by rw [dirForm_sub]; linarith [hq.le hp]
  have h5 : sin (b - a) * dirForm φ (q - p) ≤ 0 := by
    rw [sin_mul_dirForm]
    linarith [mul_nonpos_of_nonneg_of_nonpos h1 h3, mul_nonneg h2 h4]
  have h6 := nonpos_of_mul_nonpos_right h5 hpos
  rw [dirForm_sub] at h6
  linarith

private def climb (f : ℝ → ℝ) (φ M m θ : ℝ) : ℝ :=
  if θ ≤ φ then f θ else if θ ≤ φ + π then 2 * M - f θ else 2 * M + 2 * m + f θ

omit [Nonempty V] in
private theorem abs_sub_le_climb {y : V → E2} {P : ℝ → E2} (hP : ∀ θ, Far y θ (P θ)) {φ a b : ℝ}
    (hφ : φ ∈ Set.Ico 0 π) (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 2 * π) :
    |dirForm φ (P b) - dirForm φ (P a)| ≤
      climb (fun θ => dirForm φ (P θ)) φ (supp (Set.range y) φ) (supp (Set.range y) (φ + π)) b -
      climb (fun θ => dirForm φ (P θ)) φ (supp (Set.range y) φ) (supp (Set.range y) (φ + π)) a := by
  have hM : ∀ θ, dirForm φ (P θ) ≤ supp (Set.range y) φ := fun θ => le_supp (isBounded_range y) (hP θ).1 φ
  have hm : ∀ θ, -dirForm φ (P θ) ≤ supp (Set.range y) (φ + π) := fun θ =>
    dirForm_add_pi φ (P θ) ▸ le_supp (isBounded_range y) (hP θ).1 (φ + π)
  have up1 : b ≤ φ → dirForm φ (P a) ≤ dirForm φ (P b) := fun h => by
    have := (hP a).anti (φ := φ - π) (hP b) (by linarith [hφ.2]) hab (by linarith)
    have e := fun p => dirForm_add_pi (φ - π) p
    rw [sub_add_cancel] at e
    rw [e, e]
    linarith
  have down : φ < a → b ≤ φ + π → dirForm φ (P b) ≤ dirForm φ (P a) := fun h h' => (hP a).anti (hP b) h.le hab h'
  have up2 : φ + π < a → dirForm φ (P a) ≤ dirForm φ (P b) := fun h => by
    have := (hP a).anti (φ := φ + π) (hP b) h.le hab (by linarith [hφ.1])
    rw [dirForm_add_pi, dirForm_add_pi] at this
    linarith
  have := hM a; have := hM b; have := hm a; have := hm b
  rw [abs_le]
  simp only [climb]
  by_cases h1 : b ≤ φ
  · have := up1 h1
    rw [ite_eq_left h1, ite_eq_left (hab.le.trans h1)]
    constructor <;> linarith
  by_cases h2 : b ≤ φ + π
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (hab.le.trans h2)]
    split_ifs with h3
    · constructor <;> linarith
    · have := down (not_le.1 h3) h2
      constructor <;> linarith
  rw [ite_eq_right h1, ite_eq_right h2]
  split_ifs with h3 h4
  · constructor <;> linarith
  · constructor <;> linarith
  · have := up2 (not_le.1 h4)
    constructor <;> linarith

omit [Nonempty V] in
theorem variation_le_width {y : V → E2} {P : ℝ → E2} (hP : ∀ θ, Far y θ (P θ)) (hP0 : P (2 * π) = P 0) {n : ℕ}
    {t : ℕ → ℝ} (ht : StrictMono t) (h0 : t 0 = 0) (hn : t n = 2 * π) (φ : ℝ) :
    ∑ i ∈ range n, |dirForm φ (P (t (i + 1)) - P (t i))| ≤
      2 * (supp (Set.range y) φ + supp (Set.range y) (φ + π)) := by
  have hper : Function.Periodic (fun φ => 2 * (supp (Set.range y) φ + supp (Set.range y) (φ + π)) -
      ∑ i ∈ range n, |dirForm φ (P (t (i + 1)) - P (t i))|) π := fun φ => by
    simp only [dirForm_add_pi, abs_neg]
    rw [add_assoc φ, ← two_mul π, supp_periodic, add_comm (supp _ φ)]
  obtain ⟨ψ, hψ, e⟩ := hper.exists_mem_Ico₀ pi_pos φ
  rw [← sub_nonneg, e, sub_nonneg]
  set G := climb (fun θ => dirForm ψ (P θ)) ψ (supp (Set.range y) ψ) (supp (Set.range y) (ψ + π)) with hG
  calc ∑ i ∈ range n, |dirForm ψ (P (t (i + 1)) - P (t i))|
      ≤ ∑ i ∈ range n, (G (t (i + 1)) - G (t i)) := sum_le_sum fun i hi => by
        rw [dirForm_sub]
        exact abs_sub_le_climb hP hψ (h0 ▸ ht.monotone (Nat.zero_le i)) (ht (Nat.lt_succ_self i))
          (hn ▸ ht.monotone (mem_range.1 hi))
    _ = G (2 * π) - G 0 := by rw [sum_range_sub fun i => G (t i), h0, hn]
    _ = _ := by
        simp only [hG, climb]
        rw [ite_eq_left hψ.1, ite_eq_right (by linarith [hψ.2, pi_pos]), ite_eq_right (by linarith [hψ.2]), hP0]
        ring

private theorem exists_near {n : ℕ} (hn : 0 < n) {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (2 * π)) :
    ∃ i ≤ n, dist θ (i * (2 * π / n)) ≤ 2 * π / n := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hq : 0 ≤ θ / (2 * π / n) := div_nonneg hθ.1 hα.le
  refine ⟨⌊θ / (2 * π / n)⌋₊, Nat.floor_le_of_le ?_, ?_⟩
  · rw [div_le_iff₀ hα, mul_div_cancel₀ _ hn'.ne']
    exact hθ.2.le
  · have h1 := (le_div_iff₀ hα).1 (Nat.floor_le hq)
    have h2 := (div_lt_iff₀ hα).1 (Nat.lt_floor_add_one (θ / (2 * π / n)))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith

theorem exists_inscribed (y : V → E2) {η : ℝ} (hη : 0 < η) : ∃ (n : ℕ) (p : ℕ → E2), p n = p 0 ∧
    (∀ φ, ∑ i ∈ range n, |dirForm φ (p (i + 1) - p i)| ≤ 2 * (supp (Set.range y) φ + supp (Set.range y) (φ + π))) ∧
    ∀ θ, ∃ i ≤ n, supp (Set.range y) θ ≤ dirForm θ (p i) + η := by
  obtain ⟨P, hP, hP0⟩ := exists_far y
  obtain ⟨R, hR0, hR⟩ := (isBounded_range y).exists_pos_norm_le
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * R * (2 * π) / η)
  have hn' : (0 : ℝ) < n := lt_trans (by positivity) hn
  have hα : 0 < 2 * π / n := div_pos two_pi_pos hn'
  have hend : (n : ℝ) * (2 * π / n) = 2 * π := mul_div_cancel₀ _ hn'.ne'
  have hsmall : 4 * R * (2 * π / n) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ hn', mul_comm η, ← div_le_iff₀ hη]
    exact hn.le
  refine ⟨n, fun i => P (i * (2 * π / n)), by simp [hend, hP0], ?_, fun θ => ?_⟩
  · exact variation_le_width hP hP0 (t := fun i => i * (2 * π / n))
      (fun i j hij => mul_lt_mul_of_pos_right (Nat.cast_lt.2 hij) hα) (by simp) hend
  obtain ⟨k, hk, -⟩ := existsUnique_sub_zsmul_mem_Ico two_pi_pos θ 0
  rw [zero_add] at hk
  have hform : ∀ q, dirForm θ q = dirForm (θ - k • (2 * π)) q := fun q => by
    simp only [dirForm, zsmul_eq_mul, cos_sub_int_mul_two_pi, sin_sub_int_mul_two_pi]
  obtain ⟨i, hi, hd⟩ := exists_near (Nat.cast_pos.1 hn') hk
  have hmove : ∀ q ∈ Set.range y, 2 * ‖q‖ * dist (θ - k • (2 * π)) (i * (2 * π / n)) ≤ 2 * R * (2 * π / n) :=
    fun q hq => mul_le_mul (by linarith [hR q hq]) hd dist_nonneg (by positivity)
  refine ⟨i, hi, supp_range_le fun v => ?_⟩
  have h1 := dirForm_le_add_angle (θ - k • (2 * π)) (i * (2 * π / n)) (y v)
  have h2 := dirForm_le_add_angle (i * (2 * π / n)) (θ - k • (2 * π)) (P (i * (2 * π / n)))
  rw [dist_comm] at h2
  rw [hform, hform]
  linarith [(hP (i * (2 * π / n))).2 v, hmove _ ⟨v, rfl⟩, hmove _ (hP (i * (2 * π / n))).1]

end AbcFoundations.Spectral.Polygon
