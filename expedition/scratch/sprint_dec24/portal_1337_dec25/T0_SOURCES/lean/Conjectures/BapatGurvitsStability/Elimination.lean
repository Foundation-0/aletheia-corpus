import Conjectures.BapatGurvitsStability.Local
import Mathlib.Algebra.Order.Chebyshev

/-!
# Bapat–Gurvits stability: one elimination

Let `p` be a stable form of degree `n = m + 2` in `n` variables, positive on the closed orthant
away from zero, and `q = ∂_0 p |_{z_0 = 0}`.  Write `w = (0, 1, …, 1)`.  Under the normalization
`∂_0 p (w) = (n / (n - 1)) p (w)` the theorem `elim_data` compares the variance terms
`UU p = -∑ ∂_j² log p (1) - 1` and `UU q` through second-order data `W, W1, W3` of `p` at `w`.
In the notation of matrices (which are not used) with `S_i` the coefficient matrices at `w`,
`T_i = S_i - I / (n - 1)` and `H = X / tr X`, these are `W = ∑ tr T_i²`,
`W1 = -2 ∑ tr ((H - I / n) T_i²)` and `W3 = ∑ tr (S_i T_i²)`.
-/

namespace BapatGurvitsStability

open MvPolynomial

/-- `-∑ ∂_j² log p (1) - 1`. -/
noncomputable def UU {n : ℕ} (p : MvPolynomial (Fin n) ℝ) : ℝ := ∑ j, gg p j (fun _ => 1) - 1

/-- The point `(0, 1, …, 1)`. -/
def ww (m : ℕ) : Fin (m + 2) → ℝ := Fin.cons 0 fun _ => 1

variable {m : ℕ} {p : MvPolynomial (Fin (m + 2)) ℝ}

theorem ww_nonneg (j : Fin (m + 2)) : 0 ≤ ww m j := by
  refine Fin.cases ?_ (fun k => ?_) j <;> simp [ww]

@[simp] theorem ww_zero : ww m 0 = 0 := rfl

@[simp] theorem ww_succ (i : Fin (m + 1)) : ww m i.succ = 1 := rfl

theorem euler_w {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ} (hF : F.IsHomogeneous k) :
    ∑ i : Fin (m + 1), eval (ww m) (pderiv i.succ F) = k * eval (ww m) F := by
  have := congrArg (eval (ww m)) hF.sum_X_mul_pderiv
  rw [map_sum, Fin.sum_univ_succ] at this
  simpa using this

theorem euler_one {n k : ℕ} {F : MvPolynomial (Fin n) ℝ} (hF : F.IsHomogeneous k) :
    ∑ i, eval (fun _ => 1) (pderiv i F) = k * eval (fun _ => 1) F := by
  have := congrArg (eval (fun _ : Fin n => (1 : ℝ))) hF.sum_X_mul_pderiv
  rw [map_sum] at this
  simpa using this

/-- The direction `a e_0 + b w + c e_i`. -/
def dir (a b c : ℝ) (i : Fin (m + 1)) : Fin (m + 2) → ℝ :=
  Fin.cons a fun j => b + if j = i then c else 0

theorem dv_dir {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ} (hF : F.IsHomogeneous k) (a b c : ℝ)
    (i : Fin (m + 1)) : dv (dir a b c i) (ww m) F =
      a * eval (ww m) (pderiv 0 F) + b * (k * eval (ww m) F) +
        c * eval (ww m) (pderiv i.succ F) := by
  unfold dv
  rw [Fin.sum_univ_succ, ← euler_w hF]
  simp [dir, add_mul, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]

theorem dv2_dir {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ} (hF : F.IsHomogeneous (k + 1))
    (a b c : ℝ) (i : Fin (m + 1)) : dv2 (dir a b c i) (ww m) F =
      a * dv (dir a b c i) (ww m) (pderiv 0 F) + b * (k * dv (dir a b c i) (ww m) F) +
        c * dv (dir a b c i) (ww m) (pderiv i.succ F) := by
  have h1 : ∀ j, dv (dir a b c i) (ww m) (pderiv j F) =
      a * eval (ww m) (pderiv j (pderiv 0 F)) + b * (k * eval (ww m) (pderiv j F)) +
        c * eval (ww m) (pderiv j (pderiv i.succ F)) := by
    intro j
    have h2 : (pderiv j F).IsHomogeneous k := by simpa using IsHomogeneous.pderiv (i := j) hF
    rw [dv_dir h2, pderiv_comm 0 j, pderiv_comm i.succ j]
  calc dv2 (dir a b c i) (ww m) F = ∑ j, (a * (dir a b c i j * eval (ww m) (pderiv j (pderiv 0 F))) +
        b * (k * (dir a b c i j * eval (ww m) (pderiv j F))) +
        c * (dir a b c i j * eval (ww m) (pderiv j (pderiv i.succ F)))) :=
        Finset.sum_congr rfl fun j _ => by rw [h1]; ring
    _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          ← Finset.mul_sum, ← Finset.mul_sum]
        rfl

theorem pderiv_restr {n : ℕ} (i : Fin n) (F : MvPolynomial (Fin (n + 1)) ℝ) :
    pderiv i (TPos.restr F) = TPos.restr (pderiv i.succ F) := by
  classical
  unfold TPos.restr
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_mul, map_add, map_mul, map_mul]
    congr 2
    rw [aeval_X]
    refine Fin.cases ?_ (fun l => ?_) k
    · rw [Fin.cons_zero, map_zero, pderiv_X_of_ne (Fin.succ_ne_zero i).symm, map_zero]
    · rw [Fin.cons_succ]
      by_cases hl : l = i
      · subst hl; simp
      · rw [pderiv_X_of_ne hl, pderiv_X_of_ne (by simpa using hl), map_zero]

/-- The second-order data of one elimination. -/
theorem elim_data (h : TPos (m + 2) p)
    (hlam : eval (ww m) (pderiv 0 p) = ((m : ℝ) + 2) / (m + 1) * eval (ww m) p) :
    ∃ W W1 W3 : ℝ,
      (∀ c : ℝ, 0 ≤ (1 - (((m : ℝ) + 1) / (m + 2)) ^ 2 *
          (eval (ww m) (pderiv 0 (pderiv 0 p)) / eval (ww m) p) - 1 / (m + 2)) -
            c * W1 + c ^ 2 * W3) ∧
      W3 ≤ W ∧ (m = 1 → W3 = W / 2) ∧ (m = 0 → W = 0 ∧ W3 = 0) ∧
      (1 - 2 / ((m : ℝ) + 2)) * W + W1 ≤ UU (TPos.restr (pderiv 0 p)) ∧
      UU p ≤ (((m : ℝ) + 1) / (m + 2)) ^ 2 * (W + (m + 2) / (m + 1) + W1 +
          3 * ((m + 2) / (m + 1)) *
            ((m + 2) / (m + 1) * (m + 2 - lg p 0 (fun _ => 1)) - (m + 2))) +
        gg p 0 (fun _ => 1) - 1 := by
  classical
  set Z := eval (ww m) p with hZdef
  have hZ : 0 < Z := h.pos _ ww_nonneg ⟨(0 : Fin (m + 1)).succ, by rw [ww_succ]; exact zero_lt_one⟩
  have hr : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hn : (0 : ℝ) < (m : ℝ) + 2 := by positivity
  -- normalized derivatives
  let A : Fin (m + 1) → ℝ := fun i => eval (ww m) (pderiv i.succ p) / Z
  let B : Fin (m + 1) → ℝ := fun i => eval (ww m) (pderiv i.succ (pderiv i.succ p)) / Z
  let C3 : Fin (m + 1) → ℝ := fun i =>
    eval (ww m) (pderiv i.succ (pderiv i.succ (pderiv i.succ p))) / Z
  let l1 : Fin (m + 1) → ℝ := fun i => eval (ww m) (pderiv i.succ (pderiv 0 p)) / Z
  let l2 : Fin (m + 1) → ℝ := fun i =>
    eval (ww m) (pderiv i.succ (pderiv i.succ (pderiv 0 p))) / Z
  set κ : ℝ := eval (ww m) (pderiv 0 (pderiv 0 p)) / Z with hκ
  let k1 : Fin (m + 1) → ℝ := fun i => eval (ww m) (pderiv i.succ (pderiv 0 (pderiv 0 p))) / Z
  have eA : ∀ i, eval (ww m) (pderiv i.succ p) = A i * Z := fun i => by simp only [A]; field_simp
  have eB : ∀ i, eval (ww m) (pderiv i.succ (pderiv i.succ p)) = B i * Z :=
    fun i => by simp only [B]; field_simp
  have eC : ∀ i, eval (ww m) (pderiv i.succ (pderiv i.succ (pderiv i.succ p))) = C3 i * Z :=
    fun i => by simp only [C3]; field_simp
  have e1 : ∀ i, eval (ww m) (pderiv i.succ (pderiv 0 p)) = l1 i * Z :=
    fun i => by simp only [l1]; field_simp
  have e2 : ∀ i, eval (ww m) (pderiv i.succ (pderiv i.succ (pderiv 0 p))) = l2 i * Z :=
    fun i => by simp only [l2]; field_simp
  have ek : eval (ww m) (pderiv 0 (pderiv 0 p)) = κ * Z := by rw [hκ]; field_simp
  have ek1 : ∀ i, eval (ww m) (pderiv i.succ (pderiv 0 (pderiv 0 p))) = k1 i * Z :=
    fun i => by simp only [k1]; field_simp
  -- homogeneity
  have hd1 : ∀ j, (pderiv j p).IsHomogeneous (m + 1) := fun j => by
    simpa using IsHomogeneous.pderiv (i := j) h.hom
  have hd2 : ∀ j k, (pderiv j (pderiv k p)).IsHomogeneous m := fun j k => by
    simpa using IsHomogeneous.pderiv (i := j) (hd1 k)
  -- Euler sums
  have sA : ∑ i, A i = m + 2 := by
    simp only [A]; rw [← Finset.sum_div, euler_w h.hom]; push_cast; field_simp; rfl
  have sl1 : ∑ i, l1 i = m + 2 := by
    simp only [l1]; rw [← Finset.sum_div, euler_w (hd1 0), hlam]; push_cast; field_simp
  have sk1 : ∑ i, k1 i = m * κ := by
    simp only [k1]; rw [← Finset.sum_div, euler_w (hd2 0 0), hκ]; field_simp
  -- derived quantities
  let G : Fin (m + 1) → ℝ := fun i => A i ^ 2 - B i
  let A' : Fin (m + 1) → ℝ := fun i =>
    ((m : ℝ) + 1) / (m + 2) * l1 i - (m + 1) / (m + 2) * A i
  let B' : Fin (m + 1) → ℝ := fun i => ((m : ℝ) + 1) / (m + 2) * l2 i - m / (m + 2) * B i
  let G' : Fin (m + 1) → ℝ := fun i => 2 * A i * A' i - B' i
  let T3 : Fin (m + 1) → ℝ := fun i => (C3 i + 2 * A i ^ 3 - 3 * A i * B i) / 2
  let w3 : Fin (m + 1) → ℝ := fun i =>
    T3 i - 2 / ((m : ℝ) + 1) * G i + A i / ((m : ℝ) + 1) ^ 2
  have sA' : ∑ i, A' i = 0 := by
    simp only [A', Finset.sum_sub_distrib, ← Finset.mul_sum, sA, sl1]; ring
  have hwi : ∀ i : Fin (m + 1), 0 < ww m i.succ := fun i => by simp
  have hggw : ∀ i : Fin (m + 1), lg p i.succ (ww m) = A i ∧ gg p i.succ (ww m) = G i :=
    fun i => ⟨rfl, rfl⟩
  refine ⟨∑ i, G i - (m + 2) / (m + 1), ∑ i, G' i, ∑ i, w3 i, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- second derivative along modified lines
    intro c
    have hpt : ∀ i, 0 ≤ (((m : ℝ) + 1) / (m + 2)) ^ 2 * (k1 i - A i * κ) / 2 +
        ((m + 1) / (m + 2) ^ 2) * ((m + 1) * A i - m * l1 i) +
          c * (-G' i + 2 / ((m : ℝ) + 1) * A' i) + c ^ 2 * w3 i := by
      intro i
      set a : ℝ := ((m : ℝ) + 1) / (m + 2) with ha
      set b : ℝ := -(1 / ((m : ℝ) + 2)) - c / (m + 1) with hb
      have ha0 : 0 < a := by positivity
      obtain ⟨ε, hε, hε1⟩ : ∃ ε > 0, ε * (|b| + |c|) < 1 := by
        refine ⟨1 / (|b| + |c| + 1), by positivity, ?_⟩
        rw [div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]
        linarith
      have key := h.lg_second i.succ (ww m) (dir a b c i) ww_nonneg (hwi i) hε (by
        intro s hs
        have h1 : ∀ j : Fin (m + 1), 0 < ww m j.succ + s * dir a b c i j.succ := by
          intro j
          have h2 : |b + if j = i then c else 0| ≤ |b| + |c| := by
            refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
            split_ifs <;> simp
          have h3 : s * |b + if j = i then c else 0| < 1 :=
            lt_of_le_of_lt (mul_le_mul hs.2.le h2 (abs_nonneg _) hε.le) hε1
          have h4 : -(s * |b + if j = i then c else 0|) ≤ s * (b + if j = i then c else 0) := by
            rw [← mul_neg]
            exact mul_le_mul_of_nonneg_left (neg_abs_le _) hs.1.le
          simp only [ww_succ, dir, Fin.cons_succ]
          linarith
        refine ⟨fun j => ?_, h1 i⟩
        refine Fin.cases ?_ (fun k => (h1 k).le) j
        simp only [ww_zero, dir, Fin.cons_zero, zero_add]
        exact mul_nonneg hs.1.le ha0.le)
      rw [dv2_dir (k := m + 1) h.hom, dv2_dir (k := m) (hd1 i.succ), dv_dir h.hom,
        dv_dir (hd1 0), dv_dir (hd1 i.succ), dv_dir (hd2 0 i.succ), dv_dir (hd2 i.succ i.succ)]
        at key
      rw [pderiv_comm 0 i.succ p, pderiv_comm 0 i.succ (pderiv i.succ p),
        pderiv_comm 0 i.succ p, pderiv_comm 0 i.succ (pderiv 0 p)] at key
      rw [← hZdef, hlam, eA, eB, eC, e1, e2, ek, ek1] at key
      refine (mul_nonneg_iff_of_pos_left (show 0 < 2 * Z ^ 3 by positivity)).1 ?_
      refine key.trans_eq ?_
      simp only [w3, T3, G', A', B', G, ha, hb]
      push_cast
      field_simp
      ring
    have hsum := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hpt i
    refine hsum.trans_eq ?_
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, ← Finset.sum_mul, sA, sl1, sk1, sA']
    field_simp
    ring
  · -- `W3 ≤ W`
    have hpt : ∀ i, w3 i ≤ G i - 2 / ((m : ℝ) + 1) * A i + (m + 2) / ((m : ℝ) + 1) ^ 2 := by
      intro i
      have hθ : ∀ r, 1 ≤ h.rts i.succ (ww m) r := fun r => by
        simpa using h.le_rts i.succ (ww m) ww_nonneg r
      obtain ⟨h1, h2, h3⟩ := h.derivs i.succ (ww m) fun r => (zero_lt_one.trans_le (hθ r)).ne'
      set μ : Fin (m + 2) → ℝ := fun r => (h.rts i.succ (ww m) r)⁻¹
      have hμ : ∀ r, 0 ≤ μ r ∧ μ r ≤ 1 := fun r =>
        ⟨inv_nonneg.2 (zero_le_one.trans (hθ r)), inv_le_one_of_one_le₀ (hθ r)⟩
      have f1 : A i = ∑ r, μ r :=
        (congrArg (· / Z) h1).trans (mul_div_cancel_left₀ _ hZ.ne')
      have f2 : B i = (∑ r, μ r) ^ 2 - ∑ r, μ r ^ 2 :=
        (congrArg (· / Z) h2).trans (mul_div_cancel_left₀ _ hZ.ne')
      have f3 : C3 i = (∑ r, μ r) ^ 3 - 3 * (∑ r, μ r) * (∑ r, μ r ^ 2) + 2 * ∑ r, μ r ^ 3 :=
        (congrArg (· / Z) h3).trans (mul_div_cancel_left₀ _ hZ.ne')
      have g1 : w3 i = ∑ r, μ r * (μ r - 1 / ((m : ℝ) + 1)) ^ 2 := by
        have : ∀ r, μ r * (μ r - 1 / ((m : ℝ) + 1)) ^ 2 =
            μ r ^ 3 - 2 / ((m : ℝ) + 1) * μ r ^ 2 + μ r / ((m : ℝ) + 1) ^ 2 := fun r => by
          field_simp; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div]
        simp only [w3, T3, G, f1, f2, f3]
        ring
      have g2 : G i - 2 / ((m : ℝ) + 1) * A i + (m + 2) / ((m : ℝ) + 1) ^ 2 =
          ∑ r, (μ r - 1 / ((m : ℝ) + 1)) ^ 2 := by
        have : ∀ r, (μ r - 1 / ((m : ℝ) + 1)) ^ 2 =
            μ r ^ 2 - 2 / ((m : ℝ) + 1) * μ r + 1 / ((m : ℝ) + 1) ^ 2 := fun r => by
          field_simp; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        simp only [G, f1, f2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [g1, g2]
      refine Finset.sum_le_sum fun r _ => ?_
      exact mul_le_of_le_one_left (sq_nonneg _) (hμ r).2
    refine (Finset.sum_le_sum fun i _ => hpt i).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sA]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  · -- three variables
    rintro rfl
    have E1 := (Fin.sum_univ_two _).symm.trans (euler_w h.hom)
    have E2 := (Fin.sum_univ_two _).symm.trans (euler_w (hd1 (Fin.succ 0)))
    have E3 := (Fin.sum_univ_two _).symm.trans (euler_w (hd1 (Fin.succ 1)))
    have E4 := (Fin.sum_univ_two _).symm.trans (euler_w (hd2 (Fin.succ 0) (Fin.succ 0)))
    have E5 := (Fin.sum_univ_two _).symm.trans (euler_w (hd2 (Fin.succ 1) (Fin.succ 1)))
    have E6 := (Fin.sum_univ_two _).symm.trans (euler_w (hd2 (Fin.succ 1) (Fin.succ 0)))
    beta_reduce at E1 E2 E3 E4 E5 E6
    rw [pderiv_comm (Fin.succ 0) (Fin.succ 1) p] at E3
    rw [pderiv_comm (Fin.succ 0) (Fin.succ 1) (pderiv (Fin.succ 0) p)] at E6
    rw [pderiv_comm (Fin.succ 0) (Fin.succ 1) (pderiv (Fin.succ 1) p),
      pderiv_comm (Fin.succ 0) (Fin.succ 1) p] at E5
    rw [← hZdef, eA, eA] at E1
    rw [eA, eB] at E2
    rw [eA, eB] at E3
    rw [eB, eC] at E4
    rw [eB, eC] at E5
    set x12 := eval (ww 1) (pderiv (Fin.succ 1) (pderiv (Fin.succ 0) p))
    set x112 := eval (ww 1) (pderiv (Fin.succ 1) (pderiv (Fin.succ 0) (pderiv (Fin.succ 0) p)))
    set x122 := eval (ww 1) (pderiv (Fin.succ 1) (pderiv (Fin.succ 1) (pderiv (Fin.succ 0) p)))
    push_cast at E1 E2 E3 E4 E5 E6
    have F1 : A 1 = 3 - A 0 := by
      have : (A 0 + A 1 - 3) * Z = 0 := by linear_combination E1
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have F2 : B 1 = 6 - 4 * A 0 + B 0 := by
      have : (B 1 - (6 - 4 * A 0 + B 0)) * Z = 0 := by
        rw [F1] at E3; linear_combination E3 - E2
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have F3 : C3 1 = B 1 - 2 * A 0 + 2 * B 0 - C3 0 := by
      have : (C3 1 - (B 1 - 2 * A 0 + 2 * B 0 - C3 0)) * Z = 0 := by
        linear_combination E5 - E6 + E4 - E2
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have s2 : ∀ f : Fin (1 + 1) → ℝ, ∑ i, f i = f 0 + f 1 := fun f => Fin.sum_univ_two f
    rw [s2, s2]
    simp only [w3, T3, G]
    rw [F3, F2, F1]
    push_cast
    ring
  · -- two variables
    rintro rfl
    have E1 := (Fin.sum_univ_one _).symm.trans (euler_w h.hom)
    have E2 := (Fin.sum_univ_one _).symm.trans (euler_w (hd1 (Fin.succ 0)))
    have E4 := (Fin.sum_univ_one _).symm.trans (euler_w (hd2 (Fin.succ 0) (Fin.succ 0)))
    beta_reduce at E1 E2 E4
    rw [← hZdef, eA] at E1
    rw [eA, eB] at E2
    rw [eB, eC] at E4
    push_cast at E1 E2 E4
    have F1 : A 0 = 2 := by
      have : (A 0 - 2) * Z = 0 := by linear_combination E1
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have F2 : B 0 = 2 := by
      have : (B 0 - 2) * Z = 0 := by rw [F1] at E2; linear_combination E2
      rcases mul_eq_zero.1 this with h0 | h0
      · linarith
      · exact absurd h0 hZ.ne'
    have F3 : C3 0 = 0 := by
      have : C3 0 * Z = 0 := by linear_combination E4
      rcases mul_eq_zero.1 this with h0 | h0
      · exact h0
      · exact absurd h0 hZ.ne'
    have s1 : ∀ f : Fin (0 + 1) → ℝ, ∑ i, f i = f 0 := fun f => Fin.sum_univ_one f
    rw [s1, s1]
    simp only [w3, T3, G]
    rw [F3, F2, F1]
    norm_num
  · -- the eliminated polynomial
    have hq : ∀ F : MvPolynomial (Fin (m + 2)) ℝ,
        eval (fun _ => 1) (TPos.restr F) = eval (ww m) F := fun F => TPos.eval_restr F _
    let x : Fin (m + 1) → ℝ := fun i => ((m : ℝ) + 1) / (m + 2) * l1 i - A i
    have hpt : ∀ i, gg (TPos.restr (pderiv 0 p)) i (fun _ => 1) =
        (1 - 2 / ((m : ℝ) + 2)) * G i + G' i + x i ^ 2 := by
      intro i
      unfold gg lg
      rw [pderiv_restr, pderiv_restr, hq, hq, hq, e1, e2, hlam]
      simp only [G, G', A', B', x]
      field_simp
      ring
    have hx : ∑ i, x i = -1 := by
      simp only [x, Finset.sum_sub_distrib, ← Finset.mul_sum, sA, sl1]
      field_simp; ring
    have hcs : 1 ≤ ((m : ℝ) + 1) * ∑ i, x i ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
      rw [hx] at this
      simpa using this
    have hcs' : 1 / ((m : ℝ) + 1) ≤ ∑ i, x i ^ 2 := by
      rw [div_le_iff₀ hr]; linarith
    unfold UU
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h1 : (1 - 2 / ((m : ℝ) + 2)) * ((m + 2) / (m + 1)) + 1 / (m + 1) = 1 := by
      field_simp; ring
    nlinarith
  · -- the original polynomial
    have hM : (0 : ℝ) < ((m : ℝ) + 2) / (m + 1) := by positivity
    have hsc : ∀ {k : ℕ} {F : MvPolynomial (Fin (m + 2)) ℝ}, F.IsHomogeneous k →
        eval (fun _ => (((m : ℝ) + 2) / (m + 1))⁻¹) F =
          ((((m : ℝ) + 2) / (m + 1))⁻¹) ^ k * eval (fun _ => 1) F := by
      intro k F hF
      have := eval_smul_of_homogeneous hF (((m : ℝ) + 2) / (m + 1))⁻¹ (fun _ => 1)
      simpa using this
    have hp1 : 0 < eval (fun _ : Fin (m + 2) => (1 : ℝ)) p :=
      h.pos _ (fun _ => zero_le_one) ⟨0, zero_lt_one⟩
    have hlg : ∀ j, lg p j (fun _ => (((m : ℝ) + 2) / (m + 1))⁻¹) =
        ((m : ℝ) + 2) / (m + 1) * lg p j (fun _ => 1) := by
      intro j
      unfold lg
      rw [hsc h.hom, hsc (hd1 j), pow_succ _ (m + 1)]
      field_simp
    have hgg : ∀ j, gg p j (fun _ => (((m : ℝ) + 2) / (m + 1))⁻¹) =
        (((m : ℝ) + 2) / (m + 1)) ^ 2 * gg p j (fun _ => 1) := by
      intro j
      unfold gg
      rw [hlg, hsc h.hom, hsc (hd2 j j), pow_succ _ (m + 1), pow_succ _ m]
      field_simp
    have hpt : ∀ i : Fin (m + 1),
        3 * (((m : ℝ) + 2) / (m + 1)) * A i - G i +
          (3 * (((m : ℝ) + 2) / (m + 1)) * A' i - G' i) ≤
        3 * (((m : ℝ) + 2) / (m + 1)) * (((m : ℝ) + 2) / (m + 1) * lg p i.succ (fun _ => 1)) -
          (((m : ℝ) + 2) / (m + 1)) ^ 2 * gg p i.succ (fun _ => 1) := by
      intro i
      have hv : (fun j => ww m j +
          dir (((m : ℝ) + 1) / (m + 2)) (-(1 / ((m : ℝ) + 2))) 0 i j) =
          fun _ => (((m : ℝ) + 2) / (m + 1))⁻¹ := by
        funext j
        refine Fin.cases ?_ (fun k => ?_) j
        · simp [dir]
        · simp only [ww_succ, dir, Fin.cons_succ, ite_self, add_zero]
          field_simp; ring
      have hinv : (((m : ℝ) + 2) / (m + 1))⁻¹ ≤ 1 := by
        rw [inv_div, div_le_one hn]; linarith
      have key := h.gg_tangent i.succ (ww m)
        (dir (((m : ℝ) + 1) / (m + 2)) (-(1 / ((m : ℝ) + 2))) 0 i) ww_nonneg
        (fun j => by rw [congrFun hv j]; positivity) hM (by simpa using hinv)
        (by rw [congrFun hv i.succ])
      rw [hv, hlg, hgg, (hggw i).1, (hggw i).2, dv_dir h.hom, dv_dir (hd1 i.succ),
        dv_dir (hd2 i.succ i.succ), pderiv_comm 0 i.succ p,
        pderiv_comm 0 i.succ (pderiv i.succ p), pderiv_comm 0 i.succ p, ← hZdef, hlam, eA, eB,
        e1, e2] at key
      refine le_trans (le_of_eq ?_) key
      simp only [G', A', B']
      push_cast
      field_simp
      ring
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpt i
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, sA, sA'] at hsum
    have hlgs : ∑ i : Fin (m + 1), lg p i.succ (fun _ => 1) = m + 2 - lg p 0 (fun _ => 1) := by
      have := euler_one h.hom
      rw [Fin.sum_univ_succ] at this
      unfold lg
      rw [← Finset.sum_div]
      field_simp
      push_cast at this
      linarith
    rw [hlgs] at hsum
    have hU : UU p = ∑ i : Fin (m + 1), gg p i.succ (fun _ => 1) + gg p 0 (fun _ => 1) - 1 := by
      unfold UU; rw [Fin.sum_univ_succ]; ring
    rw [hU]
    set S1 := ∑ i : Fin (m + 1), gg p i.succ (fun _ => 1)
    set a := ((m : ℝ) + 1) / (m + 2) with ha
    have haM : ((m : ℝ) + 2) / (m + 1) = a⁻¹ := by rw [ha, inv_div]
    have ha0 : 0 < a := by positivity
    rw [haM] at hsum ⊢
    have h1 : S1 = a ^ 2 * (a⁻¹ ^ 2 * S1) := by field_simp
    have h2 : a ^ 2 * (a⁻¹ ^ 2 * S1) ≤ a ^ 2 * (∑ i, G i - a⁻¹ + a⁻¹ + ∑ i, G' i +
        3 * a⁻¹ * (a⁻¹ * (m + 2 - lg p 0 (fun _ => 1)) - (m + 2))) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith
    linarith

end BapatGurvitsStability
