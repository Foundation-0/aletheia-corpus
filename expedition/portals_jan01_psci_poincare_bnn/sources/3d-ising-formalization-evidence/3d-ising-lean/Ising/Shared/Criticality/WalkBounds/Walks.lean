import Ising.Shared.Foundations.GibbsModel

/-!
# The nonbacktracking walk bound and the subcritical buffer of EVAL-HT (sections 3, 4)

Upstream claim EVALUATED-HT-RADIAL-ANALYTICITY-v1, Part A, proves for
`K ∈ Ω_NB = {K ∈ (0, ∞)³ : e^{-2K_1} + e^{-2K_2} + e^{-2K_3} > 2}` the buffer
`β_c(K) ≥ 1 + d/(4S) > 1` (`S = Σ K_i`, `d = Σ e^{-2K_i} - 2`), from

* (11) `0 ≤ ⟨σ_x⟩⁺_{Λ,βJ} ≤ Σ_{n ≥ dist(x, Λᶜ)} W_n(βJ)` (high-temperature path inequality on a
  ghost multigraph; sections 1, 2 of the upstream proof);
* (12), (13) the direct anisotropic nonbacktracking bound: with `t_i = tanh K_i` and
  `a = 2 Σ_i t_i/(1 + t_i)`, if `a ≤ 1` then `W_n(K) ≤ 2 aⁿ`, and `Σ_{n ≥ L} W_n ≤ 2a^L/(1 - a)`
  for `a < 1`;
* (14) `a = 3 - Σ_i e^{-2K_i}`;
* (15) `a(λK) ≤ 1 - d/2 < 1` for `0 ≤ λ ≤ 1 + d/(4S)`.

This file proves the lattice-walk and real-variable parts (12)–(15), for walks given as
direction sequences: `W_n(K) = Σ_w ∏_{i < n} tanh K_{dir(w_i)}` over the nonbacktracking
sequences `w` of `n` signed unit steps (no step is the reversal of the previous one).

* `quickEvalHt_W_le`: `W_n(K) ≤ 2 aⁿ` when `K ≥ 0` and `a(K) ≤ 1`;
* `quickEvalHt_sum_W_le`: `Σ_{L ≤ n < N} W_n(K) ≤ 2 a^L/(1 - a)` when `a(K) < 1`;
* `quickEvalHt_a_eq`: `a(K) = 3 - Σ_i e^{-2K_i}`;
* `quickEvalHt_buffer`: for `K` with positive entries in `Ω_NB` and `λ ≤ 1 + d/(4S)`,
  `a(λK) ≤ 1 - d/2`; `quickEvalHt_walks_uniform`: hence, for `0 ≤ λ ≤ 1 + d/(4S)`,
  `W_n(λK) ≤ 2 (1 - d/2)ⁿ` and `Σ_{L ≤ n < N} W_n(λK) ≤ 4 (1 - d/2)^L/d` uniformly.

Not formalised here: the path inequality (9), the ghost identity (10) and their consequence
(11) for anisotropic plus states, the definition of `β_c(J)` through the plus spontaneous
magnetization, and the conclusion (16) `β_c ≥ 1 + d/(4S)`; also the holomorphy part, which needs
an anisotropic form of Ott's theorem.
-/

open Finset

namespace Ising3D

/-! ### Nonbacktracking walks -/

/-- The reversal `±e_i ↦ ∓e_i` of a signed lattice direction `(i, sign)`. -/
def quickEvalHt_rev (d : Fin 3 × Bool) : Fin 3 × Bool := (d.1, !d.2)

/-- The nonbacktracking direction sequences of length `n`: no step is the reversal of the
previous step. -/
def quickEvalHt_nbWalks (n : ℕ) : Finset (Fin n → Fin 3 × Bool) :=
  Finset.univ.filter fun w ↦ ∀ i j : Fin n, j.val = i.val + 1 → w j ≠ quickEvalHt_rev (w i)

/-- `W_n(K)`: the sum over the nonbacktracking walks of length `n` from a fixed vertex of the
product of the edge weights `tanh K_i` of their steps. -/
noncomputable def quickEvalHt_W (K : Fin 3 → ℝ) (n : ℕ) : ℝ :=
  ∑ w ∈ quickEvalHt_nbWalks n, ∏ i, Real.tanh (K (w i).1)

/-- `a(K) = Σ_{d ∈ ±e_i} t_d/(1 + t_d) = 2 Σ_i tanh K_i/(1 + tanh K_i)`. -/
noncomputable def quickEvalHt_a (K : Fin 3 → ℝ) : ℝ :=
  2 * ∑ i, Real.tanh (K i) / (1 + Real.tanh (K i))

/-- The walks of length `n` that may follow a step `d`: nonbacktracking and, if `n > 0`, not
starting with the reversal of `d`. -/
def quickEvalHt_nbAfter (n : ℕ) (d : Fin 3 × Bool) : Finset (Fin n → Fin 3 × Bool) :=
  (quickEvalHt_nbWalks n).filter fun w ↦ ∀ j : Fin n, j.val = 0 → w j ≠ quickEvalHt_rev d

/-- Prepending a step: `cons d w` is nonbacktracking iff `w` is a walk that may follow `d`. -/
theorem quickEvalHt_cons_mem {n : ℕ} (d : Fin 3 × Bool) (w : Fin n → Fin 3 × Bool) :
    (Fin.cons d w : Fin (n + 1) → Fin 3 × Bool) ∈ quickEvalHt_nbWalks (n + 1) ↔
      w ∈ quickEvalHt_nbAfter n d := by
  simp only [quickEvalHt_nbAfter, quickEvalHt_nbWalks, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro h
    refine ⟨fun i j hij ↦ ?_, fun j hj ↦ ?_⟩
    · have := h i.succ j.succ (by simp [hij])
      simpa using this
    · have := h 0 j.succ (by simp [hj])
      simpa using this
  · rintro ⟨h1, h2⟩ i j hij
    induction j using Fin.cases with
    | zero => simp at hij
    | succ j =>
      induction i using Fin.cases with
      | zero =>
        simp only [Fin.cons_succ, Fin.cons_zero]
        exact h2 j (by simpa using hij)
      | succ i =>
        simp only [Fin.cons_succ]
        exact h1 i j (by simpa using hij)

/-- The step `cons e w` may follow `d` iff `e` is not the reversal of `d`. -/
theorem quickEvalHt_after_cons {n : ℕ} (d e : Fin 3 × Bool) (w : Fin n → Fin 3 × Bool) :
    (∀ j : Fin (n + 1), j.val = 0 → (Fin.cons e w : Fin (n + 1) → Fin 3 × Bool) j ≠
      quickEvalHt_rev d) ↔ e ≠ quickEvalHt_rev d := by
  constructor
  · intro h
    simpa using h 0 rfl
  · intro he j hj
    rw [show j = 0 from Fin.ext hj, Fin.cons_zero]
    exact he

/-- **First-step decomposition.** A sum over the nonbacktracking walks of length `n + 1` is a sum
over the first step `d` and the walks of length `n` that may follow `d`. -/
theorem quickEvalHt_sum_nbWalks_succ {n : ℕ} (f : (Fin (n + 1) → Fin 3 × Bool) → ℝ) :
    ∑ w ∈ quickEvalHt_nbWalks (n + 1), f w =
      ∑ d : Fin 3 × Bool, ∑ w ∈ quickEvalHt_nbAfter n d, f (Fin.cons d w) := by
  have h1 : ∀ {m : ℕ} (s : Finset (Fin m → Fin 3 × Bool)) (g : (Fin m → Fin 3 × Bool) → ℝ),
      ∑ w ∈ s, g w = ∑ w, if w ∈ s then g w else 0 := by
    intro m s g
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [h1 (quickEvalHt_nbWalks (n + 1)),
    ← (Fin.consEquiv fun _ : Fin (n + 1) ↦ Fin 3 × Bool).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [h1 (quickEvalHt_nbAfter n d)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp only [Fin.consEquiv_apply, quickEvalHt_cons_mem]

/-! ### The bound `W_n ≤ 2 aⁿ` -/

/-- The weight `t_d = tanh K_i` of a signed direction `d = ±e_i`. -/
noncomputable def quickEvalHt_t (K : Fin 3 → ℝ) (d : Fin 3 × Bool) : ℝ := Real.tanh (K d.1)

/-- The restricted walk sums `R_n(d) = Σ_{w may follow d} ∏ t_{w_i}`. -/
noncomputable def quickEvalHt_R (K : Fin 3 → ℝ) (n : ℕ) (d : Fin 3 × Bool) : ℝ :=
  ∑ w ∈ quickEvalHt_nbAfter n d, ∏ i, quickEvalHt_t K (w i)

/-- The weight of `cons d w` is `t_d` times the weight of `w`. -/
theorem quickEvalHt_prod_cons (K : Fin 3 → ℝ) {n : ℕ} (d : Fin 3 × Bool)
    (w : Fin n → Fin 3 × Bool) :
    ∏ i, quickEvalHt_t K ((Fin.cons d w : Fin (n + 1) → Fin 3 × Bool) i) =
      quickEvalHt_t K d * ∏ i, quickEvalHt_t K (w i) := by
  rw [Fin.prod_univ_succ, Fin.cons_zero]
  simp only [Fin.cons_succ]

/-- `W_{n+1} = Σ_d t_d R_n(d)`. -/
theorem quickEvalHt_W_succ (K : Fin 3 → ℝ) (n : ℕ) :
    quickEvalHt_W K (n + 1) = ∑ d, quickEvalHt_t K d * quickEvalHt_R K n d := by
  rw [quickEvalHt_W, quickEvalHt_sum_nbWalks_succ]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [quickEvalHt_R, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  exact quickEvalHt_prod_cons K d w

/-- `R_{n+1}(d) = Σ_{e ≠ -d} t_e R_n(e)`. -/
theorem quickEvalHt_R_succ (K : Fin 3 → ℝ) (n : ℕ) (d : Fin 3 × Bool) :
    quickEvalHt_R K (n + 1) d = ∑ e, if e = quickEvalHt_rev d then 0 else
      quickEvalHt_t K e * quickEvalHt_R K n e := by
  rw [quickEvalHt_R, quickEvalHt_nbAfter, Finset.sum_filter, quickEvalHt_sum_nbWalks_succ]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  by_cases he : e = quickEvalHt_rev d
  · simp only [he, ↓reduceIte]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    split_ifs with hc
    · exact absurd rfl ((quickEvalHt_after_cons d (quickEvalHt_rev d) w).mp hc)
    · rfl
  · simp only [he, ↓reduceIte]
    rw [quickEvalHt_R, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    split_ifs with hc
    · exact quickEvalHt_prod_cons K e w
    · exact absurd ((quickEvalHt_after_cons d e w).mpr he) hc

/-- `Σ_d t_d/(1 + t_d) = a`. -/
theorem quickEvalHt_sum_dir (K : Fin 3 → ℝ) :
    ∑ d : Fin 3 × Bool, quickEvalHt_t K d / (1 + quickEvalHt_t K d) = quickEvalHt_a K := by
  rw [Fintype.sum_prod_type, quickEvalHt_a, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [quickEvalHt_t, Fintype.sum_bool]
  ring

/-- **The nonbacktracking bound (13).** If `K ≥ 0` and `a(K) ≤ 1`, then
`R_n(d) ≤ 2 aⁿ/(1 + t_d)` for every direction `d`, and `W_n(K) ≤ 2 aⁿ` for every `n`. -/
theorem quickEvalHt_R_le {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (ha : quickEvalHt_a K ≤ 1) (n : ℕ)
    (d : Fin 3 × Bool) :
    quickEvalHt_R K n d ≤ 2 * quickEvalHt_a K ^ n / (1 + quickEvalHt_t K d) := by
  have ht0 : ∀ e, 0 ≤ quickEvalHt_t K e := fun e ↦ by
    rw [quickEvalHt_t, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (hK _)) (Real.cosh_pos _).le
  have ht1 : ∀ e, quickEvalHt_t K e ≤ 1 := fun e ↦ (Real.tanh_lt_one _).le
  induction n generalizing d with
  | zero =>
    have h1 : quickEvalHt_R K 0 d = 1 := by
      rw [quickEvalHt_R, Finset.sum_eq_single (fun i ↦ Fin.elim0 i)]
      · simp
      · intro w _ hw
        exact absurd (funext fun i ↦ Fin.elim0 i) hw
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun i ↦ i.elim0⟩, fun j ↦ j.elim0⟩) h
    rw [h1, pow_zero, mul_one, le_div_iff₀ (by linarith [ht0 d])]
    linarith [ht1 d]
  | succ n ih =>
    rw [quickEvalHt_R_succ]
    have hrev : quickEvalHt_t K (quickEvalHt_rev d) = quickEvalHt_t K d := rfl
    have hpos : ∀ e, 0 < 1 + quickEvalHt_t K e := fun e ↦ by linarith [ht0 e]
    have hstep : ∀ e, (if e = quickEvalHt_rev d then 0 else
        quickEvalHt_t K e * quickEvalHt_R K n e) ≤
        2 * quickEvalHt_a K ^ n * ((if e = quickEvalHt_rev d then 0 else
          quickEvalHt_t K e / (1 + quickEvalHt_t K e))) := by
      intro e
      split_ifs
      · simp
      · calc quickEvalHt_t K e * quickEvalHt_R K n e
            ≤ quickEvalHt_t K e * (2 * quickEvalHt_a K ^ n / (1 + quickEvalHt_t K e)) :=
              mul_le_mul_of_nonneg_left (ih e) (ht0 e)
          _ = _ := by ring
    refine (Finset.sum_le_sum fun e _ ↦ hstep e).trans ?_
    have hsum : ∑ e : Fin 3 × Bool, (if e = quickEvalHt_rev d then 0 else
        quickEvalHt_t K e / (1 + quickEvalHt_t K e)) =
        quickEvalHt_a K - quickEvalHt_t K d / (1 + quickEvalHt_t K d) := by
      rw [← quickEvalHt_sum_dir, Finset.sum_ite, Finset.sum_const_zero, zero_add,
        Finset.filter_ne', Finset.sum_erase_eq_sub (Finset.mem_univ _), hrev]
    have ha0 : 0 ≤ quickEvalHt_a K := by
      rw [← quickEvalHt_sum_dir]
      exact Finset.sum_nonneg fun e _ ↦ div_nonneg (ht0 e) (hpos e).le
    have hx : quickEvalHt_a K - quickEvalHt_t K d / (1 + quickEvalHt_t K d) ≤
        quickEvalHt_a K / (1 + quickEvalHt_t K d) := by
      have hne := (hpos d).ne'
      have h : quickEvalHt_a K / (1 + quickEvalHt_t K d) -
          (quickEvalHt_a K - quickEvalHt_t K d / (1 + quickEvalHt_t K d)) =
          (1 - quickEvalHt_a K) * quickEvalHt_t K d / (1 + quickEvalHt_t K d) := by
        field_simp
        ring
      have : 0 ≤ (1 - quickEvalHt_a K) * quickEvalHt_t K d / (1 + quickEvalHt_t K d) :=
        div_nonneg (mul_nonneg (by linarith) (ht0 d)) (hpos d).le
      linarith
    rw [← Finset.mul_sum, hsum]
    calc 2 * quickEvalHt_a K ^ n * (quickEvalHt_a K - quickEvalHt_t K d /
          (1 + quickEvalHt_t K d))
        ≤ 2 * quickEvalHt_a K ^ n * (quickEvalHt_a K / (1 + quickEvalHt_t K d)) :=
          mul_le_mul_of_nonneg_left hx (by positivity)
      _ = 2 * quickEvalHt_a K ^ (n + 1) / (1 + quickEvalHt_t K d) := by ring

/-- `W_0 = 1`: the empty walk. -/
theorem quickEvalHt_W_zero (K : Fin 3 → ℝ) : quickEvalHt_W K 0 = 1 := by
  rw [quickEvalHt_W, Finset.sum_eq_single (fun i ↦ Fin.elim0 i)]
  · simp
  · intro w _ hw
    exact absurd (funext fun i ↦ Fin.elim0 i) hw
  · intro h
    exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i ↦ i.elim0⟩) h

/-- **The nonbacktracking bound (13): `W_n(K) ≤ 2 aⁿ`** for `K ≥ 0` with `a(K) ≤ 1`. -/
theorem quickEvalHt_W_le {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (ha : quickEvalHt_a K ≤ 1)
    (n : ℕ) : quickEvalHt_W K n ≤ 2 * quickEvalHt_a K ^ n := by
  have ht0 : ∀ e, 0 ≤ quickEvalHt_t K e := fun e ↦ by
    rw [quickEvalHt_t, Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (hK _)) (Real.cosh_pos _).le
  rcases n with _ | n
  · rw [quickEvalHt_W_zero]
    norm_num
  rw [quickEvalHt_W_succ]
  calc ∑ d, quickEvalHt_t K d * quickEvalHt_R K n d
      ≤ ∑ d, quickEvalHt_t K d * (2 * quickEvalHt_a K ^ n / (1 + quickEvalHt_t K d)) :=
        Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_left (quickEvalHt_R_le hK ha n d)
          (ht0 d)
    _ = 2 * quickEvalHt_a K ^ n *
          ∑ d : Fin 3 × Bool, quickEvalHt_t K d / (1 + quickEvalHt_t K d) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun d _ ↦ ?_
        ring
    _ = 2 * quickEvalHt_a K ^ (n + 1) := by
        rw [quickEvalHt_sum_dir]
        ring

/-- `a(K) ≥ 0` for `K ≥ 0`. -/
theorem quickEvalHt_a_nonneg {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) : 0 ≤ quickEvalHt_a K := by
  rw [quickEvalHt_a]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ ?_)
  have ht : 0 ≤ Real.tanh (K i) := by
    rw [Real.tanh_eq_sinh_div_cosh]
    exact div_nonneg (Real.sinh_nonneg_iff.mpr (hK i)) (Real.cosh_pos _).le
  exact div_nonneg ht (by linarith)

/-- **Tail bound (13).** If `K ≥ 0` and `a(K) < 1`, then `Σ_{L ≤ n < N} W_n(K) ≤ 2 a^L/(1 - a)`
for all `L, N`. -/
theorem quickEvalHt_sum_W_le {K : Fin 3 → ℝ} (hK : ∀ i, 0 ≤ K i) (ha : quickEvalHt_a K < 1)
    (L N : ℕ) :
    ∑ n ∈ Finset.Ico L N, quickEvalHt_W K n ≤ 2 * quickEvalHt_a K ^ L / (1 - quickEvalHt_a K) := by
  have ha0 := quickEvalHt_a_nonneg hK
  have h1a : 0 < 1 - quickEvalHt_a K := by linarith
  refine (Finset.sum_le_sum fun n _ ↦ quickEvalHt_W_le hK ha.le n).trans ?_
  rw [← Finset.mul_sum]
  rcases le_or_gt L N with hLN | hLN
  · rw [geom_sum_Ico' ha.ne hLN, mul_div_assoc']
    refine div_le_div_of_nonneg_right ?_ h1a.le
    have : 0 ≤ quickEvalHt_a K ^ N := pow_nonneg ha0 N
    linarith
  · rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, mul_zero]
    positivity

/-! ### The variable `a` and the subcritical buffer -/

/-- `2 tanh x/(1 + tanh x) = 1 - e^{-2x}`. -/
theorem quickEvalHt_two_tanh_div (x : ℝ) :
    2 * (Real.tanh x / (1 + Real.tanh x)) = 1 - Real.exp (-2 * x) := by
  have hy := Real.exp_pos x
  have h1 : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have h2 : Real.exp (-2 * x) = Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add]
    ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, h2, h1]
  have h3 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  have h4 : Real.exp x + (Real.exp x)⁻¹ + (Real.exp x - (Real.exp x)⁻¹) ≠ 0 := by
    have : Real.exp x + (Real.exp x)⁻¹ + (Real.exp x - (Real.exp x)⁻¹) = 2 * Real.exp x := by
      ring
    rw [this]
    positivity
  field_simp
  ring

/-- **(14): `a(K) = 3 - Σ_i e^{-2K_i}`.** -/
theorem quickEvalHt_a_eq (K : Fin 3 → ℝ) :
    quickEvalHt_a K = 3 - ∑ i, Real.exp (-2 * K i) := by
  rw [quickEvalHt_a, Finset.mul_sum]
  simp only [quickEvalHt_two_tanh_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin]
  norm_num

/-- **The subcritical buffer (15).** Let `K_i > 0` with `d = Σ_i e^{-2K_i} - 2 > 0` and put
`S = Σ_i K_i`. For every `λ ≤ 1 + d/(4S)` (in particular `0 < λ ≤ 1 + d/(4S)`),
`a(λK) ≤ 1 - d/2 < 1`. -/
theorem quickEvalHt_buffer {K : Fin 3 → ℝ} (hK : ∀ i, 0 < K i)
    (hd : 2 < ∑ i, Real.exp (-2 * K i)) {l : ℝ}
    (hl : l ≤ 1 + (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i)) :
    quickEvalHt_a (fun i ↦ l * K i) ≤ 1 - (∑ i, Real.exp (-2 * K i) - 2) / 2 := by
  set d := ∑ i, Real.exp (-2 * K i) - 2 with hdd
  set S := ∑ i, K i with hS
  have hS0 : 0 < S := Finset.sum_pos (fun i _ ↦ hK i) Finset.univ_nonempty
  set ε := d / (4 * S) with hε
  have hε0 : 0 ≤ ε := div_nonneg (by linarith) (by linarith)
  have hterm : ∀ i, Real.exp (-2 * K i) - 2 * ε * K i ≤ Real.exp (-2 * (l * K i)) := by
    intro i
    have hKi := hK i
    have e1 : Real.exp (-2 * ((1 + ε) * K i)) ≤ Real.exp (-2 * (l * K i)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have e2 : Real.exp (-2 * ((1 + ε) * K i)) =
        Real.exp (-2 * K i) * Real.exp (-(2 * ε * K i)) := by
      rw [← Real.exp_add]
      ring_nf
    have e3 : 1 - 2 * ε * K i ≤ Real.exp (-(2 * ε * K i)) := by
      have := Real.add_one_le_exp (-(2 * ε * K i))
      linarith
    have e4 : Real.exp (-2 * K i) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have e5 : 0 ≤ 2 * ε * K i := by positivity
    have e6 : Real.exp (-2 * K i) * (1 - 2 * ε * K i) ≤
        Real.exp (-2 * K i) * Real.exp (-(2 * ε * K i)) :=
      mul_le_mul_of_nonneg_left e3 (Real.exp_pos _).le
    nlinarith [Real.exp_pos (-2 * K i)]
  rw [quickEvalHt_a_eq]
  have hsum : ∑ i, Real.exp (-2 * K i) - 2 * ε * S ≤ ∑ i, Real.exp (-2 * (l * K i)) := by
    rw [hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ hterm i
  have hεS : 2 * ε * S = d / 2 := by
    rw [hε]
    field_simp
    ring
  linarith

/-- **Uniform subcritical walk bound.** For `K_i > 0` with `d = Σ_i e^{-2K_i} - 2 > 0` and every
`0 ≤ λ ≤ 1 + d/(4S)`: `W_n(λK) ≤ 2 (1 - d/2)ⁿ` for all `n`, and
`Σ_{L ≤ n < N} W_n(λK) ≤ 4 (1 - d/2)^L / d`. -/
theorem quickEvalHt_walks_uniform {K : Fin 3 → ℝ} (hK : ∀ i, 0 < K i)
    (hd : 2 < ∑ i, Real.exp (-2 * K i)) {l : ℝ} (hl0 : 0 ≤ l)
    (hl : l ≤ 1 + (∑ i, Real.exp (-2 * K i) - 2) / (4 * ∑ i, K i)) :
    (∀ n, quickEvalHt_W (fun i ↦ l * K i) n ≤
      2 * (1 - (∑ i, Real.exp (-2 * K i) - 2) / 2) ^ n) ∧
    ∀ L N, ∑ n ∈ Finset.Ico L N, quickEvalHt_W (fun i ↦ l * K i) n ≤
      4 * (1 - (∑ i, Real.exp (-2 * K i) - 2) / 2) ^ L / (∑ i, Real.exp (-2 * K i) - 2) := by
  have hb := quickEvalHt_buffer hK hd hl
  have hlK : ∀ i, 0 ≤ l * K i := fun i ↦ mul_nonneg hl0 (hK i).le
  have ha0 := quickEvalHt_a_nonneg hlK
  set d := ∑ i, Real.exp (-2 * K i) - 2 with hdd
  have hd0 : 0 < d := by linarith
  have ha1 : quickEvalHt_a (fun i ↦ l * K i) < 1 := by linarith
  refine ⟨fun n ↦ (quickEvalHt_W_le hlK ha1.le n).trans ?_, fun L N ↦ ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 hb n) (by norm_num)
  · refine (quickEvalHt_sum_W_le hlK ha1 L N).trans ?_
    have h1 : 2 * quickEvalHt_a (fun i ↦ l * K i) ^ L ≤ 2 * (1 - d / 2) ^ L :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha0 hb L) (by norm_num)
    have h2 : d / 2 ≤ 1 - quickEvalHt_a (fun i ↦ l * K i) := by linarith
    calc 2 * quickEvalHt_a (fun i ↦ l * K i) ^ L / (1 - quickEvalHt_a (fun i ↦ l * K i))
        ≤ 2 * (1 - d / 2) ^ L / (d / 2) :=
          div_le_div₀ (by have := pow_nonneg (ha0.trans hb) L; linarith) h1 (by linarith) h2
      _ = 4 * (1 - d / 2) ^ L / d := by
          field_simp
          ring

end Ising3D
