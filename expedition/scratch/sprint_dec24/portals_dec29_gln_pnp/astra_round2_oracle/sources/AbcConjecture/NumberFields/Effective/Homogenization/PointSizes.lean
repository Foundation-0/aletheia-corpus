import AbcConjecture.NumberFields.Effective.Homogenization.StatementDatum

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.E.Homog
open AbcFoundations MvPolynomial

theorem log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2 * Real.sqrt x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp
  · have h1 := Real.log_sqrt hx
    have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 h)
    linarith

theorem log_bounds {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k)
    (hJ : (((10 ^ 4 * k ^ 8 * (Q' + 1)) ^ 2 : ℕ) : ℝ) ≤ J) (hq : 1 < q)
    (hqJ : (q : ℝ) ≤ 2 * (scH k * J) ^ 10) :
    0 < Real.log q ∧ Real.log q ≤ homogenisationEta k * J ∧ Q' * Real.log q ≤ J ∧ (Q' : ℝ) * k ^ 2 ≤ J ∧ 0 < J := by
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = 10 ^ 4 * (k : ℝ) ^ 8 * (Q' + 1) := ⟨_, rfl⟩
  have hJ' : m ^ 2 ≤ J := by rw [hm]; push_cast at hJ; norm_num at hJ ⊢; linarith
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hk8 : (1 : ℝ) ≤ (k : ℝ) ^ 8 := one_le_pow₀ hk1
  have hk68 : (k : ℝ) ^ 6 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk28 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 8 := pow_le_pow_right₀ hk1 (by norm_num)
  have hk18 : (k : ℝ) ≤ (k : ℝ) ^ 8 := by simpa using pow_le_pow_right₀ hk1 (show 1 ≤ 8 by norm_num)
  have hQ0 : (0 : ℝ) ≤ Q' := Nat.cast_nonneg _
  have hm1 : 10 ^ 4 * (k : ℝ) ^ 8 ≤ m := by rw [hm]; nlinarith
  have hmQ : 10 ^ 4 * ((Q' : ℝ) + 1) ≤ m := by rw [hm]; nlinarith
  have hmk : (Q' : ℝ) * k ^ 2 ≤ m := by rw [hm]; nlinarith [mul_le_mul_of_nonneg_left hk28 hQ0]
  have hm0 : 1 ≤ m := by linarith
  have hJm : m ≤ J := by nlinarith
  have hS : m ≤ Real.sqrt J := by
    have h := Real.sqrt_le_sqrt hJ'
    rwa [Real.sqrt_sq (by linarith)] at h
  have hSS : Real.sqrt J * Real.sqrt J = J := Real.mul_self_sqrt (by linarith)
  have hS1 : 1 ≤ Real.sqrt J := by linarith
  have hsc : (scH k : ℝ) = 4 * k := by unfold scH; push_cast; ring
  have hW0 : 0 < (scH k : ℝ) * J := by rw [hsc]; exact mul_pos (by linarith) (by linarith)
  have hW : (scH k : ℝ) * J ≤ J * J := by
    rw [hsc]; exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hL : 0 < Real.log q := Real.log_pos (by exact_mod_cast hq)
  have h1 : Real.log q ≤ Real.log 2 + 10 * Real.log ((scH k : ℝ) * J) := by
    calc Real.log q ≤ Real.log (2 * ((scH k : ℝ) * J) ^ 10) := Real.log_le_log hq0 hqJ
      _ = Real.log 2 + 10 * Real.log ((scH k : ℝ) * J) := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hW0.ne'), Real.log_pow]; push_cast; ring
  have h2 : Real.log ((scH k : ℝ) * J) ≤ 2 * Real.log J := by
    calc Real.log ((scH k : ℝ) * J) ≤ Real.log (J * J) := Real.log_le_log hW0 hW
      _ = 2 * Real.log J := by rw [Real.log_mul (by linarith) (by linarith)]; ring
  have h3 : Real.log J ≤ 2 * Real.sqrt J := log_le_two_sqrt (by linarith)
  have h4 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have h5 : Real.log q ≤ 41 * Real.sqrt J := by linarith
  have h6 : m * Real.log q ≤ 41 * J := by
    calc m * Real.log q ≤ Real.sqrt J * (41 * Real.sqrt J) := mul_le_mul hS h5 hL.le (by linarith)
      _ = 41 * (Real.sqrt J * Real.sqrt J) := by ring
      _ = 41 * J := by rw [hSS]
  refine ⟨hL, ?_, ?_, by linarith, by linarith⟩
  · have h7 : 1640 * (k : ℝ) ^ 6 ≤ m := by nlinarith
    have h8 := mul_le_mul_of_nonneg_right h7 hL.le
    unfold homogenisationEta
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    nlinarith
  · have h8 := mul_le_mul_of_nonneg_right (show 41 * (Q' : ℝ) ≤ m by linarith) hL.le
    nlinarith

theorem ceilExponent_mul_log_bounds {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJ : 0 ≤ J)
    (hr : (0 : ℝ) < homogenizationDegree n k) :
    J / homogenizationDegree n k ≤ iQ n k q J * Real.log q ∧ (iQ n k q J : ℝ) * Real.log q ≤ J / homogenizationDegree n k + Real.log q := by
  have h0 : 0 ≤ J / ((homogenizationDegree n k : ℝ) * Real.log q) := div_nonneg hJ (mul_pos hr hL).le
  have h1 := Nat.le_ceil (J / ((homogenizationDegree n k : ℝ) * Real.log q))
  have h2 := Nat.ceil_lt_add_one h0
  have he : J / ((homogenizationDegree n k : ℝ) * Real.log q) * Real.log q = J / homogenizationDegree n k := by
    field_simp
  unfold iQ
  constructor
  · calc J / homogenizationDegree n k = J / ((homogenizationDegree n k : ℝ) * Real.log q) * Real.log q := he.symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 hL.le
  · calc (⌈J / ((homogenizationDegree n k : ℝ) * Real.log q)⌉₊ : ℝ) * Real.log q
        ≤ (J / ((homogenizationDegree n k : ℝ) * Real.log q) + 1) * Real.log q := mul_le_mul_of_nonneg_right h2.le hL.le
      _ = J / homogenizationDegree n k + Real.log q := by rw [add_mul, he, one_mul]

theorem div_homogenisationScale_mul {k : ℕ} (hk : 1 ≤ k) (x J : ℝ) : x / scH k * (scH k * J) = x * J := by
  have : (0 : ℝ) < scH k := by unfold scH; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem quarter_mul {k : ℕ} (hk : 1 ≤ k) (J : ℝ) : 1 / (4 * (scH k : ℝ)) * (scH k * J) = J / 4 := by
  have : (0 : ℝ) < scH k := by unfold scH; exact_mod_cast (show 0 < 4 * k by omega)
  field_simp

theorem le_homogenisationScale_mul {k : ℕ} (hk : 1 ≤ k) {J : ℝ} (hJ : 0 ≤ J) : J ≤ scH k * J :=
  le_mul_of_one_le_left hJ (by unfold scH; exact_mod_cast (show 1 ≤ 4 * k by omega))

theorem lp_eq_log_of_pos {U : ℤ} (h : 0 < U) : lp U = Real.log U := by
  have h1 : (1 : ℝ) ≤ U := by exact_mod_cast h
  rw [lp, abs_of_pos (by linarith), max_eq_right h1]

theorem mul_log_le_lp {q i : ℕ} (hq : 0 < q) {U : ℤ} (h : (q : ℤ) ^ i ≤ U) :
    (i : ℝ) * Real.log q ≤ lp U := by
  have h1 : ((q : ℝ) ^ i) ≤ max 1 |(U : ℝ)| :=
    le_max_of_le_right ((show ((q : ℝ) ^ i) ≤ U by exact_mod_cast h).trans (le_abs_self _))
  rw [lp, ← Real.log_pow]
  exact Real.log_le_log (pow_pos (by exact_mod_cast hq) _) h1

theorem lp_le_mul_log {q i : ℕ} (hq : 0 < q) {y : ℤ} (h : |y| ≤ (q : ℤ) ^ i) :
    lp y ≤ i * Real.log q := by
  have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ i := one_le_pow₀ (by exact_mod_cast hq)
  have h1 : max 1 |(y : ℝ)| ≤ (q : ℝ) ^ i :=
    max_le hq1 (by exact_mod_cast h)
  rw [lp, ← Real.log_pow]
  exact Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) h1

theorem abs_le_pow_of_lp_le {q m : ℕ} (hq : 0 < q) {x : ℤ} (h : lp x ≤ m * Real.log q) :
    |(x : ℝ)| ≤ (q : ℝ) ^ m := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : max 1 |(x : ℝ)| = Real.exp (lp x) := by
    rw [lp, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  have h2 : Real.exp ((m : ℝ) * Real.log q) = (q : ℝ) ^ m := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hq0 _)]
  calc |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
    _ = Real.exp (lp x) := h1
    _ ≤ Real.exp ((m : ℝ) * Real.log q) := Real.exp_le_exp.2 h
    _ = (q : ℝ) ^ m := h2

theorem abs_le_exp_of_lp_le {c : ℤ} {Qc : ℕ} {J : ℝ} (hQc : 0 < Qc) (h : (Qc : ℝ) * lp c ≤ J) :
    |(c : ℝ)| ≤ Real.exp (J / Qc) := by
  have h1 : lp c ≤ J / Qc := by
    rw [le_div_iff₀ (by exact_mod_cast hQc)]; linarith
  have h2 : max 1 |(c : ℝ)| = Real.exp (lp c) := by
    rw [lp, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  calc |(c : ℝ)| ≤ max 1 |(c : ℝ)| := le_max_right _ _
    _ = Real.exp (lp c) := h2
    _ ≤ Real.exp (J / Qc) := Real.exp_le_exp.2 h1

theorem card_support_le_pow_of_totalDegree_le {ι : Type} [Fintype ι] (U : MvPolynomial ι ℤ) {k : ℕ}
    (h : U.totalDegree ≤ k) : U.support.card ≤ (k + 1) ^ Fintype.card ι := by
  classical
  have key : ∀ a ∈ U.support, ∀ i, a i ≤ k := by
    intro a ha i
    refine le_trans ?_ ((MvPolynomial.le_totalDegree ha).trans h)
    by_cases hi : a i = 0
    · rw [hi]; exact Nat.zero_le _
    · exact Finset.single_le_sum (f := fun j => a j) (fun j _ => Nat.zero_le _)
        (Finsupp.mem_support_iff.2 hi)
  have h1 : U.support.card ≤ (Finset.univ : Finset (ι → Fin (k + 1))).card := by
    refine Finset.card_le_card_of_injOn (fun a i => ⟨min (a i) k, by omega⟩) ?_ ?_
    · intro a _; exact Finset.mem_univ _
    · intro a ha b hb hab
      ext i
      have h2 := congrArg Fin.val (congrFun hab i)
      have h3 := key a ha i
      have h4 := key b hb i
      simp only at h2
      omega
  simpa [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using h1

theorem abs_eval_le_of_abs_le_pow {ι : Type} (U : MvPolynomial ι ℤ) (z : ι → ℤ) (w : ι → ℕ) {B : ℝ}
    (hB : 1 ≤ B) (hz : ∀ l, |(z l : ℝ)| ≤ B ^ w l) {Qc : ℕ} {J : ℝ} (hQc : 0 < Qc)
    (hc : ∀ a, (Qc : ℝ) * lp (U.coeff a) ≤ J) :
    |((eval z U : ℤ) : ℝ)| ≤ U.support.card * (Real.exp (J / Qc) * B ^ MaxSupportWeight w U) := by
  rw [MvPolynomial.eval_eq]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_card_nsmul _ _ _ ?_).trans (le_of_eq (nsmul_eq_mul _ _)))
  intro d hd
  rw [abs_mul, Finset.abs_prod]
  refine mul_le_mul (abs_le_exp_of_lp_le hQc (hc d)) ?_ (Finset.prod_nonneg fun i _ => abs_nonneg _)
    (Real.exp_pos _).le
  calc ∏ i ∈ d.support, |(z i : ℝ) ^ d i| ≤ ∏ i ∈ d.support, (B ^ w i) ^ d i :=
        Finset.prod_le_prod₀ (fun i _ => abs_nonneg _)
          (fun i _ => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _)
    _ = B ^ Finsupp.weight w d := by
        rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_mul, smul_eq_mul, mul_comm]
    _ ≤ B ^ MaxSupportWeight w U := pow_le_pow_right₀ hB (Finset.le_sup (f := fun a => Finsupp.weight w a) hd)

theorem pow_log_le_and_lt {q : ℕ} (hq : 1 < q) {U : ℤ} (hU : 0 < U) :
    (q : ℤ) ^ Nat.log q U.toNat ≤ U ∧ U < (q : ℤ) ^ (Nat.log q U.toNat + 1) := by
  have h3 : ((U.toNat : ℕ) : ℤ) = U := Int.toNat_of_nonneg hU.le
  have h0 : U.toNat ≠ 0 := by omega
  have h1 := (Nat.cast_le (α := ℤ)).2 (Nat.pow_log_le_self q h0)
  have h2 := (Nat.cast_lt (α := ℤ)).2 (Nat.lt_pow_succ_log_self hq U.toNat)
  rw [Nat.cast_pow, h3] at h1 h2
  exact ⟨h1, h2⟩

theorem mul_sub_le_homogenisationScale_mul {Q' k : ℕ} (hk : 1 ≤ k) {J a b : ℝ} (hJ : 0 ≤ J) (h : a ≤ b) :
    (Q' : ℝ) * (a - b) ≤ scH k * J :=
  (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (by linarith)).trans (hJ.trans (le_homogenisationScale_mul hk hJ))

theorem cast_mul_mul_le {a b : ℕ} {L T W : ℝ} (h : (a : ℝ) * L ≤ T * W) :
    ((a * b : ℕ) : ℝ) * L ≤ (b : ℝ) * T * W := by
  have := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b : (0 : ℝ) ≤ b)
  push_cast
  linarith

theorem primeExponent_mul_log_le {n k q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hL : 0 < Real.log q) (hJ : 0 ≤ J)
    (hr : (0 : ℝ) < homogenizationDegree n k) (hη : Real.log q ≤ homogenisationEta k * J) :
    (iQ n k q J : ℝ) * Real.log q ≤ homogenisingTowerWeight n k * (scH k * J) := by
  have h := (ceilExponent_mul_log_bounds (n := n) (k := k) (q := q) hL hJ hr).2
  rw [homogenisingTowerWeight, div_homogenisationScale_mul hk]
  have : (1 / (homogenizationDegree n k : ℝ) + homogenisationEta k) * J = J / homogenizationDegree n k + homogenisationEta k * J := by ring
  linarith

theorem lp_le_primeExponent_mul_ceil_mul_log {n k q : ℕ} {J : ℝ} (hL : 0 < Real.log q) (hJ : 0 ≤ J)
    (hr : (0 : ℝ) < homogenizationDegree n k) {x : ℤ} {t : ℝ} (h : lp x ≤ t * J) :
    lp x ≤ ((iQ n k q J * ⌈(homogenizationDegree n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by
  have h1 : (homogenizationDegree n k : ℝ) * t ≤ ⌈(homogenizationDegree n k : ℝ) * t⌉₊ := Nat.le_ceil _
  have h2 := (ceilExponent_mul_log_bounds (n := n) (k := k) (q := q) hL hJ hr).1
  have h3 : t * J = ((homogenizationDegree n k : ℝ) * t) * (J / homogenizationDegree n k) := by field_simp
  calc lp x ≤ t * J := h
    _ = ((homogenizationDegree n k : ℝ) * t) * (J / homogenizationDegree n k) := h3
    _ ≤ (⌈(homogenizationDegree n k : ℝ) * t⌉₊ : ℝ) * (J / homogenizationDegree n k) :=
        mul_le_mul_of_nonneg_right h1 (div_nonneg hJ hr.le)
    _ ≤ (⌈(homogenizationDegree n k : ℝ) * t⌉₊ : ℝ) * (iQ n k q J * Real.log q) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = ((iQ n k q J * ⌈(homogenizationDegree n k : ℝ) * t⌉₊ : ℕ) : ℝ) * Real.log q := by push_cast; ring

theorem tower_v_bounds {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hUJ : lp U ≤ J / 4) (hQL : Q' * Real.log q ≤ J) (hJ : 0 ≤ J) :
    ((Nat.log q U.toNat : ℕ) : ℝ) * Real.log q ≤ 1 / (4 * (scH k : ℝ)) * (scH k * J) ∧
    (Q' : ℝ) * (lp U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ scH k * J := by
  obtain ⟨h1, h2⟩ := pow_log_le_and_lt hq hU
  have a1 := mul_log_le_lp (by omega) h1
  have a2 := lp_le_mul_log (q := q) (i := Nat.log q U.toNat + 1) (by omega) (y := U)
    (by rw [abs_of_pos hU]; exact h2.le)
  push_cast at a2
  refine ⟨by rw [quarter_mul hk]; linarith, ?_⟩
  calc (Q' : ℝ) * (lp U - (Nat.log q U.toNat : ℕ) * Real.log q) ≤ Q' * Real.log q :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    _ ≤ J := hQL
    _ ≤ scH k * J := le_homogenisationScale_mul hk hJ

theorem tower_s_bounds {k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hUJ : lp U ≤ J / 4) (hη : Real.log q ≤ homogenisationEta k * J) (hJ : 0 ≤ J) (a : ℕ) :
    ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / 4 + homogenisationEta k) / scH k * (scH k * J) ∧
    (Q' : ℝ) * (lp (((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) -
        ((Nat.log q U.toNat + 1 : ℕ) : ℝ) * Real.log q) ≤ scH k * J := by
  obtain ⟨h1, h2⟩ := pow_log_le_and_lt hq hU
  have a1 := mul_log_le_lp (by omega) h1
  have h3 : 0 ≤ ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U := Int.emod_nonneg _ hU.ne'
  have h4 := Int.emod_lt_of_pos ((q : ℤ) ^ a * (q : ℤ) ^ (Nat.log q U.toNat + 1)) hU
  refine ⟨?_, mul_sub_le_homogenisationScale_mul hk hJ
    (lp_le_mul_log (by omega) (by rw [abs_of_nonneg h3]; exact (h4.trans h2).le))⟩
  rw [div_homogenisationScale_mul hk]
  push_cast
  have : (1 / 4 + homogenisationEta k) * J = J / 4 + homogenisationEta k * J := by ring
  linarith

theorem abs_exact_quot_le {q : ℕ} (hq : 0 < q) {U : ℤ} (hU : 0 < U) (a i : ℕ) (hi : (q : ℤ) ^ i ≤ U) :
    |((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U) / U| ≤ (q : ℤ) ^ (a + 1) := by
  have hN0 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) := by positivity
  have h1 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) - ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) % U =
      U * ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U) := by rw [Int.emod_def]; ring
  rw [h1, Int.mul_ediv_cancel_left _ hU.ne']
  have h2 : 0 ≤ (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) / U := Int.ediv_nonneg hN0 hU.le
  have h3 := Int.ediv_mul_le ((q : ℤ) ^ a * (q : ℤ) ^ (i + 1)) hU.ne'
  have h4 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) = (q : ℤ) ^ (a + 1) * (q : ℤ) ^ i := by ring
  have h5 : (q : ℤ) ^ a * (q : ℤ) ^ (i + 1) ≤ (q : ℤ) ^ (a + 1) * U := by
    rw [h4]; exact mul_le_mul_of_nonneg_left hi (by positivity)
  rw [abs_of_nonneg h2]
  exact le_of_mul_le_mul_right (h3.trans h5) hU

theorem tower_c_bounds {n k Q' q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q) {U : ℤ} (hU : 0 < U)
    (hJ : 0 ≤ J) (hL : 0 < Real.log q) (hr : (0 : ℝ) < homogenizationDegree n k) (hη : Real.log q ≤ homogenisationEta k * J) :
    ((iQ n k q J + 1 : ℕ) : ℝ) * Real.log q ≤ (1 / (homogenizationDegree n k : ℝ) + 2 * homogenisationEta k) / scH k * (scH k * J) ∧
    (Q' : ℝ) * (lp (((q : ℤ) ^ iQ n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1) -
        ((q : ℤ) ^ iQ n k q J * (q : ℤ) ^ (Nat.log q U.toNat + 1)) % U) / U) -
        ((iQ n k q J + 1 : ℕ) : ℝ) * Real.log q) ≤ scH k * J := by
  obtain ⟨h1, -⟩ := pow_log_le_and_lt hq hU
  have h2 := (ceilExponent_mul_log_bounds (n := n) (k := k) (q := q) hL hJ hr).2
  refine ⟨?_, mul_sub_le_homogenisationScale_mul hk hJ
    (lp_le_mul_log (by omega) (abs_exact_quot_le (by omega) hU _ _ h1))⟩
  rw [div_homogenisationScale_mul hk]
  push_cast
  have : (1 / (homogenizationDegree n k : ℝ) + 2 * homogenisationEta k) * J = J / homogenizationDegree n k + 2 * (homogenisationEta k * J) := by ring
  linarith

theorem tower_e_bounds {ι : Type} [Fintype ι] {n k Q' Qc q : ℕ} {J : ℝ} (hk : 1 ≤ k) (hq : 1 < q)
    (hι : Fintype.card ι ≤ k) (hL : 0 < Real.log q) (hJ : 0 ≤ J) (hr : (0 : ℝ) < homogenizationDegree n k)
    (hIQ : (iQ n k q J : ℝ) * Real.log q ≤ homogenisingTowerWeight n k * (scH k * J))
    (hQk : (Q' : ℝ) * k ^ 2 ≤ J) (hQQ : Q' + 1 ≤ Qc) {τ : ι → ℝ} {z : ι → ℤ}
    (hz : ∀ l, lp (z l) ≤ τ l * J) {U : MvPolynomial ι ℤ} (hslow : Slow k Qc J U) (hU : 0 < eval z U) :
    ((iQ n k q J * MaxSupportWeight (kap n k τ) U : ℕ) : ℝ) * Real.log q ≤
        (MaxSupportWeight (kap n k τ) U : ℝ) * homogenisingTowerWeight n k * (scH k * J) ∧
    (Q' : ℝ) * (lp ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((iQ n k q J * MaxSupportWeight (kap n k τ) U : ℕ) : ℝ) * Real.log q) ≤ scH k * J := by
  refine ⟨cast_mul_mul_le hIQ, ?_⟩
  have hq0 : 0 < q := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hQc : 0 < Qc := by omega
  have hB : (1 : ℝ) ≤ (q : ℝ) ^ iQ n k q J := one_le_pow₀ (by exact_mod_cast hq0)
  have hzB : ∀ l, |(z l : ℝ)| ≤ ((q : ℝ) ^ iQ n k q J) ^ kap n k τ l := by
    intro l
    rw [← pow_mul]
    exact abs_le_pow_of_lp_le hq0 (lp_le_primeExponent_mul_ceil_mul_log hL hJ hr (hz l))
  have h1 := abs_eval_le_of_abs_le_pow U z (kap n k τ) hB hzB hQc hslow.2
  have hcard : (U.support.card : ℝ) ≤ ((k : ℝ) + 1) ^ k := by
    have := (card_support_le_pow_of_totalDegree_le U hslow.1).trans
      (Nat.pow_le_pow_right (Nat.succ_pos k) hι)
    exact_mod_cast this
  have hUR : (0 : ℝ) < ((eval z U : ℤ) : ℝ) := by exact_mod_cast hU
  have hpos : (0 : ℝ) < Real.exp (J / Qc) * ((q : ℝ) ^ iQ n k q J) ^ MaxSupportWeight (kap n k τ) U :=
    mul_pos (Real.exp_pos _) (pow_pos (pow_pos hqR _) _)
  have h2 : ((eval z U : ℤ) : ℝ) ≤
      ((k : ℝ) + 1) ^ k * (Real.exp (J / Qc) * ((q : ℝ) ^ iQ n k q J) ^ MaxSupportWeight (kap n k τ) U) :=
    (le_abs_self _).trans (h1.trans (mul_le_mul_of_nonneg_right hcard hpos.le))
  have h3 : Real.log ((eval z U : ℤ) : ℝ) ≤ k * Real.log ((k : ℝ) + 1) +
      (J / Qc + ((iQ n k q J * MaxSupportWeight (kap n k τ) U : ℕ) : ℝ) * Real.log q) := by
    calc Real.log ((eval z U : ℤ) : ℝ) ≤ Real.log (((k : ℝ) + 1) ^ k *
          (Real.exp (J / Qc) * ((q : ℝ) ^ iQ n k q J) ^ MaxSupportWeight (kap n k τ) U)) := Real.log_le_log hUR h2
      _ = k * Real.log ((k : ℝ) + 1) +
          (J / Qc + ((iQ n k q J * MaxSupportWeight (kap n k τ) U : ℕ) : ℝ) * Real.log q) := by
        rw [Real.log_mul (by positivity) hpos.ne', Real.log_mul (Real.exp_pos _).ne'
          (pow_pos (pow_pos hqR _) _).ne', Real.log_pow, Real.log_exp, ← pow_mul, Real.log_pow]
  obtain ⟨h4, -⟩ := pow_log_le_and_lt hq hU
  have h5 := mul_log_le_lp hq0 h4
  rw [lp_eq_log_of_pos hU] at h5
  have h6 : lp ((q : ℤ) ^ Nat.log q (eval z U).toNat) ≤ (Nat.log q (eval z U).toNat : ℕ) * Real.log q :=
    lp_le_mul_log hq0 (abs_of_nonneg (by positivity)).le
  have h7 : Real.log ((k : ℝ) + 1) ≤ k := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < k + 1 by positivity); linarith
  have h7' := mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg k : (0 : ℝ) ≤ k)
  have h8 : (Q' : ℝ) * (J / Qc) ≤ J := by
    have hQc' : (0 : ℝ) < Qc := by exact_mod_cast hQc
    have : (Q' : ℝ) ≤ Qc := by exact_mod_cast (show Q' ≤ Qc by omega)
    calc (Q' : ℝ) * (J / Qc) ≤ Qc * (J / Qc) := mul_le_mul_of_nonneg_right this (div_nonneg hJ hQc'.le)
      _ = J := by field_simp
  have h9 : lp ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
      ((iQ n k q J * MaxSupportWeight (kap n k τ) U : ℕ) : ℝ) * Real.log q ≤ k ^ 2 + J / Qc := by
    rw [sq]; linarith
  calc (Q' : ℝ) * (lp ((q : ℤ) ^ Nat.log q (eval z U).toNat) -
        ((iQ n k q J * MaxSupportWeight (kap n k τ) U : ℕ) : ℝ) * Real.log q) ≤ Q' * (k ^ 2 + J / Qc) :=
        mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg _)
    _ = Q' * k ^ 2 + Q' * (J / Qc) := by ring
    _ ≤ J + J := add_le_add hQk h8
    _ ≤ scH k * J := by unfold scH; push_cast; nlinarith

theorem hVa : HVa := by
  intro ι κ φ _ _ _ n s k hι _ _ hn hnk _ Qc Q' J z ρ u g τ γ q hJ hQ hC hq hqJ l
  have hk : 1 ≤ k := by omega
  have hq1 := hq.one_lt
  obtain ⟨hL, hη, hQL, hQk, hJ0⟩ := log_bounds hk hJ hq1 hqJ
  have hr : (0 : ℝ) < homogenizationDegree n k := by
    unfold homogenizationDegree; exact_mod_cast Nat.mul_pos (by positivity : 0 < 4 * (n + 1)) (pow_pos (by omega : 0 < k) 2)
  have hIQ := primeExponent_mul_log_le (n := n) hk hL hJ0.le hr hη
  obtain ⟨hz, -, hu⟩ := hC
  rcases l with l | (⟨⟩ | ⟨⟨j, f⟩, a⟩)
  · exact ⟨cast_mul_mul_le (a := iQ n k q J) (b := kap n k τ l) hIQ,
      mul_sub_le_homogenisationScale_mul hk hJ0.le (lp_le_primeExponent_mul_ceil_mul_log hL hJ0.le hr (hz l).1)⟩
  · refine ⟨hIQ, mul_sub_le_homogenisationScale_mul hk hJ0.le ?_⟩
    show lp 1 ≤ (iQ n k q J : ℝ) * Real.log q
    have : lp 1 = 0 := by simp [lp]
    rw [this]; positivity
  · obtain ⟨hU, -⟩ := hu j j.2
    obtain ⟨hslow, -, hpos, hUJ⟩ := hU f
    fin_cases a
    · exact tower_v_bounds (U := eval z (u j f)) hk hq1 hpos hUJ hQL hJ0.le
    · exact tower_e_bounds (U := u j f) hk hq1 hι hL hJ0.le hr hIQ hQk hQ (fun l => (hz l).1) hslow hpos
    · exact tower_s_bounds (U := eval z (u j f)) hk hq1 hpos hUJ hη hJ0.le (iQ n k q J)
    · exact tower_c_bounds (U := eval z (u j f)) hk hq1 hpos hJ0.le hL hr hη

end AbcNumberFields.E.Homog
