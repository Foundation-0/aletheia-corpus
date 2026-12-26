import Conjectures.TriangularDnQuadruples.RickertAlg

/-!
# Rickert's gap principle for `√(1 - 1/M)` and `√(1 + 1/M)`

For every order `k ≥ 1` and every integer `M ≥ 2` we prove: if `q ≠ 0`, `p₁`, `p₂` are integers,
then
`1 ≤ |q| · Rb k M + Pb k M · (|q √(1 - 1/M) - p₁| + |q √(1 + 1/M) - p₂|)`
with explicit `Rb` and `Pb` (`rickert_gap`).  This is the simultaneous-approximation
inequality behind Section 5 of the written proof, in the explicit form used here.
-/

namespace TriangularDnQuadruples

open Polynomial Finset

noncomputable section

/-! ### `3 × 3` determinants written out -/

/-- The `3 × 3` determinant, written out. -/
def det3 {R : Type*} [CommRing R] (A : Fin 3 → Fin 3 → R) : R :=
  A 0 0 * A 1 1 * A 2 2 - A 0 0 * A 1 2 * A 2 1 - A 0 1 * A 1 0 * A 2 2 +
    A 0 1 * A 1 2 * A 2 0 + A 0 2 * A 1 0 * A 2 1 - A 0 2 * A 1 1 * A 2 0

theorem det3_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : Fin 3 → Fin 3 → R) :
    f (det3 A) = det3 (fun i l => f (A i l)) := by
  simp [det3]

theorem det3_cramer {R : Type*} [CommRing R] (A : Fin 3 → Fin 3 → R) (v : Fin 3 → R)
    (h : ∀ i, A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 = 0) (j : Fin 3) : det3 A * v j = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have c0 : det3 A * v 0 = 0 := by
    unfold det3
    linear_combination (A 1 1 * A 2 2 - A 1 2 * A 2 1) * h0 - (A 0 1 * A 2 2 - A 0 2 * A 2 1) * h1 +
      (A 0 1 * A 1 2 - A 0 2 * A 1 1) * h2
  have c1 : det3 A * v 1 = 0 := by
    unfold det3
    linear_combination -(A 1 0 * A 2 2 - A 1 2 * A 2 0) * h0 + (A 0 0 * A 2 2 - A 0 2 * A 2 0) * h1 -
      (A 0 0 * A 1 2 - A 0 2 * A 1 0) * h2
  have c2 : det3 A * v 2 = 0 := by
    unfold det3
    linear_combination (A 1 0 * A 2 1 - A 1 1 * A 2 0) * h0 - (A 0 0 * A 2 1 - A 0 1 * A 2 0) * h1 +
      (A 0 0 * A 1 1 - A 0 1 * A 1 0) * h2
  fin_cases j
  · exact c0
  · exact c1
  · exact c2

/-- Replace column `0` by `∑ A i l * w l` with `w 0 = 1`. -/
theorem det3_col {R : Type*} [CommRing R] (A : Fin 3 → Fin 3 → R) (w1 w2 : R) :
    det3 (fun i l => if l = 0 then A i 0 + A i 1 * w1 + A i 2 * w2 else A i l) = det3 A := by
  simp [det3]; ring

theorem det3_smul_col {R : Type*} [CommRing R] (A : Fin 3 → Fin 3 → R) (c : R) :
    det3 (fun i l => if l = 0 then c * A i 0 else A i l) = c * det3 A := by
  simp [det3]; ring

theorem det3_smul {R : Type*} [CommRing R] (A : Fin 3 → Fin 3 → R) (c : R) :
    det3 (fun i l => c * A i l) = c ^ 3 * det3 A := by
  simp [det3]; ring

theorem D0_eq (k : ℕ) : D0 k = det3 (fun i l => if l = 0 then 1 else P0 k i l) := by
  simp [D0, det3, Matrix.det_fin_three]

/-! ### The polynomial determinant -/

theorem natDegree_ppol_le (k : ℕ) (i l : Fin 3) : (ppol k i l).natDegree ≤ k := by
  unfold ppol
  refine natDegree_sum_le_of_forall_le _ _ fun t ht => ?_
  have htk : t ≤ k := by have := mem_range.mp ht; have := mi_le k i l; omega
  refine (natDegree_mul_le).trans ?_
  have h1 : (C (gg k i l (mi k i l - 1 - t) * bco k t) * X ^ t : ℝ[X]).natDegree ≤ t :=
    natDegree_C_mul_X_pow_le _ _
  have h2 : ((1 + C (a3 l) * X) ^ (k - t) : ℝ[X]).natDegree ≤ k - t := by
    have h3 : (1 + C (a3 l) * X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le (by simp) (by simpa using natDegree_C_mul_X_pow_le (a3 l) 1))
    exact (natDegree_pow_le_of_le _ h3).trans (by omega)
  omega

/-- The determinant of the Padé polynomials. -/
def Pdet (k : ℕ) : ℝ[X] := det3 (fun i l => ppol k i l)

theorem natDegree_Pdet_le (k : ℕ) : (Pdet k).natDegree ≤ 3 * k := by
  have h : ∀ i l i' l' i'' l'', (ppol k i l * ppol k i' l' * ppol k i'' l'').natDegree ≤ 3 * k :=
    fun i l i' l' i'' l'' => by
      refine (natDegree_mul_le).trans ?_
      have := (natDegree_mul_le (p := ppol k i l) (q := ppol k i' l')).trans
        (add_le_add (natDegree_ppol_le k i l) (natDegree_ppol_le k i' l'))
      have := natDegree_ppol_le k i'' l''
      omega
  unfold Pdet det3
  refine (natDegree_sub_le _ _).trans (max_le ?_ (h _ _ _ _ _ _))
  refine (natDegree_add_le _ _).trans (max_le ?_ (h _ _ _ _ _ _))
  refine (natDegree_add_le _ _).trans (max_le ?_ (h _ _ _ _ _ _))
  refine (natDegree_sub_le _ _).trans (max_le ?_ (h _ _ _ _ _ _))
  exact (natDegree_sub_le _ _).trans (max_le (h _ _ _ _ _ _) (h _ _ _ _ _ _))

theorem Sser_zero : Sser 0 = 1 := by
  ext n
  cases n <;> simp [Sser]

theorem coe_Pdet (k : ℕ) :
    ((Pdet k : ℝ[X]) : PowerSeries ℝ) =
      det3 (fun i l => if l = 0 then Rhat k i else ((ppol k i l : ℝ[X]) : PowerSeries ℝ)) := by
  have h := det3_map (Polynomial.coeToPowerSeries.ringHom (R := ℝ)) (fun i l => ppol k i l)
  simp only [Polynomial.coeToPowerSeries.ringHom_apply] at h
  rw [Pdet, h, ← det3_col _ (Sser (a3 1)) (Sser (a3 2))]
  congr 1
  funext i l
  split_ifs with hl
  · subst hl
    simp [Rhat, Fin.sum_univ_three, a3, Sser_zero]
  · rfl

theorem coeff_Pdet_lt (k : ℕ) (hk : 1 ≤ k) (N : ℕ) (hN : N < 3 * k) : (Pdet k).coeff N = 0 := by
  have hdvd : ∀ i, PowerSeries.X ^ (3 * k) ∣ Rhat k i := fun i =>
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => by rw [coeff_Rhat, Vco_lt k hk i m hm, mul_zero]
  choose T hT using hdvd
  have e := coe_Pdet k
  have e2 : det3 (fun i l => if l = 0 then Rhat k i else ((ppol k i l : ℝ[X]) : PowerSeries ℝ)) =
      PowerSeries.X ^ (3 * k) *
        det3 (fun i l => if l = 0 then T i else ((ppol k i l : ℝ[X]) : PowerSeries ℝ)) := by
    rw [← det3_smul_col]
    congr 1; funext i l; by_cases hl : l = 0 <;> simp [hl, hT]
  rw [e2] at e
  have := congrArg (PowerSeries.coeff N) e
  rw [Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)] at this
  exact this

theorem coeff_Pdet_eq (k : ℕ) (hk : 1 ≤ k) : (Pdet k).coeff (3 * k) = bco k (3 * k) * D0 k := by
  have hdvd : ∀ i, PowerSeries.X ^ (3 * k) ∣ Rhat k i := fun i =>
    PowerSeries.X_pow_dvd_iff.mpr fun m hm => by rw [coeff_Rhat, Vco_lt k hk i m hm, mul_zero]
  choose T hT using hdvd
  have hT0 : ∀ i, PowerSeries.constantCoeff (T i) = bco k (3 * k) := fun i => by
    have := congrArg (PowerSeries.coeff (3 * k)) (hT i)
    rw [coeff_Rhat, Vco_three_mul k hk, mul_one, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl,
      Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply] at this
    exact this.symm
  have e := coe_Pdet k
  have e2 : det3 (fun i l => if l = 0 then Rhat k i else ((ppol k i l : ℝ[X]) : PowerSeries ℝ)) =
      PowerSeries.X ^ (3 * k) *
        det3 (fun i l => if l = 0 then T i else ((ppol k i l : ℝ[X]) : PowerSeries ℝ)) := by
    rw [← det3_smul_col]
    congr 1; funext i l; by_cases hl : l = 0 <;> simp [hl, hT]
  rw [e2] at e
  have := congrArg (PowerSeries.coeff (3 * k)) e
  rw [Polynomial.coeff_coe, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, det3_map] at this
  rw [this, D0_eq, ← det3_smul_col]
  congr 1; funext i l
  by_cases hl : l = 0
  · simp [hl, hT0]
  · simp only [hl, ite_false]
    rw [Polynomial.constantCoeff_coe, ← eval_zero_ppol k hk, Polynomial.coeff_zero_eq_eval_zero]

theorem Pdet_eq (k : ℕ) (hk : 1 ≤ k) : Pdet k = C (bco k (3 * k) * D0 k) * X ^ (3 * k) := by
  ext N
  rw [coeff_C_mul_X_pow]
  rcases lt_trichotomy N (3 * k) with h | h | h
  · rw [coeff_Pdet_lt k hk N h, ite_eq_right (by omega)]
  · subst h; rw [coeff_Pdet_eq k hk, ite_eq_left rfl]
  · rw [ite_eq_right (by omega)]
    exact coeff_eq_zero_of_natDegree_lt ((natDegree_Pdet_le k).trans_lt h)

theorem eval_Pdet_ne_zero (k : ℕ) (hk : 1 ≤ k) (x : ℝ) (hx : x ≠ 0) : (Pdet k).eval x ≠ 0 := by
  rw [Pdet_eq k hk]
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  refine mul_ne_zero (mul_ne_zero ?_ (D0_ne_zero k hk)) (pow_ne_zero _ hx)
  exact bco_ne_zero k (3 * k)

/-! ### The remainder -/

/-- `R_i(x) = ∑_l p_{il}(x) √(1 + a_l x)`. -/
def Rfun (k : ℕ) (i : Fin 3) (x : ℝ) : ℝ :=
  ∑ l, (ppol k i l).eval x * Real.sqrt (1 + a3 l * x)

theorem abs_a3_le (l : Fin 3) : |a3 l| ≤ 1 := by
  fin_cases l <;> norm_num [a3]

theorem hasSum_Rfun (k : ℕ) (i : Fin 3) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun N => PowerSeries.coeff N (Rhat k i) * x ^ N) (Rfun k i x) := by
  unfold Rhat Rfun
  simp only [map_sum, sum_mul]
  refine hasSum_sum fun l _ => hasSum_coe_mul _ _ _ _ ?_
  have hy : |a3 l * x| < 1 := by
    rw [abs_mul, abs_of_nonneg hx0]
    calc |a3 l| * x ≤ 1 * x := mul_le_mul_of_nonneg_right (abs_a3_le l) hx0
      _ < 1 := by linarith
  have := hasSum_sqrt _ hy
  convert this using 2 with r
  simp only [Sser, PowerSeries.coeff_mk]
  ring

theorem abs_Rfun_le (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    |Rfun k i x| ≤ |bco k (3 * k)| * x ^ (3 * k) / (1 - x) ^ (2 * k + 1) := by
  set B := |bco k (3 * k)|
  let g : ℕ → ℝ := fun N => if 3 * k ≤ N then B * ((N - 3 * k + 2 * k).choose (2 * k) : ℝ) * x ^ N
    else 0
  have hg : HasSum g (B * x ^ (3 * k) / (1 - x) ^ (2 * k + 1)) := by
    rw [← hasSum_nat_add_iff' (3 * k)]
    have hsum0 : ∑ i ∈ range (3 * k), g i = 0 :=
      sum_eq_zero fun i hi => by simp only [g]; rw [ite_eq_right (by simp at hi; omega)]
    rw [hsum0, sub_zero]
    have hb := (hasSum_choose_mul_geometric_of_norm_lt_one (2 * k)
      (r := x) (by rw [Real.norm_eq_abs, abs_of_nonneg hx0]; exact hx1)).mul_left (B * x ^ (3 * k))
    convert hb using 1
    · funext n
      simp only [g, ite_eq_left (show 3 * k ≤ n + 3 * k by omega), Nat.add_sub_cancel]
      ring
    · ring
  refine (hasSum_Rfun k i x hx0 hx1).norm_le_of_bounded hg fun N => ?_
  rw [Real.norm_eq_abs, coeff_Rhat]
  simp only [g]
  split_ifs with hN
  · rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 _)]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx0 _)
    exact mul_le_mul (abs_bco_le_of_ge k N hN hk) (abs_Vco_le k hk i N hN) (abs_nonneg _)
      (abs_nonneg _)
  · rw [Vco_lt k hk i N (by omega)]; simp

/-! ### Integer values -/

/-- The integer entries `8^k M^k p_{il}(1/M)`. -/
def Pint (k : ℕ) (M : ℝ) (i l : Fin 3) : ℝ := 8 ^ k * M ^ k * (ppol k i l).eval (1 / M)

theorem eval_ppol_scaled (k : ℕ) (M : ℝ) (hM : M ≠ 0) (i l : Fin 3) :
    M ^ k * (ppol k i l).eval (1 / M) = ∑ t ∈ range (mi k i l),
      gg k i l (mi k i l - 1 - t) * bco k t * (M + a3 l) ^ (k - t) := by
  unfold ppol
  rw [eval_finsetSum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  have htk : t ≤ k := by have := mem_range.mp ht; have := mi_le k i l; omega
  simp only [eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
  have : M ^ k = M ^ t * M ^ (k - t) := by rw [← pow_add, Nat.add_sub_cancel' htk]
  rw [this]
  have e1 : M ^ t * (1 / M) ^ t = 1 := by rw [← mul_pow, mul_one_div_cancel hM, one_pow]
  have e2 : M ^ (k - t) * (1 + a3 l * (1 / M)) ^ (k - t) = (M + a3 l) ^ (k - t) := by
    rw [← mul_pow]; congr 1; field_simp
  calc M ^ t * M ^ (k - t) * (gg k i l (mi k i l - 1 - t) * bco k t * (1 / M) ^ t *
        (1 + a3 l * (1 / M)) ^ (k - t))
      = gg k i l (mi k i l - 1 - t) * bco k t * (M ^ t * (1 / M) ^ t) *
        (M ^ (k - t) * (1 + a3 l * (1 / M)) ^ (k - t)) := by ring
    _ = _ := by rw [e1, e2, mul_one]

theorem isInt_a3 (l : Fin 3) : IsInt (a3 l) := by
  fin_cases l
  · exact ⟨0, by simp [a3]⟩
  · exact ⟨-1, by simp [a3]⟩
  · exact ⟨1, by simp [a3]⟩

theorem isInt_Pint (k : ℕ) (M : ℕ) (hM : M ≠ 0) (i l : Fin 3) : IsInt (Pint k M i l) := by
  unfold Pint
  rw [mul_assoc, eval_ppol_scaled k M (by exact_mod_cast hM), mul_sum]
  refine IsInt.sum _ _ fun t ht => ?_
  rw [← mul_assoc, ← mul_assoc]
  refine IsInt.mul ?_ (((IsInt.natCast M).add (isInt_a3 l)).pow _)
  rw [mul_assoc]
  exact isInt_coef k i l t (mem_range.mp ht)

theorem det3_Pint (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (hM : M ≠ 0) : det3 (Pint k M) ≠ 0 := by
  have h := det3_map (Polynomial.evalRingHom (1 / M)) (fun i l => ppol k i l)
  have e : Pint k M = fun i l => (8 ^ k * M ^ k) * (Polynomial.evalRingHom (1 / M)) (ppol k i l) := by
    funext i l; rfl
  rw [e, det3_smul, ← h]
  refine mul_ne_zero (pow_ne_zero _ (by positivity)) ?_
  exact eval_Pdet_ne_zero k hk _ (by simpa using hM)

theorem IsInt.one_le_abs {x : ℝ} (hx : IsInt x) (h0 : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨z, rfl⟩ := hx
  have hz : z ≠ 0 := by exact_mod_cast h0
  rw [← Int.cast_abs]
  exact_mod_cast Int.one_le_abs hz

/-! ### Bounds on the entries -/

theorem hh_mul_pow_le (α β s : ℕ) (hα : 1 ≤ α) (hβ : 1 ≤ β) (ρ : ℝ) (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    hh α β s * ρ ^ s ≤ 1 / (1 - ρ) ^ α * (1 / (1 - ρ / 2) ^ β) := by
  obtain ⟨α, rfl⟩ : ∃ a, α = a + 1 := ⟨α - 1, by omega⟩
  obtain ⟨β, rfl⟩ : ∃ b, β = b + 1 := ⟨β - 1, by omega⟩
  have hA := hasSum_choose_mul_geometric_of_norm_lt_one α (r := ρ)
    (by rw [Real.norm_eq_abs, abs_of_nonneg h0]; exact h1)
  have hB := hasSum_choose_mul_geometric_of_norm_lt_one β (r := ρ / 2)
    (by rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; linarith)
  set f : ℕ → ℝ := fun n => ((n + α).choose α : ℝ) * ρ ^ n
  set g : ℕ → ℝ := fun n => ((n + β).choose β : ℝ) * (ρ / 2) ^ n
  have hf0 : ∀ n, 0 ≤ f n := fun n => by positivity
  have hg0 : ∀ n, 0 ≤ g n := fun n => by positivity
  have e : hh (α + 1) (β + 1) s * ρ ^ s = ∑ x ∈ antidiagonal s, f x.1 * g x.2 := by
    rw [hh, sum_mul]
    refine sum_congr rfl fun x hx => ?_
    rw [← mem_antidiagonal.mp hx, pow_add, div_pow]
    simp only [f, g]
    rw [show x.1 + (α + 1) - 1 = x.1 + α by omega, show x.2 + (β + 1) - 1 = x.2 + β by omega,
      ← @Nat.choose_symm_add x.1, ← @Nat.choose_symm_add x.2]
    simp only [inv_pow, div_eq_mul_inv, mul_pow, one_pow]
    ring
  rw [e]
  calc ∑ x ∈ antidiagonal s, f x.1 * g x.2
      ≤ ∑ x ∈ range (s + 1) ×ˢ range (s + 1), f x.1 * g x.2 := by
        refine sum_le_sum_of_subset_of_nonneg ?_ fun x _ _ => mul_nonneg (hf0 _) (hg0 _)
        intro x hx
        have := mem_antidiagonal.mp hx
        simp only [mem_product, mem_range]; omega
    _ = (∑ r ∈ range (s + 1), f r) * ∑ u ∈ range (s + 1), g u := by
        rw [sum_product, sum_mul_sum]
    _ ≤ _ := mul_le_mul (sum_le_hasSum _ (fun n _ => hf0 n) hA)
        (sum_le_hasSum _ (fun n _ => hg0 n) hB) (sum_nonneg fun n _ => hg0 n)
        (by rw [one_div]; positivity)

theorem abs_gg_le (k : ℕ) (hk : 1 ≤ k) (i : Fin 3) (l : Fin 3) (hl : l ≠ 0) (s : ℕ) :
    |gg k i l s| * (2 / 5) ^ s ≤ (5 / 3) ^ (k + 1) * (5 / 8) ^ k := by
  have key : ∀ m : ℕ, k ≤ m → ∀ m0 : ℕ, 1 ≤ m0 → m0 ≤ k + 1 →
      (1 / 2) ^ m * hh m0 m s * (2 / 5) ^ s ≤ (5 / 3) ^ (k + 1) * (5 / 8) ^ k := by
    intro m hm m0 h1 h2
    have := hh_mul_pow_le m0 m s h1 (by omega) (2 / 5) (by norm_num) (by norm_num)
    have e : (1 : ℝ) / (1 - 2 / 5) ^ m0 * (1 / (1 - 2 / 5 / 2) ^ m) = (5 / 3) ^ m0 * (5 / 4) ^ m := by
      rw [one_div, one_div, ← inv_pow, ← inv_pow]; norm_num
    rw [e] at this
    calc (1 / 2) ^ m * hh m0 m s * (2 / 5) ^ s = (1 / 2) ^ m * (hh m0 m s * (2 / 5) ^ s) := by ring
      _ ≤ (1 / 2) ^ m * ((5 / 3) ^ m0 * (5 / 4) ^ m) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (5 / 3) ^ m0 * (5 / 8) ^ m := by
          rw [show (5 / 8 : ℝ) = 1 / 2 * (5 / 4) by norm_num, mul_pow]; ring
      _ ≤ (5 / 3) ^ (k + 1) * (5 / 8) ^ k := mul_le_mul
          (pow_le_pow_right₀ (by norm_num) h2) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm)
          (by positivity) (by positivity)
  have hm0 := one_le_mi hk i 0
  have hm0' := mi_le k i 0
  fin_cases l
  · exact absurd rfl hl
  · simp only [Fin.mk_one]
    rw [gg1_eq, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (hh_nonneg _ _ _), show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact key _ (by simp [mi]) _ hm0 hm0'
  · simp only [Fin.reduceFinMk]
    rw [gg2_eq, abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (hh_nonneg _ _ _), show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact key _ (by simp [mi]) _ hm0 hm0'

/-- The bound on the entries `8^k M^k p_{il}(1/M)`, `l = 1, 2`. -/
def Pb (k : ℕ) (M : ℝ) : ℝ := 5 ^ k * (5 / 3) ^ (k + 1) * (1 + 5 * (M + 1) / 2) ^ (k + 1) /
  (5 * (M + 1) / 2)

/-- The bound on `8^k M^k |R_i(1/M)|`. -/
def Rb (k : ℕ) (M : ℝ) : ℝ :=
  8 ^ k * M ^ k * (27 / 64 * (4 / 27) ^ k) * (1 / M) ^ (3 * k) / (1 - 1 / M) ^ (2 * k + 1)

theorem sum_choose_le (k : ℕ) (y : ℝ) (hy : 0 < y) :
    ∑ t ∈ range (k + 1), ((k + 1).choose t : ℝ) * y ^ (k - t) ≤ (1 + y) ^ (k + 1) / y := by
  rw [le_div_iff₀ hy, sum_mul, add_pow, sum_range_succ _ (k + 1)]
  have : ∀ t ∈ range (k + 1), ((k + 1).choose t : ℝ) * y ^ (k - t) * y =
      1 ^ t * y ^ (k + 1 - t) * ((k + 1).choose t : ℝ) := fun t ht => by
    have := mem_range.mp ht
    rw [show k + 1 - t = (k - t) + 1 by omega, pow_succ, one_pow]; ring
  rw [sum_congr rfl this]
  simp

theorem abs_Pint_le (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (hM : 1 ≤ M) (i l : Fin 3) (hl : l ≠ 0) :
    |Pint k M i l| ≤ Pb k M := by
  have hM0 : M ≠ 0 := by positivity
  set K : ℝ := (5 / 3) ^ (k + 1) * (5 / 8) ^ k
  set y : ℝ := 5 * (M + 1) / 2
  have hy : 0 < y := by positivity
  have hterm : ∀ t ∈ range (mi k i l), |gg k i l (mi k i l - 1 - t) * bco k t * (M + a3 l) ^ (k - t)|
      ≤ K * (((k + 1).choose t : ℝ) * y ^ (k - t)) := fun t ht => by
    have ht' := mem_range.mp ht
    have hle := mi_le k i l
    have hb := bco_nonneg_le (k := k) (t := t) (by omega)
    have hg := abs_gg_le k hk i l hl (mi k i l - 1 - t)
    have hMa : |M + a3 l| ≤ M + 1 := by
      have := abs_a3_le l
      rw [abs_le] at this ⊢; constructor <;> linarith
    have hpow : (5 / 2 : ℝ) ^ (mi k i l - 1 - t) ≤ (5 / 2) ^ (k - t) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hg' : |gg k i l (mi k i l - 1 - t)| ≤ K * (5 / 2) ^ (k - t) := by
      have e : |gg k i l (mi k i l - 1 - t)| = |gg k i l (mi k i l - 1 - t)| * (2 / 5) ^
          (mi k i l - 1 - t) * (5 / 2) ^ (mi k i l - 1 - t) := by
        rw [mul_assoc, ← mul_pow]; norm_num
      rw [e]
      exact mul_le_mul hg hpow (by positivity) (by positivity)
    rw [abs_mul, abs_mul, abs_of_nonneg hb.1, abs_pow]
    calc |gg k i l (mi k i l - 1 - t)| * bco k t * |M + a3 l| ^ (k - t)
        ≤ K * (5 / 2) ^ (k - t) * ((k + 1).choose t : ℝ) * (M + 1) ^ (k - t) := by
          refine mul_le_mul (mul_le_mul hg' hb.2 hb.1 (by positivity))
            (pow_le_pow_left₀ (abs_nonneg _) hMa _) (by positivity) (by positivity)
      _ = K * (((k + 1).choose t : ℝ) * y ^ (k - t)) := by
          simp only [y]; rw [show 5 * (M + 1) / 2 = 5 / 2 * (M + 1) by ring, mul_pow]; ring
  unfold Pint
  rw [mul_assoc, eval_ppol_scaled k M hM0, abs_mul, abs_of_nonneg (by positivity)]
  calc 8 ^ k * |∑ t ∈ range (mi k i l), gg k i l (mi k i l - 1 - t) * bco k t * (M + a3 l) ^ (k - t)|
      ≤ 8 ^ k * ∑ t ∈ range (k + 1), K * (((k + 1).choose t : ℝ) * y ^ (k - t)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr (by
          have := mi_le k i l; omega)) fun _ _ _ => by positivity
    _ = 8 ^ k * K * ∑ t ∈ range (k + 1), ((k + 1).choose t : ℝ) * y ^ (k - t) := by
        rw [← mul_sum]; ring
    _ ≤ 8 ^ k * K * ((1 + y) ^ (k + 1) / y) :=
        mul_le_mul_of_nonneg_left (sum_choose_le k y hy) (by positivity)
    _ = Pb k M := by
        simp only [Pb, K, y]
        rw [show (8 : ℝ) ^ k * ((5 / 3) ^ (k + 1) * (5 / 8) ^ k) = 5 ^ k * (5 / 3) ^ (k + 1) by
          rw [← mul_assoc, mul_comm ((8 : ℝ) ^ k), mul_assoc, ← mul_pow]; norm_num; ring]
        ring

theorem abs_Rint_le (k : ℕ) (hk : 1 ≤ k) (M : ℝ) (hM : 1 < M) (i : Fin 3) :
    8 ^ k * M ^ k * |Rfun k i (1 / M)| ≤ Rb k M := by
  have hx0 : (0 : ℝ) ≤ 1 / M := by positivity
  have hx1 : 1 / M < 1 := by rw [div_lt_one (by linarith)]; exact hM
  have h := abs_Rfun_le k hk i (1 / M) hx0 hx1
  have hb := abs_bco_three_mul k hk
  have hpos : (0 : ℝ) < (1 - 1 / M) ^ (2 * k + 1) := pow_pos (by linarith) _
  have hM0 : (0 : ℝ) ≤ 8 ^ k * M ^ k := by positivity
  have e : Rb k M = 8 ^ k * M ^ k * (27 / 64 * (4 / 27) ^ k * (1 / M) ^ (3 * k) /
      (1 - 1 / M) ^ (2 * k + 1)) := by unfold Rb; ring
  rw [e]
  refine mul_le_mul_of_nonneg_left (h.trans ?_) hM0
  gcongr

/-! ### The gap principle -/

/-- **Rickert's inequality.** -/
theorem rickert_gap (k : ℕ) (hk : 1 ≤ k) (M : ℕ) (hM : 2 ≤ M) (q p₁ p₂ : ℤ) (hq : q ≠ 0) :
    1 ≤ |(q : ℝ)| * Rb k M + Pb k M *
      (|q * Real.sqrt (1 - 1 / M) - p₁| + |q * Real.sqrt (1 + 1 / M) - p₂|) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hM1 : (1 : ℝ) < M := by exact_mod_cast hM
  set A := Pint k M
  set v : Fin 3 → ℝ := ![q, p₁, p₂]
  -- some linear form is nonzero
  obtain ⟨i, hi⟩ : ∃ i, A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have := det3_cramer A v hcon 0
    rcases mul_eq_zero.mp this with h | h
    · exact det3_Pint k hk M hM0 h
    · exact hq (by simpa [v] using h)
  have hint : IsInt (A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2) := by
    refine ((((isInt_Pint k M (by omega) i 0)).mul (IsInt.intCast q)).add
      ((isInt_Pint k M (by omega) i 1).mul (IsInt.intCast p₁))).add
      ((isInt_Pint k M (by omega) i 2).mul (IsInt.intCast p₂))
  have h1 := IsInt.one_le_abs hint hi
  set e₁ := (q : ℝ) * Real.sqrt (1 - 1 / M) - p₁
  set e₂ := (q : ℝ) * Real.sqrt (1 + 1 / M) - p₂
  have hR : 8 ^ k * (M : ℝ) ^ k * Rfun k i (1 / M) = A i 0 + A i 1 * Real.sqrt (1 - 1 / M) +
      A i 2 * Real.sqrt (1 + 1 / M) := by
    simp only [A, Pint, Rfun, Fin.sum_univ_three, a3]
    norm_num
    ring_nf
  have hL : A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 =
      q * (8 ^ k * (M : ℝ) ^ k * Rfun k i (1 / M)) - A i 1 * e₁ - A i 2 * e₂ := by
    rw [hR]; simp only [v, e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring
  rw [hL] at h1
  have hRb := abs_Rint_le k hk M hM1 i
  have hP1 := abs_Pint_le k hk M hM1.le i 1 (by decide)
  have hP2 := abs_Pint_le k hk M hM1.le i 2 (by decide)
  calc (1 : ℝ) ≤ |q * (8 ^ k * (M : ℝ) ^ k * Rfun k i (1 / M)) - A i 1 * e₁ - A i 2 * e₂| := h1
    _ ≤ |(q : ℝ)| * (8 ^ k * (M : ℝ) ^ k * |Rfun k i (1 / M)|) + |A i 1| * |e₁| +
        |A i 2| * |e₂| := by
        have hY : |(q : ℝ) * (8 ^ k * (M : ℝ) ^ k * Rfun k i (1 / M))| =
            |(q : ℝ)| * (8 ^ k * (M : ℝ) ^ k * |Rfun k i (1 / M)|) := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 8 ^ k * (M : ℝ) ^ k)]
        have t1 := abs_sub (q * (8 ^ k * (M : ℝ) ^ k * Rfun k i (1 / M)) - A i 1 * e₁) (A i 2 * e₂)
        have t2 := abs_sub (q * (8 ^ k * (M : ℝ) ^ k * Rfun k i (1 / M))) (A i 1 * e₁)
        rw [abs_mul (A i 2)] at t1
        rw [abs_mul (A i 1), hY] at t2
        linarith
    _ ≤ |(q : ℝ)| * Rb k M + Pb k M * |e₁| + Pb k M * |e₂| := by
        gcongr
    _ = _ := by ring

end

end TriangularDnQuadruples
