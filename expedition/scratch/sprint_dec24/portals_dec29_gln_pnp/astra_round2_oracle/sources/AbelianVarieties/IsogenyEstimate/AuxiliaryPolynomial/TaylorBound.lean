import Mathlib
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.RelationPolyNorms

open MvPolynomial NumberField IsDedekindDomain IsogenyEstimate.G IsogenyEstimate.E

noncomputable section

variable {F : Type*} [Field F]

theorem ev_yVar (y q : Fin 5 → F) (i : Fin 5) : aeval (xOf y q) (yVar i) = y i := by
  simp [yVar, xOf]

theorem ev_qVar (y q : Fin 5 → F) (i : Fin 5) : aeval (xOf y q) (qVar i) = q i := by
  simp only [qVar, xOf, aeval_X]
  exact Fin.append_right y q i

theorem aeval_bind_yVar (y q : Fin 5 → F) (b : Y) : aeval (xOf y q) (bind₁ yVar b) = aeval y b := by
  simp only [aeval_bind₁, ev_yVar]

theorem aeval_atY (y q : Fin 5 → F) (b : Y) : aeval (xOf y q) (atY b) = aeval y b :=
  aeval_bind_yVar y q b

theorem ev_tPoly (y q : Fin 5 → F) : aeval (xOf y q) tPoly = q 0 - y 0 := by
  simp [tPoly, ev_yVar, ev_qVar]

theorem fact_ne (F : Type*) [Field F] [CharZero F] (j : ℕ) : (j.factorial : F) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.factorial_ne_zero j)

theorem ev_gPoly [CharZero F] (y q : Fin 5 → F) (μ : ℕ) (i : Fin 5) :
    aeval (xOf y q) (gPoly μ i) = (μ.factorial : F) * q i -
      ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) *
        aeval y ((D ℤ)^[j] (X i)) * (q 0 - y 0) ^ j := by
  simp only [gPoly, map_sub, map_mul, map_natCast, map_sum, map_pow, ev_qVar, ev_yVar, aeval_bind_yVar]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ μ := by simpa [Nat.lt_succ_iff] using hj
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (fact_ne F j)]

theorem ev_vPoly (y q : Fin 5 → F) (μ c : ℕ) :
    aeval (xOf y q) (vPoly μ c) = (μ.factorial : F) * (q 0 - y 0) ^ (μ + 1) +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (xOf y q) (gPoly μ (IsogenyEstimate.M.indexPQR i)) := by
  simp [vPoly, ev_tPoly]

theorem eval_taylorTailPolynomial [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (t : F) :
    (taylorTailPolynomial μ T c).eval₂ (ev (xOf y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, ∑ j ∈ Finset.Ioo μ T, (c : F) ^ (i.val + 1) * μ.factorial *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (IsogenyEstimate.M.indexPQR i))) * t ^ (j - μ - 1) := by
  simp only [taylorTailPolynomial, Polynomial.eval₂_add, Polynomial.eval₂_finsetSum, Polynomial.eval₂_C,
    Polynomial.eval₂_mul, Polynomial.eval₂_X_pow]
  congr 1
  · simp [ev]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ T := (Finset.mem_Ioo.1 hj).2.le
  simp only [ev, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_natCast, aeval_atY, eq_intCast,
    Nat.cast_mul, Nat.cast_pow]
  rw [Nat.cast_div (Nat.factorial_dvd_factorial hj') (fact_ne F j)]
  simp

theorem sum_split (μ T : ℕ) (h : μ < T) (f : ℕ → F) :
    ∑ j ∈ Finset.range T, f j = ∑ j ∈ Finset.range (μ + 1), f j + ∑ j ∈ Finset.Ioo μ T, f j := by
  rw [← Finset.sum_range_add_sum_Ico f (show μ + 1 ≤ T by omega)]
  congr 1

theorem key_i [CharZero F] (μ T : ℕ) (h : μ < T) (t qi : F) (a : ℕ → F) :
    (T.factorial : F) * ((μ.factorial : F) * qi - ∑ j ∈ Finset.range (μ + 1),
        ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j) -
      t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
    (μ.factorial : F) * ((T.factorial : F) * (qi - ∑ j ∈ Finset.range T, a j * t ^ j / (j.factorial : F))) := by
  have e1 : (T.factorial : F) * ∑ j ∈ Finset.range (μ + 1), ((μ.factorial : F) / (j.factorial : F)) * a j * t ^ j =
      ∑ j ∈ Finset.range (μ + 1), (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  have e2 : t ^ (μ + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * ((T.factorial : F) / j.factorial) *
        a j * t ^ (j - μ - 1) =
      ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) * (T.factorial : F) * (a j * t ^ j / (j.factorial : F)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj : μ + 1 ≤ j := (Finset.mem_Ioo.1 hj).1
    have : t ^ j = t ^ (μ + 1) * t ^ (j - μ - 1) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring
  rw [sum_split μ T h, mul_sub, e1, e2, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem key_all [CharZero F] (y q : Fin 5 → F) (μ T c : ℕ) (h : μ < T) (ht : q 0 - y 0 ≠ 0) :
    (T.factorial : F) * aeval (xOf y q) (vPoly μ c) / (q 0 - y 0) ^ μ -
        (q 0 - y 0) * (taylorTailPolynomial μ T c).eval₂ (ev (xOf y q)) (q 0 - y 0) =
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * (μ.factorial : F) *
        ((T.factorial : F) * (q (IsogenyEstimate.M.indexPQR i) - ∑ j ∈ Finset.range T,
          aeval y ((D ℤ)^[j] (X (IsogenyEstimate.M.indexPQR i))) * (q 0 - y 0) ^ j / (j.factorial : F))) / (q 0 - y 0) ^ μ := by
  have htm : (q 0 - y 0) ^ μ ≠ 0 := pow_ne_zero _ ht
  set t := q 0 - y 0 with ht_def
  have hB : (taylorTailPolynomial μ T c).eval₂ (ev (xOf y q)) t = (μ.factorial : F) * T.factorial +
      ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (IsogenyEstimate.M.indexPQR i))) * t ^ (j - μ - 1) := by
    rw [eval_taylorTailPolynomial]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [← Finset.sum_div, eq_div_iff htm]
  calc _ = (T.factorial : F) * aeval (xOf y q) (vPoly μ c) - t ^ (μ + 1) *
        (taylorTailPolynomial μ T c).eval₂ (ev (xOf y q)) t := by rw [sub_mul, div_mul_cancel₀ _ htm]; ring
    _ = (T.factorial : F) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * aeval (xOf y q) (gPoly μ (IsogenyEstimate.M.indexPQR i)) -
        t ^ (μ + 1) * ∑ i : Fin 3, (c : F) ^ (i.val + 1) * ∑ j ∈ Finset.Ioo μ T, (μ.factorial : F) *
        ((T.factorial : F) / j.factorial) * aeval y ((D ℤ)^[j] (X (IsogenyEstimate.M.indexPQR i))) * t ^ (j - μ - 1) := by
      rw [ev_vPoly, hB]; ring
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ev_gPoly]
      linear_combination (c : F) ^ (i.val + 1) *
        key_i μ T h t (q (IsogenyEstimate.M.indexPQR i)) (fun j => aeval y ((D ℤ)^[j] (X (IsogenyEstimate.M.indexPQR i))))

section Abs
variable {F : Type*} [Field F] [NumberField F]

theorem finitePlaceAbs_sum_le (w : HeightOneSpectrum (𝓞 F)) {ι : Type*} (s : Finset ι) (f : ι → F) (b : ℝ)
    (hb : 0 ≤ b) (h : ∀ i ∈ s, Core.finitePlaceAbs w (f i) ≤ b) : Core.finitePlaceAbs w (∑ i ∈ s, f i) ≤ b := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hb
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le ?_ ?_)
    · exact h a (Finset.mem_insert_self a s)
    · exact ih fun i hi => h i (Finset.mem_insert_of_mem hi)

theorem finitePlaceAbs_nat_le (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) : Core.finitePlaceAbs w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_natCast_le_one F w n

theorem finitePlaceAbs_int_le (w : HeightOneSpectrum (𝓞 F)) (n : ℤ) : Core.finitePlaceAbs w (n : F) ≤ 1 :=
  NumberField.HeightOneSpectrum.adicAbv_intCast_le_one F w n

theorem finitePlaceAbs_mul (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finitePlaceAbs w (a * b) = Core.finitePlaceAbs w a * Core.finitePlaceAbs w b := AbsoluteValue.map_mul _ a b

theorem finitePlaceAbs_div (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finitePlaceAbs w (a / b) = Core.finitePlaceAbs w a / Core.finitePlaceAbs w b := map_div₀ (NumberField.HeightOneSpectrum.adicAbv F w) a b

theorem finitePlaceAbs_pow (w : HeightOneSpectrum (𝓞 F)) (a : F) (n : ℕ) :
    Core.finitePlaceAbs w (a ^ n) = Core.finitePlaceAbs w a ^ n := AbsoluteValue.map_pow _ a n

theorem finitePlaceAbs_sub (w : HeightOneSpectrum (𝓞 F)) (a b : F) :
    Core.finitePlaceAbs w (a - b) = Core.finitePlaceAbs w (b - a) := AbsoluteValue.map_sub _ a b

end Abs

theorem X4a_proof : X4a := by
  intro F _ _ w y q μ T' c hT' ht hTay
  rw [key_all y q μ (T' + μ) c (by omega) ht]
  refine finitePlaceAbs_sum_le w _ _ _ (by positivity) fun i _ => ?_
  obtain ⟨-, -, -, hE⟩ := hTay
  have hEi := hE (IsogenyEstimate.M.indexPQR i) (by fin_cases i <;> simp [IsogenyEstimate.M.indexPQR])
  have hta : 0 < Core.finitePlaceAbs w (q 0 - y 0) := AbsoluteValue.pos _ ht
  rw [finitePlaceAbs_div, finitePlaceAbs_mul, finitePlaceAbs_pow, div_le_iff₀ (pow_pos hta _), ← pow_add]
  have hc : Core.finitePlaceAbs w ((c : F) ^ (i.val + 1) * (μ.factorial : F)) ≤ 1 := by
    have : (c : F) ^ (i.val + 1) * (μ.factorial : F) = ((c ^ (i.val + 1) * μ.factorial : ℕ) : F) := by
      push_cast; ring
    rw [this]; exact finitePlaceAbs_nat_le w _
  calc _ ≤ 1 * Core.finitePlaceAbs w (q 0 - y 0) ^ (T' + μ) :=
        mul_le_mul hc hEi (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

section TaylorRemainderBound
variable {F : Type*} [Field F] [NumberField F]

theorem finitePlaceAbs_le_one_of_val (w : HeightOneSpectrum (𝓞 F)) (x : F) (h : w.valuation F x ≤ 1) :
    Core.finitePlaceAbs w x ≤ 1 := by
  have h1 := (WithZeroMulInt.toNNReal_le_one_iff
    (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal w)).2 h
  show (NumberField.HeightOneSpectrum.adicAbv F w) x ≤ 1
  rw [NumberField.HeightOneSpectrum.adicAbv_def]
  exact_mod_cast h1

theorem finitePlaceAbs_aeval_le (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.finitePlaceAbs w (z i) ≤ 1)
    (P : IntPolynomialTenVariables) : Core.finitePlaceAbs w (aeval z P) ≤ 1 := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using finitePlaceAbs_int_le w a
  | add p r hp hr =>
    rw [map_add]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le hp hr)
  | mul_X p i hp =>
    rw [map_mul, aeval_X, finitePlaceAbs_mul]
    exact mul_le_one₀ hp (AbsoluteValue.nonneg _ _) (hz i)

theorem finitePlaceAbs_eval₂_le (w : HeightOneSpectrum (𝓞 F)) (z : Fin 10 → F) (hz : ∀ i, Core.finitePlaceAbs w (z i) ≤ 1)
    (p : Polynomial IntPolynomialTenVariables) (t : F) (ht : Core.finitePlaceAbs w t ≤ 1) : Core.finitePlaceAbs w (p.eval₂ (ev z) t) ≤ 1 := by
  rw [Polynomial.eval₂_eq_sum_range]
  refine finitePlaceAbs_sum_le w _ _ _ zero_le_one fun n _ => ?_
  rw [finitePlaceAbs_mul, finitePlaceAbs_pow]
  exact mul_le_one₀ (finitePlaceAbs_aeval_le w z hz _) (pow_nonneg (AbsoluteValue.nonneg _ _) _) (pow_le_one₀ (AbsoluteValue.nonneg _ _) ht)

theorem finitePlaceAbs_pow_sub_le (w : HeightOneSpectrum (𝓞 F)) (a b : F) (ha : Core.finitePlaceAbs w a ≤ 1)
    (hb : Core.finitePlaceAbs w b ≤ 1) (i : ℕ) : Core.finitePlaceAbs w (a ^ i - b ^ i) ≤ Core.finitePlaceAbs w (a - b) := by
  rw [← geom_sum₂_mul, finitePlaceAbs_mul]
  have : Core.finitePlaceAbs w (∑ j ∈ Finset.range i, a ^ j * b ^ (i - 1 - j)) ≤ 1 := by
    refine finitePlaceAbs_sum_le w _ _ _ zero_le_one fun j _ => ?_
    rw [finitePlaceAbs_mul, finitePlaceAbs_pow, finitePlaceAbs_pow]
    exact mul_le_one₀ (pow_le_one₀ (AbsoluteValue.nonneg _ _) ha) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) hb)
  calc _ ≤ 1 * Core.finitePlaceAbs w (a - b) := mul_le_mul_of_nonneg_right this (AbsoluteValue.nonneg _ _)
    _ = _ := one_mul _

end TaylorRemainderBound

section Alg
variable {F : Type*} [Field F]

theorem sum_reflect_zero (k : ℕ) (b : ℕ → F) (Tf V s : F) (hs : s ≠ 0)
    (h : ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) = 0) :
    ∑ i ∈ Finset.range (k + 1), b (k - i) * Tf ^ (k - i) * (Tf * V / s) ^ i = 0 := by
  have hsk : s ^ k ≠ 0 := pow_ne_zero _ hs
  have key : s ^ k * ∑ i ∈ Finset.range (k + 1), b (k - i) * Tf ^ (k - i) * (Tf * V / s) ^ i =
      Tf ^ k * ∑ n ∈ Finset.range (k + 1), b n * s ^ n * V ^ (k - n) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_range_reflect (fun n => Tf ^ k * (b n * s ^ n * V ^ (k - n)))]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have e1 : k + 1 - 1 - i = k - i := by omega
    have e2 : k - (k - i) = i := by omega
    have e3 : s ^ k = s ^ (k - i) * s ^ i := by rw [← pow_add]; congr 1; omega
    have e4 : Tf ^ k = Tf ^ (k - i) * Tf ^ i := by rw [← pow_add]; congr 1; omega
    simp only [e1, e2]
    rw [e3, e4, div_pow, mul_pow]
    field_simp
  rw [h, mul_zero] at key
  exact (mul_eq_zero.1 key).resolve_left hsk

theorem comp_bind (ξ x : Fin 10 → F) (lam : Fin 10 → IntPolynomialTenVariables) (hx : ∀ i, aeval ξ (lam i) = x i) :
    (ev ξ).comp (bind₁ lam : IntPolynomialTenVariables →ₐ[ℤ] IntPolynomialTenVariables).toRingHom = ev x := by
  apply MvPolynomial.ringHom_ext
  · intro a; simp [ev]
  · intro i; simp [ev, hx]

theorem ev_combinedRelationPoly (ξ x : Fin 10 → F) (lam : Fin 10 → IntPolynomialTenVariables) (hx : ∀ i, aeval ξ (lam i) = x i)
    (μ T' c : ℕ) (N Pp : Polynomial IntPolynomialTenVariables) (α β' : IntPolynomialTenVariables) (t : F) :
    ((CombinedRelationPoly lam μ T' c N Pp α β').map (ev ξ)).eval t =
      (((T' + μ).factorial : F) ^ Pp.natDegree) * aeval ξ α * (N.map (ev ξ)).eval t +
        aeval ξ β' * ∑ i ∈ Finset.range (Pp.natDegree + 1), aeval ξ (Pp.coeff (Pp.natDegree - i)) *
          ((T' + μ).factorial : F) ^ (Pp.natDegree - i) *
          (t * (taylorTailPolynomial μ (T' + μ) c).eval₂ (ev x) t) ^ i := by
  have hb : ((taylorTailPolynomial μ (T' + μ) c).map (bind₁ lam)).map (ev ξ) = (taylorTailPolynomial μ (T' + μ) c).map (ev x) := by
    rw [Polynomial.map_map]
    congr 1
    exact comp_bind ξ x lam hx
  simp only [CombinedRelationPoly, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_sum,
    Polynomial.map_pow, Polynomial.map_X, hb, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_map]
  simp [ev]

end Alg

theorem X4b_proof : X4b := by
  intro F _ _ w y q ξ lam hx hξ μ T' c N Pp α β' ht hN hP hcong
  have hξa : ∀ i, Core.finitePlaceAbs w (ξ i) ≤ 1 := fun i => finitePlaceAbs_le_one_of_val w _ (hξ i)
  have hxa : ∀ i, Core.finitePlaceAbs w (xOf y q i) ≤ 1 := fun i => by rw [← hx i]; exact finitePlaceAbs_aeval_le w ξ hξa _
  have hta : Core.finitePlaceAbs w (q 0 - y 0) ≤ 1 := by rw [← ev_tPoly y q]; exact finitePlaceAbs_aeval_le w _ hxa _
  set t := q 0 - y 0 with ht_def
  set B := (taylorTailPolynomial μ (T' + μ) c).eval₂ (ev (xOf y q)) t with hB_def
  set V := aeval (xOf y q) (vPoly μ c) with hV_def
  set k := Pp.natDegree with hk
  set Tf : F := ((T' + μ).factorial : F) with hTf
  have hBa : Core.finitePlaceAbs w (t * B) ≤ 1 := by
    rw [finitePlaceAbs_mul]
    exact mul_le_one₀ hta (AbsoluteValue.nonneg _ _) (finitePlaceAbs_eval₂_le w _ hxa _ t hta)
  have htT : Core.finitePlaceAbs w t ^ T' ≤ 1 := pow_le_one₀ (AbsoluteValue.nonneg _ _) hta
  have hua : Core.finitePlaceAbs w (Tf * V / t ^ μ) ≤ 1 := by
    have : Tf * V / t ^ μ = (Tf * V / t ^ μ - t * B) + t * B := by ring
    rw [this]
    exact (NumberField.HeightOneSpectrum.adicAbv_add_le_max F w _ _).trans (max_le (hcong.trans htT) hBa)
  have hS0 := sum_reflect_zero k (fun n => aeval ξ (Pp.coeff n)) Tf V (t ^ μ) (pow_ne_zero _ ht) hP
  rw [ev_combinedRelationPoly ξ (xOf y q) lam hx, hN, mul_zero, zero_add, finitePlaceAbs_mul]
  refine (mul_le_of_le_one_left (AbsoluteValue.nonneg _ _) (finitePlaceAbs_aeval_le w ξ hξa β')).trans ?_
  rw [← sub_zero (∑ i ∈ Finset.range (k + 1), _), ← hS0, ← Finset.sum_sub_distrib]
  refine finitePlaceAbs_sum_le w _ _ _ (pow_nonneg (AbsoluteValue.nonneg _ _) _) fun i _ => ?_
  rw [← mul_sub, finitePlaceAbs_mul]
  have h1 : Core.finitePlaceAbs w (aeval ξ (Pp.coeff (k - i)) * Tf ^ (k - i)) ≤ 1 := by
    rw [finitePlaceAbs_mul, finitePlaceAbs_pow]
    exact mul_le_one₀ (finitePlaceAbs_aeval_le w ξ hξa _) (pow_nonneg (AbsoluteValue.nonneg _ _) _)
      (pow_le_one₀ (AbsoluteValue.nonneg _ _) (finitePlaceAbs_nat_le w _))
  have h2 : Core.finitePlaceAbs w ((t * B) ^ i - (Tf * V / t ^ μ) ^ i) ≤ Core.finitePlaceAbs w t ^ T' := by
    refine (finitePlaceAbs_pow_sub_le w _ _ hBa hua i).trans ?_
    rw [finitePlaceAbs_sub]
    exact hcong
  calc _ ≤ 1 * Core.finitePlaceAbs w t ^ T' := mul_le_mul h1 h2 (AbsoluteValue.nonneg _ _) zero_le_one
    _ = _ := one_mul _

end
end IsogenyEstimate.X.RelationPolyNorms

namespace IsogenyEstimate.X

theorem X4a_holds : IsogenyEstimate.X.X4a := IsogenyEstimate.X.RelationPolyNorms.X4a_proof

theorem X4b_holds : IsogenyEstimate.X.X4b := IsogenyEstimate.X.RelationPolyNorms.X4b_proof

end IsogenyEstimate.X
