/- Reading edition
Develops successive minima for positive definite quadratic forms, defines weighted size
sums of Gram determinant minima, and proves positivity, lower bounds and a drop estimate
under averaged perturbations.
-/

import P.PureShimura.S.SymmetricDomainKernelAndMetricAxioms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.SubdataAndModularForms.E
open Matrix Finset
theorem exists_target_of_doubling_steps {X : Type} {S T : X → Prop} {Φ : X → ℝ} (b : ∀ y, S y → Φ y ≤ 1) (s : ∀ y, S y → ¬ T y → ∃ y', S y' ∧ 2 * Φ y ≤ Φ y')
    {x : X} (m : S x) (p : 0 < Φ x) : ∃ y, S y ∧ T y ∧ Φ x ≤ Φ y := by
  by_contra! z
  have k : ∀ i : ℕ, ∃ y, S y ∧ 2 ^ i * Φ x ≤ Φ y := fun i => by
    induction i with
    | zero => exact ⟨x, m, by simp⟩
    | succ i ih =>
      obtain ⟨y, u, v⟩ := ih
      obtain ⟨y', u', v'⟩ := s y u fun t => (z y u t).not_ge ((le_mul_of_one_le_left p.le (one_le_pow₀ one_le_two)).trans v)
      exact ⟨y', u', by rw [pow_succ']; linarith⟩
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (1 / Φ x) one_lt_two
  obtain ⟨y, u, v⟩ := k i
  exact ((div_lt_iff₀ p).1 hi).not_ge (v.trans (b y u))
theorem exponent_arith_bound {ι : Type} [Fintype ι] [Nonempty ι] {a f : ι → ℝ} {α x η w : ℝ} {E : ℕ} (a0 : ∀ p, 0 < a p) (hAtZero3 : ∀ p, 0 ≤ f p) (α0 : 0 < α)
    (x0 : 0 < x) (s : ∑ p, a p ≤ (1 - η) * Fintype.card ι * α) (t : (w * x) ^ Fintype.card ι ≤ ∏ p, f p)
    (e : 2 < w * Real.exp η ^ E) : ∃ p, 2 * (x / α ^ E) ≤ f p / a p ^ E := by
  by_contra! z
  have u : ∏ p, a p / α ≤ Real.exp (-η) ^ Fintype.card ι := (prod_le_prod₀ (fun p _ => (div_pos (a0 p) α0).le) fun p _ =>
    (sub_add_cancel _ 1).ge.trans (Real.add_one_le_exp _)).trans (by
      rw [← Real.exp_sum, ← Real.exp_nat_mul, Real.exp_le_exp, sum_sub_distrib, ← sum_div, sum_const, card_univ, nsmul_eq_mul]
      linarith [(div_le_iff₀ α0).2 s])
  have v := t.trans (prod_le_prod₀ (fun p _ => hAtZero3 p) fun p _ => show f p ≤ 2 * x * (a p / α) ^ E from
    ((div_lt_iff₀ (pow_pos (a0 p) E)).1 (z p)).le.trans_eq (by rw [div_pow]; ring))
  rw [prod_mul_distrib, prod_pow, prod_const, card_univ] at v
  have := le_of_pow_le_pow_left₀ (b := 2 * x * Real.exp (-η) ^ E) Fintype.card_ne_zero (by positivity) ((v.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (prod_nonneg fun p _ => (div_pos (a0 p) α0).le) u E) (by positivity))).trans_eq (by rw [pow_right_comm, ← mul_pow]))
  rw [Real.exp_neg, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity)] at this
  nlinarith
theorem one_le_prod_of_one_le3 {s : Finset ℕ} {f : ℕ → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i :=
  prod_const_one.ge.trans (prod_le_prod₀ (fun _ _ => zero_le_one) h)
variable {n j : ℕ} {Q : SquareMatrix n ℝ}
def quadFormAtInt (Q : SquareMatrix n ℝ) (a : Vec2 n ℤ) : ℝ := countable_algebraicClosure_rat (matrixCentralizer a) ⬝ᵥ Q *ᵥ countable_algebraicClosure_rat (matrixCentralizer a)
theorem castVec_mulVec (B : Matrix (Fin n) (Fin j) ℤ) (z : Vec2 j ℤ) : countable_algebraicClosure_rat (matrixCentralizer (B *ᵥ z)) = B.map (Int.cast : ℤ → ℝ) *ᵥ countable_algebraicClosure_rat (matrixCentralizer z) :=
  funext fun i => by simp [countable_algebraicClosure_rat, matrixCentralizer, mulVec, dotProduct]
def weightedCost (G : ℝ) (Q : SquareMatrix n ℝ) (j : ℕ) : ℝ := successiveMinimum Q j * ∏ i ∈ range j, G ^ (n - i)
def weightedMinimaSum (s G : ℝ) (Q : SquareMatrix n ℝ) : ℝ := ∑ j ∈ range (n + 1), weightedCost G Q j ^ (-s)
theorem one_smul_sub_self_psd : ((1 : ℝ) • Q - Q).PosSemidef := by rw [one_smul, sub_self]; exact .zero
theorem successive_minima_reduction (h : HeightFiniteness) (n : ℕ) : ∃ c : ℝ, 1 ≤ c ∧ ∀ Q : SquareMatrix n ℝ, Q.PosDef → ∃ (P : IntGL n) (χ : ℕ → ℝ), (∀ i, 0 < χ i) ∧
    (∀ i i', i ≤ i' → i' < n → χ i ≤ χ i') ∧ (∀ i, quadFormAtInt Q (P.1ᵀ i) ≤ c * χ i ∧ ∀ m, m i ≠ 0 → χ i ≤ c * quadFormAtInt Q (P.1 *ᵥ m)) ∧
    ∀ j (h : j ≤ n), ∏ i ∈ range j, χ i ≤ c * successiveMinimum Q j ∧ successiveMinimum Q j ≤ c * ∏ i ∈ range j, χ i ∧ ∀ (T : ℝ) (Q' : SquareMatrix n ℝ), Q'.PosDef →
      (T • Q - Q').PosSemidef → successiveMinimum Q' j ≤ T ^ j * successiveMinimum Q j ∧ ((T • Q' - Q).PosSemidef → (∀ i i', i < j → j ≤ i' → i' < n →
        c * T ^ (2 * n) * χ i ≤ χ i') → successiveMinimum Q' j = hRelation3 Q' ((P.1.submatrix id (Fin.castLE h)).map Int.cast)) := by
  refine (h n).imp fun c ⟨c1, h⟩ => ⟨c1, fun Q q => ?_⟩
  obtain ⟨P, χ, hPoly9, ⟨-, p, hWidthBound, hGeodesic⟩, k⟩ := h Q q
  obtain ⟨χ', e, p'⟩ : ∃ χ' : ℕ → ℝ, (∀ i : Fin n, χ' i = χ i) ∧ ∀ i, 0 < χ' i :=
    ⟨fun i => if h : i < n then χ ⟨i, h⟩ else 1, fun i => dif_pos i.2, fun i => by beta_reduce; split_ifs; exacts [p _, one_pos]⟩
  have c0 := one_pos.trans_le c1
  have t : ∀ m, quadFormAtInt Q (P.1 *ᵥ m) = countable_algebraicClosure_rat (matrixCentralizer m) ⬝ᵥ ((Siegel2.intMatrixToReal2 P.1)ᵀ * Q * Siegel2.intMatrixToReal2 P.1) *ᵥ countable_algebraicClosure_rat (matrixCentralizer m) := fun m => by
    rw [quadFormAtInt, castVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec (countable_algebraicClosure_rat _), vecMul_transpose]; rfl
  refine ⟨P, χ', p', fun i i' l l' => (e ⟨i, by omega⟩).trans_le ((hPoly9 l).trans_eq (e ⟨i', l'⟩).symm), fun i => ⟨?_, fun m z => ?_⟩,
    fun j l => ?_⟩
  · rw [e, ← inv_mul_le_iff₀ c0, ← show P.1 *ᵥ Pi.single i 1 = P.1ᵀ i from mulVec_single_one _ _, t,
      show countable_algebraicClosure_rat (matrixCentralizer (Pi.single i 1)) = Pi.single i 1 from funext fun a => by by_cases o : a = i <;> simp [countable_algebraicClosure_rat, matrixCentralizer, o], single_one_dotProduct,
      mulVec_single_one]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (inv_pos.2 c0).le).trans (hWidthBound i i)
  · rw [e, ← inv_mul_le_iff₀ c0, t]
    refine (mul_le_mul_of_nonneg_left ((le_mul_of_one_le_right (p i).le ?_).trans (single_le_sum
      (fun a _ => mul_nonneg (p a).le (sq_nonneg _)) (mem_univ i))) (inv_pos.2 c0).le).trans (hGeodesic _)
    simpa [countable_algebraicClosure_rat, matrixCentralizer] using (by exact_mod_cast Int.one_le_abs z : (1 : ℝ) ≤ |(m i : ℝ)|)
  rw [prod_range, show ∏ i : Fin j, χ' i = ∏ i, χ (Fin.castLE l i) from prod_congr rfl fun i _ => e (i.castLE l)]
  exact (k j l).imp_right (.imp_right fun u T Q' a b => (u T Q' a b).imp_right fun v a b => v a fun i i' x y =>
    e i ▸ e i' ▸ b i i' x y i'.2)
variable (h : HeightFiniteness) {s η T G : ℝ}
include h
theorem sizeWeight_pos (q : Q.PosDef) (g : 1 ≤ G) (l : j ≤ n) : 0 < weightedCost G Q j := by
  obtain ⟨c, c1, k⟩ := successive_minima_reduction h n
  obtain ⟨_, χ, p, -, -, k⟩ := k Q q
  exact mul_pos ((mul_pos_iff_of_pos_left (one_pos.trans_le c1)).1 ((prod_pos fun i _ => p i).trans_le (k j l).1)) (by positivity)
theorem one_le_sizeSum (q : Q.PosDef) (g : 1 ≤ G) : 1 ≤ weightedMinimaSum s G Q := by
  obtain ⟨c, -, k⟩ := successive_minima_reduction h n
  obtain ⟨P, χ, -, -, -, k⟩ := k Q q
  refine le_of_eq_of_le ?_ (single_le_sum (fun j m => Real.rpow_nonneg (sizeWeight_pos h q g (mem_range_succ_iff.1 m)).le _)
    (mem_range.2 n.succ_pos))
  rw [weightedCost, ((k 0 n.zero_le).2.2 1 Q q one_smul_sub_self_psd).2 one_smul_sub_self_psd (by simp), hRelation3, det_isEmpty]
  simp
theorem minimaSum_le_pow_of_lower_bound (n : ℕ) (s0 : 0 < s) : ∃ m : ℕ, ∀ (G Z Y : ℝ) (Q : SquareMatrix n ℝ), Q.PosDef → 1 ≤ G → 2 ≤ Y → 0 ≤ Z → Z ≤ Y →
    (∀ a ≠ 0, 1 ≤ Z * quadFormAtInt Q a) → weightedMinimaSum s G Q ≤ Y ^ m := by
  obtain ⟨c, c1, k⟩ := successive_minima_reduction h n
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt c one_lt_two
  refine ⟨n + (a + (a + 1) * n) * ⌈s⌉₊, fun G Z Y Q q g y z0 z t => ?_⟩
  obtain ⟨P, χ, p, -, w, k⟩ := k Q q
  have hOneLeY : 1 ≤ Y := by linarith
  have hCLeYPow : c ≤ Y ^ a := ha.le.trans (pow_le_pow_left₀ two_pos.le y a)
  refine (sum_le_card_nsmul _ _ (Y ^ ((a + (a + 1) * n) * ⌈s⌉₊)) fun j m => ?_).trans ?_
  · have l := mem_range_succ_iff.1 m
    have m0 := sizeWeight_pos h q le_rfl l
    have u : 1 ≤ ∏ i ∈ range j, Y ^ (a + 1) * χ i := one_le_prod_of_one_le3 fun i o => by
      have o' := (mem_range.1 o).trans_le l
      refine (t (P.1ᵀ ⟨i, o'⟩) fun e => ?_).trans ((mul_le_mul_of_nonneg_left (w ⟨i, o'⟩).1 z0).trans ?_)
      · have := congrFun₂ P.inv_mul ⟨i, o'⟩ ⟨i, o'⟩
        rw [one_apply_eq, show _ = _ ⬝ᵥ P.1ᵀ ⟨i, o'⟩ from mul_apply, e, dotProduct_zero] at this
        exact zero_ne_one this
      · rw [← mul_assoc, pow_succ']
        exact mul_le_mul_of_nonneg_right (mul_le_mul z hCLeYPow (by linarith) (by linarith)) (p i).le
    simp only [weightedCost, one_pow, prod_const_one, mul_one] at m0
    rw [prod_mul_distrib, prod_const, card_range, ← pow_mul] at u
    have v : (weightedCost G Q j)⁻¹ ≤ Y ^ (a + (a + 1) * n) := by
      rw [inv_le_iff_one_le_mul₀ (sizeWeight_pos h q g l), pow_add, mul_comm (Y ^ a), mul_assoc]
      exact u.trans (mul_le_mul (pow_le_pow_right₀ hOneLeY (Nat.mul_le_mul_left _ l)) ((k j l).1.trans (mul_le_mul hCLeYPow
        (le_mul_of_one_le_right m0.le (one_le_prod_of_one_le3 fun i _ => one_le_pow₀ g)) m0.le (by positivity)))
          (prod_pos fun i _ => p i).le (by positivity))
    rw [Real.rpow_neg (sizeWeight_pos h q g l).le, ← Real.inv_rpow (sizeWeight_pos h q g l).le, pow_mul, ← Real.rpow_natCast _ ⌈s⌉₊]
    exact (Real.rpow_le_rpow (inv_pos.2 (sizeWeight_pos h q g l)).le v s0.le).trans
      (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ hOneLeY) (Nat.le_ceil s))
  rw [card_range, nsmul_eq_mul, pow_add Y n]
  exact mul_le_mul_of_nonneg_right ((by exact_mod_cast Nat.lt_two_pow_self : ((n + 1 : ℕ) : ℝ) ≤ 2 ^ n).trans
    (pow_le_pow_left₀ two_pos.le y n)) (by positivity)
theorem exists_contraction_or_minimum_bound (n : ℕ) (s0 : 0 < s) (hBaseCase7 : 0 < η) (hEtaLeOne4 : η ≤ 1) (T1 : 1 ≤ T) : ∃ K : ℝ, 1 ≤ K ∧ ∀ (H : ℝ) (Q : SquareMatrix n ℝ) (ι : Type) [Fintype ι]
    (Q' : ι → SquareMatrix n ℝ), 1 ≤ H → Q.PosDef → (∀ p, (Q' p).PosDef ∧ (T • Q - Q' p).PosSemidef ∧ (T • Q' p - Q).PosSemidef) →
    (∀ j (B : Matrix (Fin n) (Fin (j + 1)) ℤ), (B.map (Int.cast : ℤ → ℝ)).rank = j + 1 → (∀ k, quadFormAtInt Q (Bᵀ k) < 1 ∧
      ∀ w, quadFormAtInt Q w ≤ H * quadFormAtInt Q (Bᵀ k) → ∃ z, w = B *ᵥ z) →
        ∑ p, hRelation3 (Q' p) (B.map Int.cast) ^ (-s) ≤ (1 - η) * Fintype.card ι * hRelation3 Q (B.map Int.cast) ^ (-s)) →
    (∀ a ≠ 0, 1 ≤ (K * H) ^ (n + 1) * quadFormAtInt Q a) ∨ ∑ p, weightedMinimaSum s (K * H) (Q' p) ≤ (1 - η / 2) * Fintype.card ι * weightedMinimaSum s (K * H) Q := by
  obtain ⟨c, c1, k⟩ := successive_minima_reduction h n
  obtain ⟨ε, e1, e⟩ : ∃ ε : ℝ, 1 ≤ ε ∧ ε ^ (-s) = η / (2 * (n + 1)) := ⟨(η / (2 * (n + 1))) ^ (-s)⁻¹,
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by positivity) ((div_le_one (by positivity)).2 (by linarith [n.cast_nonneg (α := ℝ)]))
      (inv_nonpos.2 (by linarith)), Real.rpow_inv_rpow (by positivity) (by linarith)⟩
  have t1 := one_le_pow₀ (n := n) T1
  have t2 := one_le_pow₀ (n := 2 * n) T1
  obtain ⟨L, hL⟩ : ∃ L, L = c * (T ^ n * ε * c) := ⟨_, rfl⟩
  have o := fun {a b : ℝ} => one_le_mul_of_one_le_of_one_le (a := a) (b := b)
  have L1 : 1 ≤ L := hL ▸ o c1 (o (o t1 e1) c1)
  have K1 := o (o L1 L1) (o (o c1 t2) (o one_le_two c1))
  refine ⟨_, K1, fun H Q ι _ Q' H1 q q' hPairRel => or_iff_not_imp_left.2 fun hNotLeft => ?_⟩
  have hOBound := o K1 H1
  generalize hG : _ * H = G at hOBound hNotLeft
  obtain ⟨P, χ, p, hPoly9, w, k'⟩ := k Q q
  have m0 := fun j l => sizeWeight_pos h q hOBound (j := j) l
  have a0 : ∀ j ∈ range (n + 1), 0 ≤ weightedCost G Q j ^ (-s) := fun j m => Real.rpow_nonneg (m0 j (mem_range_succ_iff.1 m)).le _
  have hSumNonneg : 0 ≤ weightedMinimaSum s G Q := sum_nonneg a0
  have hProdPos : ∀ j, 0 < ∏ i ∈ range j, G ^ (n - i) := fun j => by positivity
  have sj : ∀ a, ∃ m, a = P.1 *ᵥ m := fun a => ⟨P⁻¹.1 *ᵥ a, by rw [mulVec_mulVec, P.mul_inv, one_mulVec]⟩
  simp only [weightedMinimaSum]
  rw [sum_comm]
  refine (sum_le_sum (g := fun j => (1 - η) * Fintype.card ι * weightedCost G Q j ^ (-s) + Fintype.card ι * (η / (2 * (n + 1)) * weightedMinimaSum s G Q))
    fun j m => ?_).trans_eq (by rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, weightedMinimaSum]; push_cast; field_simp; ring)
  have l := mem_range_succ_iff.1 m
  by_cases hAllLe2 : ∀ j' ≤ n, weightedCost G Q j ≤ T ^ n * ε * weightedCost G Q j'
  swap
  · obtain ⟨j', l', b⟩ : ∃ j' ≤ n, T ^ n * ε * weightedCost G Q j' < weightedCost G Q j := by simpa using hAllLe2
    refine le_add_of_nonneg_of_le (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (a0 j m))
      ((sum_le_card_nsmul _ _ _ fun r _ => ?_).trans_eq (nsmul_eq_mul _ _))
    obtain ⟨_, _, -, -, -, u⟩ := k _ (q' r).1
    have v := mul_le_mul_of_nonneg_right ((u j l).2.2 T Q q (q' r).2.2).1 (hProdPos   j).le
    rw [mul_assoc] at b v
    refine (Real.rpow_le_rpow_of_nonpos (mul_pos (by linarith) (m0 j' l'))           (le_of_mul_le_mul_left (b.le.trans (v.trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ T1 l) (sizeWeight_pos h (q' r).1       hOBound l).le))) (by linarith)) (by linarith)).trans ?_
    rw [Real.mul_rpow (by linarith) (m0 j' l').le, e]
    exact mul_le_mul_of_nonneg_left (single_le_sum a0 (mem_range_succ_iff.2          l')) (by positivity)
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  have v0 : ∀ j, 0 < ∏ i ∈ range j, χ i * G ^ (n - i) := fun j => prod_pos fun i _ => mul_pos (p i) (by positivity)
  have hProdMono : ∀ j' ≤ n, ∏ i ∈ range j, χ i * G ^ (n - i) ≤ L * ∏ i ∈ range j', χ i * G ^ (n - i) := fun j' l' => by
    rw [prod_mul_distrib, prod_mul_distrib, hL]
    refine (mul_le_mul_of_nonneg_right (k' j l).1 (hProdPos j).le).trans ((mul_assoc _ _ _).trans_le ((mul_le_mul_of_nonneg_left
      ((hAllLe2 j' l').trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (k' j' l').2.1 (hProdPos j').le) (by positivity)))
        (by linarith)).trans_eq (by ring)))
  have up : ∀ i, j ≤ i → i < n → 1 ≤ L * (χ i * G ^ (n - j)) := fun i a b => by
    have := hProdMono (j + 1) (by omega)
    rw [prod_range_succ, mul_left_comm, le_mul_iff_one_le_right (v0 j)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hPoly9 j i a b) (by positivity)) (by linarith))
  have cG : L * L * (c * T ^ (2 * n)) ≤ G ∧ L * L * (2 * c * c * H) ≤ G := hG ▸ ⟨
    (le_mul_of_one_le_right (by positivity) (o (o one_le_two c1) H1)).trans_eq (by ring),
    (le_mul_of_one_le_right (by positivity) t2).trans_eq (by ring)⟩
  have hTwoCLLeG : 2 * (c * L) ≤ G := (le_mul_of_one_le_right (by positivity) (o L1 (o c1 H1))).trans (le_of_eq_of_le (by ring) cG.2)
  rcases j with _ | j
  · refine absurd (fun a z => ?_) hNotLeft
    obtain ⟨m, rfl⟩ := sj a
    obtain ⟨i, z⟩ := Function.ne_iff.1 (show m ≠ 0 from fun u => z (by rw [u, mulVec_zero]))
    have u := (w i).2 m z
    have u0 := (mul_pos_iff_of_pos_left (one_pos.trans_le c1)).1 ((p i).trans_le u)
    refine (up i i.1.zero_le i.2).trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right u (by positivity))
      (by linarith)).trans ?_)
    rw [Nat.sub_zero, pow_succ]
    nlinarith [mul_le_mul_of_nonneg_left hTwoCLLeG (mul_pos (pow_pos (one_pos.trans_le hOBound) n) u0).le, (by positivity : 0 ≤ G ^ n * G * quadFormAtInt Q _)]
  have hChiBound : ∀ i ≤ j, G * χ i * G ^ (n - (j + 1)) ≤ L := fun i a => by
    have := hProdMono j (by omega)
    rw [prod_range_succ, mul_comm L, mul_le_mul_iff_right₀ (v0 j), show n - j = n - (j + 1) + 1 by omega, pow_succ'] at this
    exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_right (hPoly9 i j a (by omega)) (by positivity)).trans this)
  have hChiGrowth : ∀ i i' (R : ℝ), i < j + 1 → j + 1 ≤ i' → i' < n → L * L * R ≤ G → R * χ i ≤ χ i' := fun i i' R a b b' r => by
    have := p i
    have := p i'
    refine le_of_mul_le_mul_left (((mul_assoc _ _ _).ge.trans (mul_le_mul_of_nonneg_right r (p i).le)).trans
      ((le_mul_of_one_le_right (by positivity) (up i' b b')).trans ?_)) (by positivity : 0 < L * L)
    exact le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left (hChiBound i (by omega)) (by positivity : 0 ≤ L * χ i')).trans_eq (by ring))
  have eq := fun Q' a b b' => ((k' _ l).2.2 T Q' a b).2 b' fun i i' a b b' => hChiGrowth i i' _ a b b' cG.1
  have hTQSubQPsd : (T • Q - Q).PosSemidef := by simpa only [sub_smul, one_smul] using q.posSemidef.smul (sub_nonneg.2 T1)
  have hPosDefBound := fun (Q' : SquareMatrix n ℝ) (a : Q'.PosDef) => ((mul_pos_iff_of_pos_right (hProdPos _)).1 (sizeWeight_pos h a hOBound l)).le
  simp only [weightedCost, Real.mul_rpow (hPosDefBound _ q) (hProdPos _).le, fun r => Real.mul_rpow (hPosDefBound _ (q' r).1) (hProdPos (j + 1)).le (z := -s)]
  rw [← sum_mul, ← mul_assoc, eq Q q hTQSubQPsd hTQSubQPsd, sum_congr rfl fun r _ => by rw [eq _ (q' r).1 (q' r).2.1 (q' r).2.2]]
  refine mul_le_mul_of_nonneg_right (hPairRel j _ ((rank_le_width _).antisymm ?_) fun i => ?_) (Real.rpow_nonneg (hProdPos _).le _)
  · have := rank_mul_le_right ((P⁻¹.1.submatrix (Fin.castLE l) id).map (Int.castRingHom ℝ))
      ((P.1.submatrix id (Fin.castLE l)).map (Int.castRingHom ℝ))
    rwa [← Matrix.map_mul, ← submatrix_mul _ _ _ _ _ Function.bijective_id, P.inv_mul, submatrix_one _ (Fin.castLE_injective l),
      Matrix.map_one _ (map_zero _) (map_one _), rank_one, Fintype.card_fin] at this
  have u : quadFormAtInt Q ((P.1.submatrix id (Fin.castLE l))ᵀ i) ≤ c * χ i := (w (i.castLE l)).1
  have := p i
  refine ⟨u.trans_lt ?_, fun a b => ?_⟩
  · have := (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOBound)).trans (hChiBound i (by omega))
    nlinarith [mul_le_mul_of_nonneg_right hTwoCLLeG (p i).le, (by positivity : 0 < c * L * χ i)]
  obtain ⟨m, rfl⟩ := sj a
  refine ⟨m ∘ Fin.castLE l, funext fun r => (Fintype.sum_of_injective _ (Fin.castLE_injective l) _ _ (fun i' z => ?_) fun _ => rfl).symm⟩
  rw [show m i' = 0 from by_contra fun z' => ?_, mul_zero]
  have := (hChiGrowth i i' _ i.2 (not_lt.1 fun y => z ⟨⟨i', y⟩, rfl⟩) i'.2 cG.2).trans (((w i').2 m z').trans (mul_le_mul_of_nonneg_left
    (b.trans (mul_le_mul_of_nonneg_left u (by linarith))) (by linarith)))
  nlinarith [(by positivity : 0 < c * c * H * χ i)]

end PureShimura2.SubdataAndModularForms.E
