/- Reading edition
Uses a quartic theta identity and a height estimate for sums weighted by roots of unity to
bound theta heights under doubling.
-/

import P.Periods.D.DenseThetaOrbitsAndHeightCriteria
import P.Periods.L.LogHeightFromThetaRelations
import P.Periods.T.ThetaQuarticRootOfUnityRelations

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Height Module Matrix Torsion5

variable {g N : ℕ} {L : Type} [Field L] [NumberField L] {o : DenseThetaOrbit g N L} {η : ℝ}

theorem logHeight_le_of_root_unity_sums {α β δ : Type} [Fintype α] [Fintype β] [Fintype δ] [Nonempty δ] (i : L →+* ℂ)
    {X : α → L} {Y : β → L} (hY : Y ≠ 0) {c : ℂ} (c₀ : c ≠ 0)
    (h : ∀ a, ∃ (u : δ → ℂ) (t : δ → β), (∀ d, IsOfFinOrder (u d)) ∧ c * i (X a) = ∑ d, u d * i (Y (t d))) :
    logHeight X ≤ logHeight Y + Fintype.card δ * finrank ℚ L := by
  rcases eq_or_ne X 0 with rfl | hX
  · rw [logHeight_zero]
    positivity
  choose u t hu h using h
  obtain ⟨K, _, _, j, f, -, z, hf, -, hz⟩ := exists_numberField_model2 i i (x := Function.uncurry u) fun ⟨a, d⟩ => by
    obtain ⟨n, n₀, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hu a d)
    exact .of_pow n₀ (e ▸ isAlgebraic_one)
  have k := logHeight_le_of_monomial_expansion (θ := fun b => f (Y b)) (n := 1)
    (fun e => hY (funext fun b => (map_eq_zero f).1 (congrFun e b))) (u := fun a d => z (a, d))
    (fun a d => (Function.Injective.isOfFinOrder_iff (f := j.toMonoidHom) j.injective).1 (hz _ ▸ hu a d :
      IsOfFinOrder (j (z (a, d))))) (s := fun a d _ => t a d) fun _ => rfl
  obtain ⟨a, ha⟩ := Function.ne_iff.1 hX
  obtain ⟨c, rfl⟩ : ∃ b, j b = c := ⟨(∑ d, z (a, d) * f (Y (t a d))) / f (X a), by
    rw [map_div₀, hf, div_eq_iff ((map_ne_zero i).2 ha), h]
    simp [hz, hf]⟩
  rw [show (fun a => ∑ d, z (a, d) * ∏ _ : Fin 1, f (Y (t a d))) = c • fun a => f (X a) from
    funext fun a => j.injective (by simpa [hz, hf] using (h a).symm),
    logHeight_smul_eq_logHeight _ ((map_ne_zero j).1 c₀), Nat.cast_one, one_mul] at k
  have d₀ : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  have d₁ : (0 : ℝ) < finrank ℚ L := Nat.cast_pos.2 finrank_pos
  rw [← div_le_div_iff_of_pos_right d₁, add_div, mul_div_cancel_right₀ _ d₁.ne', ← Computable2.NormBound2.logHeight_div_finrank_map f, ← Computable2.NormBound2.logHeight_div_finrank_map f,
    div_le_iff₀ d₀, add_mul, div_mul_cancel₀ _ d₀.ne']
  linarith

section
variable {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem theta_pow_four_eq_sum_translates (h : CellAssignment Ω) : ∃ c : LayeredIndex (Fin g) 2 → ℚ, ∀ x, 2 ^ g * thetaChar Ω x ^ 4 =
    ∑ b, ex (c b) * (translateWitt 1 (point2 b) (thetaChar Ω) (x + x) * thetaChar Ω (point2 b) ^ 3) := by
  obtain ⟨c, hc⟩ : ∃ c : LayeredIndex (Fin g) 2 → ℚ, ∀ a : Fin 4 → RatCharSpace (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, thetaChar Ω (withTensor (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + hyPolar (hpq2 b) (∑ j, a j) : ℚ) * ∏ i, thetaChar Ω (withTensor (a i + hpq2 b)) := (complex_theta_system h two_ne_zero).exists_torsion_shift_prod_norm_le
  have dense : DenseRange (withTensor : RatCharSpace (Fin g) → V (Fin g)) :=
    (DenseRange.piMap fun _ => Rat.denseRange_cast).prodMap (DenseRange.piMap fun _ => Rat.denseRange_cast)
  refine ⟨c, fun x => dense.induction_on x (isClosed_eq ?_ (continuous_finsetSum _ fun b _ => ?_)) fun y => ?_⟩
  · exact (h.holomorphic.continuous2.pow 4).const_mul _
  · exact (((h.holomorphic.translateWitt h _).continuous2.comp (continuous_id.add continuous_id)).mul_const _).const_mul _
  have e := hc ![y + y, 0, 0, 0]
  have hHalfAdd : (2 : ℚ)⁻¹ • (y + y) = y := by rw [← two_smul ℚ, inv_smul_smul₀ two_ne_zero]
  have even : thetaChar Ω (withTensor (-y)) = thetaChar Ω (withTensor y) := (complex_theta_system h two_ne_zero).even _
  have real (b : LayeredIndex (Fin g) 2) : withTensor (hpq2 b) = point2 b := by ext <;> simp [withTensor, hpq2, point2]
  have sum (b : LayeredIndex (Fin g) 2) : withTensor (y + y + hpq2 b) = withTensor y + withTensor y + point2 b := by ext <;> simp [withTensor, hpq2, point2]
  have form (b : LayeredIndex (Fin g) 2) : ((hyPolar (hpq2 b) (y + y) : ℚ) : ℂ) = sym (point2 b) (withTensor y + withTensor y) := by
    simp [hyPolar, sym, withTensor, hpq2, point2, dotProduct]
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, cons_val, add_zero, hHalfAdd, add_sub_cancel_right, zero_sub, even,
    zero_add, real, sum, Fintype.card_fin, Rat.cast_add, form, ex_add, Nat.cast_ofNat] at e
  refine (Eq.trans (by ring) e).trans (Finset.sum_congr rfl fun d _ => ?_)
  simp only [translateWitt, Complex.ofReal_one, one_mul]
  ring

theorem theta_translate_eq_root_mul_coord (h : CellAssignment Ω) (N₀ : N ≠ 0) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    ∃ (u : ℂ) (r : LayeredIndex (Fin g) N), IsOfFinOrder u ∧ ∀ a, translateWitt 1 (scaledShiftPoint N l) (thetaChar Ω) a = u * trivialAbelianVariety N Ω a r := by
  have := NeZero.mk N₀
  obtain ⟨r, hr⟩ := reduce2 (m := N) l
  obtain ⟨q, hq⟩ := hr 0
  rw [show up (0 : LayeredIndex (Fin g) N) = 0 from rfl, zero_add, zero_add] at hq
  have e : scaledShiftPoint N l = point2 r + localShiftPoint q := by
    rw [scaledShiftPoint, hq, latticePoint_add, latticePoint_zsmul, smul_add, Int.cast_natCast, inv_smul_smul₀ (NeZero.ne _), ← torsionPoint_eq_inv_smul]
  refine ⟨ex ((-1 : ℤ) * sym (localShiftPoint q) (point2 r)) * ex ((q.1 ⬝ᵥ q.2 : ℤ) : ℚ), r,
    (isOfFinOrder_exp_int_sym_rat (isRat_latticePoint q) (isRat_torsionPoint r) _).mul (isOfFinOrder_ex_rat _), fun a => ?_⟩
  have k := congrFun (translate_translate2 1 (point2 r) (localShiftPoint q) (thetaChar Ω)) a
  rw [h.translate_lattice_thetaChar, translate_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, ← ex_intCast] at k
  rw [theta_const_eq_translate h, e, Rat.cast_intCast, mul_assoc, k, ← mul_assoc, ← ex_add]
  simp [ex_zero]

theorem theta_coord_fourth_power_identity (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : Even N) (a : V (Fin g)) (r : LayeredIndex (Fin g) N) :
    ∃ (u : LayeredIndex (Fin g) 2 → ℂ) (t : _ → LayeredIndex (Fin g) N × LayeredIndex (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * trivialAbelianVariety N Ω a r ^ 4 = ∑ d, u d * (trivialAbelianVariety N Ω (2 • a) (t d).1 * trivialAbelianVariety N Ω 0 (t d).2 ^ 3) := by
  obtain ⟨c, hc⟩ := theta_pow_four_eq_sum_translates h
  obtain ⟨j, hj⟩ := even_iff_two_dvd.1 hN
  have j₀ : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hj ▸ N₀))
  have hHalfAdd (b : LayeredIndex (Fin g) 2) : scaledShiftPoint N ((j : ℤ) • up b) = point2 b := by
    rw [scaledShiftPoint, torsionPoint_eq_inv_smul, latticePoint_zsmul, smul_smul, hj]
    congr 1
    push_cast
    field_simp
  have sum (b : LayeredIndex (Fin g) 2) : scaledShiftPoint N (up r + up r + (j : ℤ) • up b) = point2 r + point2 r + point2 b := by
    rw [← hHalfAdd, scaledShiftPoint, scaledShiftPoint, latticePoint_add, latticePoint_add, smul_add, smul_add, ← torsionPoint_eq_inv_smul]
  choose u s hu k using fun b : LayeredIndex (Fin g) 2 => theta_translate_eq_root_mul_coord h N₀ (up r + up r + (j : ℤ) • up b)
  choose u' t hu' k' using fun b : LayeredIndex (Fin g) 2 => theta_translate_eq_root_mul_coord h N₀ ((j : ℤ) • up b)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (point2 d) (point2 r)) * u d * u' d ^ 3, fun d => (s d, t d), fun d =>
    (((isOfFinOrder_ex_rat _).mul (isOfFinOrder_exp_int_sym_rat (isRat_torsionPoint d) (isRat_torsionPoint r) 2)).mul (hu d)).mul (hu' d).pow, ?_⟩
  rw [theta_const_eq_translate h, translateWitt, mul_pow, mul_left_comm, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  have e₁ := k d (2 • a)
  have e₂ := k' d 0
  simp only [sum, hHalfAdd, translateWitt, sym_zero_right, zero_add, Complex.ofReal_zero, mul_zero, ex_zero, one_mul,
    Complex.ofReal_one] at e₁ e₂
  have phase : ex (sym (point2 r) a) ^ 4 * ex (sym (point2 d) (a + point2 r + (a + point2 r))) =
      ex ((2 : ℤ) * sym (point2 d) (point2 r)) * ex (sym (point2 r + point2 r + point2 d) (2 • a)) := by
    rw [← zpow_natCast, ← ex_int_mul, ← ex_add, ← ex_add, two_smul]
    simp only [sym_add_left, sym_add_right]
    push_cast
    ring_nf
  rw [translateWitt, Complex.ofReal_one, one_mul, one_mul, e₂,
    show a + point2 r + (a + point2 r) + point2 d = 2 • a + (point2 r + point2 r + point2 d) by rw [two_smul]; abel]
  linear_combination ex (c d) * (u' d * trivialAbelianVariety N Ω 0 (t d)) ^ 3 *
    (thetaChar Ω (2 • a + (point2 r + point2 r + point2 d)) * phase + ex ((2 : ℤ) * sym (point2 d) (point2 r)) * e₁)

end

theorem theta_logHeight_doubling_bound {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : Even N) {i : L →+* ℂ}
    {a : V (Fin g)} {x x' w : LayeredIndex (Fin g) N → L} (hx : LatticeDescription i x (trivialAbelianVariety N Ω a))
    (hx' : LatticeDescription i x' (trivialAbelianVariety N Ω (2 • a))) (hw : LatticeDescription i w (trivialAbelianVariety N Ω 0)) :
    4 * logHeight x ≤ logHeight x' + 3 * logHeight w + 4 ^ g * finrank ℚ L := by
  have ne : ∀ {y : LayeredIndex (Fin g) N → L} {b}, LatticeDescription i y (trivialAbelianVariety N Ω b) → ∃ r, y r ≠ 0 := fun ⟨κ, _, e⟩ =>
    Function.ne_iff.1 fun z => trivialAbelianVariety_ne_zero h hN N₀ _ (e.trans (by ext; simp [z]))
  obtain ⟨r, hr⟩ := ne hx'
  obtain ⟨r', hr'⟩ := ne hw
  obtain ⟨κ, kappa, e⟩ := hx
  obtain ⟨μ, μ₀, e'⟩ := hx'
  obtain ⟨ν, originData, e''⟩ := hw
  have k := logHeight_le_of_root_unity_sums (δ := LayeredIndex (Fin g) 2) i (X := x ^ 4) (Y := fun p : _ × _ => x' p.1 * (w ^ 3) p.2)
    (Function.ne_iff.2 ⟨(r, r'), mul_ne_zero hr (pow_ne_zero 3 hr')⟩) (c := 2 ^ g * κ ^ 4 / (μ * ν ^ 3))
    (div_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (pow_ne_zero _ kappa)) (mul_ne_zero μ₀ (pow_ne_zero _ originData)))
    fun b => by
      obtain ⟨u, t, hu, k⟩ := theta_coord_fourth_power_identity h N₀ hN a b
      refine ⟨u, t, hu, ?_⟩
      rw [div_mul_eq_mul_div, div_eq_iff (mul_ne_zero μ₀ (pow_ne_zero _ originData)), Finset.sum_mul]
      simp only [e, e', e'', Pi.smul_apply, Function.comp_apply, smul_eq_mul] at k
      simp only [Pi.pow_apply, map_mul, map_pow]
      exact (Eq.trans (by ring) k).trans (Finset.sum_congr rfl fun d _ => by ring)
  rw [logHeight_fun_mul_eq (Function.ne_iff.2 ⟨r, hr⟩) (Function.ne_iff.2 ⟨r', pow_ne_zero 3 hr'⟩), logHeight_pow,
    logHeight_pow] at k
  simpa [← mul_pow, show (2 : ℝ) * 2 = 4 by norm_num] using k

theorem DenseThetaOrbit.HasThetaHeightBound.nonneg2 (h : o.HasThetaHeightBound η) : 0 ≤ η := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨j, k, j₀⟩ := ((h ε hε).and (Filter.eventually_gt_atTop 0)).exists
  exact nonneg_of_mul_nonneg_left ((logHeight_nonneg _).trans k) (by positivity)

theorem DenseThetaOrbit.HasThetaHeightBound.logHeight_le_of_integral_bounded (h : o.HasThetaHeightBound η) (N₀ : N ≠ 0) (hN : Even N) (j : ℕ) :
    logHeight (o.y j) ≤ η * j ^ 2 + logHeight (o.y 0) + 4 ^ g * finrank ℚ L := by
  have c₀ : (0 : ℝ) ≤ 4 ^ g * finrank ℚ L := by positivity
  rcases j.eq_zero_or_pos with rfl | j₀
  · simp
  have step (n : ℕ) := theta_logHeight_doubling_bound o.siegelProof N₀ hN (o.hMatchesClass n) (mul_smul 2 n o.a ▸ o.hMatchesClass (2 * n))
    (zero_smul ℕ o.a ▸ o.hMatchesClass 0)
  generalize (4 : ℝ) ^ g * finrank ℚ L = c at *
  have iterate (i : ℕ) : 4 ^ i * (logHeight (o.y j) - logHeight (o.y 0) - c) ≤
      logHeight (o.y (2 ^ i * j)) - logHeight (o.y 0) - c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, mul_assoc]
      linarith [step (2 ^ i * j)]
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have j₁ : (0 : ℝ) < j ^ 2 := by positivity
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.1 (h (ε / j ^ 2) (by positivity))
  have k := hn (2 ^ n * j) (n.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ j₀))
  rw [Nat.cast_mul, mul_pow, Nat.cast_pow, ← pow_mul, mul_comm n 2, pow_mul, mul_left_comm, add_mul,
    div_mul_cancel₀ _ j₁.ne', show ((2 : ℕ) : ℝ) ^ 2 = 4 by norm_num] at k
  have := le_of_mul_le_mul_left ((iterate n).trans (by linarith [logHeight_nonneg (o.y 0)] : _ ≤ 4 ^ n * (η * j ^ 2 + ε)))
    (by positivity)
  linarith

end PeriodLatticeRealization
