/- Reading edition
Proves Riemann-type addition formulas for theta functions with characteristics, the
existence of nonvanishing half-characteristics, and a quadratic growth bound from a
second-difference inequality.
-/

import P.Periods.T.ThetaDoublingHeightInequality

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Height Module Torsion5

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

private theorem theta_four_term_addition (h : CellAssignment Ω) : ∃ c : LayeredIndex (Fin g) 2 → ℚ, ∀ a : Fin 4 → V (Fin g),
    (2 : ℂ) ^ g * ∏ i, thetaChar Ω (a i - (2 : ℝ)⁻¹ • ∑ j, a j) =
      ∑ b, ex (c b + sym (point2 b) (∑ j, a j)) * ∏ i, thetaChar Ω (a i + point2 b) := by
  obtain ⟨c, hc⟩ : ∃ c : LayeredIndex (Fin g) 2 → ℚ, ∀ a : Fin 4 → RatCharSpace (Fin g),
      ((2 : ℕ) : ℂ) ^ Fintype.card (Fin g) * ∏ i, thetaChar Ω (withTensor (a i - ((2 : ℕ) : ℚ)⁻¹ • ∑ j, a j)) =
        ∑ b, ex (c b + hyPolar (hpq2 b) (∑ j, a j) : ℚ) * ∏ i, thetaChar Ω (withTensor (a i + hpq2 b)) := (complex_theta_system h two_ne_zero).exists_torsion_shift_prod_norm_le
  have one : DenseRange fun (x : Fin g → ℚ) i => (x i : ℝ) := DenseRange.piMap fun _ => Rat.denseRange_cast
  have dense : DenseRange fun (a : Fin 4 → RatCharSpace (Fin g)) i => withTensor (a i) := DenseRange.piMap fun _ => one.prodMap one
  have hT := h.holomorphic.continuous2
  have hE := differentiable_ex.continuous
  refine ⟨c, fun a => dense.induction_on a (isClosed_eq (by fun_prop) ?_) fun a => ?_⟩
  · unfold sym
    fun_prop
  · have e₁ (i) : withTensor (a i - (2 : ℚ)⁻¹ • ∑ j, a j) = withTensor (a i) - (2 : ℝ)⁻¹ • ∑ j, withTensor (a j) := by
      ext <;> simp [withTensor, Fin.sum_univ_four]
    have e₂ (i) (b : LayeredIndex (Fin g) 2) : withTensor (a i + hpq2 b) = withTensor (a i) + point2 b := by ext <;> simp [withTensor, hpq2, point2]
    have e₃ (b : LayeredIndex (Fin g) 2) : ((hyPolar (hpq2 b) (∑ j, a j) : ℚ) : ℂ) = sym (point2 b) (∑ j, withTensor (a j)) := by
      simp [hyPolar, sym, withTensor, hpq2, point2, dotProduct, Fin.sum_univ_four]
    simpa only [e₁, e₂, e₃, Rat.cast_add, Nat.cast_ofNat, Fintype.card_fin] using hc a

private theorem theta_product_addition_shifted (h : CellAssignment Ω) : ∃ c : LayeredIndex (Fin g) 2 → ℚ, ∀ x y β₁ β₂ β₃ hQuot4 σ : V (Fin g),
    β₁ + β₂ + β₃ + hQuot4 = σ + σ →
      (2 : ℂ) ^ g * (translateWitt 1 β₁ (thetaChar Ω) (x + y) * translateWitt 1 β₂ (thetaChar Ω) (x - y) * (thetaChar Ω β₃ * thetaChar Ω hQuot4)) =
        ∑ b, ex (c b) * ex ((-2 : ℤ) * sym (point2 b) σ) *
          (translateWitt 1 (β₁ - σ + point2 b) (thetaChar Ω) y * translateWitt 1 (-(β₂ - σ + point2 b)) (thetaChar Ω) y *
            (translateWitt 1 (-(β₃ - σ + point2 b)) (thetaChar Ω) x * translateWitt 1 (-(hQuot4 - σ + point2 b)) (thetaChar Ω) x)) := by
  obtain ⟨c, hc⟩ := theta_four_term_addition h
  refine ⟨c, fun x y β₁ β₂ β₃ hQuot4 σ hσ => ?_⟩
  obtain rfl : hQuot4 = σ + σ - β₁ - β₂ - β₃ := by rw [← hσ]; abel
  have e := hc ![y + β₁ - σ, -y + β₂ - σ, -x + β₃ - σ, -x + (σ + σ - β₁ - β₂ - β₃) - σ]
  have sum : y + β₁ - σ + (-y + β₂ - σ) + (-x + β₃ - σ) + (-x + (σ + σ - β₁ - β₂ - β₃) - σ) =
      (2 : ℝ) • (-x - σ) := by module
  have neg (u γ : V (Fin g)) (b : LayeredIndex (Fin g) 2) : thetaChar Ω (-u + γ - σ + point2 b) = thetaChar Ω (u + -(γ - σ + point2 b)) := by
    rw [← thetaChar_neg]
    congr 1
    abel
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum, inv_smul_smul₀ (two_ne_zero (α := ℝ)),
    neg] at e
  rw [show y + β₁ - σ - (-x - σ) = x + y + β₁ by abel, show -y + β₂ - σ - (-x - σ) = x - y + β₂ by abel,
    show -x + β₃ - σ - (-x - σ) = β₃ by abel,
    show -x + (σ + σ - β₁ - β₂ - β₃) - σ - (-x - σ) = σ + σ - β₁ - β₂ - β₃ by abel] at e
  simp only [translateWitt, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * _) ?_ ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [sym_antisymm, sym_neg_left, ← sym_antisymm, sym_antisymm]
  have phase : ex (sym β₁ (x + y)) * ex (sym β₂ (x - y)) * ex (c b + sym (point2 b) ((2 : ℝ) • (-x - σ))) =
      ex (c b) * ex ((-2 : ℤ) * sym (point2 b) σ) * (ex (sym (β₁ - σ + point2 b) y) * ex (sym (-(β₂ - σ + point2 b)) y) *
        (ex (sym (-(β₃ - σ + point2 b)) x) * ex (sym (-(σ + σ - β₁ - β₂ - β₃ - σ + point2 b)) x))) := by
    simp only [← ex_add]
    congr 1
    simp only [sub_eq_add_neg, sym_add_left, sym_add_right, sym_neg_left, sym_smul_right, minus]
    push_cast
    ring
  rw [← mul_assoc, phase, show y + β₁ - σ + point2 b = y + (β₁ - σ + point2 b) by abel]
  ring

private theorem exists_char_theta_nonzero (h : CellAssignment Ω) (β : V (Fin g)) : ∃ p : LayeredIndex (Fin g) 2, thetaChar Ω (β + point2 p) ≠ 0 := by
  obtain ⟨p, hp⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h even_two two_ne_zero β)
  rw [theta_const_eq_translate h, translateWitt] at hp
  exact ⟨p, right_ne_zero_of_mul hp⟩

private theorem theta_level_product_expansion (h : CellAssignment Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : LayeredIndex (Fin g) N → LayeredIndex (Fin g) N,
    (∀ b, trivialAbelianVariety N Ω 0 (w b) ≠ 0) ∧ ∀ x y (b : LayeredIndex (Fin g) N × LayeredIndex (Fin g) N), ∃ (u : LayeredIndex (Fin g) 2 → ℂ)
      (t : _ → (LayeredIndex (Fin g) N × LayeredIndex (Fin g) N) × LayeredIndex (Fin g) N × LayeredIndex (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧
      2 ^ g * (trivialAbelianVariety N Ω (x + y) b.1 * trivialAbelianVariety N Ω 0 (w b.1) * (trivialAbelianVariety N Ω (x - y) b.2 * trivialAbelianVariety N Ω 0 (w b.2))) =
        ∑ d, u d * (trivialAbelianVariety N Ω y (t d).1.1 * trivialAbelianVariety N Ω y (t d).1.2 *
          (trivialAbelianVariety N Ω x (t d).2.1 * trivialAbelianVariety N Ω x (t d).2.2)) := by
  obtain ⟨k, hk⟩ := hN
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  let S : AddSubgroup (V (Fin g)) :=
    (AddMonoidHom.mk' (scaledShiftPoint N) fun l l' => by rw [scaledShiftPoint, latticePoint_add, smul_add, scaledShiftPoint, scaledShiftPoint]).range
  have mem (b : LayeredIndex (Fin g) N) : point2 b ∈ S := ⟨up b, (torsionPoint_eq_inv_smul b).symm⟩
  have hHalfMem (p : LayeredIndex (Fin g) 2) : (2 : ℝ)⁻¹ • point2 p ∈ S := ⟨(k : ℤ) • up p, by
    have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
    rw [AddMonoidHom.mk'_apply, scaledShiftPoint, latticePoint_zsmul, torsionPoint_eq_inv_smul, smul_smul, smul_smul, hk]
    congr 1
    push_cast
    field_simp
    norm_num⟩
  have double (p : LayeredIndex (Fin g) 2) : point2 p = (2 : ℝ)⁻¹ • point2 p + (2 : ℝ)⁻¹ • point2 p := by module
  have two (p : LayeredIndex (Fin g) 2) : point2 p ∈ S := double p ▸ add_mem (hHalfMem p) (hHalfMem p)
  have coordinate {β} (hβ : β ∈ S) : ∃ (u : ℂ) (r : LayeredIndex (Fin g) N), IsOfFinOrder u ∧
      ∀ a, translateWitt 1 β (thetaChar Ω) a = u * trivialAbelianVariety N Ω a r := hβ.elim fun l e => e ▸ theta_translate_eq_root_mul_coord h N₀ l
  have rat {β} (hβ : β ∈ S) : IsRat β := hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ N₁ _⟩
  choose p hp using fun b : LayeredIndex (Fin g) N => exists_char_theta_nonzero h (point2 b)
  choose v w hWitness e using fun b => coordinate (add_mem (mem b) (two (p b)))
  have null (b) : thetaChar Ω (point2 b + point2 (p b)) = v b * trivialAbelianVariety N Ω 0 (w b) := by simpa [translateWitt, sym, ex_zero] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (hWitness b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := theta_product_addition_shifted h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun x y ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ S, point2 b₁ + point2 b₂ + (point2 b₁ + point2 (p b₁)) + (point2 b₂ + point2 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (hHalfMem (p b₁)) (hHalfMem (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ S) (d : LayeredIndex (Fin g) 2) : β - σ + point2 d ∈ S := add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => coordinate (shift (mem b₁) d)
  choose hMaxAtTriple r₂ f₂ e₂ using fun d => coordinate (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => coordinate (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => coordinate (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← theta_const_eq_translate h] at key
  refine ⟨_, fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
    ((isOfFinOrder_ex_rat (c d)).mul (isOfFinOrder_exp_int_sym_rat (isRat_torsionPoint d) (rat hσ) (-2)))).mul
      (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

private theorem quadratic_bound_of_second_difference {h : ℕ → ℝ} {C : ℝ} (C₀ : 0 ≤ C) (k : ∀ j, h (j + 2) + h j ≤ 2 * h (j + 1) + C) (j : ℕ) :
    h j ≤ h 0 + (h 1 - h 0) * j + C * j ^ 2 := by
  have step (j : ℕ) : h (j + 1) - h j ≤ h 1 - h 0 + C * j := by
    induction j with
    | zero => simp
    | succ j ih => push_cast; linarith [k j]
  induction j with
  | zero => simp
  | succ j ih => push_cast; nlinarith [step j, mul_nonneg C₀ j.cast_nonneg]

theorem DenseThetaOrbit.exists_root_datum {L : Type} [Field L] [NumberField L] (o : DenseThetaOrbit g N L)
    (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ η, o.HasThetaHeightBound η := by
  obtain ⟨w, hw, rel⟩ := theta_level_product_expansion o.siegelProof N₀ hN
  choose κ hKappaNe6 hκ using o.hMatchesClass
  have val (j b) : trivialAbelianVariety N o.Ω (j • o.a) b = κ j * o.i (o.y j b) := congrFun (hκ j) b
  have ne (j) : o.y j ≠ 0 := fun e => trivialAbelianVariety_ne_zero o.siegelProof (even_iff_two_dvd.2 (.trans (by decide) hN)) N₀ (j • o.a)
    (funext fun b => by rw [val, e, Pi.zero_apply, map_zero, mul_zero, Pi.zero_apply])
  have zero (b) : trivialAbelianVariety N o.Ω 0 b = κ 0 * o.i (o.y 0 b) := by rw [← val, zero_smul]
  let z : LayeredIndex (Fin g) N → L := fun b => o.y 0 (w b)
  have z₀ (b) : z b ≠ 0 := fun e => hw b (by rw [zero, show o.y 0 (w b) = 0 from e, map_zero, mul_zero])
  have cancel (j) : o.y j * z * z⁻¹ = o.y j := funext fun b => mul_inv_cancel_right₀ (z₀ b) _
  have ne' (j) : o.y j * z ≠ 0 := fun e => ne j (by rw [← cancel, e, zero_mul])
  have pair (j) : (fun t : LayeredIndex (Fin g) N × LayeredIndex (Fin g) N => o.y j t.1 * o.y j t.2) ≠ 0 :=
    (Function.ne_iff.1 (ne j)).elim fun b hb => Function.ne_iff.2 ⟨(b, b), mul_ne_zero hb hb⟩
  have step (j : ℕ) : logHeight (o.y (j + 2)) + logHeight (o.y j) ≤ 2 * logHeight (o.y (j + 1)) +
      (2 * logHeight (o.y 1) + 2 * logHeight z⁻¹ + Fintype.card (LayeredIndex (Fin g) 2) * finrank ℚ L) := by
    have k := logHeight_le_of_root_unity_sums (δ := LayeredIndex (Fin g) 2) o.i
      (X := fun b : LayeredIndex (Fin g) N × LayeredIndex (Fin g) N => (o.y (j + 2) * z) b.1 * (o.y j * z) b.2)
      (Y := fun t : (LayeredIndex (Fin g) N × LayeredIndex (Fin g) N) × LayeredIndex (Fin g) N × LayeredIndex (Fin g) N =>
        o.y 1 t.1.1 * o.y 1 t.1.2 * (o.y (j + 1) t.2.1 * o.y (j + 1) t.2.2))
      ((Function.ne_iff.1 (pair 1)).elim fun s hs => (Function.ne_iff.1 (pair (j + 1))).elim fun t ht =>
        Function.ne_iff.2 ⟨(s, t), mul_ne_zero hs ht⟩)
      (c := 2 ^ g * (κ (j + 2) * κ 0 * (κ j * κ 0)) / (κ 1 * κ 1 * (κ (j + 1) * κ (j + 1))))
      (by simp [hKappaNe6]) fun b => by
        obtain ⟨u, t, hu, e⟩ := rel ((j + 1) • o.a) (1 • o.a) b
        rw [← add_smul, show (j + 1) • o.a - 1 • o.a = j • o.a by rw [add_smul, add_sub_cancel_right]] at e
        simp only [val, zero] at e
        refine ⟨u, t, hu, ?_⟩
        rw [div_mul_eq_mul_div, div_eq_iff (by simp [hKappaNe6]), Finset.sum_mul]
        simp only [Pi.mul_apply, map_mul, z]
        exact Eq.trans (by ring) (e.trans (Finset.sum_congr rfl fun d _ => by ring))
    rw [logHeight_fun_mul_eq (ne' _) (ne' _), logHeight_fun_mul_eq (pair 1) (pair (j + 1)),
      logHeight_fun_mul_eq (ne _) (ne _), logHeight_fun_mul_eq (ne _) (ne _)] at k
    have k₁ (j) : logHeight (o.y j) ≤ logHeight (o.y j * z) + logHeight z⁻¹ :=
      (congrArg _ (cancel j).symm).trans_le (logHeight_mul_le _ _)
    linarith [k₁ (j + 2), k₁ j]
  have C₀ := add_nonneg (add_nonneg (mul_nonneg zero_le_two (logHeight_nonneg (o.y 1)))
    (mul_nonneg zero_le_two (logHeight_nonneg z⁻¹)))
    (mul_nonneg (Fintype.card (LayeredIndex (Fin g) 2)).cast_nonneg (finrank ℚ L).cast_nonneg)
  have bound := quadratic_bound_of_second_difference (h := fun j => logHeight (o.y j)) C₀ step
  generalize 2 * logHeight (o.y 1) + _ + _ = C at bound
  refine ⟨logHeight (o.y 0) + logHeight (o.y 1) + C, fun ε hε => (Filter.eventually_ge_atTop 1).mono fun j hj => ?_⟩
  have j₁ : (1 : ℝ) ≤ j := Nat.one_le_cast.2 hj
  have h₀ := logHeight_nonneg (o.y 0)
  have h₁ := logHeight_nonneg (o.y 1)
  have j₂ : (j : ℝ) ≤ j ^ 2 := le_self_pow₀ j₁ two_ne_zero
  nlinarith [bound j, mul_le_mul_of_nonneg_left j₂ h₁, mul_le_mul_of_nonneg_left (j₁.trans j₂) h₀,
    mul_nonneg h₀ j.cast_nonneg, mul_nonneg hε.le (sq_nonneg (j : ℝ))]

end PeriodLatticeRealization
