/- Reading edition
Defines a valuation weight of normalized theta values and establishes parallelogram, power
and level comparison inequalities for it, plus nonvanishing at even levels and basic
height bounds for products.
-/

import P.MixedShimura.M.MaxValuationCoordinateLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds.I
open Matrix Complex MixedShimura2.Special2
open ThetaMatrixArithmetic (logDeriv2 augmentedCoords survives twistedTranslate thetaChar riemannQuarticRelation cellsFromWires)
variable {ι κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype κ'] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ}
  {θ : (ι → ℝ) → ℂ}

def wt {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (a : ℂ)
    (N : ℕ) (P : ι → ℝ) : Γ := supCoordinateValuation ν (a⁻¹ • valClosure E θ N P)

theorem wt_parallelogram_and_scaling (tr : HasPairedFlagTransfer) (hyPolar : thetaCoordAt) : ∃ e : ℕ, ∀ {E : Matrix ι ι ℤ} {J θ g H c₀}, thetaChar E J θ → riemannQuarticRelation g E θ → arithmeticSubgroup θ → 0 < H →
    valClosure E θ (4 * H) 0 c₀ ≠ 0 → ∀ (P Q : ι → ℝ) (n : ℕ), 0 < n → ∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ]
      (ν : ℂ →*₀ Γ) t, RulePiece ν t → ∀ C w, C = t ^ 2 ^ Fintype.card ι * supCoordinateValuation ν ![1, 1 / 2] ^ g * supCoordinateValuation ν (coordinateRatio (valClosure E θ (4 * H) 0)) →
      w = wt ν E θ (valClosure E θ (4 * H) 0 c₀) →
      (w (4 * H) (P + Q) * w (4 * H) (P - Q) ≤ C ^ e * (w (4 * H) P * w (4 * H) Q) ^ 2 ∧
        (w (4 * H) P * w (4 * H) Q) ^ 2 ≤ C ^ e * (w (4 * H) (P + Q) * w (4 * H) (P - Q))) ∧
      w (4 * H) P ^ n ^ 2 ≤ C ^ (e * (n ^ 2 + 1)) * w (4 * H) (n • P) ∧ w (4 * H * n) P ≤ C ^ e * w (4 * H) P := by
  obtain ⟨e, h⟩ := tr
  refine ⟨e, fun {E J θ g H c₀} T q nz H0 h0 P Q n n0 Γ _ ν t p C w hC hw => ?_⟩
  have v : ∀ m : Fin 2 → ℤ, (of fun i => ![P i, Q i]) *ᵥ augmentedCoords m = (m 0 : ℝ) • P + (m 1 : ℝ) • Q := fun m =>
    funext fun i => by simp [mulVec, dotProduct, augmentedCoords, mul_comm]
  have s := hyPolar ι E J θ g H n 2 (of fun i => ![P i, Q i]) 0 c₀ T q nz H0 n0 h0 Γ ν t p
  obtain ⟨φ, ψ, s1, s2, hPhiSpec, hPsiSpec⟩ : ∃ φ ψ, BoxRow (n • AddMonoidHom.inl (ι → ℤ) (Fin 2 → ℤ)) (2 * H)
      (t ^ 2 ^ Fintype.card ι * supCoordinateValuation ν ![1, 1 / 2] ^ g) (supCoordinateValuation ν (coordinateRatio (valClosure E θ (4 * H) 0))) φ ψ ∧ (∀ a, ψ a ≠ 0) ∧
      (∀ m, ψ (0, m) = w (4 * H) ((m 0 : ℝ) • P + (m 1 : ℝ) • Q)) ∧
      ∀ a, ν ((valClosure E θ (4 * H) 0 c₀)⁻¹ * twistedTranslate E (survives (4 * H * n) a) θ P) = φ (a, ![1, 0]) :=
    ⟨_, _, s.1, s.2, fun m => hw ▸ congrArg (supCoordinateValuation ν) (funext fun c => by
      rw [Prod.mk_add_mk, zero_add, add_zero, translatedThetaQuadraticTerm, v, zero_mulVec, dotProduct_zero, exp_zero, mul_one,
        div_eq_inv_mul, show survives (4 * H * n) (fun i => ((n * c i : ℕ) : ℤ)) = survives (4 * H) fun i => ((c i : ℕ) : ℤ) from
          funext fun i => by
            have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n0.ne'
            simp only [survives]
            push_cast
            rw [mul_comm (n : ℝ), mul_div_mul_right _ _ this]]
      rfl), fun a => by simp only [translatedThetaQuadraticTerm, v]; simp [div_eq_inv_mul]⟩
  obtain ⟨t1, t2, hDiffRel, -⟩ := h _ _ _ _ _ _ _ _ _ s1 s2
  rw [← hC] at t1 t2 hDiffRel
  refine ⟨by simpa [hPhiSpec, sub_eq_add_neg] using t1 (0, ![1, 0]) (0, ![0, 1]),
    by simpa [hPhiSpec, Nat.cast_smul_eq_nsmul] using (hDiffRel (0, ![1, 0]) n).1, (congrFun₂ hw _ _).trans_le
      (digitIndex_le fun c => (hPsiSpec _).trans_le ?_)⟩
  have a := s1.le (fun i => ((c i : ℕ) : ℤ), ![1, 0]) 0
  have b := t2 (0, ![1, 0]) (fun i => ((c i : ℕ) : ℤ), 0) n n0 ⟨_, rfl⟩
  rw [map_zero, add_zero] at a
  rw [Prod.mk_add_mk, zero_add, add_zero, hPhiSpec] at b
  simpa using a.trans b

theorem theta_ne_zero_of_even_level (T : thetaChar E J θ) (nz : arithmeticSubgroup θ) {N : ℕ} (h : 0 < N) (h2 : 2 ∣ N) (P) : valClosure E θ N P ≠ 0 := fun e => by
  obtain ⟨K, rfl⟩ := dvd_iff_exists_eq_mul_left.1 h2
  obtain ⟨c, hc⟩ := nz P
  obtain ⟨z, d, -, k⟩ := exists_root_unity_theta_rep T h (K • fun i => ((c i : ℕ) : ℤ))
  have := k P
  rw [survives_mul_nsmul (pos_of_mul_pos_left h zero_le_two), e, Pi.zero_apply, mul_zero, show survives 2 _ = cellsFromWires c from
    funext fun i => by simp [survives, cellsFromWires]] at this
  exact mul_ne_zero (expTwoPiI_ne_zero _) hc this

theorem products_height_le_card_mul (h1 : HeightAxioms) {x : κ → ℂ} (h : HasBoundedAnnihilatingPolynomial x) (h0 : 0 ≤ projectiveHeight x) :
    HasBoundedAnnihilatingPolynomial (coordinateRatio x) ∧ projectiveHeight (coordinateRatio x) ≤ Fintype.card κ * projectiveHeight x := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (ne_zero_and_algebraic_multiple h).1
  have : Nonempty κ := ⟨i⟩
  have s0 : ∏ l with x l ≠ 0, x l ≠ 0 := Finset.prod_ne_zero_iff.2 fun l hl => (Finset.mem_filter.1 hl).2
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 (Finset.univ.filter (x · ≠ 0)).card
  obtain ⟨c, d⟩ := (h1.1 _ _ ((∏ l with x l ≠ 0, x l) • coordinateRatio x) _ 0 fun Γ _ ν t _ => by
    rw [pow_zero, one_mul, coeffNorm_pow_le3]
    refine digitIndex_le fun p => ?_
    by_cases z : x p.2 = 0
    · simp [coordinateRatio, z]
    have m : p.2 ∈ Finset.univ.filter (x · ≠ 0) := Finset.mem_filter.2 ⟨Finset.mem_univ _, z⟩
    rw [Pi.smul_apply, smul_eq_mul, coordinateRatio, ← Finset.prod_erase_mul _ _ m, mul_assoc, mul_div_cancel₀ _ z, map_mul,
      map_prod, ← Finset.card_erase_add_one m, pow_succ]
    exact mul_le_mul' (Finset.prod_le_pow_card _ _ _ fun l _ => le_digitIndex ν x l) (le_digitIndex ν x _)).2 a
    (smul_ne_zero s0 (Function.ne_iff.2 ⟨(i, i), div_ne_zero hi hi⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero s0)
  rw [inv_smul_smul₀ s0] at this
  rw [b, Nat.cast_zero, add_zero] at d
  exact ⟨this.1, (this.2.trans_le d).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Finset.card_le_univ _)) h0)⟩

theorem half_sum_le (h1 : HeightAxioms) {x : κ → ℂ} (h : HasBoundedAnnihilatingPolynomial x) : HasBoundedAnnihilatingPolynomial ![(1 : ℂ), 1 / 2] ∧ projectiveHeight ![(1 : ℂ), 1 / 2] ≤ 1 := by
  have : Nonempty κ := (Function.ne_iff.1 (ne_zero_and_algebraic_multiple h).1).nonempty
  obtain ⟨a, b⟩ := (h1.2.1 _ x h).2 0
  obtain ⟨c, d⟩ := (h1.1 _ _ ((2 : ℂ) • ![(1 : ℂ), 1 / 2]) _ 1 fun Γ _ ν t p => by
    rw [coeffNorm_pow_le3, pow_zero, pow_one, mul_one]
    exact digitIndex_le (Fin.forall_fin_two.2 ⟨by simpa [one_add_one_eq_two] using p.2 1 1, by simpa using p.1⟩)).2 a
    (smul_ne_zero two_ne_zero (Function.ne_iff.2 ⟨0, one_ne_zero⟩))
  have := (h1.2.1 _ _ c).1 _ (inv_ne_zero two_ne_zero)
  rw [inv_smul_smul₀ two_ne_zero] at this
  exact ⟨this.1, this.2.trans_le (by rwa [b, Nat.cast_zero, zero_mul, zero_add, Nat.cast_one] at d)⟩

theorem hasBoundedAnnihilating_of_prod (h0 : GlobalSections2) {x : κ → ℂ} {y : κ' → ℂ} (x0 : x ≠ 0) (hyPos : y ≠ 0)
    (h : HasBoundedAnnihilatingPolynomial fun p : κ × κ' => x p.1 * y p.2) : HasBoundedAnnihilatingPolynomial x ∧ HasBoundedAnnihilatingPolynomial y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 x0
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hyPos
  have := ((h0.1 _ _).2.1.1 h).2
  exact ⟨(h0.1 _ _).2.1.2 ⟨x0, fun a b => mul_div_mul_right (x a) (x b) hj ▸ this (a, j) (b, j)⟩,
    (h0.1 _ _).2.1.2 ⟨hyPos, fun a b => mul_div_mul_left (y a) (y b) hi ▸ this (i, a) (i, b)⟩⟩

theorem theta_parallelogram_bounds : ParallelogramFromHypotheses := by
  rintro h0 h1 tr hyPolar nz ι _ _ _ ⟨H, rfl⟩ M0
  obtain ⟨e, lc⟩ := wt_parallelogram_and_scaling (ι := ι) tr hyPolar
  refine ⟨e * (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)),
    fun E J θ g T q hg a0 => ?_⟩
  replace nz := nz ι E J θ g T q
  obtain ⟨c₀, s0⟩ := Function.ne_iff.1 (ne_zero_and_algebraic_multiple a0).1
  replace lc := fun P Q n n0 Γ (_ : LinearOrderedCommGroupWithZero Γ) ν t p =>
    lc T q nz (by omega) s0 P Q n n0 Γ ν t p _ _ rfl rfl
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  have p0 : 0 ≤ projectiveHeight (valClosure E θ (4 * H) 0) := a0.elim fun t h => ((h0.1 _ _).1 t h).2.trans_eq ((h0.1 _ _).1 t h).1.symm
  obtain ⟨r1, r2⟩ := products_height_le_card_mul h1 a0 p0
  obtain ⟨hImageEq, hImageAux⟩ := half_sum_le h1 a0
  obtain ⟨hRAux, hGrowth⟩ := (h1.2.1 _ _ hImageEq).2 g
  obtain ⟨hCoordEq, hThetaEstimate⟩ := h1.2.2 _ _ _ _ hRAux r1
  have key : ∀ {α β : Type} [Fintype α] [Fintype β] [Nonempty β] {x : α → ℂ} {y : β → ℂ} {k : ℕ},
      (∀ (Γ : Type) [LinearOrderedCommGroupWithZero Γ] (ν : ℂ →*₀ Γ) t, RulePiece ν t → supCoordinateValuation ν x ≤ (t ^ 2 ^ Fintype.card ι *
        supCoordinateValuation ν ![1, 1 / 2] ^ g * supCoordinateValuation ν (coordinateRatio (valClosure E θ (4 * H) 0))) ^ k * supCoordinateValuation ν y) → HasBoundedAnnihilatingPolynomial y → x ≠ 0 → HasBoundedAnnihilatingPolynomial x ∧ projectiveHeight x ≤ projectiveHeight y + k *
          (Fintype.card ι + Fintype.card (ι → Fin (4 * H)) + (2 ^ Fintype.card ι : ℕ)) * (projectiveHeight (valClosure E θ (4 * H) 0) + 1) :=
    fun {α β} _ _ _ x y k h hy x0 => by
      obtain ⟨hNOneLeKZero, hTagCapacity⟩ := (h1.2.1 _ _ hCoordEq).2 k
      obtain ⟨hIndexCardLe, hEstimate⟩ := h1.2.2 _ _ _ _ hNOneLeKZero hy
      refine ((h1.1 _ _ x _ (2 ^ Fintype.card ι * k) fun Γ _ ν t p => ?_).2 hIndexCardLe x0).imp_right fun b => b.trans ?_
      · rw [sup_val_tensor_mul, coeffNorm_pow_le3, sup_val_tensor_mul, coeffNorm_pow_le3, pow_mul, ← mul_assoc, ← mul_pow, ← mul_assoc]
        exact h Γ ν t p
      · rw [hEstimate, hTagCapacity, hThetaEstimate, hGrowth, Nat.cast_mul, add_comm _ (projectiveHeight y), add_assoc, mul_comm _ (k : ℝ), ← mul_add, mul_assoc]
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ k.cast_nonneg)
        have := (mul_le_of_le_one_right g.cast_nonneg hImageAux).trans (Nat.cast_le.2 hg)
        have := mul_nonneg (add_nonneg (Fintype.card ι).cast_nonneg (2 ^ Fintype.card ι : ℕ).cast_nonneg) p0
        have := (Fintype.card (ι → Fin (4 * H))).cast_nonneg (α := ℝ)
        linarith
  have sc : ∀ {N P}, HasBoundedAnnihilatingPolynomial ((valClosure E θ (4 * H) 0 c₀)⁻¹ • valClosure E θ N P) → HasBoundedAnnihilatingPolynomial (valClosure E θ N P) := fun h =>
    smul_inv_smul₀ s0 (valClosure E θ _ _) ▸ ((h1.2.1 _ _ h).1 _ s0).1
  have sc' := fun {N P} (h : HasBoundedAnnihilatingPolynomial (valClosure E θ N P)) => (h1.2.1 _ _ h).1 _ (inv_ne_zero s0)
  have ne := fun {N} h h2 P => smul_ne_zero (inv_ne_zero s0) (theta_ne_zero_of_even_level T nz (N := N) h h2 P)
  have hNeZero := ne M0 (Dvd.dvd.mul_right (by norm_num) H)
  have hProdEq : ∀ P Q, (fun p : _ × _ => ((valClosure E θ (4 * H) 0 c₀)⁻¹ • valClosure E θ (4 * H) P) p.1 *
      ((valClosure E θ (4 * H) 0 c₀)⁻¹ • valClosure E θ (4 * H) Q) p.2) ≠ 0 := fun P Q => (Function.ne_iff.1 (hNeZero P)).elim fun i hi =>
    (Function.ne_iff.1 (hNeZero Q)).elim fun j hj => Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩
  have hPowNeZero : ∀ {α : Type} {x : α → ℂ} (k : ℕ), x ≠ 0 → x ^ k ≠ 0 := fun k h =>
    Function.ne_iff.2 ((Function.ne_iff.1 h).imp fun i => pow_ne_zero k)
  have pr := fun P Q (a : HasBoundedAnnihilatingPolynomial (valClosure E θ (4 * H) P)) (b : HasBoundedAnnihilatingPolynomial (valClosure E θ (4 * H) Q)) => key (fun Γ _ ν t p => by
    rw [sup_val_tensor_mul, coeffNorm_pow_le3, sup_val_tensor_mul]
    exact (lc P Q 1 one_pos Γ _ ν t p).1.1) ((h1.2.1 _ _ (h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1).1).2 2).1
      (hProdEq (P + Q) (P - Q))
  have pm := fun P Q a b => (hasBoundedAnnihilating_of_prod h0 (hNeZero _) (hNeZero _) (pr P Q a b).1).imp sc sc
  let G : AddSubgroup (ι → ℝ) :=
    { carrier := {P | HasBoundedAnnihilatingPolynomial (valClosure E θ (4 * H) P)}
      zero_mem' := a0
      add_mem' := fun a b => (pm _ _ a b).1
      neg_mem' := fun {P} a => zero_sub P ▸ (pm _ _ a0 a).2 }
  refine ⟨{ G with smul_mem' := fun x P a => sc ((h0.1 _ _).2.1.2 ⟨hNeZero _, fun i j => ?_⟩) }, fun _ => Iff.rfl,
    fun a => ((h1.1 _ _ _ _ 0 (le_zero_of_root_unity_multiples fun c => ?_)).2 a0 (theta_ne_zero_of_even_level T nz M0 (by omega) _)).1, fun P a => ⟨?_, fun Q b => ?_⟩⟩
  · have := G.zsmul_mem a x.num
    rw [← Int.cast_smul_eq_zsmul ℚ, ← Rat.den_mul_eq_num, mul_smul, Nat.cast_smul_eq_nsmul] at this
    refine .of_pow (pow_pos x.den_pos 2) ?_
    rw [div_pow]
    exact ((h0.1 _ _).2.1.1 (key (fun Γ _ ν t p => by
      rw [coeffNorm_pow_le3]
      exact (lc (x • P) 0 x.den x.den_pos Γ _ ν t p).2.1) (sc' this).1 (hPowNeZero _ (hNeZero _))).1).2 i j
  · obtain ⟨z, d, hzEq, k⟩ := exists_root_unity_theta_rep T M0 ((fun i => ((c i : ℕ) : ℤ)) + (4 * H) • a)
    have r := ThetaMatrixArithmetic.D.expTwoPiI_pairing_pow_eq_one E M0 one_pos (fun i => ((c i : ℕ) : ℤ)) a
    rw [mul_one, survives_one2] at r
    refine ⟨_ * z, 2 * (4 * H), d, by omega, (mul_pow _ _ _).trans (by rw [r, hzEq, mul_one]), ?_⟩
    rw [mul_assoc, ← k, scaledChar_add, scaledChar_smul_self M0, valClosure, twistedTranslate, twistedTranslate, add_comm (augmentedCoords a)]
    simp [logDeriv2, expTwoPiI_zero]
  · rintro _ hPos ⟨n, rfl⟩
    have := key (fun Γ _ ν t p => (lc P 0 n (pos_of_mul_pos_right hPos M0.le) Γ _ ν t p).2.2) (sc' a).1
      (ne hPos (Dvd.dvd.mul_right (by omega) n) P)
    exact ⟨sc this.1, (sc' (sc this.1)).2 ▸ (sc' a).2 ▸ this.2⟩
  · obtain ⟨c1, c2⟩ := pm P Q a b
    obtain ⟨d1, d2⟩ := h1.2.2 _ _ _ _ (sc' a).1 (sc' b).1
    obtain ⟨d3, hCoordBound⟩ := h1.2.2 _ _ _ _ (sc' c1).1 (sc' c2).1
    have hDegTwo := ((h1.2.1 _ _ d1).2 2).2
    have hPrSpec := (pr P Q a b).2
    have hKeyApplied := (key (fun Γ _ ν t p => by
      rw [sup_val_tensor_mul, coeffNorm_pow_le3, sup_val_tensor_mul]
      exact (lc P Q 1 one_pos Γ _ ν t p).1.2) d3 (hPowNeZero 2 (hProdEq P Q))).2
    rw [hDegTwo, d2, hCoordBound, (sc' a).2, (sc' b).2, (sc' c1).2, (sc' c2).2, Nat.cast_ofNat] at hPrSpec hKeyApplied
    exact abs_le.2 ⟨by linarith, by linarith⟩

end MixedShimura2.MixedArithmeticBounds.I
