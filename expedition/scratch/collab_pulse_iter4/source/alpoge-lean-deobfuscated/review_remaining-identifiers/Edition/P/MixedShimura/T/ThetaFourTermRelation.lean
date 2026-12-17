/- Reading edition
Proves a four-term addition relation for theta functions twisted by a quadratic
exponential, with fourth-root-of-unity coefficients, and uses parity to show shifted theta
values cannot all vanish.
-/

import P.MixedShimura.M.MaxValuationCoordinateLemmas

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.MixedArithmeticBounds.I
open Matrix Complex MixedShimura2.Special2
open ThetaMatrixArithmetic (logDeriv2 augmentedCoords survives twistedTranslate thetaChar riemannQuarticRelation cellsFromWires)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℤ} {J : Matrix ι ι ℝ} {θ : (ι → ℝ) → ℂ} {g r : ℕ}

theorem hNonneg35 (a1 : ThetaMatrixArithmetic.FirstAuxIndex) (hAltInput : ThetaMatrixArithmetic.AnalyticRigidity) : ThetaNonvanishing4 := fun ι _ _ E J θ g T ⟨s, _, q⟩ P => by
  by_contra! h
  obtain ⟨b, hb⟩ := Function.ne_iff.1 T.ne
  have k : ∀ y, twistedTranslate E y θ ≠ 0 := fun y e => hb (by simpa [twistedTranslate, expTwoPiI_ne_zero] using congrFun e (b - y))
  refine (hAltInput ι E J _ _ ((a1 ι E J).2.1 P θ T.holomorphic) ((a1 ι E J).2.1 (-P) θ T.holomorphic) fun x => ?_).elim (k _) (k _)
  have := q (x + P) (-(x + -P)) b (-b)
  rw [show (1 / 2 : ℝ) • (x + P + -(x + -P) + b + -b) = P by module, T.even, T.even] at this
  simp only [twistedTranslate, h, mul_zero, zero_mul, Finset.sum_const_zero] at this
  rw [twistedTranslate, twistedTranslate, mul_mul_mul_comm, (mul_eq_zero.1 ((mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left
    (pow_ne_zero _ two_ne_zero))).resolve_right hb)).resolve_right hb, mul_zero]

theorem shift_neg_neg (T : thetaChar E J θ) (y p : ι → ℝ) : twistedTranslate E (-y) θ (-p) = twistedTranslate E y θ p := by
  rw [twistedTranslate, twistedTranslate, ← neg_add, T.even, logDeriv2, mulVec_neg, neg_dotProduct_neg, logDeriv2]

def twistedTheta (E : Matrix ι ι ℤ) (θ : (ι → ℝ) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (x : (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ)) : ℂ := twistedTranslate E x.1 θ x.2.1 * exp (x.2.2 ⬝ᵥ S *ᵥ x.2.2)

theorem exists_complex_compatible_form (T : thetaChar E J θ) (Q : riemannQuarticRelation g E θ) (S : Matrix (Fin r) (Fin r) ℂ) : ∃ s : (ι → Fin 2) → ℂ,
    (∀ h, s h ^ 4 = 1) ∧ ∀ a b c d y, a + b + c + d + (2 : ℤ) • y = 0 →
      2 ^ g * (twistedTheta E θ S a * twistedTheta E θ S b * twistedTheta E θ S c * twistedTheta E θ S d) = ∑ h, s h * ThetaMatrixArithmetic.hIdem4 (logDeriv2 E (cellsFromWires h) y.1) *
        (twistedTheta E θ S (a + y + (cellsFromWires h, 0)) * twistedTheta E θ S (b + y + (cellsFromWires h, 0)) * twistedTheta E θ S (c + y + (cellsFromWires h, 0)) *
          twistedTheta E θ S (d + y + (cellsFromWires h, 0))) := by
  obtain ⟨s, s1, q⟩ := Q
  have : ∀ h, ∃ z : ℂ, z ^ 4 = 1 ∧ ∀ p, twistedTranslate E (cellsFromWires h) θ (-p) = z * twistedTranslate E (cellsFromWires h) θ p := fun h => by
    obtain ⟨z, hOneLeZ2, e⟩ := shift_periodic_up_to_root_of_unity T two_pos (fun i => -((h i : ℕ) : ℤ)) fun i => ((h i : ℕ) : ℤ)
    rw [show survives 2 (fun i => -((h i : ℕ) : ℤ)) = -cellsFromWires h from funext fun i => by simp [survives, cellsFromWires, neg_div],
      show survives 2 _ = cellsFromWires h from funext fun i => by simp [survives, cellsFromWires]; ring] at e
    exact ⟨z, hOneLeZ2, fun p => by rw [← shift_neg_neg T, neg_neg, e]; rfl⟩
  choose z hOneLeZ2 topGram using this
  refine ⟨fun h => s h * z h ^ 3, fun h => by
    rw [mul_pow, pow_right_comm, hOneLeZ2]; obtain e | e := s1 h <;> norm_num [e], ?_⟩
  rintro ⟨fa, pa, domainMulAction⟩ ⟨fb, pb, minimalActivityWeight⟩ ⟨hFactLeAck, pc, complexMatrix⟩ d ⟨hFinFamily, projectiveDenominator, my⟩ e
  obtain rfl : d = (-(fa + fb + hFactLeAck + hFinFamily + hFinFamily), -(pa + pb + pc + projectiveDenominator + projectiveDenominator), -(domainMulAction + minimalActivityWeight + complexMatrix + my + my)) := by
    rw [two_zsmul, add_right_comm, ← add_assoc] at e
    exact eq_neg_of_add_eq_zero_right e
  clear e
  obtain ⟨fd, h1⟩ : ∃ x, x = -(fa + fb + hFactLeAck + hFinFamily + hFinFamily) := ⟨_, rfl⟩
  obtain ⟨pd, h2⟩ : ∃ x, x = -(pa + pb + pc + projectiveDenominator + projectiveDenominator) := ⟨_, rfl⟩
  have := q (pa + fa) (-(pb + fb)) (-(pc + hFactLeAck)) (-(pd + fd))
  rw [T.even, T.even, T.even,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) + -(pc + hFactLeAck) + -(pd + fd)) = pa + projectiveDenominator + (fa + hFinFamily) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa + -(pb + fb) - -(pc + hFactLeAck) - -(pd + fd)) = -(pb + projectiveDenominator + (fb + hFinFamily)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) + -(pc + hFactLeAck) - -(pd + fd)) = -(pc + projectiveDenominator + (hFactLeAck + hFinFamily)) by rw [h1, h2]; module,
    show (1 / 2 : ℝ) • (pa + fa - -(pb + fb) - -(pc + hFactLeAck) + -(pd + fd)) = -(pd + projectiveDenominator + (fd + hFinFamily)) by
      rw [h1, h2]; module] at this
  simp only [topGram] at this
  simp only [twistedTheta, Prod.mk_add_mk, add_zero, ← h1, ← h2, twistedTranslate, ThetaMatrixArithmetic.hIdem4, add_assoc (_ + projectiveDenominator),
    show ∀ a b x : ℂ, exp a * x * exp b = exp (a + b) * x from fun a b x => by rw [exp_add]; ring] at this ⊢
  rw [show ∀ x a b c d a' b' c' d' : ℂ, x * (a * a' * (b * b') * (c * c') * (d * d')) =
    a * b * c * d * (x * (a' * b' * c' * d')) by intros; ring, this, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [show ∀ x s z a b c d a' b' c' d' : ℂ, x * (s * (a * a' * (z * (b * b')) * (z * (c * c')) * (z * (d * d')))) =
    x * a * b * c * d * (s * z ^ 3 * (a' * b' * c' * d')) by intros; ring,
    show ∀ x s a b c d a' b' c' d' : ℂ, s * x * (a * a' * (b * b') * (c * c') * (d * d')) =
    x * a * b * c * d * (s * (a' * b' * c' * d')) by intros; ring]
  simp only [← exp_add, h1, h2, logDeriv2, mulVec_add, mulVec_neg, dotProduct_add, add_dotProduct, dotProduct_neg,
    neg_dotProduct]
  congr 2
  push_cast
  ring

theorem valuation_sum_le_pow_card_mul {Γ α : Type} [LinearOrderedCommGroupWithZero Γ] {ν : ℂ →*₀ Γ} {t b} (p : RulePiece ν t) {f : α → ℂ}
    (h : ∀ i, ν (f i) ≤ b) (s : Finset α) : ν (∑ i ∈ s, f i) ≤ t ^ s.card * b := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons, pow_succ', mul_assoc]
    exact (p.2 _ _).trans (mul_le_mul' le_rfl (max_le ((h i).trans (le_mul_of_one_le_left' (one_le_pow_of_one_le' p.1 _))) ih))

theorem hyPolar : thetaCoordAt := fun ι _ _ E J θ g H n r v S c₀ T Q nz H0 n0 h0 Γ _ ν t p => by
  intro ψ
  obtain ⟨s, s1, q⟩ := exists_complex_compatible_form T Q S
  have hPos : 0 < 4 * H * n := by positivity
  have : Nonempty (ι → Fin (4 * H)) := ⟨c₀⟩
  let em : (ι → ℤ) × (Fin r → ℤ) →+ (ι → ℝ) × (ι → ℝ) × (Fin r → ℂ) := AddMonoidHom.mk'
    (fun a => (survives (4 * H * n) a.1, v *ᵥ augmentedCoords a.2, fun j => (a.2 j : ℂ))) fun a b => Prod.ext (scaledChar_add _ _ _) (Prod.ext
      ((congrArg (v *ᵥ ·) (funext fun j => Int.cast_add _ _)).trans (mulVec_add v (augmentedCoords a.2) (augmentedCoords b.2))) (funext fun j => Int.cast_add _ _))
  have hEmbed : ∀ m, em ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) = (survives (4 * H) m, 0) := fun m =>
    Prod.ext ((congrArg (survives · (n • m)) (mul_comm _ n)).trans (survives_mul_nsmul n0 _ m)) (Prod.ext ((congrArg (v *ᵥ ·) (funext fun j => by simp [augmentedCoords])).trans
      (mulVec_zero _)) (funext fun j => by simp [em]))
  have hScaledIndicator : ∀ h : ι → Fin 2, survives (4 * H) ((2 * H : ℤ) • fun i => ((h i : ℕ) : ℤ)) = cellsFromWires h := fun h => funext fun i => by
    have : (H : ℝ) ≠ 0 := Nat.cast_ne_zero.2 H0.ne'
    simp only [survives, cellsFromWires, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have hCastPair : ∀ c : ι → Fin (4 * H), ((fun i => ((n * c i : ℕ) : ℤ), 0) : (ι → ℤ) × (Fin r → ℤ)) =
      (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) fun i => ((c i : ℕ) : ℤ) := fun c =>
    Prod.ext (funext fun i => by simp) (by simp)
  have u1 : ∀ a, translatedThetaQuadraticTerm E θ (4 * H * n) v S a = twistedTheta E θ S (em a) := fun _ => rfl
  have hValuation : ∀ a m, ∃ c, ν (translatedThetaQuadraticTerm E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)) =
      ν (translatedThetaQuadraticTerm E θ (4 * H * n) v S (a + (fun i => ((n * (c : ι → Fin (4 * H)) i : ℕ) : ℤ), 0))) := fun a m => by
    have hFourHPos : (0 : ℤ) < (4 * H : ℕ) := by positivity
    obtain ⟨z, hOneLeZ2, e⟩ := shift_periodic_up_to_root_of_unity T hPos (a.1 + n • m) fun i => -(m i / (4 * H : ℕ))
    refine ⟨fun i => ⟨(m i % (4 * H : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ hFourHPos.ne')).2
      (Int.emod_lt_of_pos _ hFourHPos)⟩, ?_⟩
    simp only [translatedThetaQuadraticTerm, AddMonoidHom.smul_apply, AddMonoidHom.inl_apply, Prod.smul_mk, smul_zero, Prod.fst_add,
      Prod.snd_add, e, Pi.smul_apply, smul_eq_mul, map_mul, valuation_root_of_unity_eq_one2 ν (by positivity) hOneLeZ2, one_mul]
    congr 4
    ext i
    change a.1 i + n * m i + (4 * H * n : ℕ) * -(m i / (4 * H : ℕ)) = a.1 i + (n * (m i % (4 * H : ℕ)).toNat : ℕ)
    rw [Nat.cast_mul n, Int.toNat_of_nonneg (Int.emod_nonneg _ hFourHPos.ne'), Nat.cast_mul _ n, Int.emod_def]
    ring
  have hZeroAdd : ∀ c : ι → Fin (4 * H), translatedThetaQuadraticTerm E θ (4 * H * n) v S (0 + (fun i => ((n * c i : ℕ) : ℤ), 0)) =
      valClosure E θ (4 * H) 0 c := fun c => by rw [zero_add, u1, hCastPair, hEmbed]; simp [twistedTheta, valClosure]
  have u4 : ∀ a, ∃ m, translatedThetaQuadraticTerm E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) ((2 * H : ℤ) • m)) ≠ 0 :=
    fun a => (nz ((em a).2.1 + (em a).1)).elim fun h hh => ⟨_, by
      rw [u1, map_add, hEmbed, hScaledIndicator]
      simpa [twistedTheta, twistedTranslate, expTwoPiI_ne_zero, add_assoc] using hh⟩
  have le : ∀ a m, ν (translatedThetaQuadraticTerm E θ (4 * H * n) v S (a + (n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m) /
      valClosure E θ (4 * H) 0 c₀) ≤ ψ a := fun a m => by
    obtain ⟨c, e⟩ := hValuation a m
    rw [map_div₀, e, ← map_div₀]
    exact le_digitIndex ν (fun c : ι → Fin (4 * H) => translatedThetaQuadraticTerm E θ (4 * H * n) v S (a + (fun i => ((n * c i : ℕ) : ℤ), 0)) /
      valClosure E θ (4 * H) 0 c₀) c
  refine ⟨⟨⟨one_le_mul_of_one_le_of_one_le (one_le_pow_of_one_le' p.1 _) (one_le_pow_of_one_le'
    ((map_one ν).ge.trans (le_digitIndex ν ![1, 1 / 2] 0)) _), le_trans (by simp [coordinateRatio, h0]) (le_digitIndex ν _ (c₀, c₀))⟩,
    fun a => by simp only [u1, map_neg, twistedTheta, Prod.fst_neg, Prod.snd_neg, shift_neg_neg T, mulVec_neg, neg_dotProduct_neg],
    fun a b c d y e => ?_, le, fun a => (exists_index_eq_sup ν _ : ∃ c : ι → Fin (4 * H), ψ a = _).elim fun c e => ⟨_, by rw [← hCastPair c]; exact e.symm⟩,
    digitIndex_le fun c => hZeroAdd c ▸ le_digitIndex ν (coordinateRatio _) (c, c₀), fun m => ?_⟩, fun a => (u4 a).elim fun m h =>
      ((zero_lt_iff.2 ((map_ne_zero ν).2 (div_ne_zero h h0))).trans_le (le a _)).ne'⟩
  · have := q (em a) (em b) (em c) (em d) (em y) (by simpa only [map_add, map_zsmul, map_zero] using congrArg em e)
    obtain ⟨h, -, hm⟩ := Finset.exists_max_image Finset.univ (fun h => ν (twistedTheta E θ S (em a + em y + (cellsFromWires h, 0)) *
      twistedTheta E θ S (em b + em y + (cellsFromWires h, 0)) * twistedTheta E θ S (em c + em y + (cellsFromWires h, 0)) *
        twistedTheta E θ S (em d + em y + (cellsFromWires h, 0)))) Finset.univ_nonempty
    refine ⟨fun i => ((h i : ℕ) : ℤ), ?_⟩
    simp only [← map_zsmul, u1, map_add, hEmbed, hScaledIndicator, map_div₀, div_mul_div_comm, ← map_mul]
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ zero_le
    rw [(eq_inv_mul_iff_mul_eq₀ (pow_ne_zero g two_ne_zero)).2 this, map_mul, mul_right_comm, mul_comm, ← inv_pow,
      map_pow, ← one_div]
    refine mul_le_mul' ((valuation_sum_le_pow_card_mul p (fun h => ?_) _).trans_eq (congrArg (t ^ · * _) (by simp)))
      (pow_le_pow_left' (le_digitIndex ν ![1, 1 / 2] 1) g)
    have r1 := ThetaMatrixArithmetic.D.expTwoPiI_pairing_pow_eq_one E one_pos hPos (fun i => ((h i : ℕ) : ℤ)) y.1
    rw [show logDeriv2 E (survives 1 _) _ / 2 = logDeriv2 E (cellsFromWires h) (em y).1 by
      simp [logDeriv2, survives, cellsFromWires, dotProduct, Finset.sum_div, em, div_mul_eq_mul_div]] at r1
    rw [map_mul, map_mul, valuation_root_of_unity_eq_one2 ν four_ne_zero (s1 h), valuation_root_of_unity_eq_one2 ν (by positivity) r1, one_mul, one_mul]
    exact hm h (Finset.mem_univ _)
  · obtain ⟨m', h⟩ := u4 ((n • AddMonoidHom.inl (ι → ℤ) (Fin r → ℤ)) m)
    obtain ⟨c, e⟩ := hValuation 0 (m + (2 : ℤ) • (H : ℤ) • m')
    rw [← map_add, mul_smul, ← map_ne_zero ν] at h
    rw [zero_add, hZeroAdd] at e
    refine ⟨(H : ℤ) • m', le_trans ?_ (mul_le_mul' (le_digitIndex ν _ (c₀, c)) le_rfl)⟩
    rw [coordinateRatio, map_div₀, map_div₀, ← e, div_mul_div_cancel₀ h, div_self ((map_ne_zero ν).2 h0)]

end MixedShimura2.MixedArithmeticBounds.I
