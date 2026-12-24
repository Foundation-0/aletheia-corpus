/- Reading edition
Combines an elliptic theta fourth-power identity, dyadic division estimates and algebraic
period realizations to construct abelian varieties with bad reduction in every positive
dimension.
-/

import P.Periods.P.PadicThetaCriterionForGoodReduction
import P.Periods.C.CyclotomicAndPeriodGaloisActions
import P.Periods.G.GoodReductionOutsideFinitelyManyPlaces
import P.Periods.A.AlgebraicPeriodLatticeRealization

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix Complex Filter Topology AbelianVarietyArithmetic.ArithmeticAuxiliaries Torsion5

def ExistsBadReductionInEveryDimension : Prop := ∀ g ≠ 0, ∃ (K : AbelianVarietyGalois.ComplexSubfield) (_ : NumberField K) (A : AbelianVarietyGalois.AbelianVariety3 K) (w : AbelianVarietyGalois.FinitePlace6 K),
  AbelianVarietyGalois.dim A = g ∧ ¬ AbelianVarietyGalois.GoodReduction3 A w

open Cardinal in
theorem nonempty_ringEquiv_padicAlgCl (p : ℕ) [Fact p.Prime] : Nonempty (ℂ ≃+* PadicAlgCl p) := by
  have le : #ℚ_[p] ≤ 𝔠 := mk_quotient_le.trans ((mk_subtype_le _).trans_eq (by simp))
  refine IsAlgClosed.ringEquiv_of_equiv_of_charZero (mk_complex ▸ aleph0_lt_continuum) (Cardinal.eq.1 (mk_complex.trans
    (le_antisymm ((continuum_le_cardinal_of_nontriviallyNormedField ℚ_[p]).trans
      (mk_le_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective)) ?_)))
  exact (Algebra.IsAlgebraic.cardinalMk_le_max ℚ_[p] _).trans (max_le le aleph0_le_continuum)

variable {τ : ℂ} (j : ℂ →+* PadicAlgCl 3)

theorem norm_map_ex_rat_eq_one (r : ℚ) : ‖j (ex r)‖ = 1 := by
  refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) (n := 2 * r.den) (by positivity)).1 ?_
  rw [← norm_pow, ← map_pow, ← zpow_natCast, ← ex_int_mul, ex_eq_of_sub_even (t := 0) r.num, ex_zero, map_one, norm_one]
  rw [← Rat.cast_intCast r.num, ← Rat.mul_den_eq_num]
  push_cast
  ring

noncomputable def thetaAtRationalChar (τ : ℂ) (r : ℕ) (m n : ℤ) : ℂ :=
  thetaChar (diagonal fun _ : Unit => τ) (fun _ => m / (2 * r), fun _ => n / (2 * r))

theorem four_mul_theta_half_pow_four_eq_sum (h : 0 < τ.im) (ne : ∀ s t, cellsFromWires s t ≠ cellsFromWires 1 1 → jacobiThetaChar s t τ ≠ 0) (x : V Unit) :
    4 * thetaChar (diagonal fun _ => τ) ((1 / 2 : ℝ) • x) ^ 4 = ∑ b ∈ [(0, 0), (0, 1), (1, 0)].toFinset, jacobiThetaChar b.1 b.2 τ ^ 3 *
      (trivialAbelianVariety 2 (diagonal fun _ => τ) x (cellsFromWires b.1 b.2) + trivialAbelianVariety 2 (diagonal fun _ => τ) (-x) (cellsFromWires b.1 b.2)) := by
  have h₁ := siegel_scalar_diagonal (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_odd_zero_and_jacobi_quartic h
  obtain ⟨c, hc, hc'⟩ := exists_theta_fourth_power_expansion h₁
  have sum : ∀ f : LayeredIndex Unit 2 → ℂ, ∑ b, f b = f (cellsFromWires 0 0) + f (cellsFromWires 0 1) + (f (cellsFromWires 1 0) + f (cellsFromWires 1 1)) := fun f => by
    rw [← ((Equiv.funUnique Unit (Fin 2)).prodCongr (Equiv.funUnique Unit (Fin 2))).symm.sum_comp,
      Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rfl
  have p : ex 1 = -1 := by simpa using ex_intCast 1
  have m : ex (-1) = -1 := by simpa using ex_intCast (-1)
  have k : ∀ s t, cellsFromWires s t ≠ cellsFromWires 1 1 → c (cellsFromWires s t) = 2 * jacobiThetaChar s t τ ^ 3 := fun s t o => by
    have := hc' (cellsFromWires s t)
    simp only [sum, ← jacobiThetaChar.eq_1, e₁] at this
    refine mul_right_cancel₀ (ne s t o) (this.trans ?_)
    fin_cases s <;> fin_cases t <;> simp [sym, cellsFromWires, point2, localShiftPoint, up, dotProduct, ex_zero, p, m] at o ⊢
    exacts [by linear_combination -e₂, by linear_combination e₂, by linear_combination e₂]
  have a := hc x
  have b := hc (-x)
  rw [smul_neg, thetaChar_neg] at b
  rw [sum, k 0 0 (by decide), k 0 1 (by decide), k 1 0 (by decide)] at a b
  rw [theta_odd_char_neg h₁] at b
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_unique] at a b
  rw [List.sum_toFinset _ (by decide)]
  simp only [List.map, List.sum_cons, List.sum_nil]
  push_cast at a b
  linear_combination (a + b) / 2

theorem norm_dyadic_division_theta_le (h : 0 < τ.im) (n₁ : jacobiThetaChar 1 0 τ ≠ 0) (small : ‖j (jacobiThetaChar 1 0 τ)‖ < ‖j (jacobiThetaChar 0 0 τ)‖) (k : ℕ)
    (m n : ℤ) : ‖j (thetaAtRationalChar τ (2 ^ k) m n)‖ ≤ ‖j (jacobiThetaChar 0 0 τ)‖ ∧
      (Odd m → ‖j (thetaAtRationalChar τ (2 ^ k) m n)‖ < ‖j (jacobiThetaChar 0 0 τ)‖) := by
  have h₁ := siegel_scalar_diagonal (ν := Unit) h
  obtain ⟨e₁, e₂⟩ := theta_odd_zero_and_jacobi_quartic h
  have pos := (norm_nonneg _).trans_lt small
  have eq : ‖j (jacobiThetaChar 0 1 τ)‖ = ‖j (jacobiThetaChar 0 0 τ)‖ := (pow_left_inj₀ (norm_nonneg _) pos.le four_ne_zero).1 (by
    rw [← norm_pow, ← norm_pow]
    refine norm_eq_of_norm_sub_lt ?_
    rw [← map_pow, ← map_pow, ← map_sub, sub_eq_of_eq_add e₂, map_pow, map_pow, norm_pow, norm_pow]
    gcongr)
  induction k generalizing m n with
  | zero =>
    obtain ⟨s, a, rfl⟩ : ∃ (s : Fin 2) (a : ℤ), m = s + 2 * a := ⟨⟨(m % 2).toNat, by omega⟩, m / 2, by simp; omega⟩
    obtain ⟨t, b, rfl⟩ : ∃ (t : Fin 2) (b : ℤ), n = t + 2 * b := ⟨⟨(n % 2).toNat, by omega⟩, n / 2, by simp; omega⟩
    have e : thetaAtRationalChar τ (2 ^ 0) (s + 2 * a) (t + 2 * b) = ex (a * b - (a * (t : ℕ) - b * (s : ℕ)) / 2 : ℚ) * jacobiThetaChar s t τ := by
      rw [thetaAtRationalChar, show (_, _) = point2 (cellsFromWires s t) + localShiftPoint (fun _ => a, fun _ => b) by
        ext <;> simp [point2, cellsFromWires, localShiftPoint] <;> ring, theta_lattice_shift h₁, ← ex_intCast, ← ex_add, jacobiThetaChar]
      congr 2
      simp [sym, point2, cellsFromWires, localShiftPoint, dotProduct]
      ring
    rw [e, map_mul, norm_mul, norm_map_ex_rat_eq_one, one_mul]
    fin_cases s <;> fin_cases t <;> simp [eq, e₁, small, small.le, pos, pos.le]
  | succ k ih =>
    have two : (2 : ℝ) ^ k ≠ 0 := by positivity
    have value : ∀ (m n : ℤ) s t, ‖j (trivialAbelianVariety 2 (diagonal fun _ => τ) (fun _ => m / (2 * 2 ^ k), fun _ => n / (2 * 2 ^ k))
        (cellsFromWires s t))‖ = ‖j (thetaAtRationalChar τ (2 ^ k) (m + (s : ℕ) * 2 ^ k) (n + (t : ℕ) * 2 ^ k))‖ := fun m n s t => by
      rw [theta_const_eq_translate h₁, translateWitt, map_mul, norm_mul, thetaAtRationalChar]
      convert one_mul _ using 2
      · refine .trans ?_ (norm_map_ex_rat_eq_one j (((s : ℕ) * n - (t : ℕ) * m) / (4 * 2 ^ k)))
        congr 3
        simp [sym, point2, cellsFromWires, dotProduct]
        ring
      · congr 2
        ext <;> simp [point2, cellsFromWires] <;> field_simp
    have e := congrArg (‖j ·‖) (four_mul_theta_half_pow_four_eq_sum h (by
      simp only [Fin.forall_fin_two]
      exact ⟨⟨fun _ => (map_ne_zero j).1 (norm_pos_iff.1 pos), fun _ => (map_ne_zero j).1 (norm_pos_iff.1 (eq ▸ pos))⟩,
        fun _ => n₁, fun o => (o rfl).elim⟩) (fun _ => m / (2 * 2 ^ k), fun _ => n / (2 * 2 ^ k)))
    have four : ‖(4 : PadicAlgCl 3)‖ = 1 := le_antisymm (IsUltrametricDist.norm_natCast_le_one _ 4)
      (not_lt.1 (mt (norm_nat_cast_lt_one_iff_dvd (n := 4)).1 (by decide)))
    rw [show (1 / 2 : ℝ) • _ = ((fun _ => m / (2 * (2 ^ (k + 1) : ℕ)), fun _ => n / (2 * (2 ^ (k + 1) : ℕ))) : V Unit) by
      ext <;> simp <;> ring, ← thetaAtRationalChar, show -_ = ((fun _ => (-m : ℤ) / (2 * 2 ^ k), fun _ => (-n : ℤ) / (2 * 2 ^ k)) :
        V Unit) by ext <;> simp [neg_div], List.sum_toFinset _ (by decide)] at e
    simp only [List.map, List.sum_cons, List.sum_nil, add_zero, map_add, map_mul, map_pow, map_ofNat, norm_mul,
      norm_pow, four, one_mul] at e
    have le := fun s t => val_add_le ((value m n s t).trans_le (ih _ _).1) ((value (-m) (-n) s t).trans_le (ih _ _).1)
    have lt := fun (o : Odd m) t => norm_add_lt_of_lt ((value m n 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
      ((value (-m) (-n) 0 t).trans_lt ((ih _ _).2 (by simpa using o)))
    refine ⟨le_of_pow_le_pow_left₀ four_ne_zero pos.le (e.trans_le (val_add_le ?_ (val_add_le ?_ ?_))),
      fun o => lt_of_pow_lt_pow_left₀ 4 pos.le (e.trans_lt (norm_add_lt_of_lt ?_ (norm_add_lt_of_lt ?_ ?_)))⟩ <;>
      rw [norm_mul, norm_pow, pow_succ _ 3]
    exacts [by gcongr; exact le _ _, by rw [eq]; gcongr; exact le _ _, by gcongr; exact le _ _,
      by gcongr; exact lt o _, by rw [eq]; gcongr; exact lt o _,
      mul_lt_mul_of_lt_of_le_of_nonneg_of_pos (by gcongr) (le _ _) (by positivity) pos]

theorem exists_algebraic_theta_quotient_small_j : ∃ τ : ℂ, 0 < τ.im ∧ IsAlgebraic ℚ (jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ) ∧
    jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ ≠ 0 ∧ ‖j (jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ)‖ < 1 := by
  obtain ⟨u, ⟨alg, u₀⟩, hu⟩ := (dense_algebraic_complex.sdiff_finite (Set.finite_singleton 0)).inter_nhds_nonempty
    (interior_mem_nhds.2 theta_ratio_image_mem_nhds)
  have t₁ := (tendsto_const_nhds (x := u)).div ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (3⁻¹ : ℂ))
    (by norm_num)).const_add 1) (by simp)
  have t₂ := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((norm_nat_cast_lt_one_iff_dvd (p := 3) (n := 3)).2 dvd_rfl))
  have t₃ := ((t₂.const_mul (j u)).div (t₂.add_const 1) (by simp)).norm
  rw [add_zero, div_one] at t₁
  obtain ⟨m, ⟨τ, h, e⟩, lt⟩ := ((t₁.eventually (mem_interior_iff_mem_nhds.1 hu)).and
    (t₃.eventually (gt_mem_nhds (show _ < (1 : ℝ) by simp)))).exists
  have ne : ((3 ^ m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  replace e : jacobiThetaChar 1 0 τ / jacobiThetaChar 0 0 τ = u * (3 ^ m : ℕ) / (3 ^ m + 1 : ℕ) := e.trans (by
    push_cast at ne ⊢
    simp only [Pi.div_apply, inv_pow]
    field_simp)
  refine ⟨τ, h, ?_⟩
  rw [e]
  exact ⟨(alg.mul (isAlgebraic_natCast _)).mul (isAlgebraic_natCast _).inv,
    div_ne_zero (mul_ne_zero u₀ (by simp)) ne, by simpa [map_ofNat] using lt⟩

theorem exists_abelianVariety_of_algebraic_theta_points {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} (h : CellAssignment Ω) (key : ∀ M, M ≠ 0 → 2 ∣ M →
      ∃ (L : Type) (_ : Field L) (_ : NumberField L) (z : AlgebraicThetaPoint g M L), z.Ω = Ω) (e : AbelianVarietyArithmetic.AlgNumbers →+* ℂ) :
    ∃ (K : AbelianVarietyGalois.ComplexSubfield) (_ : NumberField K) (A : AbelianVarietyGalois.AbelianVariety3 K) (F : UniformizationData A e g), IsPeriodLatticeCommensurable F.exp.ker Ω 1 := by
  obtain ⟨Λ, hΛ, k⟩ := ThetaArithmetic.T.exists_level_four_parametrization h
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  have tor : ThetaCoordinateProperties e Λ (thetaLevel 4 _) := ⟨k.diff, k.ne, k.inj, k.hFderivInj, k.hCompact2, fun z n n₀ m => by
    obtain ⟨a, rfl⟩ := P.surjective z
    rw [← map_nsmul, hP, hΛ, ThetaArithmetic.T.LevelFourTheta.mem_lattice_iff_exists_shift] at m
    obtain ⟨l, hl⟩ := m
    obtain ⟨L, _, _, z, hz⟩ := key (4 * n) (by omega) (by omega)
    obtain ⟨x, ⟨κ, -, hx⟩, -⟩ := theta_height_at_division_points g 4 _ L z (by omega) (dvd_mul_right _ _) ((16 : ℤ) • l)
    choose y hy using fun b => exists_preimage_of_isAlgebraic e
      ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (x b)).algHom z.i.toRatAlgHom)
    have e₁ : scaledShiftPoint (4 * n) ((16 : ℤ) • l) = ((4 : ℕ) : ℝ) • a := by
      have : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n₀
      rw [scaledShiftPoint, PiIExponential.latticePoint_zsmul, ← hl, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul]
      congr 1
      push_cast
      field_simp
      norm_num
    rw [hz, e₁, show trivialAbelianVariety 4 _ _ = Transcendence.K.scaledTranslatedThetaChar 4 _ a from funext fun b => theta_const_eq_translate h _ b, h.shifted_eq_exp_smul,
      ← eq_inv_smul_iff₀ (PiIExponential.ex_ne_zero _), smul_smul, ← hP] at hx
    exact ⟨_, y, hx.trans (congrArg _ (funext fun b => (hy b).symm))⟩⟩
  obtain ⟨K, _, A, c, u, hu⟩ := exists_number_field_realization tor
  obtain rfl : AbelianVarietyGalois.dim ⟨A.X, A.grp, A.proper, A.integral⟩ = g := (hu.dim tor).trans (by simp)
  obtain ⟨F⟩ := ((exists_period_data_and_finite_fixers K).2 ⟨A.X, A.grp, A.proper, A.integral⟩ e).1
  obtain ⟨T, hT⟩ := hu.exp tor (w := F.exp) ⟨F.uniformization2.1, F.uniformization2.2, F.uniformization2.3, F.uniformization2.4⟩
  have mem : ∀ v, LinearMap.toMatrix' T.symm.toLinearMap *ᵥ v ∈ F.exp.ker ↔ v ∈ periodLattice3 Ω := fun v => by
    obtain ⟨a, rfl⟩ := P.surjective v
    have e₁ : ∀ m : _ ⊕ _ → ℤ, (fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = P (localShiftPoint (m ∘ .inl, m ∘ .inr)) := fun m => by
      rw [hP, fromCols_mulVec, one_mulVec]
      rfl
    rw [← hP] at hΛ
    rw [LinearMap.toMatrix'_mulVec]
    exact (Eq.congr_left ((hT _).trans (congrArg u (T.apply_symm_apply _)))).trans
      ((SetLike.ext_iff.1 hu.ker _).trans ((hΛ a).trans (ThetaArithmetic.T.LevelFourTheta.mem_lattice_iff_exists_shift.trans
        ⟨fun ⟨l, hl⟩ => ⟨Sum.elim l.1 l.2, (e₁ (Sum.elim l.1 l.2)).trans (congrArg P hl).symm⟩,
          fun ⟨m, hm⟩ => ⟨_, P.injective (hm.symm.trans (e₁ m))⟩⟩)))
  refine ⟨K, ‹_›, _, F, h, _, ?_, fun z => (mem z).1, fun z hz => nsmul_mem ((mem z).2 hz) 1⟩
  rw [LinearMap.det_toMatrix']
  exact T.symm.toLinearEquiv.isUnit_det'.ne_zero

theorem exists_nontrivial_inertia_every_dim : ExistsBadReductionInEveryDimension := by
  intro g g₀
  obtain ⟨j⟩ := (nonempty_ringEquiv_padicAlgCl 3).map RingEquiv.toRingHom
  obtain ⟨τ, h, alg, u₀, small⟩ := exists_algebraic_theta_quotient_small_j j
  have key := fun M => exists_algebraic_theta_point_of_ratio h alg (fun e => by
    have := congrArg (‖j ·‖) (mul_right_cancel₀ u₀ (((pow_succ _ 4).symm.trans e).trans (one_mul _).symm))
    simp only [map_pow, norm_pow, map_one, norm_one] at this
    exact (pow_lt_one₀ (norm_nonneg _) small four_ne_zero).ne this) g (M := M)
  obtain ⟨n₁, n₀⟩ := div_ne_zero_iff.1 u₀
  rw [map_div₀, norm_div, div_lt_one (norm_pos_iff.2 ((map_ne_zero j).2 n₀))] at small
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : AbelianVarietyArithmetic.AlgNumbers →+* ℂ := (IsAlgClosed.lift : AbelianVarietyArithmetic.AlgNumbers →ₐ[ℚ] ℂ)
  obtain ⟨K, _, A, F, cover⟩ := exists_abelianVariety_of_algebraic_theta_points (siegel_scalar_diagonal h) key e
  obtain ⟨L, _, _, z, hz⟩ := key 8 (by decide) (by decide)
  obtain ⟨κ, hKappa, hκ⟩ := z.hMatchesClass
  choose y hy using fun b => exists_preimage_of_isAlgebraic e
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (z.y b)).algHom z.i.toRatAlgHom)
  rw [hz, show z.i ∘ z.y = e ∘ y from funext fun b => (hy b).symm] at hκ
  let E : AbelianVarietyGalois.CoordinateRankEmbedding (embeddingPrime ((j.comp e).comp (algebraMap K _))) := ⟨3, j.comp e, fun _ => Iff.rfl⟩
  refine ⟨K, ‹_›, A, embeddingPrime ((j.comp e).comp (algebraMap K _)), F.dim_eq, fun good => ?_⟩
  obtain ⟨b, t, hb, b₀, le⟩ := ((F.good_reduction_iff_enumeration one_ne_zero cover ⟨κ, hKappa, hκ⟩
    (mt (place_divides_iff_prime_dvd E 2).1 (show ¬ 3 ∣ 2 by decide))).1 good E).1 0 (1, 0)
  obtain ⟨c, c₀, hc⟩ := theta_diagonal_eq_const_mul_prod (ν := Fin g) h
  have value : ∀ b : LayeredIndex (Fin g) 8, ‖j κ‖ * ‖E.e (y b)‖ =
      ‖j c‖ * ∏ i, ‖j (thetaAtRationalChar τ (2 ^ 2) ((up b).1 i) ((up b).2 i))‖ := fun b => by
    rw [← norm_mul, ← norm_prod, ← norm_mul, ← map_prod, ← map_mul]
    refine congrArg (‖·‖) ((map_mul j _ _).symm.trans (congrArg j ((congrFun hκ b).symm.trans ((hc _).trans ?_))))
    norm_num [thetaAtRationalChar, point2, up]
  replace le := mul_le_mul_of_nonneg_left le (norm_nonneg (j κ))
  have ne := mul_ne_zero (norm_ne_zero_iff.2 ((map_ne_zero j).2 hKappa)) (norm_ne_zero_iff.2 ((map_ne_zero E.e).2 b₀))
  rw [value] at ne
  rw [value, value, mul_le_mul_iff_right₀ (norm_pos_iff.2 ((map_ne_zero j).2 c₀))] at le
  refine le.not_gt (Finset.prod_lt_prod_of_nonempty₀ (fun i hi => (norm_nonneg _).lt_of_ne'
    (Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul ne) i hi)) (fun i _ => ?_) ⟨⟨0, g₀.bot_lt⟩, Finset.mem_univ _⟩)
  refine ((norm_dyadic_division_theta_le j h n₁ small 2 _ _).2 ⟨t.1 i, by rw [hb]; simp [up, add_comm]⟩).trans_eq ?_
  simp [thetaAtRationalChar, jacobiThetaChar, cellsFromWires, point2, up]

end PeriodLatticeRealization
