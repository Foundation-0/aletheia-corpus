/- Reading edition
Collects lemmas on clearing rational denominators of matrices, transporting congruence
subgroups and slash lifts under rational conjugation, local freeness of the arithmetic
action, and polynomial growth of homogeneous evaluations and roots.
-/

import P.PureShimura.Z.ZilberPinkInputStatements
import P.PureShimura.P.PoincareSeriesLocalApproximation
import P.PureShimura.I.IntegerCastAdjointCompatibility

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.IndexBound
open PureShimura2 PureShimura2.Datum2 PureShimura2.L PureShimura2.LinearGroup.SubmoduleModel Matrix Filter Topology MvPolynomial
open W (reindexRat hasBoundedDenominator realSquareMatrix)
open SubdataAndModularForms (coefficientSpace GradingRep)
open EntrywiseAnalyticAt.P (relMatrix)
open LinearGroup (queryKey int_cast_mulVec_rat)
variable {D : Datum2} {β β' : SquareMatrix D.n ℚ} {d d' M : ℕ}

theorem exists_int_matrix_eq_smul (h : ∀ i j, (β i j).den ∣ d) : ∃ A : SquareMatrix D.n ℤ, queryKey A = (d : ℚ) • β := by
  choose c hc using h
  refine ⟨of fun i j => c i j * (β i j).num, Matrix.ext fun i j => ?_⟩
  rw [Matrix.smul_apply, hc i j, Nat.cast_mul, smul_eq_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  simp
theorem powAct (h : ∀ x, β * ad D.L ℚ x = ad D.L ℚ (β *ᵥ x) * β) (im : (realMatrix β).mulVec '' D.X = D.X) (i : β * β' = 1) (i' : β' * β = 1)
    (a : ∀ i j, (β i j).den ∣ d) (b : ∀ i j, (β' i j).den ∣ d') {γ} (g : γ ∈ D.level2 (M * (d * d'))) :
    ∃ δ ∈ D.level2 M, hgZero2 ℝ δ * realMatrix β = realMatrix β * hgZero2 ℝ γ := by
  obtain ⟨A, a⟩ := exists_int_matrix_eq_smul a
  obtain ⟨B, b⟩ := exists_int_matrix_eq_smul b
  have o : ∀ (c : ℕ) (Z : SquareMatrix D.n ℤ), queryKey (1 + (c : ℤ) • Z) = 1 + (c : ℚ) • queryKey Z := fun c Z => by
    ext i j; simp [one_apply, -zsmul_eq_mul, -natCast_zsmul]
  have k : ∀ γ ∈ D.level2 (M * (d * d')), ∃ G : SquareMatrix D.n ℤ, sameValueAt M G 1 ∧ queryKey G = β * castMap2 γ * β' := fun γ g => by
    choose Z z using (((canonical_heights_holds3 D _).1 γ).1 g).2
    refine ⟨1 + (M : ℤ) • (A * of Z * B), fun i j => by rw [add_sub_cancel_left]; exact Dvd.intro _ rfl, ?_⟩
    have : castMap2 γ = queryKey (1 + ((M * (d * d') : ℕ) : ℤ) • of Z) := congrArg queryKey (eq_add_of_sub_eq' (Matrix.ext z))
    rw [this, o, o, intMatrixToRat_mul, intMatrixToRat_mul, a, b]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, i, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Nat.cast_mul,
      mul_comm (d : ℚ)]
  obtain ⟨G, c, f⟩ := k γ g
  obtain ⟨G', -, f'⟩ := k _ (inv_mem g)
  have s : queryKey G * β = β * castMap2 γ := by rw [f, Matrix.mul_assoc, i', Matrix.mul_one]
  have gg : G * G' = 1 := intMatrixToRat_injective (by
    rw [intMatrixToRat_mul, f', ← Matrix.mul_assoc, ← Matrix.mul_assoc, s, Matrix.mul_assoc β, show castMap2 γ * castMap2 γ⁻¹ = 1 from (cast_integral_matrix_inv_products γ).1,
      Matrix.mul_one, i]
    exact (Matrix.map_one _ Int.cast_zero Int.cast_one).symm)
  have hMemG := (((canonical_heights_holds3 D _).1 γ).1 g).1
  have s' : hgZero2 ℝ (⟨G, G', gg, mul_eq_one_comm.1 gg⟩ : IntGL D.n) * realMatrix β = realMatrix β * hgZero2 ℝ γ := by
    have q : ∀ γ : IntGL D.n, hgZero2 ℝ γ = realMatrix (castMap2 γ) := fun γ => Matrix.ext fun _ _ => (Rat.cast_intCast _).symm
    rw [q, q, ← ratMatrixToReal_mul, ← ratMatrixToReal_mul]; exact congrArg realMatrix s
  refine ⟨_, ((canonical_heights_holds3 D M).1 _).2 ⟨⟨fun x => intMatrixToRat_injective ?_, ?_⟩, c⟩, s'⟩
  · rw [intMatrixToRat_mul, intMatrixToRat_mul, int_cast_ad_eq_rational_ad, int_cast_ad_eq_rational_ad, int_cast_mulVec_rat, f]
    exact mul_comp3 (lie_hom_inverse h i i') (mul_comp3 ((canonical_heights_holds3 D M).2 γ hMemG).2.2.1 h) _
  · refine (congrArg _ im.symm).trans (.trans ?_ ((congrArg _ hMemG.2).trans im))
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun x _ => (mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ x) s').trans (mulVec_mulVec _ _ _).symm)
theorem comp_mem_polynomialGrowth {g : SquareMatrix D.n ℝ} (h : ∀ y ∈ D.X, g *ᵥ y ∈ D.X) {f : Vec2 D.n ℝ → ℂ} (m : f ∈ D.polynomialGrowthFunctions) (a : D.IsHolomorphicAtIdentity fun y => f (g *ᵥ y)) :
    (fun y => f (g *ᵥ y)) ∈ D.polynomialGrowthFunctions := by
  obtain ⟨-, C, k, b⟩ := m
  obtain ⟨A, p, e⟩ := g.mulVecLin.toContinuousLinearMap.bound
  refine ⟨a, |C| * (1 + A) ^ k, k, fun y hy => (b _ (h y hy)).trans ?_⟩
  have : ‖g *ᵥ y‖ ≤ A * ‖y‖ := e y
  rw [mul_assoc, ← mul_pow]
  exact mul_le_mul (le_abs_self C) (pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg y]) k) (by positivity)
    (abs_nonneg C)
theorem exists_automorphy_factor (tensor2 : SubdataAndModularForms.ModelDimensionFormula) (tr : SubdataAndModularForms.HasPairedFlagTransfer) (D : Datum2) (α : SquareMatrix D.n ℚ) (N : ℕ) (h : D.EquivariantBasisChanges D α) (a : hasBoundedDenominator N α) (b : hasBoundedDenominator N α⁻¹) :
    ∃ (q : ℕ) (j : _ → ℂ), 0 < q ∧ q ≤ N ^ 2 ∧ (∀ y ∈ D.X, j y ≠ 0) ∧ ∀ M k f, D.IsAutomorphicForm M k f →
      (D.IsAutomorphicForm (M * q) k fun y => j y ^ k * f (reindexRat α y)) ∧ ∃ g, D.IsAutomorphicForm (M * q) k g ∧ ∀ y ∈ D.X, f y = j y ^ k * g (reindexRat α y) := by
  obtain ⟨d, d0, d1, a⟩ := a
  obtain ⟨d', hdNewSpec, hdNewBound, b⟩ := b
  obtain ⟨α', i, i'⟩ := exists_inverse_of_rank_eq h.1 h.2.1
  rw [inv_eq_right_inv i] at b
  have v : ∀ y, realMatrix α' *ᵥ realMatrix α *ᵥ y = y := fun y => by rw [mulVec_mulVec, ← ratMatrixToReal_mul, i', realMatrix_one, one_mulVec]
  obtain ⟨hBij, -, -, ho, j, hFirstCond, hSum, hCubic, hEstimate⟩ := tr D D (realMatrix α) ⟨(rank_of_isUnit _ (mulVec_injective_iff_isUnit.1 (basis_change_bijective_surjective h).1.1)).trans
    (Fintype.card_fin _), rfl, realMatrix_mul_ad_eq_ad_mul h.2.2, h.2.2.2 _ EntrywiseAnalyticAt.P.base_point_mem_domain⟩
  have hImageEq : (realMatrix α').mulVec '' D.X = D.X := by
    conv_lhs => rw [← hBij.image_eq, Set.image_image]
    simp only [v, Set.image_id']
  have hjNeZero : ∀ y ∈ D.X, j y ≠ 0 := fun y m z => ((tensor2 D y m).2.2.1 y m).2.1 (by rw [(tensor2 D y m).2.1, ← (hCubic y m).1, z]; simp)
  have co : ∀ {L} γ, ∀ δ ∈ D.level2 L, hgZero2 ℝ δ * realMatrix α = realMatrix α * hgZero2 ℝ γ → ∀ y ∈ D.X, act2 δ (realMatrix α *ᵥ y) = realMatrix α *ᵥ act2 γ y ∧
      D.idx5 (hgZero2 ℂ δ) (realMatrix α *ᵥ y) * j y = j (act2 γ y) * D.idx5 (hgZero2 ℂ γ) y := fun γ δ m e y hy => by
    have u := (((canonical_heights_holds3 D _).1 δ).1 m).1
    have := (hEstimate _ _ e).2.2 ⟨EntrywiseAnalyticAt.P.integral_cast_isAutomorphism u, fun y hy => u.2.le ⟨y, hy, rfl⟩⟩ y hy
    simp only [SubdataAndModularForms.realScaledPeriod, hgZero2, Matrix.map_map, Function.comp_def, Complex.ofReal_intCast] at this
    exact ⟨(mulVec_mulVec _ _ _).trans ((congrArg (· *ᵥ y) e).trans (mulVec_mulVec _ _ _).symm), this⟩
  refine ⟨d * d', fun y => (j y)⁻¹, Nat.mul_pos d0 hdNewSpec, (Nat.mul_le_mul d1 hdNewBound).trans_eq (sq N).symm, fun y m => inv_ne_zero (hjNeZero y m),
    fun M k f m => ⟨⟨(relMatrix D).mul_mem ((relMatrix D).pow_mem hSum k) (comp_mem_polynomialGrowth hBij.mapsTo m.1 ((ho f).1 m.1.1)), fun γ g y hy => ?_⟩,
      fun x => (j ^ k * f) (realMatrix α' *ᵥ x), ⟨?_, fun δ g x hx => ?_⟩, fun y hy => ?_⟩⟩
  · obtain ⟨δ, g', e⟩ := powAct h.2.2.1 hBij.image_eq i i' a b g
    obtain ⟨e1, e2⟩ := co γ δ g' e y hy
    have z := hjNeZero _ (((((canonical_heights_holds3 D _).1 γ).1 g).1).2.le ⟨y, hy, rfl⟩)
    show _ * f (realMatrix α *ᵥ _) = _ * (_ * f (realMatrix α *ᵥ _))
    rw [← e1, m.2 δ g' _ (hBij.mapsTo hy), eq_mul_inv_iff_mul_eq₀ (hjNeZero y hy) |>.2 e2, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow,
      mul_assoc (j _), inv_mul_cancel_left₀ z]
  · have u := (relMatrix D).mul_mem ((relMatrix D).pow_mem hFirstCond k) m.1
    exact comp_mem_polynomialGrowth (fun y hy => hImageEq.le ⟨y, hy, rfl⟩) u ((ho _).2 (by simpa only [v] using u.1))
  · obtain ⟨y, hy, rfl⟩ := hBij.surjOn hx
    obtain ⟨γ, g', e⟩ := powAct (lie_hom_inverse h.2.2.1 i i') hImageEq i' i b a (mul_comm d d' ▸ g)
    obtain ⟨e1, e2⟩ := co γ δ g (by
      rw [← mul_one (realMatrix α * _), ← realMatrix_one, ← i', ratMatrixToReal_mul, mul_assoc, ← mul_assoc (hgZero2 ℝ γ), e, ← mul_assoc, ← mul_assoc, ← ratMatrixToReal_mul, i, realMatrix_one,
        one_mul]) y hy
    simp only [e1, v, Pi.mul_apply, Pi.pow_apply]
    rw [m.2 γ g' y hy, ← mul_assoc, ← mul_assoc, ← mul_pow, ← mul_pow, e2]
  · show _ = _ * (j ^ k * f) (realMatrix α' *ᵥ realMatrix α *ᵥ y)
    rw [v, Pi.mul_apply, Pi.pow_apply, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero k (hjNeZero y hy))]

theorem eventually_eq_one_of_fixed (hc : Lie.Comparison2) (D : Datum2) (y) (hy : y ∈ D.X) : ∀ᶠ p in 𝓝 (y, y), p.1 ∈ D.X → ∀ γ ∈ D.level2 3, p.2 = act2 γ p.1 → γ = 1 := by
  obtain ⟨C, C0, h⟩ := EntrywiseAnalyticAt.P.exists_entry_bound_of_automorph (D := D) hc
  obtain ⟨B, hB⟩ := exists_nat_ge (C * ((1 + (‖y‖ + 1)) * (1 + (‖y‖ + 1))))
  have f : {γ : IntGL D.n | ∀ i j, γ.1 i j ∈ Set.Icc (-B : ℤ) B}.Finite := (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ =>
    Set.finite_Icc (-B : ℤ) B).preimage (f := fun γ : IntGL D.n => γ.1) Units.val_injective.injOn
  filter_upwards [(eventually_all_finite f).2 fun γ _ => eventually_all.2 fun n : y - act2 γ y ≠ 0 =>
    (show ContinuousAt (fun p : Vec2 D.n ℝ × Vec2 D.n ℝ => p.2 - hgZero2 ℝ γ *ᵥ p.1) (y, y) by fun_prop).eventually_ne n,
    (continuousAt_fst.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖)),
    (continuousAt_snd.norm.eventually_lt continuousAt_const (lt_add_one ‖y‖))] with p a b c m γ g e
  refine congrArg Subtype.val (EntrywiseAnalyticAt.P.linear_combination_not_torsion canonical_heights_holds3 dvd_rfl hy ⟨γ, g⟩ (by_contra fun n => a γ (fun i j => abs_le.1 ?_)
    (sub_ne_zero.2 (Ne.symm n)) (sub_eq_zero.2 e)))
  have := h γ (((canonical_heights_holds3 D 3).1 γ).1 g).1 _ m i j
  rw [← e] at this
  exact_mod_cast this.trans (le_trans (by gcongr) hB)

theorem norm_eval_le2 {ι : Type} [Fintype ι] {P : MvPolynomial ι ℂ} {k : ℕ} (h : P.IsHomogeneous k) (v : ι → ℂ) :
    ‖eval v P‖ ≤ (∑ m ∈ P.support, ‖P.coeff m‖) * ‖v‖ ^ k := by
  rw [eval_eq, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun m a => (norm_mul _ _).trans_le (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [h.degree_eq_sum_deg_support a, norm_prod, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le
    (pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) _)
theorem norm_root_le4 {n : ℕ} {a : ℕ → ℂ} {c : ℕ → ℝ} {z : ℂ} {t : ℝ} (t0 : 0 ≤ t) (c0 : ∀ m, 0 ≤ c m) (h : ∀ m, ‖a m‖ ≤ c m * t ^ (n - m))
    (e : ∑ m ∈ Finset.range n, a m * z ^ m + z ^ n = 0) : ‖z‖ ≤ (∑ m ∈ Finset.range n, c m + 1) * t := not_lt.1 fun l => by
  have s := mul_nonneg (Finset.sum_nonneg fun m (_ : m ∈ Finset.range n) => c0 m) t0
  rw [add_mul, one_mul] at l
  have z0 : 0 < ‖z‖ := by linarith
  have : ‖z‖ ^ n * ‖z‖ ≤ ‖z‖ ^ n * ((∑ m ∈ Finset.range n, c m) * t) := by
    conv_lhs => rw [← norm_pow, eq_neg_of_add_eq_zero_right e, norm_neg, ← norm_mul, Finset.sum_mul]
    rw [Finset.sum_mul, Finset.mul_sum]
    refine norm_sum_le_of_le _ fun m k => ?_
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_range.1 k)
    have := h m
    have u : t ^ r ≤ ‖z‖ ^ r := pow_le_pow_left₀ t0 (by linarith) r
    have := c0 m
    rw [show m + r + 1 - m = r + 1 by omega] at *
    calc _ = ‖a m‖ * (‖z‖ ^ m * ‖z‖) := by rw [norm_mul, norm_mul, norm_pow, mul_assoc]
      _ ≤ c m * (‖z‖ ^ r * t) * (‖z‖ ^ m * ‖z‖) := by gcongr; exact le_trans ‹_› (by rw [pow_succ]; gcongr)
      _ = _ := by ring
  linarith [le_of_mul_le_mul_left this (pow_pos z0 n)]
theorem height_domination_extension (bs : ThetaBaseExistence) (hHomog14 : ModularFunctionBounds.LinearProjectiveEmbedding) (D : Datum2) (k : ℕ) (κ : Type) [Fintype κ] (u : Vec2 D.n ℝ → κ → ℂ) (hkPos9 : 0 < k)
    (h : ∀ j f, D.IsAutomorphicForm 3 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j) : (∀ y ∈ D.X, u y ≠ 0) ∧
    ∀ Γ Y j f, GradingRep D Γ Y → coefficientSpace D Γ 1 (k * j) f → ∃ C : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ C * ‖u y‖ ^ j := by
  obtain ⟨r, θ, 𝒯, b⟩ := bs D 3 three_pos dvd_rfl
  obtain ⟨w, hwSpec, hSpanIff⟩ := b.full
  choose C hC using fun i => h w (fun y => θ y i ^ k) (mul_comm w k ▸ (hSpanIff k _).2 ⟨X i ^ k, isHomogeneous_X_pow i k, by simp⟩)
  have t : ∀ y ∈ D.X, ‖θ y‖ ^ k ≤ ‖C‖ * ‖u y‖ ^ w := fun y hy => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _) (by positivity)
    (Nat.cast_pos.2 hkPos9)).1 ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (Real.le_rpow_inv_iff_of_pos (norm_nonneg _)
      (by positivity) (Nat.cast_pos.2 hkPos9)).2 (by
        rw [Real.rpow_natCast, ← norm_pow]
        exact (hC i y hy).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (norm_le_pi_norm C i)) (by positivity))))
      |>.trans' (Real.rpow_natCast _ _).ge
  refine ⟨fun y hy z => b.model.ne y hy (by simpa [z, hwSpec.ne', hkPos9.ne'] using (t y hy).antisymm (by simp [z, hwSpec.ne'])),
    fun Γ Y j f l s => ?_⟩
  obtain ⟨A, -, hA⟩ := hHomog14 D 3 w r θ three_pos dvd_rfl hwSpec (fun i => mul_one w ▸ (hSpanIff 1 _).2 ⟨X i, isHomogeneous_X ℂ i, by simp⟩)
    fun k f m => let ⟨_, p, e⟩ := (hSpanIff k f).1 m; ⟨_, fun y hy => e y hy ▸ norm_eval_le2 p _⟩
  have fx : ∀ y ∈ D.X, y ∈ W.IsTrivialOn D (realSquareMatrix 1) := fun y m => ⟨m, by rw [show realSquareMatrix 1 = 1 from realMatrix_one, one_mulVec]⟩
  have m := (relMatrix D).pow_mem (show f ∈ D.polynomialGrowthFunctions from ⟨s.1.1, s.1.2.imp fun _ h => h.imp fun _ h y m => h y (fx y m)⟩) w
  obtain ⟨P, p1, p2, hPSpec⟩ := hA Γ Y (k * j) (f ^ w) l ⟨⟨m.1, m.2.imp fun _ h => h.imp fun _ h y m => h y m.1⟩, fun γ g c y m => by
    rw [Pi.pow_apply, Pi.pow_apply, s.2 γ g c y m, mul_pow, ← pow_mul, mul_comm w]⟩
  obtain ⟨B, hBPos, hB⟩ := A.mulVecLin.toContinuousLinearMap.bound
  obtain ⟨E, hENonneg, hE⟩ : ∃ E, 0 ≤ E ∧ ∀ y ∈ D.X, ‖f y ^ w‖ ≤ E * ‖A *ᵥ θ y‖ ^ (k * j) := ⟨_, by positivity, fun y hy =>
    norm_root_le4 (a := fun m => eval (A *ᵥ θ y) (P.coeff m)) (n := P.natDegree) (by positivity)
      (fun m => Finset.sum_nonneg fun μ (_ : μ ∈ (P.coeff m).support) => norm_nonneg ((P.coeff m).coeff μ))
      (fun m => by rw [← pow_mul, mul_comm (k * j)]; exact norm_eval_le2 (p2 m).1 _) (by
        simpa [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, p1.leadingCoeff] using hPSpec y hy)⟩
  refine ⟨E * (B ^ k * ‖C‖) ^ j + 1, fun y hy => le_of_pow_le_pow_left₀ hwSpec.ne' (by positivity) ?_⟩
  have a : ‖A *ᵥ θ y‖ ≤ B * ‖θ y‖ := hB _
  have := t y hy
  calc _ ≤ E * (B * ‖θ y‖) ^ (k * j) := (norm_pow _ _).ge.trans ((hE y hy).trans (by gcongr))
    _ ≤ E * (B ^ k * (‖C‖ * ‖u y‖ ^ w)) ^ j := by rw [pow_mul, mul_pow]; gcongr
    _ = E * (B ^ k * ‖C‖) ^ j * (‖u y‖ ^ j) ^ w := by ring
    _ ≤ _ := by
      rw [mul_pow _ _ w]; gcongr
      exact (le_add_of_nonneg_right zero_le_one).trans (le_self_pow₀ (le_add_of_nonneg_left (by positivity)) hwSpec.ne')

end PureShimuraBounds2.ThetaCoordinateBounds.IndexBound
