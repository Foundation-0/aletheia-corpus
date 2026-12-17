/- Reading edition
Strengthens the theta addition formula with bounded exponents and shows the polynomials
expressing ratio derivatives and logarithmic derivatives have bounded dyadic coefficients,
giving explicit power bounds for transfer matrices.
-/

import P.SpecialSubvarieties.D.DyadicPolynomialBoundClosure
import P.MixedShimura.T.ThetaStatementsViaLevelThetaIdentity
import P.MixedShimura.R.RationalBasisSelection
import P.SpecialSubvarieties.T.TowerAndPolynomialGrowthCalculus
set_option autoImplicit false
noncomputable section
section
namespace MixedShimura2.IsKeyConsistent
open Matrix Complex Filter Topology Siegel2 Siegel2.GaloisActionOnDomainPoints Siegel2.uniformHeightOrSubspace
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}
open ZilberPink3.H (BoundedDyadicPoly)
theorem addition_formula_bounded_exponents (h4 : 4 ∣ M) (h : 0 < M) (a b c d : LayeredIndex g M) (e : ∀ i, 2 ∣ (liftToIntegerVector a + liftToIntegerVector b + liftToIntegerVector d) i + liftToIntegerVector c i) :
    ∃ (n : (SymplecticIndex g → Fin 2) → ℕ) (p : (SymplecticIndex g → Fin 2) → Fin 4 → LayeredIndex g M), (∀ η, n η ≤ 8 * M ^ 2) ∧ ∀ τ ∈ siegelProof g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (thetaAtIndex M τ (p η 0) z / A * (thetaAtIndex M τ (p η 1) z / A)) *
        (thetaAtIndex M τ (p η 2) w / B * (thetaAtIndex M τ (p η 3) w / B)) =
      2 ^ g * (thetaAtIndex M τ a (z + w) * thetaAtIndex M τ b (z - w) * thetaConstantAtLevel M τ c * thetaConstantAtLevel M τ d) / (A ^ 2 * B ^ 2) := by
  obtain ⟨n, p, H⟩ := theta_addition_formula h4 h a b c d e
  have hMNeZero3 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have z : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by
    rw [ex_pow]; exact (congrArg ex (by push_cast; field_simp)).trans (ex_intCast 1)
  exact ⟨fun η => n η % (8 * M ^ 2), p, fun η => (Nat.mod_lt _ (by positivity)).le, by
    simpa only [← pow_eq_pow_mod _ z] using H⟩
theorem boundedDyadic_monomial {σ : Type} {n N : ℕ} (h : n ≤ N) (a b c : σ) : BoundedDyadicPoly (N + 2) (X a ^ n * (X b * X c) : MvPolynomial σ ℚ) :=
  (((BoundedDyadicPoly.coord3 a).pow n).mul ((BoundedDyadicPoly.coord3 b).mul (BoundedDyadicPoly.coord3 c))).mono (by omega)
theorem boundedDyadic_ratioScalar {σ H κ : Type} [Fintype H] [DecidableEq κ] {a : ℕ} {w : H → MvPolynomial σ ℚ} (hw : ∀ η, BoundedDyadicPoly a (w η))
    (i j : H → κ) (y : κ → σ) (c : κ) : BoundedDyadicPoly (a + 2 + Fintype.card H) (ratio_scalar_descends w i j (fun e => X (y e)) c) :=
  have t : ∀ (p : Prop) [Decidable p] e, BoundedDyadicPoly 1 (if p then X (y e) else 0 : MvPolynomial σ ℚ) := fun p _ e => by
    split_ifs; exacts [BoundedDyadicPoly.coord3 _, BoundedDyadicPoly.topPath]
  BoundedDyadicPoly.sum2 fun η _ => (hw η).mul ((t _ _).add (t _ _))
theorem exists_bounded_transfer_polys (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (LayeredIndex g M) ≤ N)
    (hH : Fintype.card (SymplecticIndex g → Fin 2) ≤ N) (Z : Set (LayeredIndex g M)) (c₀ c₁ : LayeredIndex g M) :
    ∃ 𝒟 : LayeredIndex g M → LayeredIndex g M → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ, (∀ a b, BoundedDyadicPoly (4 * N) (𝒟 a b)) ∧ ∀ τ ∈ siegelProof g, {c | thetaConstantAtLevel M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, thetaAtIndex M τ c₁ z ≠ 0 → ∀ c, totalCost M τ c₁ z v c =
        ∑ b, aeval (auxValues M τ c₀ y fun e => thetaAtIndex M τ e z / thetaAtIndex M τ c₁ z) (𝒟 c b) * totalCost M τ c₀ 0 v b := by
  by_cases! hDataZ : ∀ τ ∈ siegelProof g, {c | thetaConstantAtLevel M τ c = 0} ≠ Z
  · exact ⟨0, fun _ _ => BoundedDyadicPoly.topPath, fun τ a b => (hDataZ τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := hDataZ
  choose q cartanForm_map_one complement_mul_add using fun c => weightLevelSet h4 h h₀ (liftToIntegerVector c + liftToIntegerVector c₁ + liftToIntegerVector c₀)
  choose n p hNLe28 H using fun c => addition_formula_bounded_exponents h4 h c c₁ (q c) c₀ (complement_mul_add c)
  obtain ⟨n', p', hAdmissible14, H'⟩ := addition_formula_bounded_exponents h4 h c₁ c₁ c₀ c₀ (two_dvd_sum_of_doubled_entries _ _)
  let L : _ → _ → LayeredIndex g M → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ := fun (n : (SymplecticIndex g → Fin 2) → ℕ) (p : _ → Fin 4 → LayeredIndex g M) =>
    ratio_scalar_descends (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
    fun c b => ((BoundedDyadicPoly.cellsFromWires g).mul (((BoundedDyadicPoly.coord3 _).mul (boundedDyadic_ratioScalar (fun η => boundedDyadic_monomial ((hNLe28 c η).trans hM) _ _ _) _ _ _ b)).sub2
      ((BoundedDyadicPoly.coord3 _).mul (boundedDyadic_ratioScalar (fun η => boundedDyadic_monomial ((hAdmissible14 η).trans hM) _ _ _) _ _ _ b)))).mono (by omega),
    fun τ hτ e z0 z v y hOneLeZ2 c => ?_⟩
  rw [← e] at z0
  replace z0 : thetaConstantAtLevel M τ c₀ ≠ 0 := z0
  have dvd_of_hat_eq_zero : thetaConstantAtLevel M τ (q c) ≠ 0 := fun x => cartanForm_map_one c (e.le x)
  have hDetNe22 := (levelTheta_zero_eq_nullValue τ c₀).trans_ne z0
  have := deriv_relation_at_zero (κ := valueRatio M c₀ τ (q c)) (κ' := 1) (hasDerivAt_ratio_zero hτ v hOneLeZ2 c) (hasDerivAt_quadratic_sum _ (p c · 2) (p c · 3) (hasDerivAt_ratio_zero hτ v hDetNe22))
    (hasDerivAt_quadratic_sum _ (p' · 2) (p' · 3) (hasDerivAt_ratio_zero hτ v hDetNe22)) (by
      filter_upwards [eventually_ne_zero_along_line hτ v hOneLeZ2, eventually_ne_zero_along_line hτ v hDetNe22] with s a b
      rw [H c τ hτ z _ (thetaAtIndex M τ c₁ z), H' τ hτ z _ (thetaAtIndex M τ c₁ z), zero_add, valueRatio]
      rw [zero_add] at b
      field_simp)
  rw [H' τ hτ] at this
  simp only [zero_smul, add_zero, sub_zero, levelTheta_zero_eq_nullValue] at this
  simp only [L, map_mul, map_sub, map_ratioScalar, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_C, mul_assoc, sub_mul,
    ← Finset.mul_sum, Finset.sum_sub_distrib, map_inv₀, map_ofNat]
  refine Eq.trans ?_ (congrArg (fun t => ((2 : ℂ) ^ g)⁻¹ * ((valueRatio M c₀ τ (q c))⁻¹ * t - _)) (this.trans (one_mul _)))
  rw [inv_mul_cancel_left₀ (show valueRatio M c₀ τ (q c) ≠ 0 from div_ne_zero dvd_of_hat_eq_zero z0)]
  erw [add_sub_cancel_right]
  field_simp
theorem exists_bounded_logDeriv_poly (h4 : 4 ∣ M) (h : 0 < M) {N : ℕ} (hN : 9 ≤ N) (hg : g ≤ N) (hM : 8 * M ^ 2 ≤ N) (hI : Fintype.card (LayeredIndex g M) ≤ N)
    (hH : Fintype.card (SymplecticIndex g → Fin 2) ≤ N) (Z : Set (LayeredIndex g M)) (c₀ c₁ : LayeredIndex g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ, BoundedDyadicPoly (80 * N) W ∧ ∀ τ ∈ siegelProof g, {c | thetaConstantAtLevel M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, thetaAtIndex M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => thetaAtIndex M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => thetaAtIndex M τ c₀ (0 + s • v)) 0 =
        aeval (auxValues M τ c₀ (totalCost M τ c₀ 0 v) fun e => thetaAtIndex M τ e z / thetaAtIndex M τ c₁ z) W := by
  obtain ⟨𝒟, hDSpec, hD⟩ := exists_bounded_transfer_polys h4 h hN hg hM hI hH Z c₀ c₀
  obtain ⟨n, p, hNLe28, H⟩ := addition_formula_bounded_exponents h4 h c₁ c₁ c₀ c₀ (two_dvd_sum_of_doubled_entries _ _)
  let D : Option (Fin 4 × LayeredIndex g M) → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × LayeredIndex g M) → Option (Fin 4 × LayeredIndex g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  have c1 : Fintype.card (Option (Fin 4 × LayeredIndex g M)) ≤ 5 * N := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin]; omega
  have s1 : ∀ o, BoundedDyadicPoly (6 * N) (D o) := by
    rintro (_ | ⟨i, c⟩)
    · exact BoundedDyadicPoly.topPath
    fin_cases i
    iterate 3 exact BoundedDyadicPoly.topPath
    exact (BoundedDyadicPoly.sum2 fun b _ => (hDSpec c b).mul (BoundedDyadicPoly.coord3 _)).mono (by rw [Finset.card_univ]; omega)
  have s2 : ∀ η, BoundedDyadicPoly (12 * N) (δ (F η)) := fun η => (((BoundedDyadicPoly.coord3 _).mul (BoundedDyadicPoly.coord3 _)).shiftDerivation s1).mono (by omega)
  have hDegreeBound : ∀ G, (∀ η, BoundedDyadicPoly (35 * N) (G η)) → BoundedDyadicPoly (38 * N) (S G) := fun G x =>
    (BoundedDyadicPoly.sum2 fun η _ => (boundedDyadic_monomial ((hNLe28 η).trans hM) _ _ _).mul ((x η).rename3 ρ)).mono (by rw [Finset.card_univ]; omega)
  have hIterDeg := hDegreeBound _ fun η => (s2 η).mono (by omega)
  have hTwoDeg : BoundedDyadicPoly 2 (2 : MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ) := by simpa using BoundedDyadicPoly.int (n := 2) le_rfl
  have hDegAdd := BoundedDyadicPoly.cellsFromWires (σ := Option (Fin 4 × LayeredIndex g M)) (g * 2 + 1)
  rw [pow_succ', pow_mul] at hDegAdd
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
    (hDegAdd.mul ((((hDegreeBound _ fun η => ((s2 η).shiftDerivation s1).mono (by omega)).mul (hTwoDeg.pow g)).mono (by omega)).sub2 (hIterDeg.mul hIterDeg))).mono
      (by omega),
    fun τ hτ e z0 z v hOneLeZ2 => ?_⟩
  have dvd_of_hat_eq_zero : thetaConstantAtLevel M τ c₀ ≠ 0 := fun x => z0 (e.le x)
  have hDetNe22 := (levelTheta_zero_eq_nullValue τ c₀).trans_ne dvd_of_hat_eq_zero
  let ξ : ℂ → _ := fun s => auxValues M τ c₀ (totalCost M τ c₀ 0 v) fun e => thetaAtIndex M τ e (0 + s • v) / thetaAtIndex M τ c₀ (0 + s • v)
  let Q : (_ → MvPolynomial _ ℚ) → ℂ → ℂ := fun G s => ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
    (thetaAtIndex M τ (p η 0) z / thetaAtIndex M τ c₁ z * (thetaAtIndex M τ (p η 1) z / thetaAtIndex M τ c₁ z)) * aeval (ξ s) (G η)
  have d : ∀ᶠ s in 𝓝 (0 : ℂ), ∀ G, HasDerivAt (Q G) (Q (fun η => δ (G η)) s) s := (eventually_ne_zero_along_line hτ v hDetNe22).mono fun s a G =>
    HasDerivAt.fun_sum fun η _ => (hasDerivAt_aeval_derivation2 D (by
      rintro (_ | ⟨i, c⟩)
      · exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      fin_cases i
      iterate 3 exact (hasDerivAt_const s _).congr_deriv (map_zero _).symm
      refine (hasDerivAt_theta_ratio hτ v a c).congr_deriv ((hD τ hτ e z0 _ v (totalCost M τ c₀ 0 v) a c).trans (Eq.trans ?_ (map_sum _ _ _).symm))
      exact Finset.sum_congr rfl fun b _ => by rw [map_mul, MvPolynomial.aeval_X]; rfl) _).const_mul _
  have q : Q F = fun s => 2 ^ g * thetaConstantAtLevel M τ c₀ ^ 2 / thetaAtIndex M τ c₁ z ^ 2 * (thetaAtIndex M τ c₁ (z + s • v) * thetaAtIndex M τ c₁ (z + -s • v)) /
      thetaAtIndex M τ c₀ (0 + s • v) ^ 2 := funext fun s => by
    simp only [Q, F, map_mul, MvPolynomial.aeval_X]
    refine (H τ hτ z (0 + s • v) _ (thetaAtIndex M τ c₀ (0 + s • v))).trans ?_
    rw [zero_add, neg_smul, sub_eq_add_neg]; ring
  have := hLog2_2 (differentiable_thetaChar_line hτ _ z v) (differentiable_thetaChar_line hτ _ 0 v) (eventually_ne_zero_along_line hτ v hOneLeZ2).self_of_nhds (eventually_ne_zero_along_line hτ v hDetNe22).self_of_nhds
    (by simp [hOneLeZ2, dvd_of_hat_eq_zero]) q (d.mono fun s a => a F) (d.self_of_nhds _)
  have q0 : Q F 0 = 2 ^ g := by simp only [q, neg_zero, zero_smul, add_zero, levelTheta_zero_eq_nullValue]; field_simp
  have r : ∀ G, aeval (auxValues M τ c₀ (totalCost M τ c₀ 0 v) fun e => thetaAtIndex M τ e z / thetaAtIndex M τ c₁ z) (S G) = Q G 0 := fun G => by
    simp only [S, Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_X, MvPolynomial.aeval_rename]
    refine Finset.sum_congr rfl fun η _ => congrArg (fun x => _ * aeval x (G η)) (funext ?_)
    simp only [ξ, zero_smul, add_zero, levelTheta_zero_eq_nullValue]
    rintro (_ | ⟨i, c⟩)
    · rfl
    fin_cases i <;> rfl
  rw [q0] at this
  simp only [map_mul, map_sub, map_pow, r, MvPolynomial.aeval_C, map_inv₀, map_ofNat]
  refine mul_left_cancel₀ two_ne_zero (this.trans ?_)
  field_simp
end MixedShimura2.IsKeyConsistent
end
section
namespace MixedShimura2.IsKeyConsistent
open Matrix Complex Filter Topology Siegel2 Siegel2.GaloisActionOnDomainPoints Siegel2.uniformHeightOrSubspace
open Real (posLog)
variable {g M : ℕ}
theorem exists_matrix_bounded_by_power (h4 : 4 ∣ M) (h : 0 < M) : ∀ τ ∈ siegelProof g, ∀ (k : Type) [Field k] (φ : k →+* ℂ) (c₀ c₁ : LayeredIndex g M) z
    (u x : LayeredIndex g M → k) (v : AbsoluteValue k ℝ) (E : ℝ) (ζ : k), φ ζ = ex (1 / (8 * M ^ 2)) → thetaConstantAtLevel M τ c₀ ≠ 0 → thetaAtIndex M τ c₁ z ≠ 0 →
    (∀ c, φ (u c) = valueRatio M c₀ τ c ∧ φ (x c) = thetaAtIndex M τ c z / thetaAtIndex M τ c₁ z ∧ v (x c) ≤ 1 ∧ v (u c) ≤ E ∧ v (u c)⁻¹ ≤ E) →
    1 ≤ E → (∀ p q, v (p + q) ≤ E * max (v p) (v q)) → v 2⁻¹ ≤ E → ∃ A : Matrix (LayeredIndex g M) (LayeredIndex g M) k,
      (∀ b c, v (A b c) ≤ E ^ (g + g + 7 + 2 * Fintype.card (SymplecticIndex g → Fin 2))) ∧
      ∀ w b, totalCost M τ c₀ 0 w b = ∑ c, φ (A b c) * totalCost M τ c₁ z w c := by
  intro τ hτ k _ φ c₀ c₁ z u x v E ζ hζ z0 hOneLeZ2 hx h1 hA hEProp
  choose hu hx boxFinset bu bi using hx
  replace hEProp : AbsBoundedByPow v E 1 2⁻¹ := hEProp.trans (pow_one E).ge
  replace bu : ∀ e, AbsBoundedByPow v E 1 (u e) := fun e => (bu e).trans (pow_one E).ge
  replace bi : ∀ e, AbsBoundedByPow v E 1 (u e)⁻¹ := fun e => (bi e).trans (pow_one E).ge
  replace boxFinset : ∀ c, AbsBoundedByPow v E 0 (x c) := fun c => (boxFinset c).trans (pow_zero E).ge
  have hMNeZero3 : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.ne'
  have hZetaPow : ∀ n : ℕ, AbsBoundedByPow v E 0 (ζ ^ n) := fun n => by
    rw [AbsBoundedByPow, map_pow, (pow_eq_one_iff_of_nonneg (v.nonneg ζ) (n := 8 * M ^ 2) (by positivity)).1 (by
      rw [← map_pow, φ.injective (a₁ := ζ ^ _) (a₂ := 1) (by
        rw [map_pow, hζ, ex_pow, map_one]; exact (congrArg ex (by push_cast; field_simp)).trans (ex_intCast 1)), map_one]),
      one_pow, pow_zero]
  choose q cartanForm_map_one complement_mul_add using fun a b => weightLevelSet h4 h hτ (liftToIntegerVector a + liftToIntegerVector b + liftToIntegerVector c₀)
  choose n p H using fun a b => theta_addition_formula h4 h a b (q a b) c₀ (complement_mul_add a b)
  replace H := fun a b t => (Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _).trans
    (H a b τ hτ t z (thetaAtIndex M τ c₁ t) (thetaAtIndex M τ c₁ z))
  obtain ⟨y, hy⟩ : ∃ y : LayeredIndex g M → k, ∀ a, φ (y a) = 2 ^ g * thetaAtIndex M τ a (z + z) * thetaConstantAtLevel M τ c₀ ^ 3 / thetaAtIndex M τ c₁ z ^ 4 :=
    ⟨fun a => (u (q a c₀))⁻¹ * ∑ η, ζ ^ n a c₀ η * (x (p a c₀ η 2) * x (p a c₀ η 3)) * (x (p a c₀ η 0) * x (p a c₀ η 1)),
      fun a => by
        have := cartanForm_map_one a c₀
        simp only [map_mul, map_inv₀, map_sum, map_pow, hu, hx, hζ, H, sub_self, levelTheta_zero_eq_nullValue, valueRatio]
        field_simp⟩
  obtain ⟨n', p', D⟩ := theta_addition_formula2 (.trans ⟨2, rfl⟩ h4) h (a := liftToIntegerVector c₁) (b := liftToIntegerVector c₁) (c := liftToIntegerVector c₁) (d := -liftToIntegerVector c₁) (s := liftToIntegerVector c₁)
    (add_neg_cancel_right _ _)
  replace D := D τ hτ z z z (-z) (-z) (by ring)
  simp only [levelTheta_neg, add_neg_cancel, neg_zero, levelTheta_zero_eq_nullValue, ← neg_add, neg_neg] at D
  replace D : ∑ η, 2⁻¹ ^ (g + g) * ζ ^ n' η * u (p' η 0) * u (p' η 2) * u (p' η 3) * y (p' η 1) = 1 := φ.injective (by
    rw [map_one, ← div_self (mul_ne_zero (pow_ne_zero g two_ne_zero) (mul_ne_zero (mul_ne_zero (mul_ne_zero hOneLeZ2 hOneLeZ2) hOneLeZ2) hOneLeZ2)),
      map_sum, eq_comm, div_eq_iff (by simpa using hOneLeZ2), Finset.sum_mul]
    refine D.trans (Finset.sum_congr rfl fun η _ => ?_)
    simp only [map_mul, map_inv₀, map_pow, map_ofNat, hu, hy, hζ, valueRatio, inv_pow, pow_add]
    field_simp)
  have : Nonempty (LayeredIndex g M) := ⟨c₀⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a => v (y a)
  have hyaNe : y a ≠ 0 := fun e => by
    simp [fun b => v.nonpos_iff.1 ((ha b).trans (congrArg v e).le |>.trans v.map_zero.le)] at D
  have bi' : AbsBoundedByPow v E (1 * (g + g) + 3 + Fintype.card (SymplecticIndex g → Fin 2)) (y a)⁻¹ := by
    rw [← one_div, ← D, Finset.sum_div]
    simp only [mul_div_assoc]
    exact AbsBoundedByPow.sum2 h1 hA (fun η => (((((hEProp.pow _).mul (hZetaPow _)).mul (bu _)).mul (bu _)).mul (bu _)).mul (m := 0)
      ((map_div₀ v _ _).trans_le ((div_le_one_of_le₀ (ha _) (v.nonneg _)).trans (pow_zero E).ge))) _
  let L : LayeredIndex g M → LayeredIndex g M → k := fun b =>
    ratio_scalar_descends (fun η => ζ ^ n a b η * (x (p a b η 2) * x (p a b η 3))) (p a b · 0) (p a b · 1) x
  have bL : ∀ b c, AbsBoundedByPow v E (1 + Fintype.card (SymplecticIndex g → Fin 2)) (L b c) := fun b => AbsBoundedByPow.ratio_scalar_descends h1 hA (fun η => (hZetaPow _).mul ((boxFinset _).mul (boxFinset _))) boxFinset _ _
  refine ⟨of fun b c => (y a)⁻¹ * ((u (q a b))⁻¹ * L b c + -((u (q a c₀))⁻¹ * u b * L c₀ c)), fun b c =>
    AbsBoundedByPow.mono h1 (bi'.mul (AbsBoundedByPow.add h1 hA (AbsBoundedByPow.mono h1 ((bi _).mul (bL b c)) (by omega)) (((bi _).mul (bu b)).mul (bL c₀ c)).neg2))
      (by omega), fun w b => ?_⟩
  have hDetNe22 := (levelTheta_zero_eq_nullValue τ c₀).trans_ne z0
  have := deriv_relation_at_zero (κ := valueRatio M c₀ τ (q a b)) (κ' := valueRatio M c₀ τ (q a c₀)) (hasDerivAt_ratio_zero hτ w hDetNe22 b)
    (hasDerivAt_quadratic_sum _ (p a b · 0) (p a b · 1) (hasDerivAt_ratio_zero hτ w hOneLeZ2)) (hasDerivAt_quadratic_sum _ (p a c₀ · 0) (p a c₀ · 1) (hasDerivAt_ratio_zero hτ w hOneLeZ2)) (by
      filter_upwards [eventually_ne_zero_along_line hτ w hOneLeZ2, eventually_ne_zero_along_line hτ w hDetNe22] with s c d
      rw [H a b, H a c₀, add_sub_cancel_left, zero_add, valueRatio, valueRatio]
      rw [zero_add] at d
      field_simp)
  rw [H a c₀] at this
  simp only [zero_smul, add_zero, sub_self, levelTheta_zero_eq_nullValue, valueRatio] at this
  have hPhiNe := (map_ne_zero φ).2 hyaNe
  have e : 2 ^ g * (thetaAtIndex M τ a (z + z) * thetaConstantAtLevel M τ c₀ * thetaConstantAtLevel M τ (q a c₀) * thetaConstantAtLevel M τ c₀) / (thetaAtIndex M τ c₁ z ^ 2 * thetaAtIndex M τ c₁ z ^ 2) =
      φ (y a) * (thetaConstantAtLevel M τ (q a c₀) / thetaConstantAtLevel M τ c₀) := by rw [hy]; field_simp
  rw [e] at this
  simp only [L, of_apply, map_mul, map_add, map_neg, map_inv₀, map_ratioScalar, map_pow, hu, hx, hζ, mul_assoc, add_mul, neg_mul,
    ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_neg_distrib, valueRatio]
  rw [← (inv_mul_eq_iff_eq_mul₀ (div_ne_zero (cartanForm_map_one a c₀) z0)).2 this]
  have := cartanForm_map_one a b
  have := cartanForm_map_one a c₀
  field_simp
  ring
end MixedShimura2.IsKeyConsistent
end
section
namespace MixedShimura2.growthMultiplier
open Matrix Module Submodule
theorem gauss_lemma : ZilberPink3.H.KernelVectorOrRightInverse := by
  intro F _ k₀ ρ a α β _ _ Ω l hOmegaRank2 hCombinedRank2 hρ hRowCondition
  classical
  have hOmegaSpanFinrank : finrank F (span F (Set.range Ω)) = a := by
    have h := rank_eq_finrank_span_row (Matrix.of Ω)
    rw [hOmegaRank2] at h
    exact h.symm
  have hCombinedSpanFinrank : finrank F (span F (Set.range (Sum.elim Ω l))) = ρ := by
    have h := rank_eq_finrank_span_row (Matrix.of (Sum.elim Ω l))
    rw [hCombinedRank2] at h
    exact h.symm
  have hALeRho : a ≤ ρ := by
    rw [← hOmegaRank2]
    exact (Matrix.rank_le_card_width (Matrix.of Ω)).trans_eq (Fintype.card_fin ρ)
  obtain ⟨I₁, hI₁, -, hLeftSpan⟩ := exists_independent_extension (Sum.elim Ω l) (Set.range Sum.inl) 0
    (Fin.elim0 : Fin 0 → α ⊕ β) linearIndependent_empty_type a (by
      have h : Set.range (Sum.elim Ω l ∘ (Fin.elim0 : Fin 0 → α ⊕ β)) ∪ Sum.elim Ω l '' Set.range Sum.inl
          = Set.range Ω := by
        rw [Set.range_eq_empty, Set.empty_union, ← Set.range_comp, Sum.elim_comp_inl]
      rw [h, hOmegaSpanFinrank]
      omega)
  have hSelectedSpanEq : span F (Set.range (Sum.elim Ω l ∘ I₁)) = span F (Set.range Ω) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨b, hb⟩ := hLeftSpan j (Nat.zero_le _)
      exact subset_span ⟨b, by simp [← hb]⟩
    · rw [finrank_span_eq_card hI₁, Fintype.card_fin, hOmegaSpanFinrank]
      omega
  obtain ⟨I₂, hI₂, hRightExtension, hExtendedSpan⟩ := exists_independent_extension (Sum.elim Ω l) (Set.range Sum.inr) (0 + a) I₁ hI₁ (ρ - a) (by
      have hle : span F (Set.range (Sum.elim Ω l)) ≤
          span F (Set.range (Sum.elim Ω l ∘ I₁) ∪ Sum.elim Ω l '' Set.range Sum.inr) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        cases x with
        | inl b =>
          have hb : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
            rw [hSelectedSpanEq]
            exact subset_span ⟨b, rfl⟩
          exact span_mono Set.subset_union_left hb
        | inr b => exact subset_span (Or.inr ⟨Sum.inr b, ⟨b, rfl⟩, rfl⟩)
      have h := Submodule.finrank_mono hle
      rw [hCombinedSpanFinrank] at h
      omega)
  have hc : ρ = 0 + a + (ρ - a) := by omega
  obtain ⟨I, hI⟩ : ∃ I : Fin ρ → α ⊕ β, ∀ j, I j = I₂ (Fin.cast hc j) := ⟨fun j => I₂ (Fin.cast hc j), fun _ => rfl⟩
  have hcc : ∀ x : Fin (0 + a + (ρ - a)), Fin.cast hc (Fin.cast hc.symm x) = x := fun x => Fin.ext rfl
  have hpat : ∀ j : Fin ρ, ((I j).isLeft = true ↔ (j : ℕ) < a) := by
    intro j
    by_cases hj : (j : ℕ) < a
    · have h : Fin.cast hc j = Fin.castAdd (ρ - a) (⟨j, by omega⟩ : Fin (0 + a)) := Fin.ext rfl
      obtain ⟨b, hb⟩ := hLeftSpan ⟨j, by omega⟩ (Nat.zero_le _)
      rw [hI, h, hRightExtension, ← hb]
      simp [hj]
    · obtain ⟨b, hb⟩ := hExtendedSpan (Fin.cast hc j) (by simp; omega)
      rw [hI, ← hb]
      simp [hj]
  obtain ⟨M, hMDef⟩ : ∃ M : Matrix (Fin ρ) (Fin ρ) F, M = Matrix.of fun j => Sum.elim Ω l (I j) := ⟨_, rfl⟩
  have hMRow : ∀ j, M j = Sum.elim Ω l (I j) := by
    intro j
    rw [hMDef]
    rfl
  have hDetNeZero : M.det ≠ 0 := by
    have hind : LinearIndependent F (fun j => M j) := by
      have h : (fun j => M j) = (Sum.elim Ω l ∘ I₂) ∘ Fin.cast hc := by
        funext j
        simp [hMRow, hI]
      rw [h]
      exact hI₂.comp _ (fun x y hxy => by simpa using hxy)
    exact ((Matrix.isUnit_iff_isUnit_det _).mp ((Matrix.linearIndependent_rows_iff_isUnit).mp hind)).ne_zero
  have hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hDetNeZero
  rcases Nat.lt_or_ge a ρ with hlt | hControl4
  · left
    let a₀ : Fin ρ := ⟨a, hlt⟩
    have hInvMulVecSingle : M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = Pi.single a₀ 1 := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
    refine ⟨M⁻¹ *ᵥ Pi.single a₀ 1, ?_, ?_, ?_⟩
    · intro h0
      rw [h0, mulVec_zero] at hInvMulVecSingle
      have h := congrFun hInvMulVecSingle a₀
      simp at h
    · intro b
      have hmem : Ω b ∈ span F (Set.range (Sum.elim Ω l ∘ I₁)) := by
        rw [hSelectedSpanEq]
        exact subset_span ⟨b, rfl⟩
      refine Submodule.span_induction (p := fun w _ => w ⬝ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1) = 0) ?_ ?_ ?_ ?_ hmem
      · rintro _ ⟨j, rfl⟩
        have hj : (Sum.elim Ω l ∘ I₁) j = M (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) := by
          rw [hMRow, hI, hcc, hRightExtension]
          rfl
        rw [hj]
        show (M *ᵥ (M⁻¹ *ᵥ Pi.single a₀ 1)) (Fin.cast hc.symm (Fin.castAdd (ρ - a) j)) = 0
        rw [hInvMulVecSingle]
        apply Pi.single_eq_of_ne
        intro h
        have h' := congrArg Fin.val h
        simp [a₀] at h'
        have := j.2
        omega
      · simp
      · intro x y _ _ hx hy
        rw [add_dotProduct, hx, hy, add_zero]
      · intro c x _ hx
        rw [smul_dotProduct, hx, smul_zero]
    · intro b
      rw [dotProduct_mulVec, dotProduct_single, mul_one, vecMul_inv_cramer M hDetNeZero]
      have hUpdateRow2 : M.updateRow a₀ (l b) = Matrix.of fun j => Sum.elim Ω l (Function.update I a₀ (Sum.inr b) j) := by
        ext j c
        by_cases h : j = a₀
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, hMRow]
      rw [hUpdateRow2, hMDef]
      apply hRowCondition
      intro j
      refine ⟨?_, hpat j⟩
      by_cases h : j = a₀
      · subst h
        simp [a₀]
      · rw [Function.update_of_ne h]
        exact hpat j
  · right
    have hL : ∀ j, ∃ b, I j = Sum.inl b := by
      intro j
      have h := (hpat j).mpr (by omega)
      rcases hIj : I j with b | b
      · exact ⟨b, rfl⟩
      · rw [hIj] at h
        simp at h
    choose I' hI' using hL
    have hM' : Matrix.of (fun j => Ω (I' j)) = M := by
      ext j c
      rw [hMRow, hI']
      rfl
    refine ⟨M⁻¹, I', ?_, ?_⟩
    · rw [hM']
      exact mul_nonsing_inv _ hu
    · intro b j
      show (Ω b ᵥ* M⁻¹) j ∈ k₀
      rw [vecMul_inv_cramer M hDetNeZero]
      have hUpdateRow2 : M.updateRow j (Ω b) = Matrix.of fun j' => Sum.elim Ω l (Function.update I j (Sum.inl b) j') := by
        ext j' c
        by_cases h : j' = j
        · subst h
          simp
        · simp [Matrix.updateRow_apply, Function.update_apply, h, hMRow]
      rw [hUpdateRow2, hMDef]
      apply hRowCondition
      intro j'
      refine ⟨?_, hpat j'⟩
      have : (j' : ℕ) < a := by have := j'.2; omega
      simp only [this, iff_true]
      by_cases h : j' = j
      · subst h
        simp
      · rw [Function.update_of_ne h]
        exact (hpat j').mpr this
end MixedShimura2.growthMultiplier
end
namespace ZilberPink3.H
open Siegel2 MixedShimura2 MixedShimura2.Special2 MixedShimura2.IsKeyConsistent
open GrowthBounds (ScaleAtLeast65536 slotDegree Le)
theorem card_and_scale_le_tower {g M R : ℕ} (hR : ScaleAtLeast65536 R) (hg : g ≤ R) (hM : M ≤ R) : 80 ≤ slotDegree 3 R ∧ g ≤ slotDegree 3 R ∧ 8 * M ^ 2 ≤ slotDegree 3 R ∧
    Fintype.card (LayeredIndex g M) ≤ slotDegree 3 R ∧ Fintype.card (SymplecticIndex g → Fin 2) ≤ slotDegree 3 R ∧ 80 * slotDegree 3 R ≤ slotDegree 5 R :=
  have a : 80 ≤ slotDegree 3 R := le_trans (by norm_num) (hR.slotDegree 3)
  have i : Le 1 R (Fintype.card (SymplecticIndex g)) := (Le.pairSub hg).card_fin2.card_sum2 (Le.pairSub hg).card_fin2
  ⟨a, hg.trans (GrowthBounds.exponent_le_slotDegree 3 R), (Le.mul Le.discriminant_estimates_le_bound ((Le.pairSub hM).pow Le.discriminant_estimates_le_bound) : Le 3 R _) hR, i.card_fun3 (Le.pairSub hM).card_fin2 hR,
    i.card_fun3 (Le.card_fin2 Le.discriminant_estimates_le_bound) hR, (Nat.mul_le_mul_right _ a).trans ((GrowthBounds.square_le_bound (hR.slotDegree 3)).trans (GrowthBounds.tower_mono_height (a := 4) (by norm_num) R))⟩
theorem bounded_polys_statement_holds : ThetaNullRelationsExist := fun g M R h4 h hR hg hM Z c₀ => by
  obtain ⟨a1, a2, a3, hIterTwoPow, hMidBound3, hFinalBound10⟩ := card_and_scale_le_tower hR hg hM
  choose D s a using exists_bounded_transfer_polys h4 h (le_trans (by norm_num) a1) a2 a3 hIterTwoPow hMidBound3 Z c₀
  choose W t b using exists_bounded_logDeriv_poly h4 h (le_trans (by norm_num) a1) a2 a3 hIterTwoPow hMidBound3 Z c₀
  refine ⟨D, W, fun c => ⟨(t c).mono hFinalBound10, fun x y => (s c x y).mono (by omega)⟩, fun τ p q u => ?_⟩
  unfold ResidueBox.ThetaDerivativePolynomialIdentities thetaRatioDirectionalDeriv thetaDirectionalDerivLogDeriv
  rw [thetaFun_eq]
  exact fun c z v w => ⟨a c τ p q u z v 0 w, b c τ p q u z v w⟩
theorem exists_matrix_bounded_by_power : DerivativeCoefficientExpansion := fun g M R h4 h hR hg hM τ hτ k c₀ c₁ z u x v E hζ => by
  obtain ⟨a1, a2, -, -, hMidBound3, hFinalBound10⟩ := card_and_scale_le_tower hR hg hM
  unfold thetaRatioDirectionalDeriv
  rw [thetaFun_eq]
  exact fun p q U h2 y => (IsKeyConsistent.exists_matrix_bounded_by_power h4 h τ hτ k (algebraMap k ℂ) c₀ c₁ z u x v E ⟨_, hζ⟩ rfl p q y U.1 U.2 h2).imp fun A w =>
    ⟨fun b c => (w.1 b c).trans (pow_le_pow_right₀ U.1 (by omega)), w.2⟩
end ZilberPink3.H
