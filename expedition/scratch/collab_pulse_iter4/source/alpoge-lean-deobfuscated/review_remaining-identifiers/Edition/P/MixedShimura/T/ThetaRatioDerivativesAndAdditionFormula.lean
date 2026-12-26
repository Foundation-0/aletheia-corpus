/- Reading edition
Computes derivatives of theta ratios along lines, polynomial derivations and logarithmic
second derivatives, and uses a theta addition formula to express ratio derivatives
polynomially in auxiliary values.
-/

import P.MixedShimura.T.ThetaCharacteristicsAndRiemannRelation
set_option autoImplicit false

noncomputable section
namespace MixedShimura2.IsKeyConsistent
open Matrix Complex Filter Topology Siegel2 Siegel2.GaloisActionOnDomainPoints Siegel2.uniformHeightOrSubspace
open MvPolynomial (aeval X C)
open Real (posLog)
variable {g M : ℕ}

section
variable {R S H κ : Type} [CommRing R] [CommRing S] [Fintype H] [DecidableEq κ]
def ratio_scalar_descends (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) : R :=
  ∑ η, w η * ((if i η = b then y (j η) else 0) + if j η = b then y (i η) else 0)
theorem map_ratioScalar {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F) (w : H → R) (i j : H → κ) (y : κ → R) (b : κ) :
    f (ratio_scalar_descends w i j y b) = ratio_scalar_descends (fun η => f (w η)) i j (fun e => f (y e)) b := by simp [ratio_scalar_descends, apply_ite f]
theorem hasDerivAt_quadratic_sum [Fintype κ] (w : H → ℂ) (i j : H → κ) {Y : ℂ → κ → ℂ} {ω : κ → ℂ} {s : ℂ} (h : ∀ e, HasDerivAt (Y · e) (ω e) s) :
    HasDerivAt (fun t => ∑ η, w η * (Y t (i η) * Y t (j η))) (∑ b, ratio_scalar_descends w i j (Y s) b * ω b) s := by
  refine (HasDerivAt.fun_sum fun η _ => ((h (i η)).fun_mul (h (j η))).const_mul (w η)).congr_deriv (Eq.symm ?_)
  simp only [ratio_scalar_descends, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun η _ => ?_
  simp [mul_assoc, ← Finset.mul_sum, add_mul, Finset.sum_add_distrib, mul_comm (ω (i η))]
end
theorem deriv_relation_at_zero {R P Q : ℂ → ℂ} {κ κ' R' P' Q' : ℂ} (hR : HasDerivAt R R' 0) (hP : HasDerivAt P P' 0) (hQ : HasDerivAt Q Q' 0)
    (e : ∀ᶠ s in 𝓝 0, κ' * P s = κ * (R s * Q s)) : κ * (R' * Q 0 + R 0 * Q') = κ' * P' :=
  (((hR.fun_mul hQ).const_mul κ).congr_of_eventuallyEq e).unique (hP.const_mul κ')
theorem hasDerivAt_aeval_derivation2 {σ : Type} (D : σ → MvPolynomial σ ℚ) {x : ℂ → σ → ℂ} {s : ℂ} (h : ∀ j, HasDerivAt (x · j) (aeval (x s) (D j)) s)
    (F : MvPolynomial σ ℚ) : HasDerivAt (fun t => aeval (x t) F) (aeval (x s) (MvPolynomial.mkDerivation ℚ D F)) s := by
  induction F using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s _
  | add p q a b => simpa using a.fun_add b
  | mul_X p j a => simpa [MvPolynomial.mkDerivation_X, add_comm, mul_comm] using a.fun_mul (h j)
theorem hLog2_2 {f b Q ThetaSiegelLemma : ℂ → ℂ} {κ derivZero : ℂ} (hf : Differentiable ℂ f) (hb : Differentiable ℂ b) (hAtZero3 : f 0 ≠ 0) (exists_injective_family_of_distinct_fibers : b 0 ≠ 0)
    (hKappaNe5 : κ ≠ 0) (e : Q = fun s => κ * (f s * f (-s)) / b s ^ 2) (h1 : ∀ᶠ s in 𝓝 0, HasDerivAt Q (ThetaSiegelLemma s) s) (h2 : HasDerivAt ThetaSiegelLemma derivZero 0) :
    2 * (deriv (logDeriv f) 0 - deriv (logDeriv b) 0) = (derivZero * Q 0 - ThetaSiegelLemma 0 * ThetaSiegelLemma 0) / Q 0 ^ 2 := by
  have L : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → f 0 ≠ 0 → HasDerivAt (logDeriv f) (deriv (logDeriv f) 0) 0 := fun h h0 =>
    ((h.analyticAt 0).deriv.differentiableAt.div (h 0) h0).hasDerivAt
  have a := ((L hf hAtZero3).fun_sub ((L hf hAtZero3).comp_of_eq 0 (hasDerivAt_neg 0) neg_zero.symm)).fun_sub ((L hb exists_injective_family_of_distinct_fibers).const_mul 2)
  refine Eq.trans (by ring) ((a.congr_of_eventuallyEq ?_).unique (h2.fun_div h1.self_of_nhds (by simp [e, hAtZero3, exists_injective_family_of_distinct_fibers, hKappaNe5])))
  filter_upwards [h1, hf.continuous.continuousAt.eventually_ne hAtZero3, hb.continuous.continuousAt.eventually_ne exists_injective_family_of_distinct_fibers,
    (hf.continuous.comp continuous_neg).continuousAt.eventually_ne (show (f ∘ Neg.neg) 0 ≠ 0 by simpa using hAtZero3)] with s hs u v w
  subst e
  rw [hs.unique ((((hf s).hasDerivAt.fun_mul ((hf (-s)).hasDerivAt.comp s (hasDerivAt_neg s))).const_mul κ).fun_div
    ((hb s).hasDerivAt.fun_pow 2) (pow_ne_zero 2 v))]
  simp only [logDeriv_apply, Function.comp] at w ⊢
  field_simp
  ring

abbrev thetaAtIndex (M : ℕ) (τ : CoordinateFamily g) (c : LayeredIndex g M) : (Fin g → ℂ) → ℂ := thetaWithCharacteristic2 M τ (liftToIntegerVector c)
def totalCost (M : ℕ) (τ : CoordinateFamily g) (c₁ : LayeredIndex g M) (z v : Fin g → ℂ) (c : LayeredIndex g M) : ℂ :=
  deriv (fun s : ℂ => thetaAtIndex M τ c (z + s • v) / thetaAtIndex M τ c₁ (z + s • v)) 0
def auxValues (M : ℕ) (τ : CoordinateFamily g) (c₀ : LayeredIndex g M) (p q : LayeredIndex g M → ℂ) : Option (Fin 4 × LayeredIndex g M) → ℂ :=
  fun o => o.elim (ex (1 / (8 * M ^ 2))) fun i => ![valueRatio M c₀ τ, fun c => (valueRatio M c₀ τ c)⁻¹, p, q] i.1 i.2
section
variable {τ : CoordinateFamily g} (h : τ ∈ siegelProof g) {c₁ : LayeredIndex g M} {z : Fin g → ℂ} (v : Fin g → ℂ)
include h
theorem hasDerivAt_theta_ratio {s : ℂ} (h0 : thetaAtIndex M τ c₁ (z + s • v) ≠ 0) (e : LayeredIndex g M) :
    HasDerivAt (fun s : ℂ => thetaAtIndex M τ e (z + s • v) / thetaAtIndex M τ c₁ (z + s • v)) (totalCost M τ c₁ (z + s • v) v e) s := by
  refine ((differentiable_thetaChar_line h _ z v s).fun_div (differentiable_thetaChar_line h _ z v s) h0).hasDerivAt.congr_deriv (Eq.symm ?_)
  simp only [totalCost, add_assoc, ← add_smul]
  exact (deriv_comp_const_add (fun s : ℂ => thetaAtIndex M τ e (z + s • v) / thetaAtIndex M τ c₁ (z + s • v)) s 0).trans (by rw [add_zero]; rfl)
theorem hasDerivAt_ratio_zero (h0 : thetaAtIndex M τ c₁ z ≠ 0) (e : LayeredIndex g M) :
    HasDerivAt (fun s : ℂ => thetaAtIndex M τ e (z + s • v) / thetaAtIndex M τ c₁ (z + s • v)) (totalCost M τ c₁ z v e) 0 := by
  simpa only [zero_smul, add_zero] using hasDerivAt_theta_ratio h v (s := 0) (z := z) (by rwa [zero_smul, add_zero]) e
theorem eventually_ne_zero_along_line (h0 : thetaAtIndex M τ c₁ z ≠ 0) : ∀ᶠ s in 𝓝 (0 : ℂ), thetaAtIndex M τ c₁ (z + s • v) ≠ 0 :=
  (differentiable_thetaChar_line h _ z v).continuous.continuousAt.eventually_ne (by rwa [zero_smul, add_zero])
end

theorem addition_formula_levelTheta (h2 : 2 ∣ M) (h : 0 < M) (a b c d : LayeredIndex g M) (e : ∀ i, 2 ∣ (liftToIntegerVector a + liftToIntegerVector b + liftToIntegerVector d) i + liftToIntegerVector c i) :
    ∃ (n : (SymplecticIndex g → Fin 2) → ℕ) (p : (SymplecticIndex g → Fin 2) → Fin 4 → LayeredIndex g M), ∀ τ ∈ siegelProof g, ∀ z w,
      2 ^ g * (thetaAtIndex M τ a (z + w) * thetaAtIndex M τ b (z - w) * thetaConstantAtLevel M τ c * thetaConstantAtLevel M τ d) = ∑ η, ex (1 / (8 * M ^ 2)) ^ n η *
        (thetaAtIndex M τ (p η 0) z * thetaAtIndex M τ (p η 1) z * thetaAtIndex M τ (p η 2) w * thetaAtIndex M τ (p η 3) w) := by
  choose s hs using e
  obtain ⟨n, p, H⟩ := theta_addition_formula2 h2 h (a := liftToIntegerVector a) (b := liftToIntegerVector b) (c := liftToIntegerVector c) (d := liftToIntegerVector d) (s := s) (funext fun i => by
    have := hs i; simp only [Pi.add_apply] at this ⊢; omega)
  refine ⟨n, p, fun τ hτ z w => ?_⟩
  have := H τ hτ (z + w) (z - w) 0 0 (-z) (by ring)
  rwa [levelTheta_zero_eq_nullValue, levelTheta_zero_eq_nullValue, zero_add, neg_neg, add_neg_cancel_comm, show -(z - w + -z) = w by ring] at this
theorem theta_addition_formula (h4 : 4 ∣ M) (h : 0 < M) (a b c d : LayeredIndex g M) (e : ∀ i, 2 ∣ (liftToIntegerVector a + liftToIntegerVector b + liftToIntegerVector d) i + liftToIntegerVector c i) :
    ∃ (n : (SymplecticIndex g → Fin 2) → ℕ) (p : (SymplecticIndex g → Fin 2) → Fin 4 → LayeredIndex g M), ∀ τ ∈ siegelProof g, ∀ z w A B,
      ∑ η, ex (1 / (8 * M ^ 2)) ^ n η * (thetaAtIndex M τ (p η 0) z / A * (thetaAtIndex M τ (p η 1) z / A)) *
        (thetaAtIndex M τ (p η 2) w / B * (thetaAtIndex M τ (p η 3) w / B)) =
      2 ^ g * (thetaAtIndex M τ a (z + w) * thetaAtIndex M τ b (z - w) * thetaConstantAtLevel M τ c * thetaConstantAtLevel M τ d) / (A ^ 2 * B ^ 2) :=
  (addition_formula_levelTheta (.trans ⟨2, rfl⟩ h4) h a b c d e).imp fun n => .imp fun p H τ hτ z w A B => by
    rw [H τ hτ, Finset.sum_div]; exact Finset.sum_congr rfl fun η _ => by ring
theorem two_dvd_sum_of_doubled_entries (a b : LayeredIndex g M) (i : SymplecticIndex g) : 2 ∣ (liftToIntegerVector a + liftToIntegerVector a + liftToIntegerVector b) i + liftToIntegerVector b i := by simp only [Pi.add_apply]; omega

theorem bounded_pairing_numerators_of_inputs (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (LayeredIndex g M)) (c₀ c₁ : LayeredIndex g M) :
    ∃ 𝒟 : LayeredIndex g M → LayeredIndex g M → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ, ∀ τ ∈ siegelProof g, {c | thetaConstantAtLevel M τ c = 0} = Z → c₀ ∉ Z →
      ∀ z v y, thetaAtIndex M τ c₁ z ≠ 0 → ∀ c, totalCost M τ c₁ z v c =
        ∑ b, aeval (auxValues M τ c₀ y fun e => thetaAtIndex M τ e z / thetaAtIndex M τ c₁ z) (𝒟 c b) * totalCost M τ c₀ 0 v b := by
  by_cases! hDataZ : ∀ τ ∈ siegelProof g, {c | thetaConstantAtLevel M τ c = 0} ≠ Z
  · exact ⟨0, fun τ a b => (hDataZ τ a b).elim⟩
  obtain ⟨τ₀, h₀, rfl⟩ := hDataZ
  choose q cartanForm_map_one complement_mul_add using fun c => weightLevelSet h4 h h₀ (liftToIntegerVector c + liftToIntegerVector c₁ + liftToIntegerVector c₀)
  choose n p H using fun c => theta_addition_formula h4 h c c₁ (q c) c₀ (complement_mul_add c)
  obtain ⟨n', p', H'⟩ := theta_addition_formula h4 h c₁ c₁ c₀ c₀ (two_dvd_sum_of_doubled_entries _ _)
  let L : _ → _ → LayeredIndex g M → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ := fun (n : (SymplecticIndex g → Fin 2) → ℕ) (p : _ → Fin 4 → LayeredIndex g M) =>
    ratio_scalar_descends (fun η => X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1)))) (p · 2) (p · 3) fun e => X (some (0, e))
  refine ⟨fun c b => C (2 ^ g)⁻¹ * (X (some (1, q c)) * L (n c) (p c) b - X (some (3, c)) * L n' p' b),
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

theorem bounded_transform_numerators_of_inputs (h4 : 4 ∣ M) (h : 0 < M) (Z : Set (LayeredIndex g M)) (c₀ c₁ : LayeredIndex g M) :
    ∃ W : MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ, ∀ τ ∈ siegelProof g, {c | thetaConstantAtLevel M τ c = 0} = Z → c₀ ∉ Z → ∀ z v, thetaAtIndex M τ c₁ z ≠ 0 →
      deriv (logDeriv fun s : ℂ => thetaAtIndex M τ c₁ (z + s • v)) 0 - deriv (logDeriv fun s : ℂ => thetaAtIndex M τ c₀ (0 + s • v)) 0 =
        aeval (auxValues M τ c₀ (totalCost M τ c₀ 0 v) fun e => thetaAtIndex M τ e z / thetaAtIndex M τ c₁ z) W := by
  obtain ⟨𝒟, hD⟩ := bounded_pairing_numerators_of_inputs h4 h Z c₀ c₀
  obtain ⟨n, p, H⟩ := theta_addition_formula h4 h c₁ c₁ c₀ c₀ (two_dvd_sum_of_doubled_entries _ _)
  let D : Option (Fin 4 × LayeredIndex g M) → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ := fun o =>
    o.elim 0 fun i => ![0, 0, 0, ∑ b, 𝒟 i.2 b * X (some (2, b))] i.1
  let δ := MvPolynomial.mkDerivation ℚ D
  let F : _ → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ := fun η => X (some (3, p η 2)) * X (some (3, p η 3))
  let ρ : Option (Fin 4 × LayeredIndex g M) → Option (Fin 4 × LayeredIndex g M) := Option.map (Prod.map ![0, 1, 2, 0] id)
  let S : (_ → _) → MvPolynomial (Option (Fin 4 × LayeredIndex g M)) ℚ := fun G =>
    ∑ η, X none ^ n η * (X (some (3, p η 0)) * X (some (3, p η 1))) * MvPolynomial.rename ρ (G η)
  refine ⟨C (2 * (2 ^ g) ^ 2)⁻¹ * (S (fun η => δ (δ (F η))) * 2 ^ g - S (fun η => δ (F η)) * S fun η => δ (F η)),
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
