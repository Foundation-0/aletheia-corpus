import ZilberPink.Siegel.HeightBound.Branches.Basic
import ZilberPink.Siegel.IdealDenominators.ThetaDecay
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.R
open Matrix Complex Filter Topology
open SiegelZilberPink.AxSchanuelOnArc (SymmetricCoordinateSpace sym upperTriangleCoords HS Tot Fib IsCov UpperHalfPlaneSet₃ actF actV SiegelComplexStructureOfCoords)
open SiegelZilberPink.ScaleAuxiliaryFunction (IC AZ IntegralClosureRat K0 val intPolyEval Model HasPolyHouseBound PS)
variable {g M m n : ℕ}

theorem exists_exponent_le_add_pow₂ (m c : ℕ) (C : ℝ) : ∃ e : ℕ, ∀ (X Y d : ℕ) (Z : ℝ), 2 ≤ X → X ≤ Y → 0 ≤ Z → d ≤ X ^ m →
    (d + (X + 2 * (X * Z)) + 2) ^ c ≤ (Y + Z) ^ e ∧ C * ((d + 1) * (X + 2 * (X * Z)) + 1) ≤ (Y + Z) ^ e := by
  obtain ⟨k, hk⟩ := exists_nat_ge C
  refine ⟨(1 * m + 5 + 1 + 1 + 1) * c + (k + (1 * m + 0 + 1 + 5 + 0 + 1)), fun X Y d Z h1 h2 h3 h4 => ?_⟩
  have a1 : (2 : ℝ) ≤ X := by exact_mod_cast h1
  have a2 : (X : ℝ) ≤ Y := by exact_mod_cast h2
  have hW : (2 : ℝ) ≤ Y + Z := by linarith
  have b1 : (X : ℝ) ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b2 : Z ≤ (Y + Z) ^ 1 := by rw [pow_one]; linarith
  have b3 : (2 : ℝ) ≤ (Y + Z) ^ 1 := by rwa [pow_one]
  have b4 : (d : ℝ) ≤ (Y + Z) ^ (1 * m) := le_trans (by exact_mod_cast h4) (ThetaGaloisAction.pow_le_pow_mul_of_le_pow (by positivity) b1 m)
  have b5 : X + 2 * (X * Z) ≤ (Y + Z) ^ 5 := ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW b1 (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW (by positivity) b3 (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW h3 b1 b2))
  have b6 : (1 : ℝ) ≤ (Y + Z) ^ 0 := by simp
  exact ⟨ThetaGaloisAction.le_pow_of_le_pow_of_le hW (ThetaGaloisAction.pow_le_pow_mul_of_le_pow (by positivity) (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW b4 b5) b3) c) (Nat.le_add_right _ _),
    ThetaGaloisAction.le_pow_of_le_pow_of_le hW (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW (by positivity) (hk.trans (ThetaGaloisAction.natCast_le_pow_of_two_le₄ hW k))
      (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW (ThetaGaloisAction.mul_le_pow_add_of_le_pow hW (by positivity) (ThetaGaloisAction.add_le_pow_add_succ_of_le_pow hW b4 b6) b5) b6)) (Nat.le_add_left _ _)⟩
theorem deg_le {σ L F : Type} [Field L] [CharZero L] [Field F] {S : Fin m → F} {X Z N : ℕ} {T : σ → L} {ξ : Fin m → L}
    {ev : IntegralClosureRat T →+* F} (Mo : Model S X Z T ξ ev N) (i : Fin m) : ScaleAuxiliaryFunction.deg T (N * ξ i) ≤ X := by
  have := Mo.basis.isAlgebraic_field
  have := (Set.finite_range ξ).to_subtype
  have := IntermediateField.finiteDimensional_adjoin (K := K0 T) (S := Set.range ξ) fun x _ =>
    Algebra.IsIntegral.isIntegral x
  let a : IntermediateField.adjoin (K0 T) (Set.range ξ) :=
    ⟨N * ξ i, mul_mem (natCast_mem _ N) (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩)⟩
  have h := (minpoly.natDegree_le (A := K0 T) a).trans Mo.rank
  rwa [IntermediateField.minpoly_eq] at h
theorem root_val {σ L : Type} [Field L] {T : σ → L} (φ : IntegralClosureRat T →+* ℂ) {a : L} (h : a ∈ IntegralClosureRat T)
    {P : Polynomial (MvPolynomial σ ℤ)} (e : P.eval₂ (intPolyEval T) a = 0) :
    P.eval₂ (MvPolynomial.aeval fun i => val φ (T i) : MvPolynomial σ ℤ →ₐ[ℤ] ℂ).toRingHom (val φ a) = 0 := by
  have h1 := congrArg (val φ) e
  have h2 : ∀ f, intPolyEval T f ∈ IntegralClosureRat T := ScaleAuxiliaryFunction.aeval_mem (IntegralClosureRat T) (ScaleAuxiliaryFunction.apply_mem_integralClosureRat T)
  rw [Polynomial.eval₂_eq_sum_range, ScaleAuxiliaryFunction.val_sum φ _ fun k _ => mul_mem (h2 _) (pow_mem h k), ScaleAuxiliaryFunction.val_zero] at h1
  rw [Polynomial.eval₂_eq_sum_range, ← h1]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [ScaleAuxiliaryFunction.val_mul φ (h2 _) (pow_mem h k), ScaleAuxiliaryFunction.jZ_eq_aeval, ScaleAuxiliaryFunction.val_pow φ h, ScaleAuxiliaryFunction.val_aeval φ (ScaleAuxiliaryFunction.apply_mem_integralClosureRat T)]; rfl

theorem ari (l2 : L2) (p1 : ScaleAuxiliaryFunction.P1) (h3 : ScaleAuxiliaryFunction.H3) (g4 : MumfordTateComplexityBound.G4) (g5 : MumfordTateComplexityBound.G5) : ArithmeticSizeEstimate := by
  rintro g M m n ⟨-, ⟨𝒯, ⟨hM, -, c, c', η, c1, c2, -, red, -, Bs⟩, -⟩, -, ce, est⟩
  obtain ⟨C, hC⟩ := g5 g M c' 𝒯 Bs c1
  obtain ⟨e, he⟩ := exists_exponent_le_add_pow₂ m ce C
  refine ⟨e, fun L _ _ _ I c₀ S X Z T ξ ev N Y J 𝒮 Γ ρ Mo hX hY Cv W hW p hp ⟨q, a, q0, q1, ha⟩ => ?_⟩
  obtain ⟨⟨hτ, -, h0, -, hz, hr⟩, φ, f1, f2⟩ := Cv.pts p hp
  have hT : ∀ i, val φ (T i) = (a (finSuccEquiv n i) : ℂ) / q := fun i => by
    rw [← (ha _).2, f1, optionCoord_finSuccEquiv]
  have hv : ∀ i, val φ (N * ξ i) = N * p.2.2 i := fun i => by
    rw [ScaleAuxiliaryFunction.val_mul φ (natCast_mem _ N) (mem_ratIntegralClosure_of_natCast_mul_mem Mo.pos (Mo.hs i).1), ScaleAuxiliaryFunction.val_natCast, f2]
  have hi : ∀ i, IsIntegral ℤ ((q : ℂ) ^ X * (N * p.2.2 i)) ∧ (minpoly ℚ ((q : ℂ) ^ X * (N * p.2.2 i))).natDegree ≤ X :=
    fun i => by
      obtain ⟨P, a1, a2, a3, a4⟩ := h3 _ L T Mo.basis _ (Mo.hs i).1
      have a5 := root_val φ (Mo.hs i).aq (P := P) (by
        rw [← Polynomial.eval_map, a3, Polynomial.eval_map_algebraMap, minpoly.aeval])
      simp only [hT, hv] at a5
      have := ThetaGaloisAction.scale_int a1 q0 (fun k => a2 ▸ (p1 _ _ _ _ (a4 _ _ (one_le_pow₀ one_le_two) (Mo.hs i) k)).1) _ a5
      exact ⟨this.1, this.2.trans (a2 ▸ deg_le Mo i)⟩
  obtain ⟨k, k1, k2, k3⟩ := ThetaGaloisAction.small_field _ (fun i => ⟨(hi i).1.tower_top, (hi i).2⟩) Finset.univ
  have s0 : (q : ℂ) ^ X * N ≠ 0 := mul_ne_zero (pow_ne_zero _ (by exact_mod_cast q0.ne')) (by exact_mod_cast Mo.pos.ne')
  have k4 : ∀ i, p.2.2 i ∈ k := fun i => by
    have := mul_mem (inv_mem (mul_mem (pow_mem (natCast_mem k q) X) (natCast_mem k N))) (k3 i (Finset.mem_univ i))
    rwa [← mul_assoc (_ ^ X), inv_mul_cancel_left₀ s0] at this
  have hin : MumfordTateComplexityBound.ThetaPointInField M k (t1 p.2) := ⟨hτ, k1, hz ▸ k4 _, fun c₁ c => by
    have := div_mem (k4 (I.u c)) (k4 (I.u c₁))
    rwa [(hr c).1, (hr c₁).1, ratio, ratio, div_div_div_cancel_right₀ h0] at this⟩
  have hq : (1 : ℝ) ≤ q := by exact_mod_cast q0
  have ho : MumfordTateComplexityBound.House M k (t1 p.2) (X + 2 * (X * W)) := by
    refine ⟨by positivity, (q : ℂ) ^ X * N / thetaNull₂ M (t1 p.2) c₀, div_ne_zero s0 h0, fun c => ?_⟩
    rw [div_mul_eq_mul_div, mul_div_assoc, ← ratio, ← (hr c).1, mul_assoc]
    refine ⟨k3 _ (Finset.mem_univ _), (hi _).1, fun σ => ?_⟩
    have sv : ∀ x ∈ IntegralClosureRat T, val ((σ : ℂ →+* ℂ).comp φ) x = σ (val φ x) := fun x hx => by
      rw [ScaleAuxiliaryFunction.val_of _ hx, ScaleAuxiliaryFunction.val_of _ hx]; rfl
    have b1 := (Mo.hs (I.u c)).2 ((σ : ℂ →+* ℂ).comp φ) _ (Real.one_le_exp hW) fun i => by
      rw [sv _ (ScaleAuxiliaryFunction.apply_mem_integralClosureRat T i), hT, map_div₀, map_intCast, map_natCast, norm_div, norm_intCast, norm_natCast]
      exact (div_le_self (abs_nonneg _) hq).trans (ha _).1
    rw [sv _ (Mo.hs _).aq, hv] at b1
    have b2 : (2 : ℝ) ^ X ≤ Real.exp X := by
      rw [← mul_one (X : ℝ), Real.exp_nat_mul]
      exact pow_le_pow_left₀ two_pos.le (by linarith [Real.add_one_le_exp 1]) X
    rw [map_mul, map_pow, map_natCast, norm_mul, norm_pow, norm_natCast, two_mul, ← add_assoc, Real.exp_add,
      Real.exp_add, Real.exp_nat_mul, mul_comm]
    exact mul_le_mul (b1.trans (by gcongr)) (by gcongr) (by positivity) (by positivity)
  obtain ⟨n1, n2⟩ := he X Y _ W hX hY hW (by simpa using k2)
  obtain ⟨N', ⟨𝔥, d1, d2⟩, d3⟩ := est _ k _ hin ho
  obtain ⟨γ, hγ⟩ := red _ hτ
  obtain ⟨i1, i2⟩ := (g4 g γ _).2 M c' 𝒯 k Bs hM hin
  refine ⟨⟨𝔥, N', d1, d2, d3.trans n1⟩, γ, fun i j => ?_⟩
  rw [SiegelComplexStructureOfCoords, show sym (actV γ (prV false p.2.1)) = _ from sym_coord_of_isSymm (ThetaGaloisAction.complexStructure_act_int l2 γ hτ).1.1]
  exact ((hC _ k _ (ThetaDecayReducedBound.red_mono hγ c2 c1.le) i1 (i2 _ ho) i j).trans n2).trans (by linarith [Real.add_one_le_exp ((Y + W) ^ e)])

end SiegelZilberPink.SiegelHeightBound.R
