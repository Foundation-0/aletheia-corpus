import ZilberPink.Siegel.HeightBound.EquationStatements
import ZilberPink.Siegel.AuxiliaryFunction.Steps.Part05

set_option autoImplicit false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
open SiegelZilberPink.ScaleAuxiliaryFunction MvPolynomial Filter Topology

theorem ps_prod {σ ι : Type} (s : Finset ι) {f : ι → MvPolynomial σ ℤ} {D : ℕ} {B : ℝ} (h : ∀ i, PS (f i) D B) :
    PS (∏ i ∈ s, f i) (s.card * D) (B ^ s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PS.one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, add_mul, one_mul, add_comm, pow_succ']
    exact (h a).mul ih

def intPolyToOptionComplexPoly (n : ℕ) : MvPolynomial (Fin (n + 1)) ℤ →+* MvPolynomial (Option (Fin n)) ℂ :=
  (MvPolynomial.map (Int.castRingHom ℂ)).comp (rename (finSuccEquiv n)).toRingHom
theorem intPolyToOptionComplexPoly_injective (n : ℕ) : Function.Injective (intPolyToOptionComplexPoly n) :=
  (map_injective _ Int.cast_injective).comp (rename_injective _ (finSuccEquiv n).injective)
theorem eval_intPolyToOptionComplexPoly {n : ℕ} (t : Fin (n + 1) → ℂ) : (eval (cw t)).comp (intPolyToOptionComplexPoly n) = intPolyEval t :=
  ringHom_ext' (RingHom.ext_int _ _) fun i => by simp [intPolyToOptionComplexPoly, cw]

theorem eqs (p3 : ScaleAuxiliaryFunction.P3) (h3 : ScaleAuxiliaryFunction.H3) (disc : ScaleAuxiliaryFunction.DiscriminantAsResultant) : MinimalPolynomialEquations := by
  intro n q
  refine ⟨q + 4, ?_⟩
  intro L _ _ _ T hT κ _ b N e Y hq hY h
  classical
  have := hT.isAlgebraic_field
  have one : (1 : ℝ) ≤ 2 ^ Y := one_le_pow₀ one_le_two
  let s : κ → MvPolynomial (Fin (n + 1)) ℤ := fun k => (N k : MvPolynomial (Fin (n + 1)) ℤ) * X 0 ^ e k
  have js : ∀ {F : Type} [Field F] (t : Fin (n + 1) → F) k, intPolyEval t (s k) = N k * t 0 ^ e k := fun t k => by simp [s]
  have s0 : ∀ k, s k ≠ 0 := fun k => mul_ne_zero (Nat.cast_ne_zero.2 (h k).1.ne') (pow_ne_zero _ (X_ne_zero _))
  have sK : ∀ k, (N k * T 0 ^ e k : L) ∈ K0 T := fun k => mul_mem (natCast_mem _ _) (pow_mem (T_K0 T 0) _)
  set u : κ → L := fun k => N k * T 0 ^ e k * b k with hu
  have du : ∀ k, ScaleAuxiliaryFunction.deg T (u k) ≤ Y := fun k => by
    refine le_trans ?_ (h k).2.2
    unfold ScaleAuxiliaryFunction.deg
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := K0 T) (b k))
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _),
      ← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    exact IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_simple_le_iff.2
      (mul_mem ((IntermediateField.adjoin (K0 T) {b k}).algebraMap_mem ⟨_, sK k⟩)
         (IntermediateField.mem_adjoin_simple_self _ _)))
  choose p pm pd pe _ using fun k => h3 _ L T hT (u k) (h k).2.1.1
  choose Δ Δ0 Δs Δb Δe using fun k => (disc _ L T hT (u k) Y _ one (h k).2.1).2
  obtain ⟨a₀, J, eJ, hJ⟩ := (p3 _ (∏ k, Δ k) 0 0 0).2.2 (Finset.prod_ne_zero_iff.2 fun k _ => Δ0 k)
  have J0 : J ≠ 0 := fun h => hJ (h ▸ dvd_zero _)
  have ΔJ : ∀ k, Δ k ∣ X 0 ^ a₀ * J := fun k => eJ ▸ Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
  let a := a₀ + ∑ k, e k * (Y + 1)
  have ea : ∀ k, e k * (Y + 1) + a₀ ≤ a := fun k => by
    have := Finset.single_le_sum (f := fun k => e k * (Y + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    omega
  have sd : ∀ k, intPolyToOptionComplexPoly n (s k) ∣ intPolyToOptionComplexPoly n (X 0) ^ e k := fun k => by
    have : IsUnit (intPolyToOptionComplexPoly n (N k)) := by
      rw [map_natCast, ← map_natCast (C : ℂ →+* _)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 (h k).1.ne')).map _
    simp only [s]
    rw [map_mul, map_pow, this.mul_left_dvd]
  have big : ∀ k i, i ≤ Y + 1 → intPolyToOptionComplexPoly n (s k) ^ i * intPolyToOptionComplexPoly n (Δ k) ∣ intPolyToOptionComplexPoly n (X 0 * J) ^ (a + 1) := fun k i hi => by
    refine (mul_dvd_mul (pow_dvd_pow_of_dvd (sd k) i) (map_dvd _ (ΔJ k))).trans ?_
    rw [map_mul, map_mul, map_pow, ← pow_mul, ← mul_assoc, ← pow_add, mul_pow]
    refine mul_dvd_mul (pow_dvd_pow _ ?_) (dvd_pow_self _ (by omega))
    have := Nat.mul_le_mul_left (e k) hi
    have := ea k
    omega
  have fs : ∀ k, intPolyToOptionComplexPoly n (s k) ≠ 0 := fun k => (map_ne_zero_iff _ (intPolyToOptionComplexPoly_injective n)).2 (s0 k)
  have nd : ∀ k, (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X).natDegree = 1 := fun k =>
    Polynomial.natDegree_C_mul_X _ (fs k)
  let jA : MvPolynomial (Fin (n + 1)) ℤ →+* IntegralClosureRat T := (intPolyEval T).codRestrict _ (aeval_mem _ (apply_mem_integralClosureRat T))
  have ev : ∀ k (x : IntegralClosureRat T), ((((p k).map jA).eval x : IntegralClosureRat T) : L) = Polynomial.aeval (x : L) (minpoly (K0 T) (u k)) ∧
      (((Polynomial.derivative ((p k).map jA)).eval x : IntegralClosureRat T) : L) =
        Polynomial.aeval (x : L) (Polynomial.derivative (minpoly (K0 T) (u k))) := fun k x => by
    rw [← Polynomial.eval_map_algebraMap, ← Polynomial.eval_map_algebraMap, ← Polynomial.derivative_map, ← pe,
      Polynomial.derivative_map, Polynomial.derivative_map]
    simp only [Polynomial.eval_map]
    exact ⟨Polynomial.hom_eval₂ _ jA (IntegralClosureRat T).subtype x, Polynomial.hom_eval₂ _ jA (IntegralClosureRat T).subtype x⟩
  have rt : ∀ k, ((p k).map jA).eval ⟨u k, (h k).2.1.aq⟩ = 0 := fun k =>
    Subtype.ext ((ev k _).1.trans (minpoly.aeval _ _))
  refine ⟨J, a, ⟨fun k => ((p k).map (intPolyToOptionComplexPoly n)).comp (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X),
    intPolyToOptionComplexPoly n (X 0 * J) ^ (a + 1), pow_ne_zero _ ((map_ne_zero_iff _ (intPolyToOptionComplexPoly_injective n)).2 (mul_ne_zero (X_ne_zero _) J0)),
    fun k => ?_, fun k => ?_⟩, hJ, ?_, rfl, fun k => ?_, fun φ k y hy => ?_, fun g k hg => ?_⟩
  · rw [Polynomial.leadingCoeff_comp (by rw [nd]; exact one_ne_zero), ((pm k).map _).leadingCoeff, one_mul,
      Polynomial.leadingCoeff_C_mul_X, (pm k).natDegree_map, pd]
    exact (Dvd.intro _ rfl).trans (big k _ ((du k).trans (Nat.le_succ _)))
  · obtain ⟨A, B, hAB⟩ := Δe k (p k) (pe k)
    obtain ⟨c, hc⟩ := big k 1 (by omega)
    have := congrArg (fun r => (r.map (intPolyToOptionComplexPoly n)).comp (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X)) hAB
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.C_comp] at this
    refine ⟨Polynomial.C c * Polynomial.C (intPolyToOptionComplexPoly n (s k)) * (A.map (intPolyToOptionComplexPoly n)).comp (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X),
      Polynomial.C c * (B.map (intPolyToOptionComplexPoly n)).comp (Polynomial.C (intPolyToOptionComplexPoly n (s k)) * Polynomial.X), ?_⟩
    rw [Polynomial.derivative_comp, Polynomial.derivative_C_mul_X, Polynomial.derivative_map, hc, pow_one,
      Polynomial.C_mul, Polynomial.C_mul, ← this]
    ring
  · have b1 : ∀ k, PS (Δ k) (Y ^ 4) (2 ^ Y ^ 4) := fun k => by
      have d2 : ScaleAuxiliaryFunction.deg T (u k) ^ 2 ≤ Y ^ 2 := Nat.pow_le_pow_left (du k) 2
      have y2 : Y + 1 ≤ Y ^ 2 := by nlinarith
      have := Nat.mul_le_mul y2 d2
      refine (Δs k).mono (by nlinarith) ?_
      rw [← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two (by nlinarith)
    have b2 : Fintype.card κ * Y ^ 4 ≤ Y ^ (q + 4) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ (hq.trans (Nat.lt_pow_self (by omega)).le)
    refine (p3 _ J _ _ 0).2.1 a₀ (eJ ▸ (ps_prod Finset.univ b1).mono b2 ?_)
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_right₀ one_le_two b2
  · simp only []
    rw [Polynomial.natDegree_comp, nd, mul_one, (pm k).natDegree_map, pd]; exact du k
  · have e1 : φ.comp jA = intPolyEval fun i => val φ (T i) := ringHom_ext' (RingHom.ext_int _ _) fun i => by
      rw [jZ_eq_aeval, aeval_X, val_of φ (apply_mem_integralClosureRat T i)]; exact congrArg φ (Subtype.ext (aeval_X (R := ℤ) T i))
    have e2 := congrArg φ (rt k)
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, e1, ← val_of φ (h k).2.1.aq, ← hy, map_zero] at e2
    have e3 : eval (cw fun i => val φ (T i)) (intPolyToOptionComplexPoly n (s k)) = N k * val φ (T 0) ^ e k :=
      (RingHom.congr_fun (eval_intPolyToOptionComplexPoly _) _).trans (js _ k)
    simp only [AxSchanuelOnArc.evP, Polynomial.map_comp, Polynomial.eval_comp, Polynomial.map_map, eval_intPolyToOptionComplexPoly, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e3]
    rwa [Polynomial.eval_map]
  · have gA : g (u k) ∈ IntegralClosureRat T := map_mem_integralClosureRat (g : L →+* L) (aut_T g) (h k).2.1.aq
    have gu : g (u k) - u k = (g (b k) - b k) * (N k * T 0 ^ e k) := by
      simp only [hu, map_mul, map_natCast, map_pow, aut_T]; ring
    have g0 : g (u k) - u k ≠ 0 := by
      rw [gu, ← js]; exact mul_ne_zero (sub_ne_zero.2 hg) ((frac_jZ_of_algebraicIndependent hT.1).ne (s0 k))
    obtain ⟨c, hc⟩ := ((p k).map jA).binomExpansion ⟨u k, (h k).2.1.aq⟩ (⟨_, gA⟩ - ⟨u k, (h k).2.1.aq⟩)
    rw [add_sub_cancel, rt] at hc
    have hc' := congrArg Subtype.val hc
    push_cast at hc'
    rw [(ev k _).1, (ev k _).2, Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero] at hc'
    have df : ScaleAuxiliaryFunction.dif T (u k) = -(c * (g (u k) - u k)) :=
      mul_right_cancel₀ g0 (by unfold ScaleAuxiliaryFunction.dif; linear_combination -hc')
    obtain ⟨b', hb', eb⟩ := Δb k
    obtain ⟨r, hr⟩ := ΔJ k
    have e4 := congrArg (intPolyEval T) hr
    simp only [map_mul, map_pow, jZ_eq_aeval, aeval_X] at e4
    refine ⟨-(intPolyEval T (s k * r * X 0 * J ^ a₀) * c * b'), neg_mem (mul_mem (mul_mem (aeval_mem _ (apply_mem_integralClosureRat T) _) c.2) hb'.aq),
      a₀ + 1, ?_⟩
    rw [df, gu] at eb
    simp only [map_mul, map_pow, js]
    simp only [jZ_eq_aeval, aeval_X]
    linear_combination (aeval T r * T 0 * aeval T J ^ a₀) * eb - (T 0 * aeval T J ^ a₀) * e4

end SiegelZilberPink.SiegelHeightBound.HeightFractionEquations
