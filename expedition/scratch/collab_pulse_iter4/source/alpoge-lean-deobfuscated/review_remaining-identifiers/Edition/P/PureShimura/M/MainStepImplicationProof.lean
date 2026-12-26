/- Reading edition
Combines stabilizer, torsion rigidity and auxiliary inputs with an environment for each
scheme to prove that arithmetic forward steps exist, establishing the main step
implication.
-/

import P.PureShimura.M.MaximalTorusEigenweightsAndHeights
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.A.ArithmeticReductionStepStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Datum2
open Top (TriBits)
open Transfer4 (RulePiece)
open LatticeModel (isAdmissibleTorusPoint isFixedTorusConjugate)
open Transfer4 (queryKey)
theorem main_step_implication_holds : mainStepImplication := by
  intro hScaleAux hSeparable hScaleBound hFieldAux hFieldBound S hEnv D hRep
  classical
  obtain ⟨g, c, ζ, hζ, hE⟩ := hEnv D hRep
  obtain ⟨c₁, -, hF⟩ := hFieldBound D (S.C D) g hRep
  refine ⟨IntermediateField.adjoin ℚ {ζ}, IntermediateField.adjoin.finiteDimensional hζ.isIntegral,
    fun 𝔱 x δ₀ hm hs => ?_⟩
  obtain ⟨⟨hDeltaMem, hDetAux, hfix⟩, -, -, -⟩ := id hs
  have hu : IsUnit δ₀.det := isUnit_iff_ne_zero.2 hDetAux
  have hX : x ∈ D.X := hm.1.1
  have hFixX : normProduct.translateWitt δ₀ x = x := translate_fixes_of_fixes_torus hm hfix
  have hInvAd : ∀ a, δ₀⁻¹ * ad D.L ℚ a = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := fun a => by
    have h := hDeltaMem.1 (δ₀⁻¹ *ᵥ a)
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec] at h
    calc δ₀⁻¹ * ad D.L ℚ a = δ₀⁻¹ * (ad D.L ℚ a * δ₀) * δ₀⁻¹ := by
          simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]
      _ = δ₀⁻¹ * (δ₀ * ad D.L ℚ (δ₀⁻¹ *ᵥ a)) * δ₀⁻¹ := by rw [h]
      _ = ad D.L ℚ (δ₀⁻¹ *ᵥ a) * δ₀⁻¹ := by
          rw [← Matrix.mul_assoc δ₀⁻¹ δ₀, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul]
  have hx1 : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := by
    have h : δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x = x := hFixX
    have h2 := congrArg (Rat.castHom ℝ).mapMatrix (Matrix.nonsing_inv_mul δ₀ hu)
    rw [map_mul, map_one] at h2
    have h2' : δ₀⁻¹.map (Rat.cast : ℚ → ℝ) * δ₀.map (Rat.cast : ℚ → ℝ) = 1 := h2
    calc δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ x
        = δ₀⁻¹.map (Rat.cast : ℚ → ℝ) *ᵥ (δ₀.map (Rat.cast : ℚ → ℝ) *ᵥ x) := by rw [h]
      _ = x := by rw [Matrix.mulVec_mulVec, h2', Matrix.one_mulVec]
  have hHomInv : D.Hom D δ₀⁻¹ :=
    (hScaleBound D x hX δ₀⁻¹ hInvAd (Matrix.isUnit_nonsing_inv_det δ₀ hu).ne_zero hx1).1.2.2
  obtain ⟨d₀, hd₀, hDenDvd⟩ : ∃ d₀ : ℕ, 0 < d₀ ∧ ∀ i j, (δ₀ i j).den ∣ d₀ ∧ (δ₀⁻¹ i j).den ∣ d₀ :=
    ⟨∏ i, ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den, Finset.prod_pos fun i _ => Finset.prod_pos fun j _ =>
      Nat.mul_pos (δ₀ i j).den_pos (δ₀⁻¹ i j).den_pos, fun i j =>
    ⟨(dvd_mul_right _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i))),
     (dvd_mul_left _ _).trans ((Finset.dvd_prod_of_mem (fun j => (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem (fun i => ∏ j, (δ₀ i j).den * (δ₀⁻¹ i j).den)
        (Finset.mem_univ i)))⟩⟩
  have hClearDenom : ∀ y : ℂ, ∃ m : ℕ, 0 < m ∧ (IsIntegral ℚ y → IsIntegral ℤ ((m : ℂ) * y)) := fun y => by
    by_cases h : IsIntegral ℚ y
    · obtain ⟨m, hm0, hmi⟩ := exists_denominator_integral3 h; exact ⟨m, hm0, fun _ => hmi⟩
    · exact ⟨1, one_pos, fun h' => absurd h' h⟩
  choose hInvol hDenomPos3 hIntegralBound9 using hClearDenom
  obtain ⟨P, hP, hDiffDvd⟩ : ∃ P : ℕ, 0 < P ∧ ∀ b ∈ minpolyRootSet δ₀, ∀ b' ∈ minpolyRootSet δ₀, hInvol (b - b')⁻¹ ∣ P := by
    refine ⟨∏ b ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset,
      ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, hInvol (b - b')⁻¹,
      Finset.prod_pos fun b _ => Finset.prod_pos fun b' _ => hDenomPos3 _, fun b hb b' hb' => ?_⟩
    exact (Finset.dvd_prod_of_mem (fun b' => hInvol (b - b')⁻¹) ((Set.Finite.mem_toFinset _).2 hb')).trans
      (Finset.dvd_prod_of_mem (fun b => ∏ b' ∈ ((minpoly ℚ δ₀).rootSet_finite ℂ).toFinset, hInvol (b - b')⁻¹)
        ((Set.Finite.mem_toFinset _).2 hb))
  refine ⟨(c + c₁ + 1).factorial * d₀ * P, Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) hd₀) hP,
    fun q w u hq hw hqCond => ?_⟩
  have hqp : q.Prime := w.hp.1
  have : Fact q.Prime := ⟨hqp⟩
  have hNotDvd : ∀ m, m ∣ (c + c₁ + 1).factorial * d₀ * P → ¬ q ∣ m := fun m hm' h => hq (h.trans hm')
  have hqGt : c + c₁ + 1 < q := by
    by_contra hle
    exact hNotDvd _ (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) ((Nat.Prime.dvd_factorial hqp).2 (by omega))
  have hOneRestr : One w (IntermediateField.adjoin ℚ {ζ}) := ⟨hw.1, fun a ha => hw.2 a
    ((le_sup_left : IntermediateField.adjoin ℚ {ζ} ≤
      IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀)) ha)⟩
  have hSigmaFixZeta : w.σ ζ = ζ := fixes_field_of_one hOneRestr ζ (IntermediateField.mem_adjoin_simple_self ℚ ζ)
  obtain ⟨e, rfl, hEProp⟩ := hE q w (by omega) hw.1 hSigmaFixZeta
  have hFInst := hF q e hEProp (by omega)
  have hWeight : weightedSimplex e x δ₀ := by
    obtain ⟨wt, hwt⟩ := exists_integer_weights hm hs
    refine ⟨e.cm x hX (sd_eq_zero_of_admissible hm), ⟨d₀, Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2
      (hNotDvd d₀ (dvd_mul_of_dvd_left (dvd_mul_left _ _) _))), hd₀, hDeltaMem, δ₀⁻¹, hHomInv, Matrix.nonsing_inv_mul _ hu,
      Matrix.mul_nonsing_inv _ hu, fun i j => ⟨den_mul_eq_one3 _ (hDenDvd i j).1, den_mul_eq_one3 _ (hDenDvd j i).2⟩⟩, hFixX, wt, hwt,
      fun b hb => ⟨fun ε hε => hw.2 b ((le_sup_right : IntermediateField.adjoin ℚ (minpolyRootSet δ₀) ≤
        IntermediateField.adjoin ℚ {ζ} ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀))
          (IntermediateField.subset_adjoin ℚ (minpolyRootSet δ₀) hb)) ε hε, fun b' hb' hlt => ?_⟩⟩
    by_cases hEq33 : b = b'
    · rw [hEq33]
    · exfalso
      have hib : IsIntegral ℚ b := (show IsAlgebraic ℚ b from ⟨_, (Polynomial.mem_rootSet.1 hb).1, (Polynomial.mem_rootSet.1 hb).2⟩).isIntegral
      have hIntegral : IsIntegral ℚ b' := (show IsAlgebraic ℚ b' from ⟨_, (Polynomial.mem_rootSet.1 hb').1, (Polynomial.mem_rootSet.1 hb').2⟩).isIntegral
      have hint : IsIntegral ℚ (b - b')⁻¹ := (hib.sub hIntegral).isAlgebraic.inv.isIntegral
      have h1 := nonarch_le_one_of_integral e.v.add7 (hIntegralBound9 _ hint)
      have h2 := valuation_nat_coprime_eq_one e.v (hNotDvd _ ((hDiffDvd b hb b' hb').trans (dvd_mul_left _ _)))
      rw [map_mul, h2, one_mul, map_inv₀] at h1
      have hpos : 0 < e.v.ν (b - b') := e.v.ν.pos (sub_ne_zero.2 hEq33)
      have := (inv_le_one₀ hpos).1 h1
      linarith
  obtain ⟨α, ⟨j, hkPowLeTwoH⟩, hαx, hEqv, hAlphaProp⟩ := hFInst x δ₀ hWeight x u hqCond
  refine ⟨α, ⟨hkPowLeTwoH.2.1, ?_, ?_⟩, hEqv, fun z k a hZero hSecondCond hza => ?_⟩
  · obtain ⟨-, -, β, -, hβα, -, -⟩ := hkPowLeTwoH
    intro h0
    have := congrArg Matrix.det hβα
    rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
    exact zero_ne_one this
  · intro a ha
    obtain ⟨m, hm0, hDenDvd2⟩ : ∃ m : ℕ, 0 < m ∧ ∀ i, (a i).den ∣ m :=
      ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
        fun i => Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)⟩
    obtain ⟨a', ha'⟩ : ∃ a' : Vec2 D.n ℤ, matrixCentralizer a' = (m : ℚ) • a := by
      refine ⟨fun i => ((m : ℚ) * a i).num, ?_⟩
      funext i
      show ((((m : ℚ) * a i).num : ℤ) : ℚ) = ((m : ℚ) • a) i
      rw [Pi.smul_apply, smul_eq_mul]
      exact Rat.coe_int_num_of_den_eq_one (den_mul_eq_one3 _ (hDenDvd2 i))
    have hAdKill : ad D.L ℝ x *ᵥ countable_algebraicClosure_rat (matrixCentralizer a') = 0 := by
      rw [ha']; exact ad_kills_torus_real hm (Submodule.subset_span ⟨_, 𝔱.smul_mem _ ha, rfl⟩)
    have hT := hScaleAux D (S.C D) e.v.σ x u hqCond a' hAdKill
    suffices hs' : α *ᵥ matrixCentralizer a' = matrixCentralizer a' by
      rw [ha', Matrix.mulVec_smul] at hs'
      exact smul_right_injective _ (Nat.cast_ne_zero.2 hm0.ne') hs'
    funext i
    by_contra hNonzero
    have hr : (α *ᵥ matrixCentralizer a') i - matrixCentralizer a' i ≠ 0 := sub_ne_zero.2 hNonzero
    have hs0 : ((α *ᵥ matrixCentralizer a') i - matrixCentralizer a' i).num ≠ 0 := Rat.num_ne_zero.2 hr
    obtain ⟨r, hrDef⟩ : ∃ r : ℚ, r = (α *ᵥ matrixCentralizer a') i - matrixCentralizer a' i := ⟨_, rfl⟩
    rw [← hrDef] at hs0
    obtain ⟨M, hMDef⟩ : ∃ M : ℕ, M = q * r.num.natAbs + 1 := ⟨_, rfl⟩
    have := PureShimuraBounds2.Y.FieldInequalityAt.logDetDefect hMDef.le
    have hMPos : 0 < M := by rw [hMDef]; exact Nat.succ_pos _
    have hMq : M.Coprime q := Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hqp).2 fun h =>
      hqp.one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right (dvd_mul_right q _)).1 (hMDef ▸ h))))
    obtain ⟨qExp, A, hA⟩ := hEqv M hMPos hMq
    obtain ⟨K1, hK1⟩ := hT M i hMPos
    have e1 := congrFun (congrArg (· *ᵥ matrixCentralizer a') hA) i
    simp only [Matrix.smul_mulVec, Matrix.sub_mulVec, castInt_mulVec2, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e1
    have hDiffEq : (((u M *ᵥ a') i : ℤ) : ℚ) - ((a' i : ℤ) : ℚ) = (M : ℚ) * K1 := by
      have := congrArg (Int.cast : ℤ → ℚ) hK1; push_cast [Pi.sub_apply] at this; exact this
    have hqr : (q : ℚ) ^ qExp * r = (M : ℚ) * ((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ qExp * K1) := by
      rw [hrDef]
      have h0 : matrixCentralizer a' i = ((a' i : ℤ) : ℚ) := rfl
      have h2 : matrixCentralizer (u M *ᵥ a') i = (((u M *ᵥ a') i : ℤ) : ℚ) := rfl
      have h3 : matrixCentralizer (A *ᵥ a') i = (((A *ᵥ a') i : ℤ) : ℚ) := rfl
      rw [h2, h3] at e1
      rw [h0]
      linear_combination e1 + (q : ℚ) ^ qExp * hDiffEq
    have hDataZ : ((q : ℤ) ^ qExp * r.num : ℤ) = (M : ℤ) * (((A *ᵥ a') i + (q : ℤ) ^ qExp * K1) * r.den) := by
      have h4 : ((q : ℚ) ^ qExp * r.num : ℚ) = (M : ℚ) * (((((A *ᵥ a') i : ℤ) : ℚ) + (q : ℚ) ^ qExp * K1) * r.den) := by
        rw [← Rat.mul_den_eq_num, ← mul_assoc, hqr]; ring
      exact_mod_cast h4
    have hMDvdPow : M ∣ q ^ qExp * r.num.natAbs := by
      have := Int.natAbs_dvd_natAbs.2 (Dvd.intro _ hDataZ.symm)
      simpa [Int.natAbs_mul, Int.natAbs_pow] using this
    have hMDvd : M ∣ r.num.natAbs := (hMq.pow_right qExp).dvd_of_dvd_mul_left hMDvdPow
    have hle := Nat.le_of_dvd (Int.natAbs_pos.2 hs0) hMDvd
    have h5 : r.num.natAbs ≤ q * r.num.natAbs := Nat.le_mul_of_pos_left _ hqp.pos
    have hNumLt : r.num.natAbs < M := by rw [hMDef]; exact Nat.lt_succ_of_le h5
    exact absurd hle (not_le.2 hNumLt)
  · exact hAlphaProp 1 1 (Nat.coprime_one_left q) (projective_height_identity D)
      (by show (1 : SquareMatrix D.n ℚ).map (Rat.cast : ℚ → ℝ) *ᵥ x = x
          rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec])
      z k a hZero hSecondCond (by rw [Matrix.one_mul]; exact hza)
end PureShimura2.hasTranslationInvariantSize
