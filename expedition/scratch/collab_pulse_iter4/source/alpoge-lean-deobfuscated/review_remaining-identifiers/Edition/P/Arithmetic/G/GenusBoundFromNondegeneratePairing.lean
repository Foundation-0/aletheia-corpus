/- Reading edition
Proves that under the toolkit, a nondegenerate frame pairing forces genus plus two to be
at most twice the frame degree, using that compatible derivations preserve valuation rings
at places.
-/

import P.Arithmetic.C.CurveFieldReductionStatements
import P.Arithmetic.F.FrameDerivationAtUniformizer

noncomputable section

namespace ArithmeticCore.ValuedFunctionFields.Slope3

open Module IntermediateField

theorem derivation_mem_local_ring {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveFunctionField k F] (hC : FunctionFieldInputs)
    (P : Place5 k F) (a : Derivation ℤ F F) (b : Derivation ℤ k k)
    (hab : ∀ c, a (algebraMap k F c) = algebraMap k F (b c)) (hz : a P.uniformizer5 ∈ P.R) {u : F}
    (hu : u ∈ P.R) : a u ∈ P.R :=
  (hC.latticeFrame k F P P.uniformizer5 a b (P.order_uniformizer hC.valNeZero) hab).1.2 hz u hu

theorem genus_frame_bound_of_toolkit : GenusFrameBoundStep := by
  intro hCond k F _ _ _ _ X hV
  have hC := hCond.saturated_of_lift_base
  have hPairing := hCond.pairing
  have hM := hC.existence3
  have hK0 := hC.valZero
  have hR := hC.hMemIff
  have hP := hC.valNeZero
  have hCField := hC.finiteSupport2
  have hI := hC.spaceMono
  have hE := hC.valMul2
  have hO := hC.valInv
  have hCProp := hC.valSub2
  have hnc : ∀ c : k, X.x ≠ algebraMap k F c := by
    intro c h
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  have hx0 : X.x ≠ 0 := fun h => hnc 0 (by rw [h, map_zero])
  have hTransc : Transcendental k X.x := by
    intro halg
    have : IsAlgClosed k := IsCurveFunctionField.isAlgClosed2 (F := F)
    have : FiniteDimensional k k⟮X.x⟯ := adjoin.finiteDimensional halg.isIntegral
    obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := k⟮X.x⟯)).2
      ⟨X.x, mem_adjoin_simple_self k X.x⟩
    exact hnc c (congrArg Subtype.val hc).symm
  let L : Divisor2 k F := Finsupp.mapRange (fun m : ℤ => max 0 (-m)) (by simp) (principalDivisor k X.x)
  have hLP : ∀ P : Place5 k F, L P = max 0 (-P.order3 X.x) := by
    intro P
    simp only [L, Finsupp.mapRange_apply, principal_divisor_apply2 hCField hx0 P]
  have hu : ∀ P : Place5 k F, ∃ u : F, u ∈ P.R ∧ X.D u ≠ 0 ∧
      P.order3 (X.D u) = 2 * max 0 (-P.order3 X.x) ∧ ∀ a : Derivation ℤ F F, a X.x = 0 → a u = 0 := by
    intro P
    by_cases hUpperTail6 : P.OrderAtLeast3 0 X.x
    · refine ⟨X.x, (hR k F P _).2 hUpperTail6, by rw [X.hD]; exact one_ne_zero, ?_, fun a ha => ha⟩
      have h0 := (P.upperTail_iff_of_ne_zero hx0).1 hUpperTail6
      rw [X.hD, P.order_one13 hM, max_eq_left (by omega : -P.order3 X.x ≤ 0)]
      ring
    · have hlt : P.order3 X.x < 0 := by
        by_contra h
        exact hUpperTail6 (Or.inr (by omega))
      refine ⟨X.x⁻¹, (hR k F P _).2 (Or.inr (by rw [P.valuation_order_inv hM hx0]; omega)), ?_, ?_, ?_⟩
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, neg_ne_zero]
        exact pow_ne_zero _ (inv_ne_zero hx0)
      · rw [Derivation.leibniz_inv, X.hD, smul_eq_mul, mul_one, P.order_neg10 hM,
          P.order_pow18 hM (inv_ne_zero hx0), P.valuation_order_inv hM hx0,
          max_eq_right (by omega : (0 : ℤ) ≤ -P.order3 X.x)]
        push_cast
        ring
      · intro a ha
        rw [Derivation.leibniz_inv, ha, smul_zero]
  have hKL : ∀ P : Place5 k F, 0 ≤ X.K P + 2 * max 0 (-P.order3 X.x) := by
    intro P
    obtain ⟨u, huMem17, huNeZero2, hDerivOrder, -⟩ := hu P
    have hEvalParam := P.order_uniformizer hP
    obtain ⟨hDz, hKP⟩ := Frame.canonical_order_eq_neg_order_deriv hK0 hE hO hCProp X P hEvalParam
    let a' : Derivation ℤ F F := ((X.D P.uniformizer5)⁻¹ • X.D).restrictScalars ℤ
    have ha' : ∀ f, a' f = (X.D P.uniformizer5)⁻¹ * X.D f := fun f => rfl
    have hk : a' P.uniformizer5 ∈ P.R := by
      rw [ha', inv_mul_cancel₀ hDz]
      exact P.R.one_mem
    have hab : ∀ c, a' (algebraMap k F c) = algebraMap k F ((0 : Derivation ℤ k k) c) := by
      intro c
      rw [ha', Derivation.map_algebraMap, mul_zero, Derivation.zero_apply, map_zero]
    have h1 := derivation_mem_local_ring hC P a' 0 hab hk huMem17
    rw [hR k F P] at h1
    have haNe : a' u ≠ 0 := by rw [ha']; exact mul_ne_zero (inv_ne_zero hDz) huNeZero2
    have h2 := (P.upperTail_iff_of_ne_zero haNe).1 h1
    rw [ha', hM k F P _ _ (inv_ne_zero hDz) huNeZero2, P.valuation_order_inv hM hDz, hDerivOrder] at h2
    rw [hKP]
    linarith
  have hq : ∀ h ∈ riemannRochSpace2 k (X.K - (2 : ℤ) • L), h ∈ X.R 2 0 := by
    intro h hh
    rw [hI k F] at hh
    show h ∈ riemannRochSpace2 k ((2 : ℤ) • X.K + 0)
    rw [hI k F]
    intro P
    have h1 := hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at h1
    simp only [add_zero, Finsupp.smul_apply, smul_eq_mul]
    exact P.bounded_mono232 (by linarith [hKL P]) h1
  have hDerivVanish : ∀ (d : Derivation ℤ k k) (a₀ : Derivation ℤ F F), ExtendsDerivation d a₀ → a₀ X.x = 0 →
      ∀ h ∈ riemannRochSpace2 k (X.K - (2 : ℤ) • L), ∀ P : Place5 k F,
        X.residue4 P (h * a₀ P.uniformizer5 / X.D P.uniformizer5) = 0 := by
    intro d a₀ hl ha0 h hh P
    obtain ⟨u, huMem17, huNeZero2, hDerivOrder, hau⟩ := hu P
    have hEvalParam := P.order_uniformizer hP
    obtain ⟨hDz, hKP⟩ := Frame.canonical_order_eq_neg_order_deriv hK0 hE hO hCProp X P hEvalParam
    let b₀ : Derivation ℤ F F := a₀ - ((a₀ P.uniformizer5 * (X.D P.uniformizer5)⁻¹) • X.D).restrictScalars ℤ
    have hb₀ : ∀ f, b₀ f = a₀ f - a₀ P.uniformizer5 * (X.D P.uniformizer5)⁻¹ * X.D f := fun f => rfl
    have hbz : b₀ P.uniformizer5 ∈ P.R := by
      rw [hb₀, mul_assoc, inv_mul_cancel₀ hDz, mul_one, sub_self]
      exact P.R.zero_mem
    have hbc : ∀ c, b₀ (algebraMap k F c) = algebraMap k F (d c) := by
      intro c
      rw [hb₀, Derivation.map_algebraMap, mul_zero, sub_zero]
      exact hl c
    have hbu := derivation_mem_local_ring hC P b₀ d hbc hbz huMem17
    rw [hb₀, hau a₀ ha0, zero_sub] at hbu
    have hs : P.OrderAtLeast3 0 (a₀ P.uniformizer5 * (X.D P.uniformizer5)⁻¹ * X.D u) := by
      have h1 := P.R.neg_mem _ hbu
      rw [neg_neg] at h1
      exact (hR k F P _).1 h1
    apply hC.basisSpec k F X P
    have hh' := (hI k F _ h).1 hh P
    simp only [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul, hLP] at hh'
    have hfac : P.OrderAtLeast3 0 (h / (X.D u * X.D P.uniformizer5)) := by
      by_cases h0 : h = 0
      · exact Or.inl (by simp [h0])
      · refine Or.inr ?_
        rw [P.order_div9 hM h0 (mul_ne_zero huNeZero2 hDz), hM k F P _ _ huNeZero2 hDz, hDerivOrder]
        have h3 := (P.upperTail_iff_of_ne_zero h0).1 hh'
        linarith
    have heq : h * a₀ P.uniformizer5 / X.D P.uniformizer5 =
        (h / (X.D u * X.D P.uniformizer5)) * (a₀ P.uniformizer5 * (X.D P.uniformizer5)⁻¹ * X.D u) * X.D P.uniformizer5 := by
      field_simp
    rw [heq, hKP, neg_neg]
    have h4 := P.bounded_mul67 hM (P.bounded_mul67 hM hfac hs) ((P.upperTail_iff_of_ne_zero hDz).2 le_rfl)
    simpa using h4
  have hbot : ∀ h ∈ riemannRochSpace2 k (X.K - (2 : ℤ) • L), h = 0 := by
    intro h hh
    have hqm := hq h hh
    refine hV h hqm ?_
    intro d a hla
    obtain ⟨hlift, θ, hθ, -⟩ := hPairing k F X
    obtain ⟨a₀, ⟨hLiftA, ha0⟩, -⟩ := hlift d 0
    have e1 : derivationResidueSum X a h = θ d ⟨h, hqm⟩ := hθ d a hla ⟨h, hqm⟩
    have e0 : derivationResidueSum X a₀ h = θ d ⟨h, hqm⟩ := hθ d a₀ hLiftA ⟨h, hqm⟩
    rw [e1, ← e0]
    unfold derivationResidueSum
    rw [finsum_congr (fun P => hDerivVanish d a₀ hLiftA ha0 h hh P)]
    exact finsum_zero
  have hFinrankZero : finrank k (riemannRochSpace2 k (X.K - (2 : ℤ) • L)) = 0 := by
    have h1 : riemannRochSpace2 k (X.K - (2 : ℤ) • L) = ⊥ := (Submodule.eq_bot_iff _).2 hbot
    rw [h1, finrank_bot]
  have hCApplied := hC.degreeMul k F X ((2 : ℤ) • L)
  have hIndexWeight : L.indexWeight = (finrank k⟮X.x⟯ F : ℤ) := by
    rw [← (hC.poleDegree k F X.x hnc).2]
    unfold Divisor2.indexWeight Divisor2.poleDegree
    rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  rw [hFinrankZero, Divisor2.degree_zsmul, hIndexWeight] at hCApplied
  have := hC.finiteDim k F ((2 : ℤ) • L)
  have hmem : ∀ i : Fin 3, X.x ^ (i : ℕ) ∈ riemannRochSpace2 k ((2 : ℤ) • L) := by
    intro i
    rw [hI k F]
    intro P
    refine Or.inr ?_
    rw [P.order_pow18 hM hx0]
    simp only [Finsupp.smul_apply, smul_eq_mul, hLP]
    have hi : ((i : ℕ) : ℤ) ≤ 2 := by have := i.isLt; omega
    have hiNonneg : (0 : ℤ) ≤ ((i : ℕ) : ℤ) := by positivity
    rcases le_or_gt 0 (P.order3 X.x) with h | h
    · rw [max_eq_left (by omega : -P.order3 X.x ≤ 0)]
      nlinarith
    · rw [max_eq_right (by omega : (0 : ℤ) ≤ -P.order3 X.x)]
      nlinarith
  have hli : LinearIndependent k (fun i : Fin 3 => X.x ^ (i : ℕ)) := by
    have h1 := (Polynomial.basisMonomials k).linearIndependent.map' (Polynomial.aeval X.x).toLinearMap
      (LinearMap.ker_eq_bot.2 (transcendental_iff_injective.1 hTransc))
    have h2 := h1.comp (fun i : Fin 3 => (i : ℕ)) Fin.val_injective
    convert h2 using 1
    funext i
    simp [Polynomial.coe_basisMonomials]
  let v : Fin 3 → riemannRochSpace2 k ((2 : ℤ) • L) := fun i => ⟨X.x ^ (i : ℕ), hmem i⟩
  have hLinIndep : LinearIndependent k v := LinearIndependent.of_comp (riemannRochSpace2 k ((2 : ℤ) • L)).subtype hli
  have h3 := hLinIndep.fintype_card_le_finrank
  simp only [Fintype.card_fin] at h3
  push_cast at hCApplied
  omega

end ArithmeticCore.ValuedFunctionFields.Slope3
