/- Reading edition
Proves the sharper alternative that a specialization is exceptional or satisfies a height
bound whose discriminant error term is divided by the field degree, handling vanishing
forms separately.
-/

module
public import P.Arithmetic.C.CoreHeightInequalityAssembly
public import P.Vojta.S.SummingLocalChartHeightBounds
public import P.Vojta.T.TruncatedCountFinitePlaceFormula

@[expose] public section

noncomputable section
namespace ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.Field ArithmeticCore.V.importedCharts

private theorem height_bound_of_zero_forms {G' : ℕ → ℕ} {g : ℕ} {P : Pair} {m k N : ℕ} {f : Fin N → P.K}
    {p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ} {q : P.K} (hf : f = 0)
    (hpq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises2 P.x y) :
    logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y +
      (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  have hEvalZero : (fun i => aeval y (p i)) = 0 := by
    funext i
    exact hy _ (by rw [← hpq i, hf, Pi.zero_apply, mul_zero])
  rw [hEvalZero, logHeight_zero, zero_div]
  have := (trunc_count_properties P F y).2.1
  have := logHeight_nonneg y
  have := log_abs_discr_nonneg36 F
  positivity

theorem exceptional_or_sharp_height_bound {G G' : ℕ → ℕ}
    (hL : Lift G G') (hBox13 : Size2.BoxEstimates G) (hSpecDomain : Field.finiteFamilyBounds G) (hGaussCharts : BoundedGaussianCharts G)
    (hSecondFamily4 : Main7.Compatibility.AdmissiblePairPlaceSumBound G)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hD : ExplicitBoundsAndTwoVarietyInputs.IsAdmissiblePair2 P T)
    (hB : FormsBounded2 g P T m k f)
    (hF : HasBoundedGaussianWitness g P m k f) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises2 P.x y) :
    Exceptional2 (G' (g + finrank ℚ F)) (y ∘ T) ∨ logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤
      m * P.truncCount2 y + (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
        (m * (Real.log |(discr F : ℝ)| / finrank ℚ F) + G' (g + finrank ℚ F)) := by
  classical
  have hG := hL.1
  set d := finrank ℚ F
  obtain ⟨hb1, hb2, hShiftBound, hLiftBound⟩ := growth_lift_shifted_bounds hL g d
  by_cases hf : f = 0
  · exact Or.inr (height_bound_of_zero_forms hf hq F y hy)
  have hBFirst := hB.1
  have hmLeG : m ≤ g := by have := hB.2.1; omega
  obtain ⟨n, R, u, mappedFamily, hnR, hnAux, hMappedFamily, hR, hu, huAux, hUnitHyp⟩ := hGaussCharts g P T m k N f hf hD hB hF
  have hg₁ : g ≤ G g := (Nat.le_add_right g 2).trans (add_two_le_growth hG g)
  have hg₂ : g ≤ G g + d := hg₁.trans (Nat.le_add_right _ _)
  obtain ⟨secondFamily, hSecondAux, hSecondSpec⟩ := hSecondFamily4 (G g + d) P T (Fin n) u (pair_bounded_mono hg₂ hBFirst) hD
    (by rw [Fintype.card_fin]; omega) (fun β i => quot_of_size_mono hg₂ (hu β i)) huAux
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hBFirst.2.1 }
  have hGStep : G g + d ≤ G (G g + d) := (Nat.le_add_right _ 2).trans (add_two_le_growth hG _)
  have hn : P.n ≤ P.M + 1 := by
    simpa using Fintype.card_le_of_injective T (hBFirst.2.1.injective.of_comp)
  have hM : P.M + 1 ≤ G g := by have := hBFirst.1; have := add_two_le_growth hG g; omega
  have hEProp : E.StructuralData (G g + G (G g + d)) P.x :=
    ⟨by simp only [E, Fintype.card_fin]; omega, by rw [Fintype.card_fin]; omega,
      fun l => alg_of_size_mono2 (by omega) (hBFirst.2.2.1 l)⟩
  have hUnionProp : IsAdmissible8 (G g + G (G g + d)) E.y (mappedFamily ∪ secondFamily) := by
    refine ⟨(Finset.card_union_le _ _).trans (Nat.add_le_add hnAux.1 hSecondAux.1), fun a ha => ?_⟩
    rcases Finset.mem_union.mp ha with ha | ha
    · exact alg_of_size_mono2 (by omega) (hnAux.2 a ha)
    · exact alg_of_size_mono2 (by omega) (hSecondAux.2 a ha)
  obtain ⟨h, hSizeBound, formHeight, hHSpec2⟩ := hSpecDomain E _ (Fin (P.M + 1)) P.x (mappedFamily ∪ secondFamily) hEProp P.coordinatesGenerateField hUnionProp
  by_cases hyh : aeval y h = 0
  · have hgLeG : g ≤ G (G g + G (G g + d)) :=
      (hg₁.trans (Nat.le_add_right _ _)).trans ((Nat.le_add_right _ 2).trans (add_two_le_growth hG _))
    obtain ⟨H, hHNonneg, hHBound, hHSpec⟩ := hBox13.2.2.2.2.2.2.2.2.1 E (G (G g + G (G g + d)))
      (Fin (P.M + 1)) P.x T h rfl (fun l => alg_of_size_mono2 hgLeG (hBFirst.2.2.1 l)) hSizeBound formHeight
    exact Or.inl ⟨H, hHNonneg, polynomial_bound_mono hb2 hHBound, hHSpec F y hy hyh⟩
  obtain ⟨z, hzMem, hzx⟩ := hHSpec2 F y hy hyh
  have hzEval : (fun b => z.val (P.x b)) = y := funext fun b => (hzx b).2
  rcases hSecondSpec F z (Nat.le_add_left _ _) (fun a ha => hzMem a (Finset.mem_union_right _ ha))
    with hE | hSumBound39
  · refine Or.inl (exceptional_mono hb1 ?_)
    convert hE using 1
    funext i
    exact ((hzx (T i)).2).symm
  right
  obtain ⟨hfz, hJ, huZ, hzSpec, poleSupportedFunction, hLoc, hBAux⟩ :=
    hUnitHyp F z (fun a ha => hzMem a (Finset.mem_union_left _ ha))
  rw [hzEval] at hBAux hzSpec
  have hy0 : y ≠ 0 := by
    intro h0
    have := hy (X 0 - 1) (by simp [P.x_zero])
    simp [h0] at this
  have hS := height_bound_from_local_estimates F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R _ y _ _ _ poleSupportedFunction hLoc
    hR hfz hy0 hJ huZ ((trunc_count_properties P F y).2.2 hzSpec) hBAux
  have hmem : ∀ i, f i ∈ z.A := fun i => hzMem _ (Finset.mem_union_left _ (hMappedFamily i))
  have hxA : ∀ b, P.x b ∈ z.A := fun b => (hzx b).1
  have hpf : logHeight (fun i => aeval y (p i)) ≤ logHeight (fun i => z.val (f i)) := by
    refine log_height_le_of_cross_mul_eq hfz fun i j => ?_
    have hK : aeval P.x (p i) * f j = aeval P.x (p j) * f i := by
      rw [← hq i, ← hq j]
      ring
    have hi := aeval_mem_and_val_eq5 z P.x hxA (p i)
    have hj := aeval_mem_and_val_eq5 z P.x hxA (p j)
    rw [hzEval] at hi hj
    rw [← hi.2, ← hj.2, ← val_mul_of_mem z hi.1 (hmem j), ← val_mul_of_mem z hj.1 (hmem i), hK]
  have hSumEq : ∑ l : Fin m, placeLogSum (fun a => z.val (P.logJacobian2 (u a)))
      (fun a i => z.val (u a i)) (poleSupportedFunction l) (hLoc l) ≤
        m * ((1 / ((G g + d : ℕ) + 1) : ℝ) * logHeight y + Real.log |(discr F : ℝ)| +
          (G (G g + d) : ℝ)) := by
    have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin m)) _ _
      fun l _ => hSumBound39 (poleSupportedFunction l) (hLoc l)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hzEval] at this
    exact_mod_cast this
  rw [(trunc_count_properties P F y).1]
  exact log_power_height_split_bound (by exact_mod_cast Module.finrank_pos) (logHeight_nonneg y) hR
    (by positivity) hpf hS hSumEq (hLiftBound m hmLeG) (by exact_mod_cast hShiftBound m R hmLeG (by omega))

end ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds
