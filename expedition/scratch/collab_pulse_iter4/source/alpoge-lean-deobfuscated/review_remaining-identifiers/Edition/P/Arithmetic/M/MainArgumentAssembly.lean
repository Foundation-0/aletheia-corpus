/- Reading edition
Transfers divisibility conditions across a change of derivation basis and proves a height
inequality or degeneracy alternative, then assembles the main argument from these growth
hypotheses.
-/

module
public import P.Arithmetic.U.UnitStepAndHeightInequalities
public import P.Arithmetic.A.AdmissibleDerivationBasisChange
public import P.Vojta.T.TruncatedCountFinitePlaceFormula
public import P.Vojta.G.GrowthIterationAndJumpClosure

@[expose] public section

noncomputable section
namespace ArithmeticCore.ProofSteps
open StatementData NumberField Height MvPolynomial Module ArithmeticCore.V ArithmeticCore.V.Vojta ArithmeticCore.V.SchemeSetting2 ArithmeticCore.Complete2 ArithmeticCore.EffectiveHeights
open ArithmeticCore.EffectiveHeights.LiftedPairHeightBounds (withDerivationBasis exists_admissible_basis_change form_family_bounded_of_basis_change exceptional_mono alg_of_size_mono2
  pair_bounded_mono val_eq_phi_of_mem23 val_mul_of_mem aeval_mem_and_val_eq5 log_height_le_of_cross_mul_eq log_abs_discr_nonneg36)

private theorem basis_change_divisible {m k : ℕ} {P : Pair} {b : Basis (Fin P.n) P.K (Derivation ℚ P.K P.K)}
    {δ f : P.K} (hScale47 : ∀ u : Fin P.n → P.K, P.logJacobian2 u = (withDerivationBasis P b).logJacobian2 u * δ)
    (h : IsDivisorialForm2 P m k f) : IsDivisorialForm2 (withDerivationBasis P b) m k (f / δ ^ m) := by
  intro O c hO hc
  obtain ⟨u, hu, hmem, hunit⟩ := h O c hO hc
  have hScaleEq := hScale47 u
  refine ⟨u, fun h0 => hu (by rw [hScaleEq]; exact mul_eq_zero_of_left h0 δ), ?_, hunit⟩
  change f / δ ^ m / (P.x c ^ k * (withDerivationBasis P b).logJacobian2 u ^ m) ∈ O
  have e : f / δ ^ m / (P.x c ^ k * (withDerivationBasis P b).logJacobian2 u ^ m) = f / (P.x c ^ k * P.logJacobian2 u ^ m) := by
    rw [hScaleEq]
    ring
  rw [e]
  exact hmem

private theorem height_bound_or_degenerate {G : ℕ → ℕ} (hG : Good G) (hBoxEstimates3 : Size2.BoxEstimates G) (hAdmissible74 : FiniteAuxiliarySum G)
    (hGE : PointSpecialisationLift G) (hHG : GlobalHeightInequality2 G) (e : ℕ → ℕ → ℕ) (err : ℕ → ℕ → ℝ → ℝ)
    (hErr4 : PairLocalSumInequality e err) (he : ∀ g d, G g ≤ e g d) (hErrNonneg13 : ∀ g d L, 0 ≤ L → 0 ≤ err g d L)
    (g : ℕ) (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (m k N : ℕ) (f : Fin N → P.K)
    (p : Fin N → MvPolynomial (Fin (P.M + 1)) ℤ) (q : P.K) (hB : FormsBounded2 g P T m k f)
    (hF : ∀ i, IsDivisorialForm2 P m k (f i)) (hq : ∀ i, q * f i = aeval P.x (p i))
    (F : Type) [Field F] [NumberField F] (y : Fin (P.M + 1) → F) (hy : Specialises2 P.x y) :
    Exceptional2 (G (e (G g) (finrank ℚ F) + G g)) (y ∘ T) ∨ Exceptional2 (e (G g) (finrank ℚ F)) (y ∘ T) ∨
      logHeight (fun i => aeval y (p i)) / finrank ℚ F ≤ m * P.truncCount2 y +
        (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) +
          (m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F + G g) := by
  classical
  have hB1 := hB.1
  have hg : g ≤ G g := (hG.lowerTail g).le
  by_cases hf : f = 0
  · right; right
    have hEvalZero : (fun i => aeval y (p i)) = 0 := funext fun i =>
      hy _ (by rw [← hq i, hf, Pi.zero_apply, mul_zero])
    rw [hEvalZero, logHeight_zero, zero_div]
    have h1 := (importedCharts.trunc_count_properties P F y).2.1
    have h2 := logHeight_nonneg y
    have h3 := hErrNonneg13 (G g) (finrank ℚ F) _ (log_abs_discr_nonneg36 F)
    have h4 : (0 : ℝ) ≤ finrank ℚ F := Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ 1 / (g + 1) := by positivity
    have hCoefNonneg : (0 : ℝ) ≤ k + 1 / (g + 1) := by positivity
    have h7 : (0 : ℝ) ≤ m * err (G g) (finrank ℚ F) (Real.log |(discr F : ℝ)|) / finrank ℚ F :=
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) h3) h4
    have hMHeightNonneg : (0 : ℝ) ≤ m * P.truncCount2 y := mul_nonneg (Nat.cast_nonneg _) h1
    have hProdNonneg : (0 : ℝ) ≤ (k + 1 / (g + 1) : ℝ) * (logHeight y / finrank ℚ F) := mul_nonneg hCoefNonneg (div_nonneg h2 h4)
    have hGNonneg : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
    linarith
  obtain ⟨b, δ, hδ, hD, hScale47⟩ := exists_admissible_basis_change P T hB1
  have hB' : FormsBounded2 g (withDerivationBasis P b) T m k fun i => f i / δ ^ m := form_family_bounded_of_basis_change hScale47 hB
  have hF' : ∀ i, IsDivisorialForm2 (withDerivationBasis P b) m k (f i / δ ^ m) := fun i => basis_change_divisible hScale47 (hF i)
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hf
  have hf₀ : f i₀ / δ ^ m ≠ 0 := div_ne_zero hi₀ (pow_ne_zero _ hδ)
  have hf' : (fun i => f i / δ ^ m) ≠ 0 := fun h => hf₀ (congrFun h i₀)
  set d := finrank ℚ F
  have hle : G g ≤ e (G g) d + G g := Nat.le_add_left _ _
  rcases hGE (e (G g) d + G g) P T (pair_bounded_mono (hg.trans hle) hB1) F y hy with hE | ⟨z, hz, hzy⟩
  · exact Or.inl hE
  rcases hHG e err hErr4 g (withDerivationBasis P b) T m k N _ hB' hD hF' hf' F z hz with hE | hH
  · refine Or.inr (Or.inl ?_)
    have hc : z.val ∘ P.x ∘ T = y ∘ T := by rw [← hzy]; rfl
    exact hc ▸ hE
  right; right
  change logHeight (z.val ∘ fun i => f i / δ ^ m) / d ≤ m * P.truncCount2 (z.val ∘ P.x) +
    (k + 1 / (g + 1) : ℝ) * (logHeight (z.val ∘ P.x) / d) + _ at hH
  rw [hzy] at hH
  refine le_trans ?_ hH
  have hA := (hAdmissible74 g (withDerivationBasis P b) T m k N _ hB' hD).1
  have hmem : ∀ i, f i / δ ^ m ∈ z.A := fun i => hz _ (alg_of_size_mono2 hle (hA i))
  let E : IndependentParameterField := { K := P.K, τ := Fin P.n, y := P.x ∘ T, indep := hB1.2.1 }
  have hinv : (f i₀ / δ ^ m)⁻¹ ∈ z.A :=
    hz _ (alg_of_size_mono2 ((he (G g) d).trans (Nat.le_add_right _ _)) ((hBoxEstimates3.1 E (G g) _ _ (hA i₀) (hA i₀)).2.2.2.1))
  have hValOne : z.val 1 = 1 := by rw [val_eq_phi_of_mem23 z z.A.one_mem]; exact map_one z.φ
  have hw : (z.val ∘ fun i => f i / δ ^ m) ≠ 0 := by
    intro h0
    have h1 := val_mul_of_mem z (hmem i₀) hinv
    rw [mul_inv_cancel₀ hf₀, hValOne] at h1
    have h2 : z.val (f i₀ / δ ^ m) = 0 := congrFun h0 i₀
    rw [h2, zero_mul] at h1
    exact one_ne_zero h1
  have hxA : ∀ c, P.x c ∈ z.A := fun c => hz _ (alg_of_size_mono2 (hg.trans hle) (hB1.2.2.1 c))
  have hValComp : (fun c => z.val (P.x c)) = y := hzy
  have hp : logHeight (fun i => aeval y (p i)) ≤ logHeight (z.val ∘ fun i => f i / δ ^ m) := by
    refine log_height_le_of_cross_mul_eq hw fun i j => ?_
    have hK : aeval P.x (p i) * (f j / δ ^ m) = aeval P.x (p j) * (f i / δ ^ m) := by
      rw [← hq i, ← hq j]
      ring
    have hi := aeval_mem_and_val_eq5 z P.x hxA (p i)
    have hj := aeval_mem_and_val_eq5 z P.x hxA (p j)
    rw [hValComp] at hi hj
    simp only [Function.comp_apply]
    rw [← hi.2, ← hj.2, ← val_mul_of_mem z hi.1 (hmem j), ← val_mul_of_mem z hj.1 (hmem i), hK]
  exact div_le_div_of_nonneg_right hp (Nat.cast_nonneg _)

private theorem nested_growth_bounds_of_lift {G G' : ℕ → ℕ} (hL : Lift G G') (g d : ℕ) :
    g * G (G g + d) + G g ≤ G' (g + d) ∧ G (G (G g + d) + G g) ≤ G' (g + d) ∧ G (G g + d) ≤ G' (g + d) ∧
      G (G (G g) + G g) ≤ G' g ∧ G (G g) ≤ G' g := by
  have hG := hL.1
  have h0 : g ≤ G^[0] (g + d) := Nat.le_add_right g d
  have hd : d ≤ G^[0] (g + d) := Nat.le_add_left d g
  have h1 : G g ≤ G^[0 + 1] (g + d) := hG.growth_le_step h0
  have h2 : G g + d ≤ G^[0 + 1 + 1] (g + d) := hG.val_add_le h1 (hG.up hd (by norm_num))
  have h3 : G (G g + d) ≤ G^[0 + 1 + 1 + 1] (g + d) := hG.growth_le_step h2
  have h4 : g * G (G g + d) ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.val_prod_le_add (hG.up h0 (by norm_num)) h3
  have h5 : G (G g + d) + G g ≤ G^[0 + 1 + 1 + 1 + 1] (g + d) := hG.val_add_le h3 (hG.up h1 (by norm_num))
  have hgLeIterZero : g ≤ G^[0] g := le_rfl
  have hGLeIterOne : G g ≤ G^[0 + 1] g := hG.growth_le_step hgLeIterZero
  have hGGLeIterTwo : G (G g) ≤ G^[0 + 1 + 1] g := hG.growth_le_step hGLeIterOne
  have hSumLeIterThree : G (G g) + G g ≤ G^[0 + 1 + 1 + 1] g := hG.val_add_le hGGLeIterTwo (hG.up hGLeIterOne (by norm_num))
  exact ⟨hL.le (hG.val_add_le h4 (hG.up h1 (by norm_num))) (by norm_num), hL.le (hG.growth_le_step h5) (by norm_num),
    hL.le h3 (by norm_num), hL.le (hG.growth_le_step hSumLeIterThree) (by norm_num), hL.le hGGLeIterTwo (by norm_num)⟩

theorem assembled_main_proof : ArithmeticCore.ProofSteps.LiftedPairHeightBounds := by
  intro G G' hL hBoxEstimates3 hAdmissible74 hGE hHG
  have hG := hL.1
  refine ⟨fun hErr4 => ?_, fun hErr4 => ?_⟩
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have hmLe12 : m ≤ g := by have := hB.2.1; omega
    have hSize30 := nested_growth_bounds_of_lift hL g (finrank ℚ F)
    rcases height_bound_or_degenerate hG hBoxEstimates3 hAdmissible74 hGE hHG _ _ hErr4 (fun _ _ => le_rfl)
        (fun _ _ _ h => mul_nonneg (Nat.cast_nonneg _) (by linarith)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (exceptional_mono hSize30.2.2.2.1 hE)
    · exact Or.inl (exceptional_mono hSize30.2.2.2.2 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have hDisc := log_abs_discr_nonneg36 F
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast hmLe12
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast hSize30.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set A : ℝ := 1 + Real.log |(discr F : ℝ)|
      have hA : 1 ≤ A := by simp only [A]; linarith
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have s1 : m * (X * A) / finrank ℚ F ≤ m * (X * A) := div_le_self (by positivity) hd
      have s2 : m * (X * A) ≤ g * (X * A) := mul_le_mul_of_nonneg_right hm (by positivity)
      have hGLeMulA : (G g : ℝ) ≤ G g * A := le_mul_of_one_le_right (Nat.cast_nonneg _) hA
      have hMulLe : ((g : ℝ) * X + G g) * A ≤ G' (g + finrank ℚ F) * A := mul_le_mul_of_nonneg_right hk (by linarith)
      nlinarith
  · intro g P T m k N f p q hB hF _ hq F _ _ y hy
    have hmLe12 : m ≤ g := by have := hB.2.1; omega
    have hSize30 := nested_growth_bounds_of_lift hL g (finrank ℚ F)
    rcases height_bound_or_degenerate hG hBoxEstimates3 hAdmissible74 hGE hHG _ _ hErr4 (fun g' d => hG.1 (Nat.le_add_right g' d))
        (fun _ _ _ h => add_nonneg h (Nat.cast_nonneg _)) g P T m k N f p q hB hF hq F y hy
      with hE | hE | hH
    · exact Or.inl (exceptional_mono hSize30.2.1 hE)
    · exact Or.inl (exceptional_mono hSize30.2.2.1 hE)
    · refine Or.inr (le_trans hH ?_)
      beta_reduce
      have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
      have hm : (m : ℝ) ≤ g := by exact_mod_cast hmLe12
      have hk : (g : ℝ) * G (G g + finrank ℚ F) + G g ≤ G' (g + finrank ℚ F) := by exact_mod_cast hSize30.1
      set X : ℝ := ((G (G g + finrank ℚ F) : ℕ) : ℝ)
      set L : ℝ := Real.log |(discr F : ℝ)|
      have hX : 0 ≤ X := Nat.cast_nonneg _
      have e1 : m * (L + X) / finrank ℚ F = m * (L / finrank ℚ F) + m * X / finrank ℚ F := by ring
      have s1 : m * X / finrank ℚ F ≤ m * X := div_le_self (by positivity) hd
      have s2 : m * X ≤ g * X := mul_le_mul_of_nonneg_right hm hX
      linarith

end ArithmeticCore.ProofSteps
