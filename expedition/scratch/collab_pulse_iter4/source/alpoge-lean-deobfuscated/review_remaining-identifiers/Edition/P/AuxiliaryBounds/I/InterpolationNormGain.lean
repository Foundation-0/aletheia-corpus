/- Reading edition
Combines profile gaps, support windows and boundedness of the decreasing weight profiles
to bound below the gain in squared distance from zero between two generic fibres, up to a
shear error budget.
-/

module

public import P.AuxiliaryBounds.S.ShearGramLowerBoundBudget
public import P.AuxiliaryBounds.S.ScaledGridApproximant
public import P.AuxiliaryBounds.F.FibreInterpolationEnergyIncrement
public import P.AuxiliaryBounds.P.PrimeWeightingMostPrimesApi
public import P.AuxiliaryBounds.I.IntegerMatrixPencilExpansion
public import P.AuxiliaryBounds.S.ShearMatrixIntegralCertificates

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

variable (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scale12 lo hi supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)

theorem normSq_gain_lower_bound (hT : 100 ≤ T) (hn : ∀ P ∈ ω.S, n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hScaleLarge : 100 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (he₁ : e₁ ≤ scale12)
    (hScaledSqLeR : scale12 ^ 2 * T ^ 2 + 1 ≤ R) (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∀ P ∈ ω.S, ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hτ : 0 ≤ τ) (hTauLeErr : τ ≤ gatherBound) (hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * gatherBound ≤ 1 / 2)
    (hc : Function.Injective c) (hLogBound28 : ∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T ^ 2)
    (hMostPrimes3 : ω.ForMostGoodPrimes ε fun P => Function.Injective fun v => (c v : ZMod P))
    (hg : ∀ v, D.g v = shear6 (c v)) (hR : ∀ v, (D.R v : ℝ) ≤ R) (hfin : ∀ v, w.A.isFiniteBasic (D.z v))
    (hD : ∀ v, w.d.D (D.z v) ≤ B)
    (hCover18 : ∀ v, ω.ForMostGoodPrimes ε fun P => ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    (hε : (k + 2) * ε ≤ 1 / 2) (hΛ : ((k + 2) * (R + B + T + 100)) ^ 80 ≤ ω.Λ)
    {N : ℕ} [NeZero N] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid] (X : SampleDomain → ZMod N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid)
    (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T) (hCardSecondLe : (Fintype.card Grid : ℝ) ≤ Real.exp T) (hVNoneEq : V none = lift2 X)
    (hVLeft : ∀ a, determinedBy (V (some (.inl a))) T₀) (hV₁ : ∀ b', determinedBy (V (some (.inr b'))) T₁) :
    ∃ y : w.A.M.F, w.A.isFiniteBasic y ∧ IsIntegerStep y (shearGridSize scale12 T) ∧
      dist y (hi.toNNReal • partitionValue w.A.toEquivariantModel T₁) ≤ 3 ∧
      norm2 y ^ 2 ≤ shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ∧
      ∀ liftData3 : LocalModels.Data2 w.A.M (k + 1), (∀ v : Fin k, liftData3.g v.castSucc = D.g v) →
        (∀ v : Fin k, liftData3.z v.castSucc = D.z v) → (∀ v : Fin k, liftData3.R v.castSucc = D.R v) →
        liftData3.g (Fin.last k) = chartMatrix OnePoint.infty → liftData3.z (Fin.last k) = y →
        liftData3.R (Fin.last k) = shearGridSize scale12 T →
        2 * k * (hi * profileMassSum n (fun b' : σ₁ => b (some (.inr b'))) +
            positiveProfileGap n (b none) (b (some (.inr j)))) - shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
          norm2 (liftData3.supportFiltration.eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
  classical
  have hOneLeT : (1 : ℝ) ≤ T := le_trans (by norm_num) hT
  have hOneLeK : 1 ≤ k := by omega
  have hgi : intMatrixCast ℚ !![(0 : ℤ), 1; -1, 0] = chartMatrix (OnePoint.infty : OnePoint ℚ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [intMatrixCast, chartMatrix, Matrix.map_apply]
  have hdi : (!![(0 : ℤ), 1; -1, 0]).det = 1 := by simp [Matrix.det_fin_two]
  have hsi : (matrixHeight !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ Real.exp (T ^ 2) := by
    have h1 : matrixHeight !![(0 : ℤ), 1; -1, 0] ≤ 1 := by
      unfold matrixHeight
      refine Finset.sup_le fun q _ => ?_
      obtain ⟨a, b⟩ := q
      fin_cases a <;> fin_cases b <;> simp
    exact (by exact_mod_cast h1 : (matrixHeight !![(0 : ℤ), 1; -1, 0] : ℝ) ≤ 1).trans (Real.one_le_exp (sq_nonneg T))
  have hri : ∀ P : Nat.Primes, evalFirstRow !![(0 : ℤ), 1; -1, 0] (LocalModels.point2 (OnePoint.infty : OnePoint (algClosureZMod P))) = 0 := by
    intro P; simp [evalFirstRow, LocalModels.point2]
  have hSnocInjective : ω.ForMostGoodPrimes ε fun P => Function.Injective
      (Fin.snoc (α := fun _ => OnePoint (algClosureZMod P)) (FibreInterpolation.intLiftPoints P c) OnePoint.infty) := by
    refine PrimeWeights2.ForMostGoodPrimes.mono ω hMostPrimes3 le_rfl fun P _ hP => ?_
    haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
    intro u v huv
    induction u using Fin.lastCases with
    | last =>
      induction v using Fin.lastCases with
      | last => rfl
      | cast v => simp [FibreInterpolation.intLiftPoints] at huv
    | cast u =>
      induction v using Fin.lastCases with
      | last => simp [FibreInterpolation.intLiftPoints] at huv
      | cast v =>
        simp only [Fin.snoc_castSucc, FibreInterpolation.intLiftPoints] at huv
        have h1 : (c u : algClosureZMod P) = (c v : algClosureZMod P) := OnePoint.coe_injective huv
        congr 1
        apply hP
        have hu : (c u : algClosureZMod P) = algebraMap (ZMod P) (algClosureZMod P) (c u : ZMod P) := by simp
        have hWitness : (c v : algClosureZMod P) = algebraMap (ZMod P) (algClosureZMod P) (c v : ZMod P) := by simp
        rw [hu, hWitness] at h1
        exact (algebraMap (ZMod P) (algClosureZMod P)).injective h1
  have hPairAux := main_transfer_bound w b V none (some (.inr j)) c D hOneLeT hOneLeK hLogBound28 hg hR hfin hD hExistsApproximation hCover18 _ hdi hsi
    (fun _ => OnePoint.infty) hri hSnocInjective hε hΛ
  clear hΛ
  have hThreeLeKReal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkPos : 0 < k := by omega
  have hEpsLtOne : ε < 1 := by
    by_contra h
    push_neg at h
    have : (5 : ℝ) ≤ k + 2 := by linarith
    nlinarith
  have heOneNonneg : 0 ≤ e₁ := by
    obtain ⟨P, hP, hQ⟩ := PrimeWeights2.ForMostGoodPrimes.exists ω (hCover18 ⟨0, hkPos⟩) hEpsLtOne
    obtain ⟨E, hE⟩ := hExistsApproximation P hP
    exact dist_nonneg.trans (hQ E hE)
  have hB0 : 0 ≤ B := (w.d.D_nonneg (hfin ⟨0, hkPos⟩)).trans (hD ⟨0, hkPos⟩)
  have h3 := hNondegData.1
  have hT₁ : Loc T₁ := Loc.of_determined h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
  have hNPos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hEntropyTOneLeThreeT : H T₁ ≤ 3 * T := by
    have h1 : H T₁ ≤ H (fun ω => (X ω, T₀ ω, T₁ ω)) :=
      entropy_le_of_measurable h3 fun ω ω' h => (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    rw [Uniform2.H hNondegData] at h1
    refine h1.trans ?_
    simp only [Fintype.card_prod, ZMod.card, Nat.cast_mul]
    rcases (Nat.cast_nonneg (α := ℝ) (Fintype.card Nodes * Fintype.card Grid)).eq_or_lt with h0 | h0
    · have : ((N : ℝ) * ((Fintype.card Nodes : ℝ) * Fintype.card Grid)) = 0 := by
        push_cast at h0; rw [← h0]; ring
      rw [this, Real.log_zero]; linarith
    · push_cast at h0
      have hpos : (0 : ℝ) < N * ((Fintype.card Nodes : ℝ) * Fintype.card Grid) := mul_pos hNPos h0
      rw [Real.log_le_iff_le_exp hpos]
      have hExpThree : Real.exp (3 * T) = Real.exp T * (Real.exp T * Real.exp T) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
      rw [hExpThree]
      have hScaleCardNonneg : (0 : ℝ) ≤ Fintype.card Nodes := Nat.cast_nonneg _
      have hIdxCardNonneg : (0 : ℝ) ≤ Fintype.card Grid := Nat.cast_nonneg _
      exact mul_le_mul hN (mul_le_mul hCardLe35 hCardSecondLe hIdxCardNonneg (Real.exp_pos T).le) (mul_nonneg hScaleCardNonneg hIdxCardNonneg) (Real.exp_pos T).le
  obtain ⟨y, hfy, hyLower, hyUpper, hdy, hyAux, hny⟩ :=
    exists_scaled_grid_approx w hT hScaleLarge (hlo.trans hlh) hhi hT₁ (by linarith)
  have hTermNonneg : 0 ≤ shearErrorBound scale12 T gatherBound (Fintype.card (Option (σ₀ ⊕ σ₁))) k := by
    unfold shearErrorBound entropyScale; positivity
  refine ⟨y, hfy, hyLower, hdy, ?_, ?_⟩
  · unfold shearErrorBudget
    have : 0 ≤ 100 * (k : ℝ) ^ 2 * (e₁ + 3) * scale12 * T := by positivity
    linarith
  intro liftData3 hEq hDV hConstBound hgl hz2 hRadius
  have hLastRadiusLeR : (liftData3.R (Fin.last k) : ℝ) ≤ R := by
    rw [hRadius]; unfold shearGridSize
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ scale12 ^ 2 * T ^ 2 by positivity)
    linarith only [h1, hScaledSqLeR]
  have hLastDLeBAddR : w.d.D (liftData3.z (Fin.last k)) ≤ B + R := by
    rw [hz2]
    have hTenThousandLeProduct : 10000 ≤ scale12 * T := by nlinarith only [hScaleLarge, hT]
    have h1 : hi * T ≤ scale12 * T := mul_le_mul_of_nonneg_right hhi (by linarith only [hT])
    have h2 : scale12 ≤ scale12 * T := by nlinarith only [hScaleLarge, hT]
    have h3 : 10000 * (scale12 * T) ≤ (scale12 * T) * (scale12 * T) :=
      mul_le_mul_of_nonneg_right hTenThousandLeProduct (by linarith only [hTenThousandLeProduct])
    have h4 : (scale12 * T) * (scale12 * T) = scale12 ^ 2 * T ^ 2 := by ring
    linarith only [hyUpper, h1, h2, h3, h4, hTenThousandLeProduct, hhi, hScaledSqLeR, hB0]
  obtain ⟨P, hPIn, hCastInj, hPSpec, hSurj, hInd, hLow⟩ :=
    hPairAux liftData3 hEq hDV hConstBound (hgl.trans hgi.symm) hLastRadiusLeR (by rw [hz2]; exact hfy) hLastDLeBAddR
  haveI : Fact (P : ℕ).Prime := ⟨P.2⟩
  have hinj : Function.Injective fun v => (c v : ZMod P) := by
    intro u v huv
    have h1 : (c u : algClosureZMod P) = (c v : algClosureZMod P) := by
      have hu : (c u : algClosureZMod P) = algebraMap (ZMod P) (algClosureZMod P) (c u : ZMod P) := by simp
      have hWitness : (c v : algClosureZMod P) = algebraMap (ZMod P) (algClosureZMod P) (c v : ZMod P) := by simp
      rw [hu, hWitness]; exact congrArg _ huv
    have h2 := hCastInj (a₁ := u.castSucc) (a₂ := v.castSucc) (by simp [FibreInterpolation.intLiftPoints, castPointsToClosure, h1])
    exact Fin.castSucc_injective _ h2
  have hnd : FibreInterpolation.intLiftPointsWithInfty P c =
      Fin.snoc (α := fun _ => OnePoint (algClosureZMod P)) (FibreInterpolation.intLiftPoints P c) OnePoint.infty := by
    funext v
    induction v using Fin.lastCases with
    | last => simp [FibreInterpolation.intLiftPointsWithInfty]
    | cast v => simp [FibreInterpolation.intLiftPointsWithInfty]
  exact FibreInterpolation.energy_increment_lower_bound w j b V c D P hPIn hT (hn P hPIn) hcard hb hScaleLarge hLowerBound17 he₁ hsupp hPrimeCondition3 hint hk
    hEval13 hlo hlh hhi hV hPSpec hτ hTauLeErr hCardErrLeHalf heOneNonneg hinj hSurj X T₀ T₁ hNondegData hN hCardLe35 hCardSecondLe hVNoneEq hVLeft hV₁ y (hyAux P) liftData3 hDV hz2
    (fun z hz => by rw [hnd] at hz ⊢; exact hLow z hz _) (fun z hz => hInd z hz _)

end ZeroEstimates
