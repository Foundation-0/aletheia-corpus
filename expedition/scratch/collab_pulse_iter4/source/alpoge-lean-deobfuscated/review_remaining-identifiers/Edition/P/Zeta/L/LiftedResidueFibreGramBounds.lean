/- Reading edition
Derives Gram lower bounds for support fibre limits over lifted integer residues and
infinity, including comparisons with reduced shifted approximants.
-/

module

public import P.Zeta.F.FiberElementPrimeApprox
public import P.Zeta.P.ProfileWindowEquivalence
public import P.Zeta.P.PerturbedFibreGramTransfer
public import P.Zeta.G.GenericFiberGramLift
public import P.Zeta.P.PrimePowerMatrixReduction
public import P.Zeta.P.PrimeResidueCollisionBounds
public import P.Zeta.L.LargePrimeThresholds
public import P.ZeroEstimates.S.ScalingParameterInequalities

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.LiftedResidueFibreBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates.EvaluationPoints ZetaTheory.IsAdmissibleZeta.isPadicScaling ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta ZetaTheory.IsAdmissibleZeta.GradedFamilies2

open Classical in
def residuePoints (P : Nat.Primes) {k : ℕ} (ν : Fin k → ℤ) : Finset (OnePoint (ZMod (P : ℕ))) :=
  Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))

open ZeroEstimates.Cone in
open Classical in
theorem lifted_residue_fibre_gram_lower (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ]
    [DecidableEq σ] (e : PairDecomposition Pl Rest σ) (st : σ → ℕ → ℝ → ℝ≥0)
    (hst : ∀ α, IsDecreasingProfile sc.n (st α)) (hle : ∀ α j μ, st α j μ ≤ 1) (hStepCompatibility : isInterlacedProfile e st)
    (lo hi : ℝ) (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi)
    (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ) (hhi : hi ≤ 19 / 10 * lo) (hlh : lo ≤ hi)
    (σ' : ℝ≥0) (hσ1 : 1 ≤ σ') (hSigmaLeLo : (σ' : ℝ) ≤ lo)
    (P : Nat.Primes) (hPrimeGeSeven : 7 ≤ (P : ℕ)) [Fact (P : ℕ).Prime]
    (E : σ → SampleDomain → ZMod ((P : ℕ) ^ sc.n)) (hE : Uniform2 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => (ν v : ZMod P))
    (s : ℤ) (hSNotNu : ∀ v, (ν v : ZMod P) ≠ (s : ZMod P))
    (x : Fin k → w.A.M.F) (jetFiltration2 y : w.A.M.F) {δ₁ η coords4 : ℝ} (hδ₁ : 0 ≤ δ₁)
    (hx : ∀ v : Fin k, ∃ fixedRemainder : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedRemainder ∧
      dist (w.A.restrictValue P (x v)) ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ fixedRemainder)) ≤ δ₁)
    (hxi : ∃ fixedTerm : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedTerm ∧
      dist (w.A.restrictValue P jetFiltration2) ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
        (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e.lo π)))
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ fixedTerm)) ≤ δ₁)
    (hy : dist (w.A.restrictValue P y) ((w.core P).shiftIncrement (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
          (((s : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))))) ≤ δ₁)
    (D : LocalModels.Data2 w.A.M (k + 1)) (hNormDzLe : ∀ u, norm2 (D.z u) ≤ coords4)
    (hDz : ∀ u : Fin k, dist (D.z u.castSucc) (σ' • x u) ≤ η)
    (hLastDistLe : dist (D.z (Fin.last k)) (hi.toNNReal • jetFiltration2) ≤ η)
    (hp : 16 * (sc.n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (hPLowerBound : 8 * √(sc.n : ℝ) * ((k + 1) * (coords4 + η + ((σ' : ℝ) + hi) * δ₁)) ≤ (P : ℕ))
    (z : OnePoint (algClosureZMod P) → (w.A.res P).M.F) (hz : ∀ v, z (intLiftPoints P ν v) = w.A.restrictValue P (D.z v.castSucc))
    (hzi : z OnePoint.infty = w.A.restrictValue P (D.z (Fin.last k))) :
    k * σ' * totalSelfEnergy sc.n st + hi * lowerTotalWeight e sc.n st - 2 * Fintype.card Pl -
        ((k + 1) * (η + ((σ' : ℝ) + hi) * δ₁) * norm2 y + δ₁ * ((k + 1) * (coords4 + η + ((σ' : ℝ) + hi) * δ₁))) ≤
      pairing2 (supportFiberLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (intLiftPoints P ν))) z
        ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) (w.A.restrictValue P y) := by
  have hOneLeSigmaPrime2 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hHiPos : (0 : ℝ) ≤ hi := by linarith
  have hHiCoe : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ hHiPos
  have hι : Function.Injective fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) :=
    fun a b h => hinj (OnePoint.coe_injective h)
  have hNcard : (residuePoints P ν).card = k := by
    rw [residuePoints, Finset.card_image_of_injective _ hι, Finset.card_univ, Fintype.card_fin]
  have hInftyNotMem : OnePoint.infty ∉ residuePoints P ν := by
    intro h
    rw [residuePoints, Finset.mem_image] at h
    obtain ⟨v, -, hWitness⟩ := h
    exact OnePoint.coe_ne_infty _ hWitness
  choose fixedRemainder hSpan2 using hx
  obtain ⟨fixedTerm, hXiRight⟩ := hxi
  obtain ⟨B, hB⟩ : ∃ B : Fin k → (w.core P).W'.M.F, ∀ u, B u = coneSum Finset.univ (Sum.elim
      (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
        ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
      (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) := ⟨_, fun u => rfl⟩
  obtain ⟨bi, hBi⟩ : ∃ bi : (w.core P).W'.M.F, bi = coneSum Finset.univ (Sum.elim
      (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e.lo π)))
      (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e (Sum.inr i))))) := ⟨_, rfl⟩
  have hFixedApprox : ∀ u, FixedByFiniteCoordStabilizer (fixedRemainder u) ∧ dist (w.A.restrictValue P (x u)) ((w.core P).shiftIncrement (B u ⊞₂ fixedRemainder u)) ≤ δ₁ := fun u => by
    rw [hB u]
    exact hSpan2 u
  have hFixedApproxZero : FixedByFiniteCoordStabilizer fixedTerm ∧ dist (w.A.restrictValue P jetFiltration2) ((w.core P).shiftIncrement (bi ⊞₂ fixedTerm)) ≤ δ₁ := by
    rw [hBi]
    exact hXiRight
  obtain ⟨zc, hZcProperty, hZcApprox⟩ : ∃ zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F,
      (∀ u, zc ((((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = σ' • (B u ⊞₂ fixedRemainder u)) ∧
        zc OnePoint.infty = hi.toNNReal • (bi ⊞₂ fixedTerm) := by
    refine ⟨fun v => if v = OnePoint.infty then hi.toNNReal • (bi ⊞₂ fixedTerm) else
      Function.extend (fun u : Fin k => (((ν u : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (fun u => σ' • (B u ⊞₂ fixedRemainder u)) (fun _ => 0) v, fun u => ?_, ?_⟩
    · simp only [if_neg (OnePoint.coe_ne_infty _)]
      exact hι.extend_apply _ _ u
    · exact if_pos rfl
  have hExistsAtEachPoint : ∀ v ∈ residuePoints P ν, ∃ fixedComponent : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer fixedComponent ∧
      zc v = σ' • (coneSum Finset.univ (Sum.elim
        (fun π => pairedCone (w.sys P hPrimeGeSeven) sc.n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π)) v)
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ fixedComponent) := by
    intro v hWitness
    rw [residuePoints, Finset.mem_image] at hWitness
    obtain ⟨u, -, rfl⟩ := hWitness
    exact ⟨fixedRemainder u, (hSpan2 u).1, by rw [hZcProperty u, hB u]⟩
  have hzI : ∃ ei' : (w.core P).W'.M.F, FixedByFiniteCoordStabilizer ei' ∧
      zc OnePoint.infty = hi.toNNReal • (coneSum Finset.univ (Sum.elim
        (fun π => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e.lo π)))
        (fun i => layeredDigitSum (w.sys P hPrimeGeSeven) sc.n (prefixProfile sc.n fun _ => 1) (E (e (Sum.inr i))))) ⊞₂ ei') :=
    ⟨fixedTerm, hXiRight.1, by rw [hZcApprox, hBi]⟩
  have hs' : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ insert OnePoint.infty (residuePoints P ν) := by
    rw [Finset.mem_insert, not_or]
    refine ⟨OnePoint.coe_ne_infty _, ?_⟩
    rw [residuePoints, Finset.mem_image]
    rintro ⟨v, -, hWitness⟩
    exact hSNotNu v (OnePoint.coe_injective hWitness)
  have hDistTransfer : ∀ (a : w.A.M.F) (b : (w.core P).W'.M.F), dist (w.A.restrictValue P a) ((w.core P).shiftIncrement b) ≤ δ₁ →
      norm2 b ≤ norm2 a + δ₁ := by
    intro a b hab
    rw [← (Core.gram_norm_pushforward (w.core P) b b).2, ← AuxiliaryTheory.ArithmeticModel.norm_reduce P a]
    have h2 := dist_triangle ((w.core P).shiftIncrement b) (w.A.restrictValue P a) 0
    rw [dist_comm ((w.core P).shiftIncrement b) (w.A.restrictValue P a)] at h2
    show dist ((w.core P).shiftIncrement b) 0 ≤ dist (w.A.restrictValue P a) 0 + δ₁
    linarith
  have hNormLeNormAddDist : ∀ (a b : w.A.M.F), norm2 a ≤ norm2 b + dist b a := by
    intro a b
    show dist a 0 ≤ dist b 0 + dist b a
    linarith [dist_triangle a b 0, dist_comm a b]
  have hNormZcLe : ∀ v ∈ insert OnePoint.infty (residuePoints P ν), norm2 (zc v) ≤ coords4 + η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v hWitness
    rw [Finset.mem_insert] at hWitness
    rcases hWitness with rfl | hWitness
    · rw [hZcApprox, MetricCone.normOf_smul, hHiCoe]
      have h1 := hDistTransfer jetFiltration2 _ hFixedApproxZero.2
      have h3 := hNormLeNormAddDist (hi.toNNReal • jetFiltration2) (D.z (Fin.last k))
      rw [MetricCone.normOf_smul, hHiCoe] at h3
      have h4 := hNormDzLe (Fin.last k)
      have h5 : hi * norm2 (bi ⊞₂ fixedTerm) ≤ hi * norm2 jetFiltration2 + hi * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 hHiPos
      have h6 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [hLastDistLe]
    · rw [residuePoints, Finset.mem_image] at hWitness
      obtain ⟨u, -, rfl⟩ := hWitness
      rw [hZcProperty u, MetricCone.normOf_smul]
      have h1 := hDistTransfer (x u) _ (hFixedApprox u).2
      have h3 := hNormLeNormAddDist (σ' • x u) (D.z u.castSucc)
      rw [MetricCone.normOf_smul] at h3
      have h4 := hNormDzLe u.castSucc
      have h5 : (σ' : ℝ) * norm2 (B u ⊞₂ fixedRemainder u) ≤ σ' * norm2 (x u) + σ' * δ₁ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg σ')
      have h6 : 0 ≤ hi * δ₁ := by positivity
      have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
      linarith [hDz u]
  have hwit := ZetaTheory.IsAdmissibleZeta.ProfileWindowEquivalence.layered_digit_sum_decomposition w sc e st hst hle hStepCompatibility lo hi hsupp hs1 hhi hlh σ' hσ1 hSigmaLeLo P hPrimeGeSeven
    E hE (residuePoints P ν) hInftyNotMem (by rw [hNcard]; exact hk) zc hExistsAtEachPoint hzI _ hs' hNormZcLe (by rw [hNcard]; exact hp)
    (by rw [hNcard]; exact hPLowerBound)
  rw [hNcard] at hwit
  have hDistZToLift : ∀ v, dist (z (intLiftPoints P ν v))
      ((w.core P).shiftIncrement (zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))) ≤
      η + ((σ' : ℝ) + hi) * δ₁ := by
    intro v
    rw [hz v, hZcProperty v, Core.pushforward_smul]
    have h1 := dist_triangle (w.A.restrictValue P (D.z v.castSucc)) (w.A.restrictValue P (σ' • x v))
      (σ' • (w.core P).shiftIncrement (B v ⊞₂ fixedRemainder v))
    rw [AuxiliaryTheory.ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul] at h1
    have h2 := w.reduceFiltration_dist_le P (D.z v.castSucc) (σ' • x v)
    rw [AuxiliaryTheory.ArithmeticModel.reduce_smul] at h2
    have h3 := mul_le_mul_of_nonneg_left (hFixedApprox v).2 (NNReal.coe_nonneg σ')
    have h4 : 0 ≤ hi * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [hDz v]
  have hDistInftyLe : dist (z OnePoint.infty) ((w.core P).shiftIncrement (zc OnePoint.infty)) ≤ η + ((σ' : ℝ) + hi) * δ₁ := by
    rw [hzi, hZcApprox, Core.pushforward_smul]
    have h1 := dist_triangle (w.A.restrictValue P (D.z (Fin.last k))) (w.A.restrictValue P (hi.toNNReal • jetFiltration2))
      (hi.toNNReal • (w.core P).shiftIncrement (bi ⊞₂ fixedTerm))
    rw [AuxiliaryTheory.ArithmeticModel.reduce_smul, MetricCone.dist_smul_smul, hHiCoe] at h1
    have h2 := w.reduceFiltration_dist_le P (D.z (Fin.last k)) (hi.toNNReal • jetFiltration2)
    rw [AuxiliaryTheory.ArithmeticModel.reduce_smul] at h2
    have h3 := mul_le_mul_of_nonneg_left hFixedApproxZero.2 hHiPos
    have h4 : 0 ≤ (σ' : ℝ) * δ₁ := by positivity
    have h7 : ((σ' : ℝ) + hi) * δ₁ = σ' * δ₁ + hi * δ₁ := by ring
    linarith [hLastDistLe]
  have hfin := ZetaTheory.IsAdmissibleZeta.FiniteApproximation.lifted_fibre_gram_lower_of_approx w P ν s zc _ hwit z hDistZToLift hDistInftyLe (w.A.restrictValue P y) hy
  rw [AuxiliaryTheory.ArithmeticModel.norm_reduce] at hfin
  have hsum : ∑ v ∈ insert OnePoint.infty (residuePoints P ν), norm2 (zc v) ≤
      (k + 1) * (coords4 + η + ((σ' : ℝ) + hi) * δ₁) := by
    calc ∑ v ∈ insert OnePoint.infty (residuePoints P ν), norm2 (zc v)
        ≤ ∑ _v ∈ insert OnePoint.infty (residuePoints P ν), (coords4 + η + ((σ' : ℝ) + hi) * δ₁) :=
          Finset.sum_le_sum hNormZcLe
      _ = (k + 1) * (coords4 + η + ((σ' : ℝ) + hi) * δ₁) := by
          rw [Finset.sum_const, Finset.card_insert_eq_ite, if_neg hInftyNotMem, hNcard, nsmul_eq_mul]
          push_cast
          ring
  have hm := mul_le_mul_of_nonneg_left hsum hδ₁
  unfold residuePoints at hm
  linarith

open Classical in
theorem shifted_approximant_fibre_gram_lower (hS : BandApproximantExists) (c₁ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (lo hi : ℝ), (∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) → hi ≤ 19 / 10 * lo → lo ≤ hi →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) {k : ℕ} (ν : Fin k → ℤ), Function.Injective ν → 3 ≤ k →
      (k : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) → (∀ u, (|ν u| : ℝ) ≤ H) →
    ∀ (σ' : ℝ≥0), 1 ≤ σ' → (σ' : ℝ) ≤ lo → 4 * hi ≤ k * σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N), Uniform2 (pair2 B' Z) → ∀ s : ℤ, (|s| : ℝ) ≤ H → (∀ u, s ≠ ν u) →
    ∀ D : LocalModels.Data2 w.A.M (k + 1), (∀ u : Fin k, D.g u.castSucc = shear6 (ν u)) →
      D.g (Fin.last k) = LocalModels.chartMatrix OnePoint.infty →
    ∀ η coords4 : ℝ, 0 ≤ η → η ≤ 5 * ((σ' : ℝ) + hi) → coords4 ≤ 10 * ((σ' : ℝ) + hi) * sc.T → (∀ u, norm2 (D.z u) ≤ coords4) →
      (∀ u : Fin k, dist (D.z u.castSucc) (σ' • (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z)) ≤ η) →
      dist (D.z (Fin.last k)) (hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ hi.toNNReal • partitionValue w.A.toEquivariantModel (restrictLower e B')) ≤ η →
    sc.ω.ForMostGoodPrimes (2 * (sc.T ^ c₁)⁻¹) fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      (∀ v, (ν v : ZMod P) ≠ (s : ZMod P)) ∧
      ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P ν v) = w.A.restrictValue P (D.z v.castSucc)) →
        z OnePoint.infty = w.A.restrictValue P (D.z (Fin.last k)) →
        k * σ' * totalSelfEnergy sc.n st + hi * lowerTotalWeight e sc.n st - 2 * Fintype.card Pl -
            ((k + 1) * (η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹) * norm2 ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) +
              (sc.T ^ c₁)⁻¹ * ((k + 1) * (coords4 + η + ((σ' : ℝ) + hi) * (sc.T ^ c₁)⁻¹))) ≤
          pairing2 (supportFiberLimit (P : ℕ) (insert OnePoint.infty (Finset.univ.image (intLiftPoints P ν))) z
            ((s : algClosureZMod P) : OnePoint (algClosureZMod P))) (w.A.restrictValue P ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o)))) := by
  obtain ⟨level, hL⟩ := ZetaTheory.IsAdmissibleZeta.FiberElementPrimeApprox.fiberElement_prime_approx_bound hS c₁
  refine ⟨level + c₁ + 8, ?_⟩
  intro c hc w sc g hBalance hG Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet lo hi hsupp hhi hlh J k ν hNuInj hk hkLeTPow
    hNuAbsLe2 σ' hσ1 hSigmaLeLo hKSigmaPrimeNonneg hΛ B' Z hNondegPair11 s hSLe5 hSNotNu D hGEq15 hTransferAux2 η coords4 hEtaLower5 hEtaEstimate hErrBound6 hNormDzLe hDz hLastDistLe
  have hT := sc.hundred_le_T
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith
  have hScaleBound := sc.threshold_le_half
  have hOneLeSigmaPrime2 : (1 : ℝ) ≤ σ' := by exact_mod_cast hσ1
  have hOneLeLo : (1 : ℝ) ≤ lo := hOneLeSigmaPrime2.trans hSigmaLeLo
  have hHiPos : (0 : ℝ) ≤ hi := by linarith
  have hLeTOfLeRoot : ∀ x : ℝ, x ≤ sc.T ^ ((1 : ℝ) / 100) → x ≤ sc.T := fun x hx => by
    have := Real.rpow_le_rpow_of_exponent_le hOneLeT (show (1 : ℝ) / 100 ≤ 1 by norm_num)
    rw [Real.rpow_one] at this
    linarith
  have hkLeT2 : (k : ℝ) ≤ sc.T := hLeTOfLeRoot _ hkLeTPow
  have hUX : Uniform2 fun o => liftAdd (B' o) (Z o) := Uniform2.comp hNondegPair11 shiftAdd_isBalanced
  have hTLeSigmaGT : sc.T ≤ (σ' : ℝ) * sc.G * sc.T := by
    have h1 : (1 : ℝ) ≤ (σ' : ℝ) * sc.G := by nlinarith
    nlinarith
  have hTPowLeLambda : sc.T ^ (c₁ + 2) ≤ sc.ω.Λ := by
    refine le_trans ?_ hΛ
    calc sc.T ^ (c₁ + 2) ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
      _ ≤ ((σ' : ℝ) * sc.G * sc.T) ^ c := pow_le_pow_left₀ (by linarith) hTLeSigmaGT c
  have hNuAux := ZetaTheory.IsAdmissibleZeta.PrimeResidueSeparation.most_primes_injective_and_avoid sc.ω c₁ ν hNuInj s hSNotNu hT hkLeTPow hLevelSet.one_le_height_of_totalRadius_pos hLevelSet.hLogHLe2
    hNuAbsLe2 hSLe5 hTPowLeLambda
  have hLApplied := hL c (by omega) w sc g hBalance hG e st m l L q₀ N Q H hLevelSet J ν hkLeTPow hNuAbsLe2 s hSLe5 B' Z hNondegPair11
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω hLApplied hNuAux) (two_mul _).symm.le ?_
  rintro P hPIn ⟨hl, hinj, hPCondition⟩
  refine ⟨hinj, hPCondition, fun z hz hzi => ?_⟩
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  obtain ⟨-, -, hBalanceBound, hBalanceAux, -, -, -, hBalanceLast⟩ := id hBalance.2
  have hOneLeBeta : 1 ≤ g.β := (one_le_pow₀ hOneLeT).trans hBalanceBound
  have hOneLeBetaT : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le hOneLeBeta hOneLeT
  have hPBounds := sc.bounded2 P hPIn
  have hHundredLeLo : (100 : ℝ) ≤ sc.lo := by
    have h1 : sc.T ≤ g.β * sc.T := by nlinarith
    have h2 : g.β * sc.T ≤ (g.β * sc.T) ^ c := le_self_pow₀ hOneLeBetaT (by omega)
    linarith
  have hPrimeGeSeven : 7 ≤ (P : ℕ) := by
    have : (7 : ℝ) ≤ (P : ℕ) := by linarith [hPBounds.1]
    exact_mod_cast this
  have hYNonneg : 0 ≤ sc.Y := by linarith [hPBounds.2]
  have hδ₁ : (sc.T ^ c₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hOneLeT)
  have hInvTPowNonneg : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
  obtain ⟨hp, hPLowerBound⟩ := ZetaTheory.IsAdmissibleZeta.LargePrimeThresholds.scale_error_bounds_le_prime (c := c) (n := sc.n) (k := k) (p := ((P : ℕ) : ℝ)) (by omega) hT hScaleBound
    hOneLeSigmaPrime2 sc.n_le_T2 hkLeT2 hHiPos hKSigmaPrimeNonneg hErrBound6 hEtaEstimate hδ₁ hΛ sc.Lambda_le_Y_sq hYNonneg (hBalanceLast.trans (mul_le_mul_of_nonneg_left hPBounds.1 (by norm_num)))
  have hq : ∀ α, (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.τ / 4 := by
    intro α
    have hQ := hLevelSet.alphaBound2 α
    have hBetaTSqLePow : (g.β * sc.T) ^ 2 ≤ (g.β * sc.T) ^ c := pow_le_pow_right₀ hOneLeBetaT (by omega)
    have hYPowNonneg : 0 ≤ sc.Y ^ sc.n := pow_nonneg hYNonneg _
    have hQPos : (0 : ℝ) < Q α := Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
    have hcard : (Fintype.card σ : ℝ) ≤ sc.T := hLeTOfLeRoot _ hLevelSet.card_le
    have hτ : g.β⁻¹ ≤ sc.τ := hBalance.1.2
    have hBetaPos : (0 : ℝ) < g.β := by linarith
    have h1 : 10 * sc.Y ^ sc.n / Q α ≤ 10 / (g.β * sc.T) ^ 2 := by
      rw [div_le_div_iff₀ hQPos (by positivity)]
      have : sc.Y ^ sc.n * (g.β * sc.T) ^ 2 ≤ Q α :=
        le_trans (mul_le_mul_of_nonneg_left hBetaTSqLePow hYPowNonneg) hQ
      linarith
    have h2 : sc.T * (10 / (g.β * sc.T) ^ 2) ≤ g.β⁻¹ / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num), inv_mul_eq_div, le_div_iff₀ hBetaPos]
      have hFortyLeBetaT : 40 ≤ g.β * sc.T := by
        have : sc.T ≤ g.β * sc.T := le_mul_of_one_le_left (by linarith) hOneLeBeta
        linarith
      have key : sc.T * 10 * 4 * g.β ≤ (g.β * sc.T) ^ 2 := by
        calc sc.T * 10 * 4 * g.β = 40 * (g.β * sc.T) := by ring
          _ ≤ (g.β * sc.T) * (g.β * sc.T) := mul_le_mul_of_nonneg_right hFortyLeBetaT (by positivity)
          _ = (g.β * sc.T) ^ 2 := by ring
      linarith [key]
    calc (Fintype.card σ : ℝ) * (10 * sc.Y ^ sc.n / Q α) ≤ sc.T * (10 / (g.β * sc.T) ^ 2) :=
          mul_le_mul hcard h1 (by positivity) (by linarith)
      _ ≤ g.β⁻¹ / 4 := h2
      _ ≤ sc.τ / 4 := by linarith
  have hCoordNeBound : ∀ α, prob (fun ω => lift2 (fun o => liftAdd (B' o) (Z o) α) ω ≠
      ∑ β, (1 : Matrix σ σ ℤ) α β * lift2 (fun o => liftAdd (B' o) (Z o) β) ω) ≤ sc.τ / 4 := by
    intro α
    have h0 : prob (fun ω => lift2 (fun o => liftAdd (B' o) (Z o) α) ω ≠
        ∑ β, (1 : Matrix σ σ ℤ) α β * lift2 (fun o => liftAdd (B' o) (Z o) β) ω) = 0 := by
      first
        | exact AuxiliaryTheory.PrimeCoordinates.FiniteProbability.prob_eq_zero_of_impossible (fun ω h => h (by simp [Matrix.one_apply]))
        | simp [Matrix.one_apply, pr]
    rw [h0]
    exact div_nonneg sc.tauPos.le (by norm_num)
  obtain ⟨E, hEProperty, hEBound, -⟩ := ZetaTheory.SelectedCoordinatePairs.PrimeReductionTransfer.exists_matrix_compatible_residues (1 : Matrix σ σ ℤ) hPIn
    (X := fun α o => liftAdd (B' o) (Z o) α) (X' := fun α o => liftAdd (B' o) (Z o) α) hUX hCoordNeBound hq
  have hTauCondition : Bounds5 sc.τ E (fun α => lift2 fun o => liftAdd (B' o) (Z o) α) :=
    ⟨hEProperty, fun α => (hEBound α).trans (by linarith [sc.tauPos])⟩
  obtain ⟨hxl, hIntervalAux, hLastCondition⟩ := hl hPrimeGeSeven E hTauCondition
  have hLastDistBound : dist (D.z (Fin.last k)) (hi.toNNReal • (partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂
      partitionValue w.A.toEquivariantModel (restrictLower e B'))) ≤ η := by
    rw [MetricCone.smul_box]
    exact hLastDistLe
  exact lifted_residue_fibre_gram_lower w sc e st (fun α => (J α).toBoundedStep) hLevelSet.le_one hLevelSet.interlacedProfile lo hi hsupp
    (fun α j μ h => ((J α).supp j μ h).1) hhi hlh σ' hσ1 hSigmaLeLo P hPrimeGeSeven E hEProperty hk ν hinj s hPCondition
    (fun u => (reweightedShearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) (ν u) N).Y (pair2 B' Z))
    (partitionValue w.A.toEquivariantModel (restrictLower e Z) ⊞₂ partitionValue w.A.toEquivariantModel (restrictLower e B'))
    ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) s).Y (fun o => liftAdd (B' o) (Z o))) hInvTPowNonneg hxl hIntervalAux hLastCondition D hNormDzLe hDz
    hLastDistBound hp hPLowerBound z hz hzi

end ZetaTheory.IsAdmissibleZeta.LiftedResidueFibreBounds
