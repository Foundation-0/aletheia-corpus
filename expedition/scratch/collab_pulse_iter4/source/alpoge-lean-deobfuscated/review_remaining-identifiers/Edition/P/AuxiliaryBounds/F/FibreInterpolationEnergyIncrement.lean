/- Reading edition
Bounds norms of fibre interpolations by sums, gives elementary square comparison
inequalities, relates integer lifts to algebraic closure points, and assembles these into
a lower bound for an energy increment.
-/

module

public import P.AuxiliaryBounds.S.ShearGramLowerBoundBudget
public import P.AuxiliaryBounds.S.ShearEstimatesWithWindowedGaps
public import P.AuxiliaryBounds.S.ShearedConeInterpolationEstimate
public import P.AuxiliaryBounds.L.LogMeasureSupportIdentities
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumGramAndDistanceBounds
public import P.AuxiliaryBounds.I.IndependentShiftedResiduesAndDigits

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal
namespace ZeroEstimates
namespace FibreInterpolation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels

theorem forty_sigma_le_two_hundred_sq {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (s : OnePoint (PrimeFieldClosure p)) :
    supportFiberLimit p (N.map (AuxiliaryTheory.PrimeCoordinates.embed2 p)) (fun _ => (0 : M.F)) s = 0 := by
  have h1 := supportFiberLimit_prime_smul (M := M) (p := p) (z := fun _ => (0 : M.F)) (s := s) N 1
  have h2 := norm_supportFiberLimit_indep (M := M) p (N.map (AuxiliaryTheory.PrimeCoordinates.embed2 p)) (fun _ => (0 : M.F)) (invFrobeniusPow p 1 s) s
  simp only [MetricCone.smul_zero2] at h1
  rw [h1, normOf_smul] at h2
  have hp : (1 : ℝ) < ((p : ℝ≥0) ^ 1 : ℝ≥0) := by
    have := (Fact.out : p.Prime).one_lt
    simp only [pow_one, NNReal.coe_natCast]
    exact_mod_cast this
  have h0 : norm2 (supportFiberLimit p (N.map (AuxiliaryTheory.PrimeCoordinates.embed2 p)) (fun _ => (0 : M.F)) s) = 0 := by
    have hn := normOf_nonneg (supportFiberLimit p (N.map (AuxiliaryTheory.PrimeCoordinates.embed2 p)) (fun _ => (0 : M.F)) s)
    nlinarith
  exact dist_eq_zero.mp h0

theorem norm_fibreInterp_le_sum {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (N : Finset (OnePoint (ZMod p)))
    (z : OnePoint (ZMod p) → M.F) (s : OnePoint (ZMod p)) : norm2 (fibreInterp p N z s) ≤ ∑ v ∈ N, norm2 (z v) := by
  unfold fibreInterp
  have hl := dist_supportFiberLimit_le (M := M) p (N.map (AuxiliaryTheory.PrimeCoordinates.embed2 p)) (fun v => z (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 p) v))
    (fun _ => 0) (AuxiliaryTheory.PrimeCoordinates.embed2 p s)
  rw [forty_sigma_le_two_hundred_sq] at hl
  refine hl.trans (le_of_eq ?_)
  rw [Finset.sum_map]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 p).injective v]
  rfl

theorem sq_sub_le_sq_of_close {A A' δ M : ℝ} (hA : 0 ≤ A) (hA' : 0 ≤ A') (hδ : 0 ≤ δ) (hALower4 : A' - δ ≤ A)
    (hM : A' ≤ M) : A' ^ 2 - 2 * M * δ ≤ A ^ 2 := by
  rcases le_or_gt δ A' with h | h
  · nlinarith
  · nlinarith

theorem supportFiberLimit_zero2 {B B' δ M : ℝ} (hB : 0 ≤ B) (hBUpper4 : B ≤ B' + δ) (hM : B' ≤ M) (hδ : 0 ≤ δ) :
    B ^ 2 ≤ B' ^ 2 + 2 * M * δ + δ ^ 2 := by
  nlinarith

variable (w : Setup2) {ω : PrimeWeights2} {n : ℕ} {T scale12 lo hi supportUpper τ gatherBound ε e₁ R B : ℝ} {σ₀ σ₁ : Type} [Fintype σ₀]
  [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁] (j : σ₁) (b : Option (σ₀ ⊕ σ₁) → ℕ → ℝ → ℝ≥0) {k : ℕ}
  (V : Option (σ₀ ⊕ σ₁) → SampleDomain → ℤ) (c : Fin k → ℤ) (D : LocalModels.Data2 w.A.M k)

def intLiftPoints (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin k → OnePoint (algClosureZMod P) :=
  fun v => ((c v : algClosureZMod P) : OnePoint (algClosureZMod P))

def intLiftPointsWithInfty (P : Nat.Primes) {k : ℕ} (c : Fin k → ℤ) : Fin (k + 1) → OnePoint (algClosureZMod P) :=
  fun v => Fin.lastCases OnePoint.infty (intLiftPoints P c) v

theorem norm_fibreInterp_eq_support (P : Nat.Primes) [Fact (P : ℕ).Prime] (C : Finset (OnePoint (ZMod P)))
    (Z : OnePoint (ZMod P) → (w.core P).W'.M.F) (r : OnePoint (ZMod P)) :
    norm2 (fibreInterp (P : ℕ) C Z r) = norm2 (supportFiberLimit (P : ℕ) (C.map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)))
      (fun s => (w.core P).shiftIncrement (Z (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s))) (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) r)) := by
  rw [← ((w.core P).pushforward_gram_and_norm_from_zero (fibreInterp (P : ℕ) C Z r) 0).2]
  unfold fibreInterp Core.shiftIncrement
  rw [supportFiberLimit_map]

theorem embedding_intCast (P : Nat.Primes) [Fact (P : ℕ).Prime] (u : ℤ) :
    AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P) ((u : ZMod P) : OnePoint (ZMod P)) = ((u : algClosureZMod P) : OnePoint (algClosureZMod P)) := by
  simp [AuxiliaryTheory.PrimeCoordinates.embed2]

open Classical in
theorem energy_increment_lower_bound (P : Nat.Primes) (hPMem5 : P ∈ ω.S) (hT : 100 ≤ T) (hn : n * Real.log P ≤ T)
    (hcard : (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) ≤ T) (hb : ∀ α, IsDecreasingProfile n (b α))
    (hScaleLarge : 100 ≤ scale12) (hLowerBound17 : ∀ α m μ, (b α m μ : ℝ) ≤ scale12) (he₁ : e₁ ≤ scale12)
    (hsupp : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < supportUpper)
    (hPrimeCondition3 : ∀ P ∈ ω.S, supportUpper ≤ (P : ℝ))
    (hint : ∀ m μ, b (some (.inr j)) m μ ≤ b none m μ ∧ b none (m + 1) μ ≤ b (some (.inr j)) m μ) (hk : 3 ≤ k)
    (hEval13 : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / k ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧ (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ)
    (hlo : 1 ≤ lo) (hlh : lo ≤ hi) (hhi : hi ≤ scale12) (hV : ∀ α, Loc (V α))
    (hExistsApproximation : ∃ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V)
    (hτ : 0 ≤ τ) (hTauLeErr : τ ≤ gatherBound) (hCardErrLeHalf : 8 * Fintype.card (Option (σ₀ ⊕ σ₁)) * gatherBound ≤ 1 / 2)
    (he₀ : 0 ≤ e₁) (hinj : Function.Injective fun v => (c v : ZMod P))
    (hCover18 : ∀ v, ∀ E : Option (σ₀ ⊕ σ₁) → SampleDomain → ZMod ((P : ℕ) ^ n), Bounds5 τ E V →
      dist (w.A.restrictValue P (D.z v)) (w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n)))) ≤ e₁)
    {N : ℕ} [NeZero N] {Nodes Grid : Type} [Fintype Nodes] [Fintype Grid] (X : SampleDomain → ZMod N) (T₀ : SampleDomain → Nodes) (T₁ : SampleDomain → Grid)
    (hNondegData : Uniform2 fun ω => (X ω, T₀ ω, T₁ ω)) (hN : (N : ℝ) ≤ Real.exp T)
    (hCardLe35 : (Fintype.card Nodes : ℝ) ≤ Real.exp T) (hCardSecondLe : (Fintype.card Grid : ℝ) ≤ Real.exp T) (hVNoneEq : V none = lift2 X)
    (hVLeft : ∀ a, determinedBy (V (some (.inl a))) T₀) (hV₁ : ∀ b', determinedBy (V (some (.inr b'))) T₁)
    (y : w.A.M.F) (hy : dist (w.A.restrictValue P y) (hi.toNNReal • partitionValue (w.A.res P) T₁) ≤ 3)
    (liftData3 : LocalModels.Data2 w.A.M (k + 1)) (h2 : ∀ v : Fin k, liftData3.z v.castSucc = D.z v) (h5 : liftData3.z (Fin.last k) = y)
    (affine_height_le_projection_add_const : ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPointsWithInfty P c v) = w.A.restrictValue P (liftData3.z v)) →
      norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPointsWithInfty P c)) z OnePoint.infty) ^ 2 ≤ norm2 (liftData3.supportFiltration.eval2 (0, 1)) ^ 2 + 1)
    (affine_height_linear_forms_le_add_const : ∀ z : OnePoint (algClosureZMod P) → (w.A.res P).M.F, (∀ v, z (intLiftPoints P c v) = w.A.restrictValue P (D.z v)) →
      norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 ≤ norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) z OnePoint.infty) ^ 2) :
    2 * k * (hi * profileMassSum n (fun b' : σ₁ => b (some (.inr b'))) +
        positiveProfileGap n (b none) (b (some (.inr j)))) - shearErrorBudget scale12 T gatherBound e₁ (Fintype.card (Option (σ₀ ⊕ σ₁))) k ≤
      norm2 (liftData3.supportFiltration.eval2 (0, 1)) ^ 2 - norm2 (D.supportFiltration.eval2 (0, 1)) ^ 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hPMem5
  obtain ⟨E, hE⟩ := hExistsApproximation
  have hEVCond : Bounds5 gatherBound E V := ⟨hE.1, fun α => (hE.2 α).trans hTauLeErr⟩
  set S := w.sys P h7 with hS
  set x := shearedFieldElement S n b E none (some (.inr j)) with hx
  set nodeSet : Finset (OnePoint (ZMod P)) := Finset.univ.image fun v => ((c v : ZMod P) : OnePoint (ZMod P)) with hBoxDef4
  have hNodeInjective : Function.Injective fun v => ((c v : ZMod P) : OnePoint (ZMod P)) :=
    fun a a' h => hinj (OnePoint.coe_injective h)
  have hNcard : nodeSet.card = k := by
    rw [hBoxDef4, Finset.card_image_of_injective _ hNodeInjective]; simp
  have hInftyNotMemNodes : (OnePoint.infty : OnePoint (ZMod P)) ∉ nodeSet := by simp [hBoxDef4]
  have hk' : 3 ≤ nodeSet.card := hNcard ▸ hk
  have hSupportOneLtMuLtP : ∀ α m μ, b α m μ ≠ 0 → 1 < μ ∧ μ < ((P : ℕ) : ℝ) := fun α m μ h =>
    ⟨(hsupp α m μ h).1, (hsupp α m μ h).2.trans_le (hPrimeCondition3 P hPMem5)⟩
  have hDiffSupportBounds : ∀ m μ, (b none m μ : ℝ) - b (some (.inr j)) m μ ≠ 0 → (lo ≤ μ ∧ μ ≤ hi) ∧
      2 * μ / nodeSet.card ≤ (b none m μ : ℝ) - b (some (.inr j)) m μ ∧
        (b none m μ : ℝ) - b (some (.inr j)) m μ ≤ μ := by
    rw [hNcard]; exact hEval13
  have hOneLeT : (1 : ℝ) ≤ T := by linarith
  have hNodeEstimate := shear_estimate_of_windowed_gap S j b nodeSet w.uniform_zilber_pink_of_reduction hOneLeT hn hcard hb hLowerBound17 hSupportOneLtMuLtP hint hInftyNotMemNodes hk' hDiffSupportBounds (by linarith) hlh hhi
    E hE.1
  have wi := sheared_cone_interp_estimate S j b nodeSet w.uniform_zilber_pink_of_reduction hOneLeT hn hcard hb hLowerBound17 hSupportOneLtMuLtP hint hInftyNotMemNodes hk' hDiffSupportBounds (by linarith) hlh hhi
    (le_trans hτ hTauLeErr) hCardErrLeHalf X T₀ T₁ hNondegData hN hCardLe35 hCardSecondLe V hVNoneEq (fun a => ⟨hV _, hVLeft a⟩) (fun b' => ⟨hV _, hV₁ b'⟩) E hEVCond
  have hcong : ∀ v, x (((c v : ZMod P)).val : ℤ) = x (c v) := fun v =>
    hNodeEstimate.1 _ _ ((ZMod.intCast_eq_intCast_iff _ _ _).mp (by simp))
  have hCoreAtNodes : ∀ v, (w.core P).shiftIncrement (x (c v)) =
      w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := fun v => by
    rw [w.conePoint_eq_core_shift P h7]; rfl
  have hx0 : ∀ s, norm2 (x s) ≤ scale12 * T := by
    intro s
    have h1 := hNodeEstimate.2.1 s
    have h2 := hNodeEstimate.2.1 0
    have hXZeroEq : x 0 = Cone.coneSum2 S n b fun o α => E α o := by
      simp [hx, shearedFieldElement, rowShear2]
    have h3 : norm2 (x 0) ≤ scale12.toNNReal * √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) := by
      rw [hXZeroEq]
      refine Cone.norm_cone_sum_le S hb (fun α μ _ => ?_) hE.1
      exact (Real.le_toNNReal_iff_coe_le (by linarith)).mpr (hLowerBound17 α 0 μ)
    have hsq : √(Fintype.card (Option (σ₀ ⊕ σ₁)) * n * Real.log (P : ℕ)) ≤ T := by
      rw [Real.sqrt_le_left (by linarith)]
      have hl : 0 ≤ (n : ℝ) * Real.log (P : ℕ) :=
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Fact.out : (P : ℕ).Prime).one_le))
      calc (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * n * Real.log (P : ℕ)
          = (Fintype.card (Option (σ₀ ⊕ σ₁)) : ℝ) * (n * Real.log (P : ℕ)) := by ring
        _ ≤ T * T := mul_le_mul hcard hn hl (by linarith)
        _ = T ^ 2 := by ring
    have heq : norm2 (x s) = norm2 (x 0) := by
      have := normOf_nonneg (x s); have := normOf_nonneg (x 0)
      nlinarith [h1, h2]
    rw [heq]
    refine h3.trans ?_
    rw [Real.coe_toNNReal _ (by linarith)]
    exact mul_le_mul_of_nonneg_left hsq (by linarith)
  have hEmbeddingInfty : AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P) (OnePoint.infty : OnePoint (ZMod P)) = OnePoint.infty := by
    simp [AuxiliaryTheory.PrimeCoordinates.embed2]
  have hNodeEqEmbedding : ∀ v, intLiftPoints P c v = AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) ((c v : ZMod P) : OnePoint (ZMod P)) := fun v =>
    (embedding_intCast P (c v)).symm
  have hEmbeddedNodesInjective : Function.Injective (intLiftPoints P c) := fun a a' h => by
    rw [hNodeEqEmbedding, hNodeEqEmbedding] at h
    exact hNodeInjective ((AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective h)
  have hInvEmbeddingNode : ∀ v, Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P)) (intLiftPoints P c v) =
      ((c v : ZMod P) : OnePoint (ZMod P)) := fun v => by
    rw [hNodeEqEmbedding]; exact Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective _
  have hInvFunInfty : Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ) (K := algClosureZMod P)) OnePoint.infty = OnePoint.infty := by
    rw [← hEmbeddingInfty]; exact Function.leftInverse_invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)).injective _
  have hMapNodesEqImage : nodeSet.map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) = Finset.univ.image (intLiftPoints P c) := by
    rw [hBoxDef4, Finset.map_eq_image, Finset.image_image]
    exact Finset.image_congr fun v _ => (hNodeEqEmbedding v).symm
  have hMapImage : (insert OnePoint.infty nodeSet).map (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) = Finset.univ.image (intLiftPointsWithInfty P c) := by
    rw [Finset.map_insert, hMapNodesEqImage]
    ext s
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_succ', intLiftPointsWithInfty,
      Fin.lastCases_castSucc, Fin.lastCases_last, hEmbeddingInfty]
    tauto
  set z : OnePoint (algClosureZMod P) → (w.A.res P).M.F := Function.extend (intLiftPoints P c) (fun v => w.A.restrictValue P (D.z v)) 0
    with hzDef
  have hz : ∀ v, z (intLiftPoints P c v) = w.A.restrictValue P (D.z v) := fun v => hEmbeddedNodesInjective.extend_apply _ _ v
  set updatedZ := Function.update z OnePoint.infty (w.A.restrictValue P y) with extendedValues
  have hPointsNeInfty : ∀ v, intLiftPoints P c v ≠ OnePoint.infty := fun v => OnePoint.coe_ne_infty _
  have hzI : ∀ v, updatedZ (intLiftPointsWithInfty P c v) = w.A.restrictValue P (liftData3.z v) := by
    intro v
    induction v using Fin.lastCases with
    | last => simp [extendedValues, intLiftPointsWithInfty, h5]
    | cast u => simp [extendedValues, intLiftPointsWithInfty, Function.update_of_ne (hPointsNeInfty u), hz, h2]
  set F₁ := hi.toNNReal • partitionValue (w.core P).W' T₁ with hExpansion9
  set nodeValues3 : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).shiftIncrement (extendByZeroAtInfinity2 x (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s)) with hfw
  set nodeValues2 : OnePoint (algClosureZMod P) → (w.A.res P).M.F := fun s =>
    (w.core P).shiftIncrement (Function.update (extendByZeroAtInfinity2 x) OnePoint.infty F₁ (Function.invFun (AuxiliaryTheory.PrimeCoordinates.embed2 (P : ℕ)) s))
    with updatedValues
  have hNodeValuesEq : ∀ v, nodeValues3 (intLiftPoints P c v) = w.coneSum2 P n b (rowShear2 E none (some (.inr j)) (c v : ZMod ((P : ℕ) ^ n))) := by
    intro v
    simp only [hfw, hInvEmbeddingNode]
    rw [← hCoreAtNodes, ← hcong]
    rfl
  have hCastSuccEval : ∀ v, nodeValues2 (intLiftPointsWithInfty P c v.castSucc) = nodeValues3 (intLiftPoints P c v) := by
    intro v
    simp only [updatedValues, hfw, intLiftPointsWithInfty, Fin.lastCases_castSucc, hInvEmbeddingNode]
    rw [Function.update_of_ne (OnePoint.coe_ne_infty _)]
  have hLocTOne : Loc T₁ := hNondegData.1.comp (fun t => t.2.2)
  have hPointsInjective : Function.Injective (intLiftPointsWithInfty P c) := by
    intro a a' h
    induction a using Fin.lastCases with
    | last =>
      induction a' using Fin.lastCases with
      | last => rfl
      | cast u' => simp [intLiftPointsWithInfty] at h; exact absurd h.symm (hPointsNeInfty u')
    | cast u =>
      induction a' using Fin.lastCases with
      | last => simp [intLiftPointsWithInfty] at h; exact absurd h (hPointsNeInfty u)
      | cast u' => simp only [intLiftPointsWithInfty, Fin.lastCases_castSucc] at h; rw [hEmbeddedNodesInjective h]
  have hFiberLimitDist : dist (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) z OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) nodeValues3 OnePoint.infty) ≤ k * e₁ := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hEmbeddedNodesInjective h]
    calc ∑ v, dist (z (intLiftPoints P c v)) (nodeValues3 (intLiftPoints P c v)) ≤ ∑ _v : Fin k, e₁ :=
          Finset.sum_le_sum fun v _ => by rw [hz, hNodeValuesEq]; exact hCover18 v E hE
      _ = k * e₁ := by simp
  have hF₁ : (w.core P).shiftIncrement F₁ = hi.toNNReal • partitionValue (w.A.res P) T₁ := by
    rw [hExpansion9, Core.shift_increment_smul, Core.pushforward_partition_element _ hLocTOne]
  have hInftyLimitDist : dist (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPointsWithInfty P c)) updatedZ OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPointsWithInfty P c)) nodeValues2 OnePoint.infty) ≤ k * e₁ + 3 := by
    refine (dist_supportFiberLimit_le _ _ _ _ _).trans ?_
    rw [Finset.sum_image fun a _ a' _ h => hPointsInjective h, Fin.sum_univ_castSucc]
    refine add_le_add ?_ ?_
    · calc ∑ v : Fin k, dist (updatedZ (intLiftPointsWithInfty P c v.castSucc)) (nodeValues2 (intLiftPointsWithInfty P c v.castSucc)) ≤ ∑ _v : Fin k, e₁ :=
            Finset.sum_le_sum fun v _ => by rw [hzI, hCastSuccEval, h2, hNodeValuesEq]; exact hCover18 v E hE
        _ = k * e₁ := by simp
    · rw [hzI, h5]
      simp only [updatedValues, intLiftPointsWithInfty, Fin.lastCases_last, hInvFunInfty, Function.update_self]
      rw [hF₁]; exact hy
  have hNodeNormBound : ∀ u, norm2 (extendByZeroAtInfinity2 x u) ≤ scale12 * T := by
    intro u
    induction u using OnePoint.rec with
    | infty => simp only [extendByZeroAtInfinity2, OnePoint.elim_infty]; rw [norm2, dist_self]; positivity
    | coe a => exact hx0 _
  have hHT : AuxiliaryTheory.PrimeCoordinates.H T₁ ≤ T := by
    refine (entropy_le_log_card hLocTOne).trans ?_
    rcases eq_or_ne (Fintype.card Grid : ℝ) 0 with h0 | h0
    · rw [h0, Real.log_zero]; linarith
    · exact (Real.log_le_log (lt_of_le_of_ne (Nat.cast_nonneg _) h0.symm) hCardSecondLe).trans (by rw [Real.log_exp])
  have hNormFOneLe : norm2 F₁ ≤ hi * √T := by
    rw [hExpansion9, normOf_smul, Real.coe_toNNReal _ (by linarith)]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    calc norm2 (partitionValue (w.core P).W' T₁) = √(norm2 (partitionValue (w.core P).W' T₁) ^ 2) := (Real.sqrt_sq (normOf_nonneg _)).symm
      _ = √(AuxiliaryTheory.PrimeCoordinates.H T₁) := by rw [normFromZero_partitionElement_sq hLocTOne]
      _ ≤ √T := Real.sqrt_le_sqrt hHT
  have hInterpNormBound : norm2 (fibreInterp (P : ℕ) nodeSet (extendByZeroAtInfinity2 x) OnePoint.infty) ≤ k * (scale12 * T) := by
    refine (norm_fibreInterp_le_sum _ _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun u _ => hNodeNormBound u).trans ?_
    rw [hNcard, nsmul_eq_mul]
  have hUpdatedNormBound2 : norm2 (fibreInterp (P : ℕ) (insert OnePoint.infty nodeSet) (Function.update (extendByZeroAtInfinity2 x) OnePoint.infty F₁)
      OnePoint.infty) ≤ k * (scale12 * T) + hi * √T := by
    refine (norm_fibreInterp_le_sum _ _ _).trans ?_
    rw [Finset.sum_insert hInftyNotMemNodes, Function.update_self, add_comm]
    refine add_le_add ?_ hNormFOneLe
    refine (Finset.sum_le_card_nsmul nodeSet _ (scale12 * T) fun u hu => ?_).trans ?_
    · rw [Function.update_of_ne (by rintro rfl; exact hInftyNotMemNodes hu)]; exact hNodeNormBound u
    · rw [hNcard, nsmul_eq_mul]
  have hInterpNormEq : norm2 (fibreInterp (P : ℕ) nodeSet (extendByZeroAtInfinity2 x) OnePoint.infty) =
      norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) nodeValues3 OnePoint.infty) := by
    rw [norm_fibreInterp_eq_support, hMapNodesEqImage, hEmbeddingInfty]
  have hUpdatedNormBound : norm2 (fibreInterp (P : ℕ) (insert OnePoint.infty nodeSet) (Function.update (extendByZeroAtInfinity2 x) OnePoint.infty F₁)
      OnePoint.infty) = norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPointsWithInfty P c)) nodeValues2 OnePoint.infty) := by
    rw [norm_fibreInterp_eq_support, hMapImage, hEmbeddingInfty]
  have hRightFamily := (placeSums_eq_of_support w.uniform_zilber_pink_of_reduction (σ := σ₁) (fun b' => b (some (.inr b'))) (fun _ => hb _)
    (fun _ => hSupportOneLtMuLtP _)).2
  have hNoneRightPair := pairSum_eq_of_support w.uniform_zilber_pink_of_reduction (b none) (b (some (.inr j))) (hb _) (hb _) (hSupportOneLtMuLtP _) (hSupportOneLtMuLtP _)
  have wi' := wi OnePoint.infty
  rw [hRightFamily, hNoneRightPair, hNcard, hInterpNormEq, hUpdatedNormBound] at wi'
  rw [hInterpNormEq] at hInterpNormBound
  rw [hUpdatedNormBound] at hUpdatedNormBound2
  have hIndexAux := affine_height_le_projection_add_const updatedZ hzI
  have hIndZ := affine_height_linear_forms_le_add_const z hz
  set A := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPointsWithInfty P c)) updatedZ OnePoint.infty) with hA
  set A' := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPointsWithInfty P c)) nodeValues2 OnePoint.infty) with hA'
  set B₀ := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) z OnePoint.infty) with hB₀
  set B' := norm2 (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) nodeValues3 OnePoint.infty) with hB'
  have hALower4 : A' - (k * e₁ + 3) ≤ A := by
    have := dist_triangle (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPointsWithInfty P c)) nodeValues2 OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPointsWithInfty P c)) updatedZ OnePoint.infty) 0
    rw [dist_comm] at hInftyLimitDist
    simp only [hA, hA', norm2] at this ⊢
    linarith
  have hBUpper4 : B₀ ≤ B' + k * e₁ := by
    have := dist_triangle (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) z OnePoint.infty)
      (supportFiberLimit (P : ℕ) (Finset.univ.image (intLiftPoints P c)) nodeValues3 OnePoint.infty) 0
    simp only [hB₀, hB', norm2] at this ⊢
    linarith
  have hK : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hQ : 0 ≤ scale12 * T := by positivity
  have hSqrtTLeT : √T ≤ T := by
    rw [Real.sqrt_le_left (by linarith)]; nlinarith only [hT]
  have hSumLeDouble : (k : ℝ) * (scale12 * T) + hi * √T ≤ 2 * k * (scale12 * T) := by
    have : hi * √T ≤ scale12 * T := mul_le_mul hhi hSqrtTLeT (Real.sqrt_nonneg _) (by linarith)
    nlinarith only [this, hK, hQ]
  have hδ : (k : ℝ) * e₁ + 3 ≤ k * (e₁ + 3) := by nlinarith only [hK]
  have hNormComparison := sq_sub_le_sq_of_close (normOf_nonneg _) (normOf_nonneg _) (by positivity) hALower4 hUpdatedNormBound2
  have hCombinedEstimate := supportFiberLimit_zero2 (normOf_nonneg _) hBUpper4 hInterpNormBound (by positivity)
  have h1 : 2 * ((k : ℝ) * (scale12 * T) + hi * √T) * (k * e₁ + 3) ≤ 4 * k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have := mul_le_mul hSumLeDouble hδ (by positivity) (by positivity)
    nlinarith only [this]
  have h2' : ((k : ℝ) * e₁) ^ 2 ≤ k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have hFactorLeFactorMulT : scale12 ≤ scale12 * T := by nlinarith only [hT, hScaleLarge]
    have : e₁ * e₁ ≤ (e₁ + 3) * (scale12 * T) := mul_le_mul (by linarith) (he₁.trans hFactorLeFactorMulT) he₀ (by linarith)
    have hKSqNonneg : (0 : ℝ) ≤ k ^ 2 := by positivity
    nlinarith only [mul_le_mul_of_nonneg_left this hKSqNonneg]
  have h3 : 2 * ((k : ℝ) * (scale12 * T)) * (k * e₁) ≤ 2 * k ^ 2 * (e₁ + 3) * (scale12 * T) := by
    have : (k : ℝ) ^ 2 * e₁ * (scale12 * T) ≤ k ^ 2 * (e₁ + 3) * (scale12 * T) := by
      have := mul_le_mul_of_nonneg_left (by linarith : e₁ ≤ e₁ + 3) (by positivity : (0 : ℝ) ≤ k ^ 2 * (scale12 * T))
      linarith only [this]
    linarith only [this]
  have hTenMulSqTNonneg : 0 ≤ 10 * scale12 ^ 2 * T := by positivity
  have hScaledErrorNonneg : 0 ≤ (k : ℝ) ^ 2 * (e₁ + 3) * (scale12 * T) := by positivity
  unfold shearErrorBudget
  linarith only [hIndexAux, hIndZ, hNormComparison, hCombinedEstimate, wi', h1, h2', h3, hTenMulSqTNonneg, hScaledErrorNonneg]


end FibreInterpolation
end ZeroEstimates
