/- Reading edition
Establishes local pairing lower bounds at the cap's model points and at zero for
nonnegative scales up to the lower endpoint.
-/

module
public import P.Zeta.S.SmallDigitCapData
public import P.Zeta.H.HeightTransferSiteReductionLaws
public import P.Zeta.S.ScaledProfileWeightsAtLowerEndpoint
public import P.Zeta.S.ShiftedCoordinateLiftError
public import P.Zeta.L.LocalPairingBoundFromChartLift
public import P.ZeroEstimates.S.SignedExpansionTransvection
public import P.PrimeCoordinates.F.FiniteProbabilityRenamingCouplings

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ZetaTheory.SmallDigitFold
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone LocalModels ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SphereCapData

variable {w : Setup2 L} {sc : InfiniteDepthScaling} {g : ExtendedGridPoint} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {bound12 indexType2 : Type} [Fintype bound12] [DecidableEq bound12] [Fintype indexType2] [DecidableEq indexType2] {N : ℕ} [NeZero N]
  {AlgNumbers : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (AlgNumbers γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : PermutingSymmetry w.toExt} {p : Place2 L}
  {S : ImportedHeightTransferSite w.toLocalExpansionData cp p} (D : SphereCapData w sc g c σ₀ bound12 indexType2 N AlgNumbers C S)

variable {D}

theorem left_mass_sub_error_le_local_pairing (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseAndLeftWeightMass - D.o ≤ ProjectiveFiltration.localPairing (D.point2 v) (t • D.stepFiber fun o => (D.shiftedX v o, D.transfer16.T₀ o)) D.projectiveFiltration := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hThousandLeC2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeBeta5 : 1 ≤ g.β := by
    obtain ⟨-, -, hTPowLeBeta, -⟩ := D.width_params_exist.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hTPowLeBeta
  have hOneLeLo : 1 ≤ D.lo := hOneLeBeta5.trans D.lamLower
  have hLoLeBetaTSq : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.upper_scale_le
  have hDetBy : determinedBy (w.galoisIntegerLift 1 (D.transfer16.U (.inr D.transfer16.j))) D.transfer16.T₁ := fun o o' h => by
    simp only [Setup2.galoisIntegerLift]; rw [D.transfer16.factorsThrough D.transfer16.j o o' h]
  obtain ⟨hSplit, _, _, hNondegFamily⟩ := PairEstimates.exists_signed_expansion_transvection w p D.transfer16.X D.transfer16.T₀ D.transfer16.T₁ D.transfer16.exists_uniform_multiplier_of_lifts D.transfer16.cardBounds.2
    D.transfer16.firstBound D.transfer16.firstLower (w.galoisIntegerLift 1 (D.transfer16.U (.inr D.transfer16.j))) hDetBy
  have hNondegPair : Uniform2 (fun o => (D.shiftedX v o, D.transfer16.T₀ o)) := (hNondegFamily (D.ul v)).1
  have hcard : (Fintype.card (ResidueVector w.D N × bound12) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_prod, Fintype.card_fun, ZMod.card]
    push_cast
    have hNPos7 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hCardPowLe3 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos hNPos7 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.transfer16.cardBounds.2
    rw [show 2 * sc.T = sc.T + sc.T by ring, Real.exp_add]
    exact mul_le_mul hCardPowLe3 D.transfer16.firstBound (by positivity) (Real.exp_pos _).le
  have hLogBound28 := ChartLiftPairing.log_one_add_le_sq_of_le_pow3 hT (NumberField.house_nonneg _) (D.houseBound3 v)
  have hκ : prob (fun o => (fun z : ResidueVector w.D N × bound12 => lift2 (w.galoisConjugateBasis 1) z.1) (D.shiftedX v o, D.transfer16.T₀ o) ≠
      D.transfer16.V none o + D.ul v * D.transfer16.V (some (.inr D.transfer16.j)) o) ≤ (sc.T ^ 901)⁻¹ := ShiftedLiftBounds.foldToWindow D v
  have hfA : ∀ γ ∈ Finset.univ.map (Function.Embedding.inl : σ₀ ↪ σ₀ ⊕ Unit),
      determinedBy (D.transfer16.U γ) fun o => (D.shiftedX v o, D.transfer16.T₀ o) := by
    intro γ hγ
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hγ
    obtain ⟨a', -, rfl⟩ := hγ
    intro o o' h
    exact D.transfer16.baseCondition2 a' o o' (congrArg Prod.snd h)
  obtain ⟨y, hyI, hYDist, hyc⟩ := D.cur.hUniformEstimate4 (D.ul v) (D.off v) hLogBound28 D.lo hOneLeLo hLoLeBetaTSq (ResidueVector w.D N × bound12) hcard
    _ hNondegPair (fun z => lift2 (w.galoisConjugateBasis 1) z.1) hκ (Finset.univ.map Function.Embedding.inl) (by simp) hfA
  rw [LowerEndpointWeights.product_le_sections_lo_univ_inl D] at hyc
  have hg₀ : (upperShear2 (D.transfer16.τ • D.ul v)).det = 1 := by simp [upperShear2, Matrix.det_fin_two_of]
  have hgx : (upperShear2 (D.transfer16.τ • D.ul v)).map p.1.ι = chartMatrix (D.point2 v) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear2, chartMatrix, SphereCapData.point2]
  exact ChartLiftPairing.mul_sub_error_le_local_pairing D (D.point2 v) _ hg₀ hgx _ hNondegPair.1 D.baseAndLeftWeightMass y hyI hYDist hyc (D.ord v _) t ht

theorem extension_zero (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.baseWeightMass - D.o ≤ ProjectiveFiltration.localPairing ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) (t • D.stepFiber D.transfer16.X) D.projectiveFiltration := by
  classical
  have hc1 : 1 ≤ c := le_trans (by norm_num) D.hThousandLeC2
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hOneLeBeta5 : 1 ≤ g.β := by
    obtain ⟨-, -, hTPowLeBeta, -⟩ := D.width_params_exist.1.2
    exact le_trans (one_le_pow₀ (by linarith)) hTPowLeBeta
  have hOneLeLo : 1 ≤ D.lo := hOneLeBeta5.trans D.lamLower
  have hLoLeBetaTSq : D.lo ≤ g.β * sc.T ^ 2 := D.lo_le.trans D.upper_scale_le
  obtain ⟨hX, -, -⟩ := nondegenerate_pair_iff.1 D.transfer16.exists_uniform_multiplier_of_lifts
  have hcard : (Fintype.card (ResidueVector w.D N) : ℝ) ≤ Real.exp (2 * sc.T) := by
    rw [Fintype.card_fun, ZMod.card]
    push_cast
    have hNPos7 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
    have hCardPowLe3 : (N : ℝ) ^ Fintype.card w.D ≤ Real.exp sc.T := by
      rw [← Real.exp_log (pow_pos hNPos7 _), Real.log_pow]
      exact Real.exp_le_exp.2 D.transfer16.cardBounds.2
    exact hCardPowLe3.trans (Real.exp_le_exp.2 (by linarith))
  have hLogBound28 := ChartLiftPairing.log_one_add_le_sq_of_le_pow3 hT (NumberField.house_nonneg _) (D.houseBound3 D.c₀)
  have hκ : prob (fun o => (fun z : ResidueVector w.D N => lift2 (w.galoisConjugateBasis 1) z) (D.transfer16.X o) ≠
      D.transfer16.V none o + D.ul D.c₀ * D.transfer16.V (some (.inr D.transfer16.j)) o) ≤ (sc.T ^ 901)⁻¹ := by
    rw [FiniteProbability.prob_eq_zero_of_impossible (fun o h => h (by simp [D.ul_base_zero, ProfilePerturbationData.V, Setup2.galoisIntegerLift]))]
    positivity
  obtain ⟨y, hyI, hYDist, hyc⟩ := D.cur.hUniformEstimate4 (D.ul D.c₀) (D.off D.c₀) hLogBound28 D.lo hOneLeLo hLoLeBetaTSq (ResidueVector w.D N) hcard
    D.transfer16.X hX (fun z => lift2 (w.galoisConjugateBasis 1) z) hκ ∅ (by simp) (by simp)
  rw [LowerEndpointWeights.product_le_sections_lo_empty D] at hyc
  have hBasePointZero : D.point2 D.c₀ = ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := by simp [SphereCapData.point2, D.ul_base_zero]
  have hg₀ : (upperShear2 (D.transfer16.τ • D.ul D.c₀)).det = 1 := by simp [upperShear2, Matrix.det_fin_two_of]
  have hgx : (upperShear2 (D.transfer16.τ • D.ul D.c₀)).map p.1.ι = chartMatrix ((0 : algClosureZMod p.1.P) : OnePoint (algClosureZMod p.1.P)) := by
    rw [← hBasePointZero]; ext i j; fin_cases i <;> fin_cases j <;> simp [upperShear2, chartMatrix, SphereCapData.point2]
  have hOr : S.res.filtrationDefect D.cur.D.supportFiltration (D.point2 D.c₀) (2 * betaScaleIndex sc g) ≤ g.β ^ 2 * sc.T ^ 40 := D.ord D.c₀ _
  rw [hBasePointZero] at hOr
  exact ChartLiftPairing.mul_sub_error_le_local_pairing D _ _ hg₀ hgx D.transfer16.X hX.1 D.baseWeightMass y hyI hYDist hyc hOr t ht

end SphereCapData

end ZetaTheory.SmallDigitFold
