/- Reading edition
Combines norm, fixed projection and profile approximation bounds to construct a finite
family of rational pairs whose invariant family contains the specified gathered pairs.
-/

module

public import P.Zeta.D.DepthTruncatedScalesAndRealizations
public import P.Zeta.I.ImportedHeightTransferSites
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.G.GridProfileQuantization
public import P.Zeta.P.ProfileCodePairCounting
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.B.BoxSumAndControlledApproxCalculus

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.RealizationSystem
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : ZeroEstimates.Field.Quantitative2.Setup2 L} {sc : InfiniteDepthScaling} {c : ℕ} {B : ℝ}
  (R : RealizationSystem w sc c B)

theorem fixed_proj_zero (w : ZeroEstimates.Field.Quantitative2.Setup2 L) : fixedProj (0 : w.W.M.F) = 0 := by
  refine (fixed_polar_iff_fixed_proj_eq_zero (0 : w.W.M.F)).1 fun p _ => ?_
  simp [pairing2, norm2, dist_comm]

theorem exp_nine_lt_ten_pow_four : Real.exp 9 < 10 ^ 4 := by
  have h := Real.exp_one_lt_d9
  have hExpNineEq : Real.exp 9 = Real.exp 1 ^ 9 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hExpNineEq]
  calc Real.exp 1 ^ 9 < 2.7182818286 ^ 9 := by gcongr
    _ < 10 ^ 4 := by norm_num

theorem norm_and_fixed_proj_le_near_gather (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) {m q : ℕ} [NeZero q] {a : GaloisWeightFamily L} {X : SampleDomain → ResidueVector w.D q}
    (ta : ShiftChainCondition w sc c B m a) (hq : IsAdmissibleExtension w sc m q) (hX : Uniform2 X) (hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T)
    (y : w.W.M.F) (hy : dist y (R.evalOrZero a q X) ≤ sc.e / sc.T ^ 2) :
    norm2 y ≤ sc.T / 2 ∧ norm2 (fixedProj y) ≤ 10 * (sc.e * sc.T ^ 2) := by
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have he0 := sc.tPowInvPos
  have hOneLeTSq : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have hx2 := R.norm_gather_sq_le2 hc hTwoLeC3 ta hq hX
  have hxn : 0 ≤ norm2 (R.evalOrZero a q X) := dist_nonneg
  have hx : norm2 (R.evalOrZero a q X) ≤ 0.48 * sc.T := by
    by_contra hh
    push_neg at hh
    nlinarith
  have hNormYTri : norm2 y ≤ dist y (R.evalOrZero a q X) + norm2 (R.evalOrZero a q X) := dist_triangle _ _ _
  have hp0 : fixedProj (R.evalOrZero a q X) = 0 := (fixed_polar_iff_fixed_proj_eq_zero _).1 (R.outputNode X ta hq hX)
  have hp := EquivariantPartitions.norm_global_proj_le_add_dist y (R.evalOrZero a q X)
  rw [hp0] at hp
  have hz : norm2 (0 : w.W.M.F) = 0 := dist_self _
  have he1 : sc.e ≤ 0.01 := sc.power_bound.trans (by rw [div_le_iff₀ hTPos4]; linarith)
  have heDivTSqLe : sc.e / sc.T ^ 2 ≤ sc.e := div_le_self he0.le hOneLeTSq
  have hELeETSq : sc.e ≤ sc.e * sc.T ^ 2 := le_mul_of_one_le_right he0.le hOneLeTSq
  constructor
  · linarith
  · linarith

theorem first_moment_gather_eq_zero {m q : ℕ} [NeZero q] {b : GaloisWeightFamily L} {X : SampleDomain → ResidueVector w.D q} (tb : ShiftChainCondition w sc c B m b)
    (hq : IsAdmissibleExtension w sc m q) (hX : Uniform2 X) : (R.evalOrZero b q X).mean2 = 0 := by
  have hT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have ht := (R.hApproximation8 m (fun _ : Unit => b) (fun _ => q) (fun _ => X) (fun _ => 1) (by simpa using hT)
    (fun _ => tb) (fun _ => hq) (fun _ => hX) (fun _ => le_rfl)).1
  rwa [DigitPartitions.finsetBoxSum_eq_single (Finset.mem_univ ()) (fun j _ hj => absurd (Subsingleton.elim j ()) hj), one_smul] at ht

theorem dist_gather_rounded_profile_le (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) {g : ExtendedGridPoint} {m q : ℕ} [NeZero q] {b : GaloisWeightFamily L}
    {X : SampleDomain → ResidueVector w.D q} (hb : GaloisWeightFamily.On2 g m b) (tb : ShiftChainCondition w sc c B m b)
    (hProfileBound : ShiftChainCondition w sc c B m (GridProfileQuantization.roundProfile ⟨sc.e, sc.tPowInvPos.le⟩ b)) (hq : IsAdmissibleExtension w sc m q) (hX : Uniform2 X)
    (hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4) :
    dist (R.evalOrZero b q X) (R.evalOrZero (GridProfileQuantization.roundProfile ⟨sc.e, sc.tPowInvPos.le⟩ b) q X) ≤ 2 * (sc.e * sc.T ^ 2) := by
  have h1 := R.dist_gather_le_sqrt_profile_dist_sq hc hTwoLeC3 tb hProfileBound hq hX
  have h2 := GridProfileQuantization.round_profile_energy_error_le hb (ε := ⟨sc.e, sc.tPowInvPos.le⟩) sc.tPowInvPos
  have h3 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (((⟨sc.e, sc.tPowInvPos.le⟩ : ℝ≥0) : ℝ)) ^ 2 * (g.K * g.η) ≤
      (sc.e * sc.T ^ 2) ^ 2 := by
    show (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η) ≤ (sc.e * sc.T ^ 2) ^ 2
    calc (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * sc.e ^ 2 * (g.K * g.η)
        = sc.e ^ 2 * ((Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η)) := by ring
      _ ≤ sc.e ^ 2 * sc.T ^ 4 := mul_le_mul_of_nonneg_left hA (sq_nonneg _)
      _ = (sc.e * sc.T ^ 2) ^ 2 := by ring
  have he0 := sc.tPowInvPos
  have h4 : √(energyDistanceSq m b (GridProfileQuantization.roundProfile ⟨sc.e, sc.tPowInvPos.le⟩ b)) ≤ sc.e * sc.T ^ 2 := by
    calc √(energyDistanceSq m b (GridProfileQuantization.roundProfile ⟨sc.e, sc.tPowInvPos.le⟩ b)) ≤ √((sc.e * sc.T ^ 2) ^ 2) :=
          Real.sqrt_le_sqrt (h2.trans h3)
      _ = sc.e * sc.T ^ 2 := Real.sqrt_sq (by positivity)
  linarith

theorem parameter_bounds_of_balanced_witness (g : ExtendedGridPoint) (hc : 1 ≤ c) (hY : sc.lo ≤ sc.Y) (hg : w.HasBalancedWitness c sc g) {m₀ q₀ : ℕ}
    (hA₀ : IsAdmissibleExtension w sc m₀ q₀) :
    (g.K : ℝ) ≤ sc.T ∧ (g.K : ℝ) * g.η ≤ sc.T ∧ (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T ∧
      (sc.n : ℝ) ≤ sc.T ∧ 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
  obtain ⟨⟨⟨-, -⟩, hK, hKEta, hTPowLeBeta, hBetaLeLo, -, -, -, -⟩, -⟩ := hg
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hc1 : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hlo : sc.T ^ (c * (c + 1)) ≤ sc.lo := by
    have h1 : (sc.T ^ c * sc.T) ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hTPowLeBeta hTPos4.le) c
    have h2 : (sc.T ^ c * sc.T) ^ c = sc.T ^ (c * (c + 1)) := by
      rw [← pow_succ, ← pow_mul, mul_comm]
    linarith
  have hOneLeLo : 1 ≤ sc.lo := le_trans (one_le_pow₀ (by linarith)) hlo
  have hLoPos : 0 < sc.lo := by linarith
  have hNineLeTwoLogT : 9 ≤ 2 * Real.log sc.T := by
    have h1 : Real.exp 9 ≤ sc.T ^ 2 := by nlinarith [exp_nine_lt_ten_pow_four]
    have h2 := Real.log_le_log (Real.exp_pos 9) h1
    rw [Real.log_exp, Real.log_pow] at h2
    push_cast at h2
    linarith
  have hcc : (2 : ℝ) ≤ c * (c + 1) := by nlinarith
  have hLogTLeLogLo : c * (c + 1) * Real.log sc.T ≤ Real.log sc.lo := by
    have h := Real.log_le_log (by positivity) hlo
    rw [Real.log_pow] at h
    push_cast at h
    linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := by linarith
  have hNineLeMulLogT : 9 ≤ c * (c + 1) * Real.log sc.T := by nlinarith
  have hLogTLeLogY : c * (c + 1) * Real.log sc.T ≤ Real.log sc.Y := hLogTLeLogLo.trans (Real.log_le_log hLoPos hY)
  have hn : (sc.n : ℝ) * (c * (c + 1) * Real.log sc.T) ≤ sc.T :=
    (mul_le_mul_of_nonneg_left hLogTLeLogY (Nat.cast_nonneg _)).trans sc.depthBound2
  have hNNonneg : (0 : ℝ) ≤ sc.n := Nat.cast_nonneg _
  have hNBound16 : (sc.n : ℝ) ≤ sc.T := by nlinarith
  have hKEtaLeT : (g.K : ℝ) * g.η ≤ sc.T := by
    have := Real.log_le_log (Real.exp_pos _) hKEta
    rw [Real.log_exp] at this
    linarith [Real.log_le_sub_one_of_pos hTPos4]
  have hd : 9 * (Fintype.card w.D : ℝ) ≤ sc.T := by
    obtain ⟨hAFst, hASnd⟩ := hA₀
    have hOneLeYPow : 1 ≤ sc.Y ^ m₀ := one_le_pow₀ (by linarith)
    have hq : sc.lo ≤ (q₀ : ℝ) := by nlinarith
    have hlq : 9 ≤ Real.log q₀ := by
      have := Real.log_le_log hLoPos hq
      linarith
    have hCardDNonneg : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
    nlinarith
  exact ⟨hK, hKEtaLeT, hn, hNBound16, hd⟩

theorem exists_finite_rational_invariant_family (g : ExtendedGridPoint) (hc : 1 ≤ c) (hTwoLeC3 : 2 ≤ c) (he : (sc.T ^ c)⁻¹ ≤ sc.e) (hY : sc.lo ≤ sc.Y) (hg : w.HasBalancedWitness c sc g) (hB : g.β * sc.T ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (ℓ : ι → w.W.M.F × w.W.M.F), (Fintype.card ι : ℝ) ≤ Real.exp (sc.T ^ 4) ∧
      (∀ i, w.IsRat (ℓ i).1 sc.G sc.G ∧ w.IsRat (ℓ i).2 sc.G sc.G ∧ norm2 (ℓ i).1 ≤ sc.T / 2 ∧ norm2 (ℓ i).2 ≤ sc.T / 2 ∧
        norm2 (fixedProj (ℓ i).1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ norm2 (fixedProj (ℓ i).2) ≤ 10 * (sc.e * sc.T ^ 2)) ∧
      ∀ (m q : ℕ) [NeZero q] (a a' : GaloisWeightFamily L) (X : SampleDomain → ResidueVector w.D q), 1 ≤ m → m ≤ sc.n → GaloisWeightFamily.On2 g m a →
        GaloisWeightFamily.On2 g m a' → IsAdmissibleExtension w sc m q → Uniform2 X →
        (R.evalOrZero a q X, R.evalOrZero a' q X) ∈ centeredPairOrbitNeighborhood w.toExt ℓ (10 * (sc.e * sc.T ^ 2)) := by
  classical
  by_cases hex : ∃ m q : ℕ, q ≠ 0 ∧ IsAdmissibleExtension w sc m q
  swap
  · refine ⟨Empty, inferInstance, Empty.elim, by simp; positivity, fun i => i.elim, ?_⟩
    intro m q _ a a' X _ _ _ _ hq _
    exact absurd ⟨m, q, NeZero.ne q, hq⟩ hex
  obtain ⟨m₀, q₀, -, hA₀⟩ := hex
  obtain ⟨hK, hKEtaLeT, hn, hNBound16, hd⟩ := parameter_bounds_of_balanced_witness g hc hY hg hA₀
  have hT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have he0 := sc.tPowInvPos
  have hAutCardEqCardD : Fintype.card (L ≃ₐ[ℚ] L) = Fintype.card w.D := by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ L, ← NumberField.RingOfIntegers.rank L,
      Module.finrank_eq_card_basis (w.galoisConjugateBasis 1)]
  set ε : ℝ≥0 := ⟨sc.e, sc.tPowInvPos.le⟩ with hε
  set N : ℕ := ⌊ε⁻¹⌋₊ with hNEq3
  have hN : (N : ℝ) ≤ sc.T ^ c := by
    have h1 : (N : ℝ) ≤ ((ε⁻¹ : ℝ≥0) : ℝ) := by exact_mod_cast Nat.floor_le bot_le
    have h2 : ((ε⁻¹ : ℝ≥0) : ℝ) = sc.e⁻¹ := by rw [NNReal.coe_inv]; rfl
    have h3 : sc.e⁻¹ ≤ sc.T ^ c := by
      have := inv_anti₀ (by positivity) he
      rwa [inv_inv] at this
    linarith
  set Q : ℕ := ⌊Real.exp sc.T⌋₊ with hQ
  let C := (L ≃ₐ[ℚ] L) → Fin sc.n → Fin g.K → Fin (N + 1)
  let Spec : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F → Prop := fun i p =>
    w.IsRat p.1 sc.G sc.G ∧ w.IsRat p.2 sc.G sc.G ∧ norm2 p.1 ≤ sc.T / 2 ∧ norm2 p.2 ≤ sc.T / 2 ∧
      norm2 (fixedProj p.1) ≤ 10 * (sc.e * sc.T ^ 2) ∧ norm2 (fixedProj p.2) ≤ 10 * (sc.e * sc.T ^ 2) ∧
      ∃ (m : ℕ) (a a' : GaloisWeightFamily L) (X : SampleDomain → ResidueVector w.D ((i.2.2 : ℕ) + 1)), 1 ≤ m ∧ m ≤ sc.n ∧ GaloisWeightFamily.On2 g m a ∧
        GaloisWeightFamily.On2 g m a' ∧ IsAdmissibleExtension w sc m ((i.2.2 : ℕ) + 1) ∧ Uniform2 X ∧ GridProfileQuantization.quantizedProfileIndices g sc.n N ε a = i.1 ∧
        GridProfileQuantization.quantizedProfileIndices g sc.n N ε a' = i.2.1 ∧
        dist p.1 (R.evalOrZero (GridProfileQuantization.roundProfile ε a) ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2 ∧
        dist p.2 (R.evalOrZero (GridProfileQuantization.roundProfile ε a') ((i.2.2 : ℕ) + 1) X) ≤ sc.e / sc.T ^ 2
  let ℓ : C × C × Fin (Q + 1) → w.W.M.F × w.W.M.F := fun i =>
    if h : ∃ p, Spec i p then h.choose else (0, 0)
  have hℓ : ∀ i, (∃ p, Spec i p) → Spec i (ℓ i) := fun i h => by
    simp only [ℓ, dif_pos h]
    exact h.choose_spec
  have hOneLeTSq : (1 : ℝ) ≤ sc.T ^ 2 := one_le_pow₀ (by linarith)
  have heDivTSqLeMul : sc.e / sc.T ^ 2 ≤ sc.e * sc.T ^ 2 :=
    (div_le_self he0.le hOneLeTSq).trans (le_mul_of_one_le_right he0.le hOneLeTSq)
  refine ⟨C × C × Fin (Q + 1), inferInstance, ℓ, ?_, ?_, ?_⟩
  ·
    have hcard : Fintype.card (C × C × Fin (Q + 1)) =
        (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) * (((N + 1) ^ g.K) ^ sc.n) ^ Fintype.card (L ≃ₐ[ℚ] L) *
          (Q + 1) := by
      simp only [C, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, mul_assoc]
    rw [hcard]
    exact ProfileCodeCounting.card_le_pow_two_of_fixed_squares hT hc hK (by rw [hAutCardEqCardD]; exact hd) hn hN
  · intro i
    by_cases h : ∃ p, Spec i p
    · obtain ⟨h1, h2, h3, h4, h5, hLast, -⟩ := hℓ i h
      exact ⟨h1, h2, h3, h4, h5, hLast⟩
    · have h0 : ℓ i = (0, 0) := by simp only [ℓ, dif_neg h]
      have hz : norm2 (0 : w.W.M.F) = 0 := dist_self _
      have hr : w.IsRat (0 : w.W.M.F) sc.G sc.G :=
        (Ext.IsRat.topPath (h := w.toExt)).mono (by linarith [sc.threshold_le_half]) (by linarith [sc.threshold_le_half])
      rw [h0]
      simp only [fixed_proj_zero w, hz]
      exact ⟨hr, hr, by linarith, by linarith, by positivity, by positivity⟩
  · intro m q _ a a' X hm hmn ha ha' hq hX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne q)
    have hk : k < Q + 1 := by
      have hOneLeCardD : (1 : ℝ) ≤ Fintype.card w.D := by
        rw [← hAutCardEqCardD]
        exact_mod_cast Fintype.card_pos
      have h0 : 0 ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
        Real.log_nonneg (by push_cast; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
      have hl : Real.log ((k + 1 : ℕ) : ℝ) ≤ sc.T := by
        have := hq.2
        nlinarith
      have hle : ((k + 1 : ℕ) : ℝ) ≤ Real.exp sc.T := by
        rw [← Real.exp_log (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
        exact Real.exp_le_exp.2 hl
      have : k + 1 ≤ Q := Nat.le_floor hle
      omega
    have ta : ShiftChainCondition w sc c B m a := ⟨hm, hmn, g, hg, hB, ha⟩
    have hShiftChain : ShiftChainCondition w sc c B m a' := ⟨hm, hmn, g, hg, hB, ha'⟩
    have t0 : ShiftChainCondition w sc c B m (GridProfileQuantization.roundProfile ε a) := ⟨hm, hmn, g, hg, hB, GridProfileQuantization.on_round_profile ε ha⟩
    have hShiftChainMapped : ShiftChainCondition w sc c B m (GridProfileQuantization.roundProfile ε a') := ⟨hm, hmn, g, hg, hB, GridProfileQuantization.on_round_profile ε ha'⟩
    let i : C × C × Fin (Q + 1) := (GridProfileQuantization.quantizedProfileIndices g sc.n N ε a, GridProfileQuantization.quantizedProfileIndices g sc.n N ε a', ⟨k, hk⟩)
    have hi : ∃ p, Spec i p := by
      obtain ⟨y, hyr, hyApprox⟩ := R.approx X t0 hq hX
      obtain ⟨y', hMapY2, hyPrimeApprox⟩ := R.approx X hShiftChainMapped hq hX
      obtain ⟨n1, p1⟩ := R.norm_and_fixed_proj_le_near_gather hc hTwoLeC3 t0 hq hX hd y hyApprox
      obtain ⟨nTwo, p2⟩ := R.norm_and_fixed_proj_le_near_gather hc hTwoLeC3 hShiftChainMapped hq hX hd y' hyPrimeApprox
      exact ⟨(y, y'), hyr, hMapY2, n1, nTwo, p1, p2, m, a, a', X, hm, hmn, ha, ha', hq, hX, rfl, rfl, hyApprox, hyPrimeApprox⟩
    obtain ⟨-, -, -, -, -, -, m₁, a₁, a₁', X₁, -, hm₁, ha₁, haOnePrime, -, hX₁, hc₁, hcOneBound, hd₁, hOneSpec⟩ := hℓ i hi
    have he₁ : GridProfileQuantization.roundProfile ε a₁ = GridProfileQuantization.roundProfile ε a := GridProfileQuantization.round_profile_eq_of_code_eq le_rfl ha₁ ha hm₁ hmn hc₁
    have hMappedAOnePrimeEq : GridProfileQuantization.roundProfile ε a₁' = GridProfileQuantization.roundProfile ε a' :=
      GridProfileQuantization.round_profile_eq_of_code_eq le_rfl haOnePrime ha' hm₁ hmn hcOneBound
    rw [he₁] at hd₁
    rw [hMappedAOnePrimeEq] at hOneSpec
    obtain ⟨γ, hγ⟩ := conj' hX₁.1 hX.1 (fun x => (hX₁.2 x).trans (hX.2 x).symm)
    have hGammaGatherA : γ • R.evalOrZero (GridProfileQuantization.roundProfile ε a) (k + 1) X₁ = R.evalOrZero (GridProfileQuantization.roundProfile ε a) (k + 1) X := by
      rw [R.eqv t0 hq γ X₁ hX₁, hγ]
    have hGammaGatherAPrime : γ • R.evalOrZero (GridProfileQuantization.roundProfile ε a') (k + 1) X₁ = R.evalOrZero (GridProfileQuantization.roundProfile ε a') (k + 1) X := by
      rw [R.eqv hShiftChainMapped hq γ X₁ hX₁, hγ]
    have hA : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T ^ 4 := by
      have hKEtaNonneg : 0 ≤ (g.K : ℝ) * g.η := mul_nonneg (Nat.cast_nonneg _) g.etaPos.le
      have hMLeT : (m : ℝ) ≤ sc.T := le_trans (by exact_mod_cast hmn) hNBound16
      have hAutCardLeT : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ≤ sc.T := by
        rw [hAutCardEqCardD]
        linarith
      have h1 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * m * (g.K * g.η) ≤ sc.T * sc.T * sc.T :=
        mul_le_mul (mul_le_mul hAutCardLeT hMLeT (Nat.cast_nonneg _) hTPos4.le) hKEtaLeT hKEtaNonneg (by positivity)
      have h2 : sc.T * sc.T * sc.T ≤ sc.T ^ 4 := by
        have : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
        calc sc.T * sc.T * sc.T = sc.T ^ 3 := by ring
          _ ≤ sc.T ^ 4 := this
      linarith
    have hpos : 0 ≤ sc.e * sc.T ^ 2 := by positivity
    refine ⟨R.first_moment_gather_eq_zero ta hq hX, R.first_moment_gather_eq_zero hShiftChain hq hX, i, γ, ?_, ?_⟩
    · calc dist (R.evalOrZero a (k + 1) X) (γ • (ℓ i).1)
          ≤ dist (R.evalOrZero a (k + 1) X) (R.evalOrZero (GridProfileQuantization.roundProfile ε a) (k + 1) X) +
              dist (R.evalOrZero (GridProfileQuantization.roundProfile ε a) (k + 1) X) (γ • (ℓ i).1) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.dist_gather_rounded_profile_le hc hTwoLeC3 ha ta t0 hq hX hA
          · rw [← hGammaGatherA, _root_.dist_smul, dist_comm]
            exact hd₁
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith
    · calc dist (R.evalOrZero a' (k + 1) X) (γ • (ℓ i).2)
          ≤ dist (R.evalOrZero a' (k + 1) X) (R.evalOrZero (GridProfileQuantization.roundProfile ε a') (k + 1) X) +
              dist (R.evalOrZero (GridProfileQuantization.roundProfile ε a') (k + 1) X) (γ • (ℓ i).2) := dist_triangle _ _ _
        _ ≤ 2 * (sc.e * sc.T ^ 2) + sc.e / sc.T ^ 2 := by
          gcongr
          · exact R.dist_gather_rounded_profile_le hc hTwoLeC3 ha' hShiftChain hShiftChainMapped hq hX hA
          · rw [← hGammaGatherAPrime, _root_.dist_smul, dist_comm]
            exact hOneSpec
        _ ≤ 10 * (sc.e * sc.T ^ 2) := by linarith

end ZetaTheory.RealizationSystem
