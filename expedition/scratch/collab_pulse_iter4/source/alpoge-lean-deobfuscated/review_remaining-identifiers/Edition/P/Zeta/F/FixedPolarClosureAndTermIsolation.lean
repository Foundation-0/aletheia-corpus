/- Reading edition
Proves fixed-polar closure under zero and finite box sums, distance invariance under
independent translation, and an approximation isolating a single gathered term from a
paired profile sum.
-/

module

public import P.Zeta.P.PairedShiftConstructionsAndBudget
public import P.Zeta.P.PairedSetupShiftLiftDecomposition
public import P.Zeta.I.IndependentBoxSumGramAdditivity
public import P.Zeta.A.AffineLiftPartitionStability
public import P.Zeta.F.FlatBoxSumDecomposition
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.F.FixedPolarOrthogonalDecomposition
public import P.Auxiliary.C.ConeMetricInnerProductLemmas
public import P.PrimeCoordinates.W.WeightedSupportSystemOrthogonality
public import P.PrimeCoordinates.U.UniformLocalVariablesAndIndependence

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.PairedSumDecoupling

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace SingleTerm

theorem fixed_by_stabilizer_of_determined_by5 (w : Quantitative2.Setup2 L) {Γ Δ : Type} {Y : SampleDomain → Γ} {Z : SampleDomain → Δ} (h : determinedBy Y Z)
    {y : w.W.M.F} (hy : Invariant2 Y y) : Invariant2 Z y := by
  intro g hg
  apply hy g
  funext ω
  exact h _ _ (congrFun hg ω)

theorem inFixedPolar_zero (w : Quantitative2.Setup2 L) : InFixedPolar (0 : w.W.M.F) := by
  have h0 : InFixedPolar (partitionValue w.W (fun _ : SampleDomain => ())) := polar_partitionElement ⟨∅, fun _ _ _ => rfl⟩
  have := (w.toExt.polar_weighted_box).2.2 0 _ h0
  rwa [MetricCone.zero_smul2] at this

theorem inFixedPolar_finsetBoxSum4 (w : Quantitative2.Setup2 L) {ι : Type} (s : Finset ι) (u : ι → w.W.M.F) (hu : ∀ i, InFixedPolar (u i)) :
    InFixedPolar (coneSum s u) := by
  unfold coneSum
  generalize s.toList = l
  induction l with
  | nil => exact inFixedPolar_zero w
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact (w.toExt.polar_weighted_box).2.1 _ _ (hu a) ih

theorem dist_box_le_right (w : Quantitative2.Setup2 L) {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {T : SampleDomain → Γ} {T' : SampleDomain → Δ}
    (hT : Uniform2 (pair2 T T')) {a b r : w.W.M.F} (ha : Invariant2 T a) (hb : Invariant2 T b) (hr : Invariant2 T' r) (haN : InFixedPolar a)
    (hbN : InFixedPolar b) (hrN : InFixedPolar r) : dist (a ⊞₂ r) (b ⊞₂ r) = dist a b := by
  have h1 := (fixed_box_of_eqv w hT ha hb hr hr haN hbN hrN hrN).2
  have h2 := (fixed_box_of_eqv w hT ha ha hr hr haN haN hrN hrN).2
  have h3 := (fixed_box_of_eqv w hT hb hb hr hr hbN hbN hrN hrN).2
  have e1 := MetricCone.dist_sq_eq_norm_sq_sub_inner (a ⊞₂ r) (b ⊞₂ r)
  have e2 := MetricCone.dist_sq_eq_norm_sq_sub_inner a b
  have hInnerAR := MetricCone.inner_self (a ⊞₂ r)
  have hInnerBR := MetricCone.inner_self (b ⊞₂ r)
  have hInnerA := MetricCone.inner_self a
  have hInnerB := MetricCone.inner_self b
  have hsq : dist (a ⊞₂ r) (b ⊞₂ r) ^ 2 = dist a b ^ 2 := by linarith
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).1 hsq

end SingleTerm

open SingleTerm

theorem move : ∀ integerShift : ℕ, ∃ c : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (matrixBlock : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q'),
      E.HasPairedSetup integerShift matrixBlock m q q' X blockPoints →
    ∀ (Θ : ι → GaloisWeightFamily L) (s : ℝ), (∀ b, GaloisWeightFamily.On2 E.g m (Θ b)) → (∀ b τ j μ, (E.A : ℝ) * (Θ b τ j μ : ℝ) ≤ s) →
      s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      dist (E.pairedProfileSum matrixBlock Θ s X blockPoints)
        (E.A • (E.ℛ.evalOrZero (Θ (matrixBlock k₁)) q (X k₁) ⊞₂
          (coneSum (Finset.univ.filter fun b => b ≠ matrixBlock k₁) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂
            (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints))) ≤ 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
  intro integerShift
  refine ⟨integerShift + 1, ?_⟩
  intro E hE ι κ _ _ _ _ matrixBlock m q q' _ _ X blockPoints hF Θ s hs hΘ hsA hsLower k₁
  obtain ⟨hU, hUProp⟩ := coordinateVectors E matrixBlock m q q' X blockPoints integerShift hF
  obtain ⟨bZero, hpr, -⟩ := hUProp k₁
  obtain ⟨hm1, hFProp, hXNondeg, -, -, hFBound, -, hXCond, hUCond, -, -, -⟩ := hF
  set b₀ := matrixBlock k₁ with hb₀
  set evalMap : SampleDomain → κ → ResidueVector E.w.D q := fun o k => E.shiftByLift matrixBlock X blockPoints k o with hZBound9
  set T : SampleDomain → ResidueVector E.w.D q' × (κ → ResidueVector E.w.D q) := pair2 (blockPoints b₀) evalMap with hT
  set T' : SampleDomain → {b // b ≠ b₀} → ResidueVector E.w.D q' := fun o b => blockPoints b.1 o with hT'
  have hPairNondeg10 : Uniform2 (pair2 T T') := by
    let e : (ι → ResidueVector E.w.D q') × (κ → ResidueVector E.w.D q) ≃
        (ResidueVector E.w.D q' × (κ → ResidueVector E.w.D q)) × ({b // b ≠ b₀} → ResidueVector E.w.D q') :=
      { toFun := fun p => ((p.1 b₀, p.2), fun b => p.1 b.1)
        invFun := fun r => (fun b => if h : b = b₀ then r.1.1 else r.2 ⟨b, h⟩, r.1.2)
        left_inv := fun p => by
          refine Prod.ext (funext fun b => ?_) rfl
          by_cases h : b = b₀
          · subst h; simp
          · simp [h]
        right_inv := fun r => by
          refine Prod.ext (Prod.ext (by simp) rfl) (funext fun b => ?_)
          simp [b.2] }
    exact Locality.nondegenerate_comp_equiv hU e
  have hUT : Uniform2 T := Uniform2.toPaired hPairNondeg10
  have hUT' : Uniform2 T' := Uniform2.snd hPairNondeg10
  have hBaseNondeg : Uniform2 (blockPoints b₀) := Uniform2.toPaired hUT
  have hMapNondeg : Uniform2 evalMap := Uniform2.snd hUT
  have hPairedUNondeg : Uniform2 (fun o b => blockPoints b o) := Uniform2.toPaired hU
  have hEachUNondeg : ∀ b, Uniform2 (blockPoints b) := fun b => Uniform2.one2 hPairedUNondeg b
  have hPairedXNondeg : Uniform2 (fun o k => X k o) := Uniform2.toPaired hXNondeg
  have hXkNondeg : Uniform2 (X k₁) := (nondegenerate_family_iff.1 hPairedXNondeg).1 k₁
  have hmn : m ≤ E.sc.n := by exact_mod_cast hFProp.trans E.hZLeNPrime
  have hThetaSpec : ∀ b, ShiftChainCondition E.w E.sc E.depth6 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.width_params_exist, E.hAdmit, hs b⟩
  have hfB : determinedBy (blockPoints b₀) T := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    exact h1
  have hDetByT : determinedBy evalMap T := by
    intro ω ω' h
    have h1 := congrArg Prod.snd h
    exact h1
  have hfK : determinedBy (X k₁) T := by
    intro ω ω' h
    apply bZero ω ω'
    exact Prod.ext (hfB ω ω' h) (congrFun (hDetByT ω ω' h) k₁)
  have hfR : ∀ b, b ≠ b₀ → determinedBy (blockPoints b) T' := fun b hb ω ω' h => congrFun h ⟨b, hb⟩
  set x := E.ℛ.evalOrZero (Θ b₀) q' (blockPoints b₀) with hx
  set y := E.ℛ.evalOrZero (Θ b₀) q (X k₁) with hy
  set t := (s / E.A).toNNReal • E.shiftedPartition2 matrixBlock X blockPoints with ht
  set restSum := coneSum (Finset.univ.filter fun b => b ≠ b₀) (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) with hRest
  have hxF : Invariant2 T x := fixed_by_stabilizer_of_determined_by5 E.w hfB (E.ℛ.fix (blockPoints b₀) (hThetaSpec b₀) hUCond hBaseNondeg)
  have hFixY : Invariant2 T y := fixed_by_stabilizer_of_determined_by5 E.w hfK (E.ℛ.fix (X k₁) (hThetaSpec b₀) hXCond hXkNondeg)
  have hFixT : Invariant2 T (E.shiftedPartition2 matrixBlock X blockPoints) := fixed_by_stabilizer_of_determined_by5 E.w hDetByT (partitionElement_fixedByStabilizer hMapNondeg.1)
  have htF : Invariant2 T t := (stabilizer_fixed_closed_subcone T).1.smul _ _ hFixT
  have hFixRest : Invariant2 T' restSum := (stabilizer_fixed_closed_subcone T').1.coneSum fun b hb =>
    fixed_by_stabilizer_of_determined_by5 E.w (hfR b (Finset.mem_filter.1 hb).2) (E.ℛ.fix (blockPoints b) (hThetaSpec b) hUCond (hEachUNondeg b))
  have hFixedZero : Invariant2 T' (0 : E.w.W.M.F) := (stabilizer_fixed_closed_subcone T').1.zero
  have hxInPolar : InFixedPolar x := E.ℛ.outputNode (blockPoints b₀) (hThetaSpec b₀) hUCond hBaseNondeg
  have hyInPolar : InFixedPolar y := E.ℛ.outputNode (X k₁) (hThetaSpec b₀) hXCond hXkNondeg
  have htInPolar : InFixedPolar t := (polar_partitionElement hMapNondeg.1 : InFixedPolar (E.shiftedPartition2 matrixBlock X blockPoints)).smul _
  have hrN : InFixedPolar restSum := inFixedPolar_finsetBoxSum4 E.w _ _ fun b => E.ℛ.outputNode (blockPoints b) (hThetaSpec b) hUCond (hEachUNondeg b)
  have hZeroInPolar : InFixedPolar (0 : E.w.W.M.F) := inFixedPolar_zero E.w
  have hP : (x ⊞₂ restSum) ⊞₂ t = (x ⊞₂ t) ⊞₂ restSum := by
    have h := (fixed_box_of_eqv E.w hPairNondeg10 hxF htF hFixRest hFixedZero hxInPolar htInPolar hrN hZeroInPolar).1
    rwa [box_zero, box_zero] at h
  have hQ : y ⊞₂ (restSum ⊞₂ t) = (y ⊞₂ t) ⊞₂ restSum := by
    have h := (fixed_box_of_eqv E.w hPairNondeg10 hFixY htF hFixedZero hFixRest hyInPolar htInPolar hZeroInPolar hrN).1
    rwa [box_zero, zero_box, box_comm t restSum] at h
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hZPos : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos hOneLeZ
  have hBetaPos : 0 < E.g.β := E.g.betaPos
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    rw [ZeroDensityData2.A, Real.coe_toNNReal _ (mul_nonneg hBetaPos.le hZPos.le)]
  have hAPos : (0 : ℝ) < E.A := by rw [hA]; positivity
  have hs0 : 0 ≤ s := hBetaPos.le.trans hsLower
  have hsToNNRealEq : s.toNNReal = E.A * (s / E.A).toNNReal := by
    apply NNReal.eq
    rw [NNReal.coe_mul, Real.coe_toNNReal _ hs0, Real.coe_toNNReal _ (div_nonneg hs0 hAPos.le)]
    field_simp
  have hu : E.pairedProfileSum matrixBlock Θ s X blockPoints = E.A • ((x ⊞₂ restSum) ⊞₂ t) := by
    have hUnivEqInsert : (Finset.univ : Finset ι) = insert b₀ (Finset.univ.filter fun b => b ≠ b₀) := by
      ext b; by_cases h : b = b₀ <;> simp [h]
    have hnot : b₀ ∉ Finset.univ.filter fun b => b ≠ b₀ := by simp
    have hsplit : coneSum Finset.univ (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) = x ⊞₂ restSum := by
      rw [hUnivEqInsert]
      exact ZetaTheory.RealizationSystem.finset_box_sum_insert_of_flat hPairedUNondeg _ (fun b => E.ℛ.outputNode (blockPoints b) (hThetaSpec b) hUCond (hEachUNondeg b))
        (fun b => E.ℛ.fix (blockPoints b) (hThetaSpec b) hUCond (hEachUNondeg b)) hnot
    rw [ZeroDensityData2.pairedProfileSum, show coneSum Finset.univ (fun b => E.A • E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) =
        E.A • coneSum Finset.univ (fun b => E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) from (ZeroEstimates.smul_box_sum _ _ _).symm,
      hsplit, hsToNNRealEq, ← smul_smul, smul_box E.A (x ⊞₂ restSum) t, ht]
  have hc1 : 1 ≤ E.depth6 := le_trans (by omega) hE.1
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hH : H evalMap ≤ E.sc.T ^ 2 := by
    have hHEq : H evalMap = E.entropyBudget κ q := by
      rw [Uniform2.H hMapNondeg, ZeroDensityData2.entropyBudget, Fintype.card_fun, Fintype.card_fun, ZMod.card]
      push_cast
      rw [Real.log_pow, Real.log_pow]
      ring
    rw [hHEq]
    calc E.entropyBudget κ q ≤ E.Z ^ integerShift := hFBound
      _ ≤ E.Z ^ (integerShift + 1) := pow_le_pow_right₀ hOneLeZ (by omega)
      _ ≤ E.sc.T := hE.2.1
      _ ≤ E.sc.T ^ 2 := by nlinarith
  have hThetaLe : ∀ τ j μ, Θ b₀ τ j μ ≤ (s / E.A).toNNReal := by
    intro τ j μ
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (div_nonneg hs0 hAPos.le), le_div_iff₀ hAPos]
    linarith [hΘ b₀ τ j μ]
  have hs1 : (s / E.A).toNNReal ≤ 1 := by
    rw [Real.toNNReal_le_one]
    exact (div_le_one hAPos).2 hsA
  have hErrLe : prob (fun o => E.w.galoisIntegerLift 1 (X k₁) o ≠
      1 * E.w.galoisIntegerLift 1 (blockPoints b₀) o + (fun z : κ → ResidueVector E.w.D q => lift2 (E.w.galoisConjugateBasis 1) (z k₁)) (evalMap o)) ≤
      E.sc.τ / 8 := by
    have he : (fun o => E.w.galoisIntegerLift 1 (X k₁) o ≠
        1 * E.w.galoisIntegerLift 1 (blockPoints b₀) o + (fun z : κ → ResidueVector E.w.D q => lift2 (E.w.galoisConjugateBasis 1) (z k₁)) (evalMap o)) =
        (fun o => E.w.galoisIntegerLift 1 (X k₁) o ≠ E.w.galoisIntegerLift 1 (blockPoints b₀) o + E.w.galoisIntegerLift 1 (E.shiftByLift matrixBlock X blockPoints k₁) o) := by
      funext o
      rw [one_mul]
    rw [he]
    linarith [E.sc.tauPos]
  have hMainStep := ZetaTheory.RealizationSystem.dist_gather_affine_le_three_mul_error E.ℛ hc1 (hThetaSpec b₀) hUCond hXCond hUT hXkNondeg hH hThetaLe hs1 1
    (Or.inl rfl) (fun z : κ → ResidueVector E.w.D q => lift2 (E.w.galoisConjugateBasis 1) (z k₁)) hErrLe
  have hFixedXT : Invariant2 T (x ⊞₂ t) := (stabilizer_fixed_closed_subcone T).1.box _ hxF _ htF
  have hFixedYT : Invariant2 T (y ⊞₂ t) := (stabilizer_fixed_closed_subcone T).1.box _ hFixY _ htF
  have hPolarXT : InFixedPolar (x ⊞₂ t) := (E.w.toExt.polar_weighted_box).2.1 _ _ hxInPolar htInPolar
  have hPolarYT : InFixedPolar (y ⊞₂ t) := (E.w.toExt.polar_weighted_box).2.1 _ _ hyInPolar htInPolar
  have hd : dist ((x ⊞₂ t) ⊞₂ restSum) ((y ⊞₂ t) ⊞₂ restSum) = dist (x ⊞₂ t) (y ⊞₂ t) :=
    dist_box_le_right E.w hPairNondeg10 hFixedXT hFixedYT hFixRest hPolarXT hPolarYT hrN
  have key : dist (E.A • ((x ⊞₂ restSum) ⊞₂ t)) (E.A • (y ⊞₂ (restSum ⊞₂ t))) ≤
      3 * E.A * (E.sc.e * E.sc.T ^ 2) := by
    rw [MetricCone.dist_smul_smul2, hP, hQ, hd, dist_comm]
    calc (E.A : ℝ) * dist (y ⊞₂ t) (x ⊞₂ t) ≤ E.A * (3 * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul_of_nonneg_left hMainStep E.A.coe_nonneg
      _ = 3 * E.A * (E.sc.e * E.sc.T ^ 2) := by ring
  rw [hu]
  exact key

end ZetaTheory.PairedSumDecoupling

end
