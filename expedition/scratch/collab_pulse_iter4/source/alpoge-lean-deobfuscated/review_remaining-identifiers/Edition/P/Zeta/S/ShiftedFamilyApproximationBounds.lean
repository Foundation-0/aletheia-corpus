/- Reading edition
Derives coordinatewise nondegeneracy and mutual independence from paired nondegeneracy,
and proves an inverse-power distance bound between shifted evaluations of graded
approximant families coupled with a partition element under scaling and balance
hypotheses.
-/

module
public import P.Zeta.L.LevelInductionHypotheses
public import P.Zeta.P.PartitionShiftEntropy
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.I.IndependentBoxSumIdentities
public import P.ZeroEstimates.S.SupportedDegreeZeroSplitting
public import P.ZeroEstimates.C.CoordinateShearsAndInterpolationNorms
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBounds
public import P.Zeta.S.ShearLiftAndEntropyErrors

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.IsAdmissibleZeta.ShearedOrthogonality

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.IsAdmissibleZeta

private theorem coord_pairs_nondegenerate_and_indep {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {A : SampleDomain → ∀ α, Γ α} {X : SampleDomain → ∀ α, Δ α} (h : Uniform2 (pair2 A X)) :
    (∀ α, Uniform2 fun o => (A o α, X o α)) ∧ mutuallyIndep fun α o => (A o α, X o α) := by
  have hu : Uniform2 (fun o (α : σ) => (A o α, X o α)) :=
    Uniform2.comp h (f := fun p α => (p.1 α, p.2 α))
      (uniform_fibers_equiv
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
  exact nondegenerate_family_iff.1 hu

theorem shifted_family_dist_le_inv_pow (hS : BandApproximantExists) (c₂ : ℕ) :
    ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleConditions2 c sc g → (g.β * sc.T) ^ c ≤ sc.G →
    ∀ {Pl Rest σ : Type} [Fintype Pl] [Fintype Rest] [Fintype σ] [DecidableEq σ] (e : PairDecomposition Pl Rest σ)
      (st : σ → ℕ → ℝ → ℝ≥0) (m l L q₀ : ℕ) (N Q : σ → ℕ) [∀ α, NeZero (N α)] [∀ α, NeZero (Q α)] (H : ℝ),
      LevelInductionData c sc g e st m l L q₀ N Q H →
    ∀ (J : ∀ α, w.VanishingWeights sc (Q α) (st α)) (u : ℤ), (|u| : ℝ) ≤ H →
    ∀ (sc₂ : InfiniteDepthScaling) (Q₂ : σ → ℕ) [∀ α, NeZero (Q₂ α)] (J₂ : ∀ α, w.VanishingWeights sc₂ (Q₂ α) (st α)),
      sc₂.ω = sc.ω → sc₂.n = sc.n → sc₂.lo = sc.lo → sc₂.Y = sc.Y → sc.T ≤ sc₂.T → sc.e ≤ sc₂.e →
      sc₂.G = sc.G → sc₂.τ = sc.τ → ∀ c' : ℕ, c₀ ≤ c' → ScaleConditions2 c' sc₂ g →
      (∀ α, (Q α : ℝ) * sc.T ^ c ≤ Q₂ α) → (∀ α, Real.log (Q₂ α) ≤ 2 * sc.T) →
      scaleGap e Q₂ (H * (g.β * sc.T) ^ c) 1 →
    ∀ (B' : SampleDomain → Box Q) (Z : SampleDomain → Box N) (D : SampleDomain → Box Q₂), Uniform2 (fun o => (B' o, Z o, D o)) →
      dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
          partitionValue w.A.toEquivariantModel D)
        ((shearedFamily e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u).Y
            (fun o => liftAdd (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
          partitionValue w.A.toEquivariantModel D) ≤ (sc.T ^ c₂)⁻¹ := by
  classical
  refine ⟨8 * c₂ + 40, ?_⟩
  intro c hc w sc g hR hRData Pl Rest σ _ _ _ _ e st m l L q₀ N Q _ _ H hLevelSet J u hu sc₂ Q₂ _ J₂ hω hn hlo hY hT he
    hG₂ hτ c' hc' hR₂ hQ₂ hLogQTwoLe2 hEval13 B' Z D hU
  have hHundredLeT : 100 ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  set t : ℝ := (sc.T ^ c)⁻¹ with ht
  have hTNonneg : 0 ≤ t := by positivity
  have hOneLeTPow : 1 ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hTLeOne : t ≤ 1 := inv_le_one_of_one_le₀ hOneLeTPow
  obtain ⟨hB', hZDNondeg, hIndepBZD⟩ := (nondegenerate_pair_iff (E := B') (E' := fun o => (Z o, D o))).1 hU
  obtain ⟨hZNondeg, hD, hIndepZD⟩ := (nondegenerate_pair_iff (E := Z) (E' := D)).1 hZDNondeg
  have hind : Indep (pair2 B' Z) D := (Indep.box_assoc2 hIndepBZD hIndepZD).1
  have hNondegBZ : Uniform2 (pair2 B' Z) := nondegenerate_pair_iff.2 ⟨hB', hZNondeg,
    hIndepBZD.mono (fun _ _ h => h) (fun o o' h => congrArg Prod.fst h)⟩
  set X₁ : SampleDomain → Box Q := fun o => e.shearMatrix u (liftAdd (B' o) (Z o)) with hX₁
  set D' : SampleDomain → Box Q₂ := fun o => e.shearMatrix u (D o) with hD'
  set X₂ : SampleDomain → Box Q₂ := fun o => e.shearMatrix u (liftAdd (D o + fun β => ((B' o β).val : ZMod (Q₂ β))) (Z o))
    with hX₂
  have hNondegX1 : Uniform2 X₁ := Uniform2.comp (Uniform2.comp hNondegBZ shiftAdd_isBalanced) (e.shear_matrix_balanced u)
  have hNondegDPrime : Uniform2 D' := Uniform2.comp hD (e.shear_matrix_balanced u)
  have hXDetermined : determinedBy X₁ (pair2 B' Z) := fun o o' h => by
    have h1 : B' o = B' o' := congrArg Prod.fst h
    have h2 : Z o = Z o' := congrArg Prod.snd h
    show e.shearMatrix u (liftAdd (B' o) (Z o)) = e.shearMatrix u (liftAdd (B' o') (Z o'))
    rw [h1, h2]
  have hDPrimeDetD : determinedBy D' D := fun o o' h => by
    show e.shearMatrix u (D o) = e.shearMatrix u (D o')
    rw [h]
  have hDDetDPrime : determinedBy D D' := fun o o' h => (e.shearMatrix u).injective h
  have hIndepXD : Indep X₁ D' := hind.mono hXDetermined hDPrimeDetD
  have hDX : Uniform2 (pair2 D' X₁) := nondegenerate_pair_iff.2 ⟨hNondegDPrime, hNondegX1, hIndepXD.symm⟩
  obtain ⟨hcu, hci⟩ := coord_pairs_nondegenerate_and_indep hDX
  have hDFamily2 := (nondegenerate_family_iff (E := fun α o => D' o α)).1 hNondegDPrime
  have hXOneFamily := (nondegenerate_family_iff (E := fun α o => X₁ o α)).1 hNondegX1
  have hNondegDBZ : Uniform2 (pair2 D (pair2 B' Z)) := nondegenerate_pair_iff.2 ⟨hD, hNondegBZ, hind.symm⟩
  have hNondegShifted : Uniform2 (pair2 (fun o => D o + fun β => ((B' o β).val : ZMod (Q₂ β))) Z) := by
    obtain ⟨hFirstNondeg, -, hi⟩ := nondegenerate_pair_iff.1
      (Uniform2.pair_add_function_of_snd hNondegDBZ (fun p : Box Q × Box N => fun β => ((p.1 β).val : ZMod (Q₂ β))))
    exact nondegenerate_pair_iff.2 ⟨hFirstNondeg, hZNondeg, hi.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.snd h)⟩
  have hNondegX2 : Uniform2 X₂ := Uniform2.comp (Uniform2.comp hNondegShifted shiftAdd_isBalanced) (e.shear_matrix_balanced u)
  have hXTwoFamily := (nondegenerate_family_iff (E := fun α o => X₂ o α)).1 hNondegX2
  have hT₂ : sc.T ≤ sc₂.T := hT
  have hMinLower : 100 ≤ min (2 * sc.T) sc₂.T := le_min (by linarith) (by linarith)
  have hMinLeT : min (2 * sc.T) sc₂.T ≤ sc₂.T := min_le_right _ _
  let sc₃ : InfiniteDepthScaling :=
    { ω := sc₂.ω, n := sc₂.n, T := min (2 * sc.T) sc₂.T, e := sc₂.e, τ := sc₂.τ, G := sc₂.G, lo := sc₂.lo,
      Y := sc₂.Y, bounded2 := sc₂.bounded2, one_le_n := sc₂.one_le_n,
      depthBound2 := le_min (by rw [hn, hY]; linarith [sc.depthBound2]) sc₂.depthBound2,
      hundred_le_T := hMinLower, threshold_le_half := hMinLeT.trans sc₂.threshold_le_half, tPowInvPos := sc₂.tPowInvPos,
      power_bound := sc₂.power_bound.trans (one_div_le_one_div_of_le (by linarith) hMinLeT),
      tauPos := sc₂.tauPos,
      tauBound2 := sc₂.tauBound2.trans (pow_le_pow_left₀ (div_nonneg sc₂.tPowInvPos.le (by linarith))
        (div_le_div_of_nonneg_left sc₂.tPowInvPos.le (by linarith) hMinLeT) 4),
      lambdaLe := sc₂.lambdaLe }
  let vanishingWeights : ∀ α, w.VanishingWeights sc₃ (Q₂ α) (st α) := fun α =>
    { toRationalApproximantFamily := (J₂ α).toRationalApproximantFamily, toBoundedStep := (J₂ α).toBoundedStep, le_one := (J₂ α).le_one, supp := (J₂ α).supp,
      hat := (J₂ α).hat, qCondition := le_min (hLogQTwoLe2 α) (J₂ α).qCondition }
  have hTauEq : sc₃.τ = sc.τ := hτ
  have hTauLe : sc.τ ≤ t := by
    have h1 : sc.e ≤ t := hR.1.1
    have he1 : sc.e ≤ 1 := sc.power_bound.trans (by rw [div_le_one hTPos]; linarith)
    have h2 : sc.e / sc.T ≤ sc.e := div_le_self sc.tPowInvPos.le hOneLeT
    have h3 : (sc.e / sc.T) ^ 4 ≤ sc.e / sc.T :=
      pow_le_of_le_one (div_nonneg sc.tPowInvPos.le hTPos.le) (h2.trans he1) (by norm_num)
    linarith [sc.tauBound2]
  have hres : ∀ α, ∃ J' : w.VanishingWeights sc₃ (Q α) (st α), J'.Y = (J α).Y := fun α =>
    ZeroEstimates.Setup2.VanishingWeights.of_le_params w (J α) hω hn hlo hY (le_min (by linarith) hT₂) he (le_of_eq hG₂.symm) (le_of_eq hτ)
      (by show 10 * sc₂.Y ^ sc₂.n ≤ sc₂.τ * Q α; rw [hY, hn, hτ]; exact (J α).hat)
  choose residueWitness hNonemptyX using hres
  set W : ∀ α, SampleDomain → ZMod (Q₂ α) := fun α => shift2 (fun o => D' o α) (lift2 fun o => X₁ o α) with hW
  have hNondegW : ∀ α, Uniform2 (W α) := fun α => by
    have hi : Indep (fun o => D' o α) (lift2 fun o => X₁ o α) :=
      ((nondegenerate_pair_iff (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.mono
        (fun o o' h => h) (fun o o' h => by simp only [lift2, h])
    exact AuxiliaryTheory.PrimeCoordinates.ImportedChain.nondegenerate_shift_of_indep (hDFamily2.1 α) hi
  have hA : ∀ α, dist ((vanishingWeights α).Y (W α) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => D' o α))
      ((residueWitness α).Y (fun o => X₁ o α) ⊞₂ partitionValue w.A.toEquivariantModel (fun o => D' o α)) ≤
      50 * sc₃.e + 4 * entropyScale (t + sc₃.τ) sc₃.T := fun α => by
    have hXD : Indep (fun o => X₁ o α) (fun o => D' o α) :=
      ((nondegenerate_pair_iff (E := fun o => D' o α) (E' := fun o => X₁ o α)).1 (hcu α)).2.2.symm
    have hDiv : Indep (fun o => D' o α) (lift2 fun o => X₁ o α) :=
      hXD.symm.mono (fun o o' h => h) (fun o o' h => by simp only [lift2, h])
    have hQPos : (0 : ℝ) < Q α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q α))
    have hQ2Pos : (0 : ℝ) < Q₂ α := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (Q₂ α))
    have hcard : (Fintype.card (ZMod (Q₂ α)) : ℝ) ≤ Real.exp sc₃.T := by
      rw [ZMod.card]
      calc (Q₂ α : ℝ) = Real.exp (Real.log (Q₂ α)) := (Real.exp_log hQ2Pos).symm
        _ ≤ Real.exp sc₃.T := Real.exp_le_exp.2 ((vanishingWeights α).qCondition)
    have hSumLeHalf : t + sc₃.τ ≤ 1 / 2 := by
      have : t ≤ 1 / 100 := by
        rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans hHundredLeT (le_self_pow₀ hOneLeT (by omega)))).trans
          (by norm_num)
      rw [hTauEq]; linarith
    refine ZetaTheory.PrimePowerApproximation.PartitionShiftEntropy.dist_box_partition_le_entropy_half w (vanishingWeights α) (residueWitness α) (c := fun o => D' o α)
      (hDFamily2.1 α).1 hcard (hXOneFamily.1 α) hXD (fun d => ((d.val : ℕ) : ℤ)) (hNondegW α) hSumLeHalf ?_
    have hIndepDiv := shift_wraparound_prob_le (X := fun o => D' o α) (V := lift2 fun o => X₁ o α) (hDFamily2.1 α) hDiv (m := Q α)
      (fun o => by
        have h1 : ((X₁ o α).val : ℝ) < Q α := by exact_mod_cast ZMod.val_lt (X₁ o α)
        simp only [lift2]
        rw [abs_of_nonneg (by positivity)]
        push_cast
        exact h1.le)
    have hle : (Q α : ℝ) / Q₂ α ≤ t := by
      rw [div_le_iff₀ hQ2Pos, ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hQ₂ α
    exact hIndepDiv.trans hle
  have hOneLeBeta : 1 ≤ g.β := hOneLeTPow.trans hR.2.2.2.1
  have hN' : ∀ α, (N α : ℝ) ≤ t * Q α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hLevelSet.alphaProductBound α
  have hQ' : ∀ α, (Q α : ℝ) ≤ t * Q₂ α := fun α => by
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]; exact hQ₂ α
  have hShearBound : ∀ π, |(u : ℝ)| * Q (e.lo π) ≤ t * Q (e.up π) := fun π => by
    have h1 := hLevelSet.piBound π
    have hPowMono : sc.T ^ c ≤ (g.β * sc.T) ^ c :=
      pow_le_pow_left₀ hTPos.le (le_mul_of_one_le_left hTPos.le hOneLeBeta) c
    have hQl : (0 : ℝ) ≤ Q (e.lo π) := Nat.cast_nonneg _
    rw [ht, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    have hHNonneg : 0 ≤ H := by linarith [hLevelSet.one_le_height_of_totalRadius_pos]
    calc |(u : ℝ)| * Q (e.lo π) * sc.T ^ c ≤ H * Q (e.lo π) * (g.β * sc.T) ^ c :=
          mul_le_mul (mul_le_mul_of_nonneg_right hu hQl) hPowMono (by positivity) (mul_nonneg hHNonneg hQl)
      _ = H * (g.β * sc.T) ^ c * 1 * Q (e.lo π) := by ring
      _ ≤ Q (e.up π) := h1
  have hFourTLe : 4 * t ≤ 1 / 4 := by
    have : t ≤ 1 / 100 := by
      rw [ht]; exact (inv_anti₀ (by norm_num) (le_trans hHundredLeT (le_self_pow₀ hOneLeT (by omega)))).trans
        (by norm_num)
    linarith
  have hB : ∀ α, dist ((vanishingWeights α).Y (W α)) ((vanishingWeights α).Y (fun o => X₂ o α)) ≤
      20 * sc₃.e + 20 * entropyScale (2 * (4 * t) + 2 * sc₃.τ) sc₃.T := fun α =>
    ZeroEstimates.Setup2.VanishingWeights.dist_le_of_disagreement w (vanishingWeights α) (vanishingWeights α) (hNondegW α) (hXTwoFamily.1 α) hFourTLe
      (ZetaTheory.ShearErrorBounds.shear_carry_disagreement_measure_le e u hTNonneg hN' hQ' hShearBound hU α)
  have hF : partitionValue w.A.toEquivariantModel D = coneSum Finset.univ fun α => partitionValue w.A.toEquivariantModel fun o => D' o α := by
    rw [ZeroEstimates.ConeBounds.partition_eq_of_mutual_determination hDDetDPrime hDPrimeDetD]
    exact (finset_box_sum_partition_eq_joint w.A hDFamily2.2 fun α => (hDFamily2.1 α).1).symm
  set x : σ → w.A.M.F := fun α => (J α).Y fun o => X₁ o α with hx
  set y : σ → w.A.M.F := fun α => (J₂ α).Y (W α) with hy
  set z : σ → w.A.M.F := fun α => (J₂ α).Y fun o => X₂ o α with hz
  set f : σ → w.A.M.F := fun α => partitionValue w.A.toEquivariantModel fun o => D' o α with hf
  have hgoal : dist ((shearedFamily e (fun α => (J α).toRationalApproximantFamily.toStructuralData) u).Y (fun o => liftAdd (B' o) (Z o)) ⊞₂
        partitionValue w.A.toEquivariantModel D)
      ((shearedFamily e (fun α => (J₂ α).toRationalApproximantFamily.toStructuralData) u).Y
          (fun o => liftAdd (D o + fun α => ((B' o α).val : ZMod (Q₂ α))) (Z o)) ⊞₂
        partitionValue w.A.toEquivariantModel D) =
      dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ f) (coneSum Finset.univ z ⊞₂ coneSum Finset.univ f) := by
    rw [hF]; rfl
  rw [hgoal]
  set pairMap : ∀ α, SampleDomain → ZMod (Q₂ α) × ZMod (Q α) := fun α o => (D' o α, X₁ o α) with hXsAux
  have hmem : ∀ α, x α ∈ stabilizerSlice w.A (pairMap α) ∧ y α ∈ stabilizerSlice w.A (pairMap α) ∧
      f α ∈ stabilizerSlice w.A (pairMap α) := by
    intro α
    refine ⟨⟨((J α).fix _ (hXOneFamily.1 α)).mono fun o o' h => congrArg Prod.snd h, (J α).mean _ (hXOneFamily.1 α)⟩,
      ⟨((J₂ α).fix _ (hNondegW α)).mono fun o o' h => ?_, (J₂ α).mean _ (hNondegW α)⟩,
      ⟨(partitionElement_fixedByStabilizer (hDFamily2.1 α).1).mono fun o o' h => congrArg Prod.fst h, ?_⟩⟩
    · have h1 : D' o α = D' o' α := congrArg Prod.fst h
      have h2 : X₁ o α = X₁ o' α := congrArg Prod.snd h
      simp only [hW, shift2, lift2, h1, h2]
    · simpa using StructuralData.scaledPartition_mean_zero (w := w) (1 : ℝ≥0) _ (hDFamily2.1 α)
  have hxf : ∀ α, x α ⊞₂ f α ∈ stabilizerSlice w.A (pairMap α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).1.2, (hmem α).2.2.2, add_zero]⟩
  have hyf : ∀ α, y α ⊞₂ f α ∈ stabilizerSlice w.A (pairMap α) := fun α =>
    ⟨AuxiliaryTheory.PrimeCoordinates.TowerApproximation.fixed_box (hmem α).2.1.1 (hmem α).2.2.1, by
      rw [Filtration2.degree_box, (hmem α).2.1.2, (hmem α).2.2.2, add_zero]⟩
  have hxy := (dist_sq_and_box_sum_of_mutually_indep w.A hci hxf hyf).1
  rw [← (dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).1) (fun α => (hmem α).2.2)).2,
    ← (dist_sq_and_box_sum_of_mutually_indep w.A hci (fun α => (hmem α).2.1) (fun α => (hmem α).2.2)).2] at hxy
  set M : ℝ := (Fintype.card σ : ℝ) with hM
  set b₁ : ℝ := 50 * sc₃.e + 4 * entropyScale (t + sc₃.τ) sc₃.T with hb₁
  set b₂ : ℝ := 20 * sc₃.e + 20 * entropyScale (2 * (4 * t) + 2 * sc₃.τ) sc₃.T with hb₂
  have hB1Nonneg : 0 ≤ b₁ := by
    have := sc₂.tPowInvPos
    have : 0 ≤ entropyScale (t + sc₃.τ) sc₃.T := Real.sqrt_nonneg _
    show 0 ≤ 50 * sc₂.e + 4 * entropyScale (t + sc₃.τ) sc₃.T
    positivity
  have hDistLeXY : dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ f) (coneSum Finset.univ y ⊞₂ coneSum Finset.univ f) ≤
      √M * b₁ := by
    have hsq : dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ f) (coneSum Finset.univ y ⊞₂ coneSum Finset.univ f) ^ 2 ≤
        (√M * b₁) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hxy]
      calc ∑ α, dist (x α ⊞₂ f α) (y α ⊞₂ f α) ^ 2 ≤ ∑ _α : σ, b₁ ^ 2 :=
            Finset.sum_le_sum fun α _ => by
              refine pow_le_pow_left₀ dist_nonneg ?_ 2
              have h := hA α
              rw [hNonemptyX α] at h
              rw [dist_comm]
              exact h
        _ = M * b₁ ^ 2 := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq dist_nonneg, Real.sqrt_sq (by positivity)] at h
  have hDistLeYZ : dist (coneSum Finset.univ y ⊞₂ coneSum Finset.univ f) (coneSum Finset.univ z ⊞₂ coneSum Finset.univ f) ≤
      M * b₂ := by
    refine (dist_box_eq_of_compatible _ _ _ _).trans ?_
    rw [dist_self, add_zero]
    refine (dist_finset_box_sum_le_sum_dist _ _ _).trans ?_
    calc ∑ α, dist (y α) (z α) ≤ ∑ _α : σ, b₂ := Finset.sum_le_sum fun α _ => hB α
      _ = M * b₂ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hMLeT : M ≤ sc.T := by
    have h1 := hLevelSet.card_le
    have h2 : sc.T ^ ((1 : ℝ) / 100) ≤ sc.T ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
    rw [Real.rpow_one] at h2
    exact h1.trans h2
  have he₂ : sc₂.e ≤ (sc.T ^ c')⁻¹ :=
    hR₂.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ hTPos.le hT₂ c'))
  have hnum := ZetaTheory.ShearErrorBounds.weighted_entropy_error_le_inv_pow (T := sc.T) (T₃ := sc₃.T) (M := M) (e₂ := sc₂.e) (τ := sc.τ) c c₂ c' hc hc' hHundredLeT
    (by show (0 : ℝ) ≤ min (2 * sc.T) sc₂.T; linarith) (min_le_left _ _) hMLeT
    sc₂.tPowInvPos.le he₂ sc.tauPos.le hTauLe
  have hb : √M * b₁ + M * b₂ = √M * (50 * sc₂.e + 4 * entropyScale ((sc.T ^ c)⁻¹ + sc.τ) sc₃.T) +
      M * (20 * sc₂.e + 20 * entropyScale (2 * (4 * (sc.T ^ c)⁻¹) + 2 * sc.τ) sc₃.T) := by
    rw [hb₁, hb₂, hTauEq]
  calc dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ f) (coneSum Finset.univ z ⊞₂ coneSum Finset.univ f)
      ≤ dist (coneSum Finset.univ x ⊞₂ coneSum Finset.univ f) (coneSum Finset.univ y ⊞₂ coneSum Finset.univ f) +
        dist (coneSum Finset.univ y ⊞₂ coneSum Finset.univ f) (coneSum Finset.univ z ⊞₂ coneSum Finset.univ f) :=
        dist_triangle _ _ _
    _ ≤ √M * b₁ + M * b₂ := add_le_add hDistLeXY hDistLeYZ
    _ ≤ (sc.T ^ c₂)⁻¹ := by rw [hb]; exact hnum

end ZetaTheory.IsAdmissibleZeta.ShearedOrthogonality
