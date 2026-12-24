/- Reading edition
Bounds a small numerical error by T^(−1/3) and shows that an approximation of reduced
modular families yields prime-wise box approximations for most good primes.
-/

module
public import P.Zeta.C.CellIndicatorProfiles
public import P.Zeta.U.UniformCompatibility
public import P.Zeta.M.ModularDigitReductionErrors
public import P.Zeta.E.EquivariantApproxSingleWitness
public import P.Zeta.M.ModularQuotientCouplingConstruction
public import P.Zeta.W.WittReductionPrimeAssembly
public import P.Zeta.M.MixedRowCouplingAndIsometryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.Full2.AdaptedRange
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory.Full2
open AuxiliaryTheory.PrimeCoordinates.Locality

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ : Type} [Fintype σ] [DecidableEq σ] {Q q : σ → ℕ} [∀ α, NeZero (Q α)]
  [∀ α, NeZero (q α)]

private theorem error_le_neg_third_rpow {T o : ℝ} (hT : (10 : ℝ) ^ 5000 ≤ T) (ho : o ≤ T ^ (-(1 / 2 : ℝ))) :
    116 * o + 124 / T ≤ T ^ (-((1 / 3 : ℝ) ^ 1)) := by
  have hTPos2 : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hTLarge : (1000 : ℝ) ^ 6 ≤ T :=
    ((by norm_num : (1000 : ℝ) ^ 6 ≤ 10 ^ 18).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans hT
  set a := T ^ (-(1 / 6 : ℝ)) with ha
  have ha0 : 0 < a := Real.rpow_pos_of_pos hTPos2 _
  have h2 : T ^ (-((1 / 3 : ℝ) ^ 1)) = a ^ 2 := by
    rw [ha, ← Real.rpow_mul_natCast hTPos2.le]; congr 1; norm_num
  have h3 : T ^ (-(1 / 2 : ℝ)) = a ^ 3 := by
    rw [ha, ← Real.rpow_mul_natCast hTPos2.le]; congr 1; norm_num
  have hOneDivTEqASix : 1 / T = a ^ 6 := by
    rw [ha, ← Real.rpow_mul_natCast hTPos2.le, show (-(1 / 6 : ℝ)) * ((6 : ℕ) : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have hALe : a ≤ 1 / 1000 := by
    by_contra hc
    push Not at hc
    have h1 : (1 / 1000 : ℝ) ^ 6 < a ^ 6 := pow_lt_pow_left₀ hc (by norm_num) (by norm_num)
    have hInvTLe : 1 / T ≤ (1 / 1000 : ℝ) ^ 6 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) hTLarge
    linarith
  rw [h2]
  rw [h3] at ho
  have e1 : 124 / T = 124 * a ^ 6 := by rw [← hOneDivTEqASix]; ring
  rw [e1]
  have hsq : 0 ≤ a ^ 2 := by positivity
  have k1_2 : a ^ 3 ≤ a ^ 2 * (1 / 1000) := by
    have := mul_le_mul_of_nonneg_left hALe hsq; nlinarith
  have k2 : a ^ 6 ≤ a ^ 2 * (1 / 1000) := by
    have h4 : a ^ 4 ≤ 1 / 1000 := by
      have : a ^ 4 ≤ a := by
        have h1 : a ≤ 1 := by linarith
        calc a ^ 4 = a * a ^ 3 := by ring
          _ ≤ a * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ ha0.le h1) ha0.le
          _ = a := by ring
      linarith
    have := mul_le_mul_of_nonneg_left h4 hsq
    nlinarith
  nlinarith

theorem box_approx_of_reduction_le (hT : PrimePowerApproximation.isAdmissible2 sc) {τ' : ℝ} (hτ : 0 < τ') (hTauLe5 : τ' ≤ sc.τ)
    (hCardSigmaBound : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) (hq : ∀ α, 10 * sc.Y ^ sc.n ≤ τ' * q α)
    (hlq : ∀ α, Real.log (q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    (hQ : ∀ α, (q α : ℝ) ≤ τ' * Q α) (hLogQBound7 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ))
    {ξ : StructuralData w (∀ α, ZMod (Q α))} {y : StructuralData w (∀ α, ZMod (q α))} (θ : ℝ≥0) (hθ : (θ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ))
    {δ ε : ℝ} (hle : Le liftAdd ξ (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y) δ)
    {o : ℝ} (ho : o ≤ sc.T ^ (-(1 / 2 : ℝ))) (hUniformPathXi : TransferCertificate.HasUniformPathApproximation ξ sc.G sc.G o) (hyR : TransferCertificate.HasUniformPathApproximation y sc.G sc.G o)
    {xiPrime2 yp : ∀ P : Nat.Primes, (SampleDomain → σ → ZMod ((P : ℕ) ^ sc.n)) → (w.core P).W'.M.F}
    (hXiPrimeEqv : ∀ P, Eqv (xiPrime2 P)) (hYPrimeEqv : ∀ P, Eqv (yp P)) (hξ : HasPrimewiseApproximation sc τ' ξ xiPrime2 ε) (hy : HasPrimewiseApproximation sc τ' y yp ε) :
    sc.ω.ForMostGoodPrimes (2 * ε + PrimePowerApproximation.lowDigitSum sc 1) fun P => ApproxLe (δ + 4 * ε + 4 * o + PrimePowerApproximation.lowDigitSum sc 1) (xiPrime2 P)
      (fun E => coneSum Finset.univ (fun α => θ • partitionValue (w.core P).W' fun o => E o α) ⊞₂ yp P E) := by
  classical
  have he : PrimePowerApproximation.lowDigitSum sc 1 = sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := rfl
  obtain ⟨Z₀, hZeroSpec, -⟩ := exists_nondegenerate_indep (∀ α, ZMod (Q α)) (Z := fun _ : SampleDomain => (0 : ℕ)) ⟨∅, by intro x y _; rfl⟩
  have hONonneg : 0 ≤ o := by
    obtain ⟨z, -, hz⟩ := hUniformPathXi Z₀ hZeroSpec
    exact dist_nonneg.trans hz
  have hBound := error_le_neg_third_rpow hT.1 ho
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hM := PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω (PrimeWeights2.ForMostGoodPrimes.conj2 sc.ω
    (CompatSwap.compat_uniform_in_inputs hXiPrimeEqv hξ) (CompatSwap.compat_uniform_in_inputs hYPrimeEqv hy))
    (PartitionPath.reduce_filtration_mix_rows_error_bound hT hCardSigmaBound hlq θ hθ ho hUniformPathXi hyR)
  refine PrimeWeights2.ForMostGoodPrimes.mono sc.ω hM ?_ ?_
  · rw [he]
    have : (0 : ℝ) ≤ 124 / sc.T := by positivity
    have h2 : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
    linarith
  rintro P hPMem ⟨⟨g1, g2⟩, rr⟩
  set m : ℕ := (P : ℕ) ^ sc.n with hmDef
  have hPLeY : (P : ℝ) ≤ sc.Y := (sc.bounded2 P hPMem).2
  have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg _
  have hm : (m : ℝ) ≤ sc.Y ^ sc.n := by
    rw [hmDef]; push_cast
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hPLeY _
  have hEDivTLeOne : sc.e / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    have : 1 / sc.T ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith [sc.power_bound]
  have hτ1 : τ' ≤ 1 := hTauLe5.trans (sc.tauBound2.trans (pow_le_one₀ (div_nonneg sc.tPowInvPos.le (by linarith)) hEDivTLeOne))
  have hSmallQPos : ∀ α, (0 : ℝ) < q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hLargeQPos : ∀ α, (0 : ℝ) < Q α := fun α => Nat.cast_pos.2 (Nat.pos_of_ne_zero (NeZero.ne _))
  have hSmallQLeLargeQ : ∀ α, (q α : ℝ) ≤ Q α := fun α => (hQ α).trans (by nlinarith [hLargeQPos α])
  have hRatioSmall : ∀ α, (m : ℝ) / q α ≤ τ' / 10 := fun α => by
    rw [div_le_iff₀ (hSmallQPos α)]; nlinarith [hq α]
  have hRatioSmallQ : ∀ α, (m : ℝ) / Q α ≤ τ' / 10 := fun α =>
    (div_le_div_of_nonneg_left hm0 (hSmallQPos α) (hSmallQLeLargeQ α)).trans (hRatioSmall α)
  have hwr : ∀ α, (q α : ℝ) / (2 * Q α) ≤ τ' / 2 := fun α => by
    rw [div_le_iff₀ (by linarith [hLargeQPos α])]; nlinarith [hQ α]
  have hmLeq : ∀ α, m ≤ q α := fun α => by
    have h1 : (m : ℝ) ≤ q α := by
      have := hRatioSmall α
      rw [div_le_iff₀ (hSmallQPos α)] at this
      nlinarith [hSmallQPos α]
    exact_mod_cast h1
  have hqLeQNat : ∀ α, q α ≤ Q α := fun α => by exact_mod_cast hSmallQLeLargeQ α
  have : NeZero m := ⟨by rw [hmDef]; exact pow_ne_zero _ P.2.ne_zero⟩
  obtain ⟨A, X, leftDigits, rightDigits, T, hAX, hE, hEA, hDetermined, hES, hMulTZeroEqHalf, hNondegYT, hProb, hJoint6⟩ :=
    PartitionPath.exists_coupled_mod_quotient_vars (Q := Q) m hmLeq hqLeQNat
  have hA : Uniform2 A := nondegenerate_fst_of_pair hAX
  have hX : Uniform2 X := nondegenerate_snd_of_pair hAX
  have hA' : Uniform2 fun o => liftAdd (A o) (X o) := (DigitReduction2.carry_digit_decomposition 1 hAX).1
  have hKP : ∃ a : algClosureZMod P, a ≠ 0 ∧ a ≠ 1 := by
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset ({0, 1} : Finset (algClosureZMod P))
    exact ⟨a, fun h => ha (by simp [h]), fun h => ha (by simp [h])⟩
  refine NondegeneratePair.approxLe_of_equivariant_witness (hXiPrimeEqv P) (PartitionPath.eqv_scaled_partition_box_add θ (hYPrimeEqv P)) hE ?_
  rw [PartitionPath.dist_core_shift_mixRows_eq hKP (w.core P) hE hMulTZeroEqHalf hNondegYT (hXiPrimeEqv P) (hYPrimeEqv P) θ]
  have d1 := g1 _ hA' _ (NondegeneratePair.nondegenerate_pair_add_left hE) fun α => (hES α).trans (by linarith [hRatioSmallQ α, hRatioSmall α, hwr α])
  have d2 := g1 A hA leftDigits (nondegenerate_fst_of_pair hE) fun α => (hEA α).trans (by linarith [hRatioSmallQ α, hRatioSmall α])
  have d3 := g2 X hX rightDigits (nondegenerate_snd_of_pair hE) fun α => (hDetermined α).trans (by linarith [hRatioSmall α])
  have hDistChain := (PartitionPath.dist_mixRows_coupled_quotient_le (w.A.res P) hKP hX hNondegYT hProb hJoint6 hmLeq θ).trans
    (PartitionPath.scaled_sum_approxError_le_inv_T hT hCardSigmaBound hlq (fun α => (hRatioSmall α).trans (by linarith)) θ hθ)
  obtain ⟨r1, r2⟩ := rr A X hAX
  have hLeApply := hle.2 A X hAX
  have hReduceDist : dist (w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂
      (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y).Y X))
      (w.A.restrictValue P (ξ.Y A ⊞₂ (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y).Y X)) ≤ δ :=
    (w.reduceFiltration_dist_le P _ _).trans (by rw [dist_comm]; exact hLeApply)
  set pairedSum := mixRows (w.A.res P) (fun α => pair2 (fun o => rightDigits o α) (fun o => T o α)) (fun _ => θ)
  set baseSum := mixRows (w.A.res P) (fun α o => X o α) (fun _ => θ)
  set a' := w.A.restrictValue P (ξ.Y fun o => liftAdd (A o) (X o))
  set a := w.A.restrictValue P (ξ.Y A)
  set b := w.A.restrictValue P (y.Y X)
  set i' := (w.core P).shiftIncrement (xiPrime2 P fun o => leftDigits o + rightDigits o)
  set i := (w.core P).shiftIncrement (xiPrime2 P leftDigits)
  set j := (w.core P).shiftIncrement (yp P rightDigits)
  have u1 := MetricCone.dist_box_eq_of_compatible i' (pairedSum ⊞₂ j) a' (baseSum ⊞₂ b)
  have hDistBox := MetricCone.dist_box_eq_of_compatible a (baseSum ⊞₂ b) i (pairedSum ⊞₂ j)
  have hDistBoxAlt := MetricCone.dist_box_eq_of_compatible pairedSum j baseSum b
  have u4 := MetricCone.dist_box_eq_of_compatible baseSum b pairedSum j
  have c1 : dist i' a' = dist a' i' := dist_comm _ _
  have hDistCommJB : dist j b = dist b j := dist_comm _ _
  have widthFactor : dist baseSum pairedSum = dist pairedSum baseSum := dist_comm _ _
  have hTwoLe : (2 : ℝ) / sc.T ≤ 124 / sc.T := by gcongr; norm_num
  have hTPos : (0 : ℝ) < sc.T := by linarith
  set R' := w.A.restrictValue P (ξ.Y (fun o => liftAdd (A o) (X o)) ⊞₂
      (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y).Y X) with hR'
  set R := w.A.restrictValue P (ξ.Y A ⊞₂ (StructuralData.addFamily (StructuralData.stack fun _ : σ => StructuralData.scaledPartitionFamily θ) y).Y X) with hR
  have s1 : dist (i' ⊞₂ (pairedSum ⊞₂ j)) (a' ⊞₂ (baseSum ⊞₂ b)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm pairedSum baseSum]
  have s2 : dist (a' ⊞₂ (baseSum ⊞₂ b)) R' ≤ 60 * o + 61 / sc.T := by rw [dist_comm]; exact r2
  have hDistRR : dist R R' ≤ δ := by rw [dist_comm]; exact hReduceDist
  have hDistRA : dist R (a ⊞₂ (baseSum ⊞₂ b)) ≤ 60 * o + 61 / sc.T := r1
  have hDistAI : dist (a ⊞₂ (baseSum ⊞₂ b)) (i ⊞₂ (pairedSum ⊞₂ j)) ≤ ε + (1 / sc.T + ε) := by
    linarith [dist_comm a i, dist_comm b j]
  rw [he]
  show dist (i' ⊞₂ (pairedSum ⊞₂ j)) (i ⊞₂ (pairedSum ⊞₂ j)) ≤ _
  have k1_2 := dist_triangle (i' ⊞₂ (pairedSum ⊞₂ j)) (a' ⊞₂ (baseSum ⊞₂ b)) (i ⊞₂ (pairedSum ⊞₂ j))
  have k2 := dist_triangle (a' ⊞₂ (baseSum ⊞₂ b)) R' (i ⊞₂ (pairedSum ⊞₂ j))
  have hTriRPrime := dist_triangle R' R (i ⊞₂ (pairedSum ⊞₂ j))
  have hTriR := dist_triangle R (a ⊞₂ (baseSum ⊞₂ b)) (i ⊞₂ (pairedSum ⊞₂ j))
  have hDistRPrimeR : dist R' R ≤ δ := by rw [dist_comm]; exact hDistRR
  have hDistShift : dist (i' ⊞₂ (pairedSum ⊞₂ j)) (i ⊞₂ (pairedSum ⊞₂ j)) ≤
      δ + 4 * ε + (120 * o + 124 / sc.T) := by
    have : (120 : ℝ) * o + 124 / sc.T = (60 * o + 61 / sc.T) + (60 * o + 61 / sc.T) + 2 / sc.T := by ring
    have hTwoDivTEq : (2 : ℝ) / sc.T = 1 / sc.T + 1 / sc.T := by ring
    linarith
  linarith

end ZetaTheory.Full2.AdaptedRange
