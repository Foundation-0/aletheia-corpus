/- Reading edition
Compares approximants at moduli q and q′ when the larger modulus is at least q′T⁴. Covers
both additive lifting and a mixed-radix digit decomposition, with the distance bounded by
the level-two scale.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.G.GradedFamilyChartAveraging
public import P.Zeta.P.PartitionElementBracketCalculus
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.F.FlatSubconeBoxSumCalculus
public import P.ZeroEstimates.B.BinaryEntropySquareRootEstimates
public import P.Auxiliary.U.UniformCoordinateCouplings
public import P.Auxiliary.B.BoxMidpointGramIdentities
public import P.PrimeCoordinates.R.RenamingGroupStabilizerProjections
public import P.PrimeCoordinates.S.ScaleBudgetsAndStabilizerApproximation
public import P.Zeta.T.ThreeTermDistanceComparison

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ThreeTermComparison2

variable {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q Q : ℕ} [NeZero q] [NeZero Q] {a b : ℕ → ℝ → ℝ≥0}

theorem dist_coarsen_modulus_le {q' : ℕ} [NeZero q'] (hq : (q' : ℝ) * sc.T ^ 4 ≤ q) (hQ : (q : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc) (_J : w.VanishingWeights sc Q a) {ζ : CellStableFamily w sc q a} {ζ' : CellStableFamily w sc q' a}
    (hζ : CellApproximationBounds ζ) (hζ' : CellApproximationBounds ζ') {Z : SampleDomain → ZMod q} {X' : SampleDomain → ZMod q'}
    (hIndep : Uniform2 fun o => (Z o, X' o)) :
    dist (ζ.Y (fun o => Z o + ((X' o).val : ZMod q)) ⊞₂ partitionValue w.A.toEquivariantModel Z)
      (ζ'.Y X' ⊞₂ partitionValue w.A.toEquivariantModel Z) ≤ lowDigitSum sc 2 := by
  classical
  obtain ⟨hHundredLeT, he, hLogAux7⟩ := scale_conditions_of_valid hT hLogQBound4
  set W := w.A.toEquivariantModel with hW
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hT4Ge : (1 : ℝ) ≤ sc.T ^ 4 := one_le_pow₀ hOneLeT5
  have hTLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
  have hqPrimePos : (0 : ℝ) < q' := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q')
  have hQPos : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hQPrimeRealLeQ : (q' : ℝ) ≤ q := by nlinarith
  have hqPrimeLeNat : q' ≤ q := by exact_mod_cast hQPrimeRealLeQ
  have hQLeCapitalQ : (q : ℝ) ≤ Q := by nlinarith
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q := le_trans (by nlinarith) hQ
  have hLogQLeLogCapitalQ : Real.log q ≤ Real.log Q := Real.log_le_log hQPos hQLeCapitalQ
  have hLogCardProdLe : Real.log (Fintype.card (ZMod Q × ZMod q)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne q)]
    linarith
  set c : SampleDomain → ZMod q × ZMod q' := pair2 Z X' with hcEq8
  have hcU : Uniform2 c := hIndep
  have hZNondegenerate : Uniform2 Z := Locality.nondegenerate_fst_of_pair hcU
  have hZIndepXPrime : Indep Z X' := ((nondegenerate_pair_iff).1 hcU).2.2
  obtain ⟨B, hB, hBc⟩ := exists_nondegenerate_indep (ZMod Q) hcU.1
  set X : SampleDomain → ZMod q := fun o => Z o + ((X' o).val : ZMod q) with hXDef2
  have hNondegIff : determinedBy X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have hXNondeg8 : Uniform2 X :=
    (Indep.shearMatrix hZNondegenerate hZIndepXPrime fun x : ZMod q' => Equiv.addRight ((x.val : ℕ) : ZMod q)).1
  have hNegSteps := Indep.shearMatrix hB hBc fun y : ZMod q × ZMod q' => Equiv.addRight ((y.1.val : ℕ) : ZMod Q)
  set B' : SampleDomain → ZMod Q := fun o => B o + ((Z o).val : ZMod Q) with hBPrimeDef4
  have hNondegBPrime : Uniform2 B' := hNegSteps.1
  have hBPrime : Indep B' c := hNegSteps.2
  have hShearB := Indep.shearMatrix hB hBc fun y : ZMod q × ZMod q' =>
    Equiv.addRight (((y.1.val : ℕ) : ZMod Q) + ((y.2.val : ℕ) : ZMod Q) -
      (((y.1 + ((y.2.val : ℕ) : ZMod q)).val : ℕ) : ZMod Q))
  set B₁ : SampleDomain → ZMod Q := fun o => B o + (((Z o).val : ZMod Q) + ((X' o).val : ZMod Q) - ((X o).val : ZMod Q))
    with hB1Def
  have hNondegBOne : Uniform2 B₁ := hShearB.1
  have hIndepBOneC : Indep B₁ c := hShearB.2
  have hU : shift2 B₁ (lift2 X) = shift2 B' (lift2 X') := by
    funext o
    simp only [shift2, lift2, B₁, B', Int.cast_natCast]
    ring
  have hBOneIndepZ : Indep B₁ Z := Indep.mono hIndepBOneC (Locality.factors_through_self _) (Locality.fst_factors_through_pair Z X')
  have hBPrimeIndepZ : Indep B' Z := Indep.mono hBPrime (Locality.factors_through_self _) (Locality.fst_factors_through_pair Z X')
  have hPairPart := (partitionElement_pair_of_indep (W := W) hBOneIndepZ).1
  have hIndepAux := (partitionElement_pair_of_indep (W := W) hBPrimeIndepZ).1
  have sY := Indep.shearMatrix hNondegBOne hBOneIndepZ fun z : ZMod q => Equiv.addRight ((z.val : ℕ) : ZMod Q)
  set Y₁ : SampleDomain → ZMod Q × ZMod q := pair2 (fun o => B₁ o + ((Z o).val : ZMod Q)) Z with hYSpec2
  have hNondegYOne : Uniform2 Y₁ := (nondegenerate_pair_iff).2 ⟨sY.1, hZNondegenerate, sY.2⟩
  have hBPrimeZNondegenerate : Uniform2 (pair2 B' Z) := (nondegenerate_pair_iff).2 ⟨hNondegBPrime, hZNondegenerate, hBPrimeIndepZ⟩
  have hPartitionYOneEq : partitionValue W (pair2 B₁ Z) = partitionValue W Y₁ := by
    apply partitionElement_eq_of_refines
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Y₁] at h1 h2
      rw [h2] at h1
      show (B₁ ω, Z ω) = (B₁ ω', Z ω')
      rw [add_right_cancel h1, h2]
    · intro ω ω' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only at h1 h2
      show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B₁ ω' + ((Z ω').val : ZMod Q), Z ω')
      rw [h1, h2]
  set A : Finset (ZMod q) := Finset.univ.filter (fun z : ZMod q => q - q' ≤ z.val) with hA
  have hCardALeQPrime : A.card ≤ q' := by
    have := Finset.card_le_card_of_injOn (s := A) (t := Finset.range q') (fun z : ZMod q => z.val - (q - q'))
      (by
        intro z hz
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        simp only [Finset.mem_coe, Finset.mem_range]
        have := ZMod.val_lt z
        omega)
      (by
        intro z hz z' hz' h
        simp only [A, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hz hz'
        apply ZMod.val_injective
        simp only at h
        omega)
    simpa using this
  have hMismatchMemA : ∀ ω, Y₁ ω ≠ pair2 B' Z ω → Z ω ∈ A := by
    intro ω hMismatch
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    by_contra hlt
    rw [not_le] at hlt
    apply hMismatch
    have hXPrimeValLt : (X' ω).val < q' := ZMod.val_lt _
    have hsum : (Z ω).val + (X' ω).val < q := by omega
    have hValEq30 : (X ω).val = (Z ω).val + (X' ω).val := by
      simp only [X]
      rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_lt_of_le hXPrimeValLt hqPrimeLeNat),
        Nat.mod_eq_of_lt hsum]
    show (B₁ ω + ((Z ω).val : ZMod Q), Z ω) = (B' ω, Z ω)
    refine Prod.ext ?_ rfl
    show B₁ ω + ((Z ω).val : ZMod Q) = B' ω
    simp only [B₁, B', hValEq30, Nat.cast_add]
    ring
  have hpr : prob (fun ω => Y₁ ω ≠ pair2 B' Z ω) ≤ (sc.T ^ 4)⁻¹ := by
    have h4 : (q' : ℝ) ≤ (sc.T ^ 4)⁻¹ * q := by
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      exact hq
    have hCardARealLeQPrime : (A.card : ℝ) ≤ q' := by exact_mod_cast hCardALeQPrime
    calc prob (fun ω => Y₁ ω ≠ pair2 B' Z ω) ≤ prob (fun ω => Z ω ∈ A) := AuxiliaryTheory.GrowthScaleModels.UniformCoordinates.prob_mono hMismatchMemA
      _ ≤ A.card / Fintype.card (ZMod q) := AuxiliaryTheory.GrowthScaleModels.UniformCoordinates.prob_mem_le_card_ratio hZNondegenerate A
      _ ≤ (sc.T ^ 4)⁻¹ := by
        rw [ZMod.card, div_le_iff₀ hQPos]
        linarith
  have hTLeTFourth : sc.T ≤ sc.T ^ 4 := le_self_pow₀ hOneLeT5 (by norm_num)
  have hτ2 : (sc.T ^ 4)⁻¹ ≤ 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hPartitionEstimate := partition_dist_le_of_disagreement W hNondegYOne.1 hBPrimeZNondegenerate.1 hpr hτ2 hLogCardProdLe
  have hEntropyErrorLe2 : entropyScale (sc.T ^ 4)⁻¹ sc.T ≤ 3 * sc.T⁻¹ := by
    apply entropy_error_le (by positivity) (by positivity) hτ2
    · rw [inv_pow]
      have := inv_pos.2 (pow_pos hTPos4 4)
      linarith
    · apply mul_le_sqrt_of_sq_le_one (by positivity) hTPos4.le
      rw [inv_mul_le_iff₀ (by positivity), mul_one]
      exact pow_le_pow_right₀ hOneLeT5 (by norm_num)
  have hPartitionDistLe : dist (partitionValue W B₁ ⊞₂ partitionValue W Z) (partitionValue W B' ⊞₂ partitionValue W Z) ≤ 6 / sc.T := by
    rw [← hPairPart, ← hIndepAux, hPartitionYOneEq]
    calc _ ≤ 2 * entropyScale (sc.T ^ 4)⁻¹ sc.T := hPartitionEstimate
      _ ≤ 2 * (3 * sc.T⁻¹) := by linarith
      _ = 6 / sc.T := by ring
  exact (dist_box_partition_element_le hHundredLeT he hLogAux7 hQ hQ' hLogCardProdLe _J hζ hζ' hcU hXNondeg8 hNondegIff hNondegBOne hIndepBOneC hNondegBPrime hBPrime hU hPartitionDistLe).trans
    (partition_error_le_neg_rpow sc.T hT.1 le_rfl)

theorem dist_mixed_radix_lift_le {q' r : ℕ} [NeZero q'] [NeZero r] [NeZero (q' * r)]
    (hq : (q' : ℝ) * sc.T ^ 4 ≤ q' * r) (hQ : ((q' * r : ℕ) : ℝ) * sc.T ^ 10 ≤ Q)
    (hLogQBound4 : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ)) (hT : isAdmissible2 sc) (_J : w.VanishingWeights sc Q a) {ζ : CellStableFamily w sc (q' * r) a}
    {ζ' : CellStableFamily w sc q' a} (hζ : CellApproximationBounds ζ) (hζ' : CellApproximationBounds ζ') {V : SampleDomain → ZMod r} {D : SampleDomain → ZMod q'}
    (hNondegVD : Uniform2 fun o => (V o, D o)) :
    dist (ζ.Y (fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r))) ⊞₂ partitionValue w.A.toEquivariantModel V)
      (ζ'.Y D ⊞₂ partitionValue w.A.toEquivariantModel V) ≤ lowDigitSum sc 2 := by
  classical
  obtain ⟨hHundredLeT, he, hLogAux7⟩ := scale_conditions_of_valid hT hLogQBound4
  set W := w.A.toEquivariantModel with hW
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hTLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT5
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne r)
  have hOneLeQPrime : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q')
  have hCastQPrimeMulR : ((q' * r : ℕ) : ℝ) = (q' : ℝ) * r := by push_cast; ring
  rw [hCastQPrimeMulR] at hQ
  have hqPrimeLeMul : (q' : ℝ) ≤ q' * r := le_mul_of_one_le_right (by linarith) hr1
  have hRLeQPrimeMulR : (r : ℝ) ≤ q' * r := le_mul_of_one_le_left (by linarith) hOneLeQPrime
  have hQ' : (q' : ℝ) * sc.T ^ 10 ≤ Q :=
    le_trans (mul_le_mul_of_nonneg_right hqPrimeLeMul (by positivity)) hQ
  have hRLeQ : (r : ℝ) ≤ Q := le_trans (hRLeQPrimeMulR.trans (le_mul_of_one_le_right (by positivity) hTLeTPowTen)) hQ
  have hLogCardProdLeT : Real.log (Fintype.card (ZMod Q × ZMod r)) ≤ sc.T := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
      Real.log_mul (by exact_mod_cast NeZero.ne Q) (by exact_mod_cast NeZero.ne r)]
    have := Real.log_le_log (by linarith) hRLeQ
    linarith
  rw [← hCastQPrimeMulR] at hQ
  set c : SampleDomain → ZMod r × ZMod q' := pair2 V D with hcEq8
  have hcU : Uniform2 c := hNondegVD
  have hV : Uniform2 V := Locality.nondegenerate_fst_of_pair hcU
  obtain ⟨B, hB, hBc⟩ := exists_nondegenerate_indep (ZMod Q) hcU.1
  have hlt : ∀ (v : ZMod r) (d : ZMod q'), q' * v.val + d.val < q' * r := by
    intro v d
    have h1 := ZMod.val_lt d
    have h2 : v.val + 1 ≤ r := ZMod.val_lt v
    calc q' * v.val + d.val < q' * v.val + q' := by omega
      _ = q' * (v.val + 1) := by ring
      _ ≤ q' * r := Nat.mul_le_mul_left _ h2
  set f : ZMod r × ZMod q' → ZMod (q' * r) := fun y => ((q' * y.1.val + y.2.val : ℕ) : ZMod (q' * r))
    with hf
  have hFVal : ∀ y, (f y).val = q' * y.1.val + y.2.val := fun y => by
    simp only [f]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (hlt y.1 y.2)]
  have hfinj : Function.Injective f := by
    intro y y' h
    have hQPrimePos : 0 < q' := Nat.pos_of_ne_zero (NeZero.ne q')
    have e : q' * y.1.val + y.2.val = q' * y'.1.val + y'.2.val := (hFVal y).symm.trans (h ▸ hFVal y')
    have hSndValEq : y.2.val = y'.2.val := by
      have e' : y.1.val * q' + y.2.val = y'.1.val * q' + y'.2.val := by rw [mul_comm _ q', mul_comm _ q']; exact e
      have := congrArg (· % q') e'
      rwa [Nat.mul_add_mod_of_lt (ZMod.val_lt _), Nat.mul_add_mod_of_lt (ZMod.val_lt _)] at this
    have hFstValEq : y.1.val = y'.1.val := by
      have := congrArg (· / q') e
      rwa [Nat.mul_add_div hQPrimePos, Nat.mul_add_div hQPrimePos, Nat.div_eq_of_lt (ZMod.val_lt _),
        Nat.div_eq_of_lt (ZMod.val_lt _), add_zero, add_zero] at this
    exact Prod.ext (ZMod.val_injective _ hFstValEq) (ZMod.val_injective _ hSndValEq)
  have hfbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2 ⟨hfinj, by simp [ZMod.card, mul_comm]⟩
  set X : SampleDomain → ZMod (q' * r) := fun o => ((q' * (V o).val + (D o).val : ℕ) : ZMod (q' * r)) with hXDef2
  have hXNondeg8 : Uniform2 X := Locality.nondegenerate_comp_equiv hcU (Equiv.ofBijective f hfbij)
  have hValEq30 : ∀ o, (X o).val = q' * (V o).val + (D o).val := fun o => hFVal (V o, D o)
  have hNondegIff : determinedBy X c := by
    intro ω ω' h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [c] at h1 h2
    simp only [X, h1, h2]
  have hNegSteps := Indep.shearMatrix hB hBc fun y : ZMod r × ZMod q' => Equiv.addRight ((q' * y.1.val : ℕ) : ZMod Q)
  set B' : SampleDomain → ZMod Q := fun o => B o + ((q' * (V o).val : ℕ) : ZMod Q) with hBPrimeDef4
  have hNondegBPrime : Uniform2 B' := hNegSteps.1
  have hBPrime : Indep B' c := hNegSteps.2
  have hU : shift2 B (lift2 X) = shift2 B' (lift2 D) := by
    funext o
    show B o + (((X o).val : ℤ) : ZMod Q) = (B o + ((q' * (V o).val : ℕ) : ZMod Q)) + (((D o).val : ℤ) : ZMod Q)
    rw [hValEq30 o]
    push_cast
    ring
  have hBIndepV : Indep B V := Indep.mono hBc (Locality.factors_through_self _) (Locality.fst_factors_through_pair V D)
  have hIndepBPrimeV : Indep B' V := Indep.mono hBPrime (Locality.factors_through_self _) (Locality.fst_factors_through_pair V D)
  have hδ : dist (partitionValue W B ⊞₂ partitionValue W V) (partitionValue W B' ⊞₂ partitionValue W V) ≤ 0 := by
    rw [← (partitionElement_pair_of_indep (W := W) hBIndepV).1, ← (partitionElement_pair_of_indep (W := W) hIndepBPrimeV).1]
    have hcg : partitionValue W (pair2 B V) = partitionValue W (pair2 B' V) := by
      apply partitionElement_eq_of_refines
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only [B'] at h1 h2
        rw [h2] at h1
        show (B ω, V ω) = (B ω', V ω')
        rw [add_right_cancel h1, h2]
      · intro ω ω' h
        have h1 := congrArg Prod.fst h
        have h2 := congrArg Prod.snd h
        simp only at h1 h2
        show (B ω + ((q' * (V ω).val : ℕ) : ZMod Q), V ω) = (B ω' + ((q' * (V ω').val : ℕ) : ZMod Q), V ω')
        rw [h1, h2]
    rw [hcg, dist_self]
  exact (dist_box_partition_element_le hHundredLeT he hLogAux7 hQ hQ' hLogCardProdLeT _J hζ hζ' hcU hXNondeg8 hNondegIff hB hBc hNondegBPrime hBPrime hU hδ).trans
    (partition_error_le_neg_rpow sc.T hT.1 (by positivity))

end ZetaTheory.PrimePowerApproximation
