/- Reading edition
Combines comparison estimates for equal moduli, numerical error bounds and vanishing on
subsingleton targets to handle approximation when there are no coordinate pairs.
-/

module

public import P.Zeta.R.RegroupingStackedAndGluedFamilies

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.PairedBoxDecomposition

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests


theorem dist_weights_le_of_modulus_eq {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' : ℕ} [NeZero q] [NeZero q'] (hq : q = q')
    {s s' : ℕ → ℝ → ℝ≥0} (hs : s' = s) (J : w.VanishingWeights sc q s) (J' : w.VanishingWeights sc q' s') {W : SampleDomain → ZMod q'}
    (hW : Uniform2 W) : dist (J.toRationalApproximantFamily.toStructuralData.Y fun o => ((W o).val : ZMod q)) (J'.toRationalApproximantFamily.toStructuralData.Y W) ≤ 20 * sc.e := by
  subst hq
  subst hs
  have hX : (fun o => ((W o).val : ZMod q)) = W := funext fun o => ZMod.natCast_zmod_val (W o)
  rw [hX]
  show dist (J.Y W) (J'.Y W) ≤ 20 * sc.e
  refine J.dist_le_of_small_disagreement w J' hW hW ?_
  have : (fun ω => lift2 W ω ≠ lift2 W ω) = fun _ => False := funext fun ω => by simp
  rw [this]
  have hτ := sc.tauPos
  simp [prob]
  positivity

theorem combined_block_error_le (P I : ℕ) (hP : 1 ≤ P) {e t invLogPow : ℝ} (he : 0 ≤ e) (ht : 0 < t) (hEtaLe12 : 54 * e ≤ invLogPow) :
    (4 * e + 22 / t) * (P + I) + Real.sqrt P * (28 * e + 4 / t) + Real.sqrt I * (22 * e + 22 / t) ≤
      (2 * P + I) * (invLogPow + 30 / t) := by
  set p := Real.sqrt (P : ℝ) with hpDef
  set s := Real.sqrt (I : ℝ) with hsDef
  have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg P
  have hI0 : (0 : ℝ) ≤ I := Nat.cast_nonneg I
  have hP1 : (1 : ℝ) ≤ P := by exact_mod_cast hP
  have hp2 : p ^ 2 = P := Real.sq_sqrt hP0
  have hSSq : s ^ 2 = I := Real.sq_sqrt hI0
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hp1 : 1 ≤ p := by rw [hpDef]; exact Real.one_le_sqrt.mpr hP1
  have hpP : p ≤ P := by nlinarith
  have hSLeI : s ≤ I := by
    rcases Nat.eq_zero_or_pos I with h | h
    · subst h; simp [hsDef]
    · have : (1 : ℝ) ≤ I := by exact_mod_cast h
      have : 1 ≤ s := by rw [hsDef]; exact Real.one_le_sqrt.mpr this
      nlinarith
  have hLinearSBound : 22 * s ≤ 8 * I + 34 := by nlinarith [sq_nonneg (s - 11 / 8)]
  set u := 1 / t with hu
  have hu0 : 0 < u := by positivity
  have h22Div : 22 / t = 22 * u := by rw [hu]; ring
  have h4 : 4 / t = 4 * u := by rw [hu]; ring
  have h30Div : 30 / t = 30 * u := by rw [hu]; ring
  rw [h22Div, h4, h30Div]
  have k1_2 : p * (28 * e + 4 * u) ≤ P * (28 * e + 4 * u) := mul_le_mul_of_nonneg_right hpP (by positivity)
  have k2 : s * (22 * e) ≤ I * (22 * e) := mul_le_mul_of_nonneg_right hSLeI (by positivity)
  have hLower8 : (22 * s) * u ≤ (8 * I + 34) * u := mul_le_mul_of_nonneg_right hLinearSBound hu0.le
  have h34Le : 34 * u ≤ 34 * P * u := by nlinarith
  have hMulLe : (2 * P + I) * (54 * e) ≤ (2 * P + I) * invLogPow := mul_le_mul_of_nonneg_left hEtaLe12 (by positivity)
  have hEPNonneg : 0 ≤ e * P := by positivity
  have hEINonneg : 0 ≤ e * I := by positivity
  nlinarith

theorem sqrt_weighted_sq_add_le {P I A C : ℝ} (hP : 0 ≤ P) (hI : 0 ≤ I) (hA : 0 ≤ A) (hC : 0 ≤ C) :
    Real.sqrt (P * A ^ 2 + I * C ^ 2) ≤ Real.sqrt P * A + Real.sqrt I * C := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h1 := Real.sq_sqrt hP
  have h2 := Real.sq_sqrt hI
  have h3 : 0 ≤ Real.sqrt P * A * (Real.sqrt I * C) := by positivity
  have : (Real.sqrt P * A + Real.sqrt I * C) ^ 2 =
      Real.sqrt P ^ 2 * A ^ 2 + Real.sqrt I ^ 2 * C ^ 2 + 2 * (Real.sqrt P * A * (Real.sqrt I * C)) := by ring
  rw [this, h1, h2]
  linarith

theorem error_mul_le_lowDigitSum_one {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) (he : sc.e ≤ (sc.T ^ 1)⁻¹) : 54 * sc.e ≤ PrimePowerApproximation.lowDigitSum sc 1 := by
  have hTLower : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTLower
  have h4 : (2916 : ℝ) ≤ 10 ^ 4 := by norm_num
  have hTenPowLe : (10 : ℝ) ^ 4 ≤ 10 ^ 5000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have h2916LeT : (2916 : ℝ) ≤ sc.T := le_trans (le_trans h4 hTenPowLe) hTLower
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) h2916LeT
  unfold PrimePowerApproximation.lowDigitSum
  rw [pow_one] at he
  have hsq : (54 : ℝ) ≤ Real.sqrt sc.T := by
    rw [Real.le_sqrt (by norm_num) hTPos.le]
    calc (54 : ℝ) ^ 2 = 2916 := by norm_num
      _ ≤ sc.T := h2916LeT
  have h23 : Real.sqrt sc.T ≤ sc.T ^ (2 / 3 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hmul : sc.T ^ (-((1 / 3 : ℝ) ^ 1)) * sc.T = sc.T ^ (2 / 3 : ℝ) := by
    have := Real.rpow_add hTPos (-((1 / 3 : ℝ) ^ 1)) 1
    rw [Real.rpow_one] at this
    rw [← this]; norm_num
  have hpos : 0 < sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := Real.rpow_pos_of_pos hTPos _
  have h1 : 54 * sc.e ≤ 54 * sc.T⁻¹ := by linarith
  have h2 : 54 * sc.T⁻¹ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 1)) := by
    rw [← div_eq_mul_inv, div_le_iff₀ hTPos, hmul]; linarith
  linarith


theorem ext_of_y_eq {w : ZeroEstimates.Setup2} {Γ : Type} [Fintype Γ] {y y' : StructuralData w Γ} (h : y.Y = y'.Y) : y = y' := by
  cases y; cases y'; cases h; rfl

theorem eq_zero_of_fixed_subsingleton {w : ZeroEstimates.Setup2} {Γ : Type} [Subsingleton Γ] {Z : SampleDomain → Γ} {y : w.A.M.F}
    (hf : Invariant2 Z y) (hm : y.mean2 = 0) : y = 0 := by
  have hinv : GloballyFixed y := fun g => hf g (funext fun _ => Subsingleton.elim _ _)
  have hN : InFixedPolar y := polar_of_firstMoment_eq_zero hm
  have h1 : pairing2 y y ≤ 0 := hN y hinv
  rw [inner_self] at h1
  have h2 : norm2 y = 0 := by nlinarith [normOf_nonneg y]
  exact normOf_eq_zero.mp h2

theorem glued_approximation_of_isEmpty_pairs {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Pl] [DecidableEq Pl] [Fintype Rest] [IsEmpty Pl] (e : PairDecomposition Pl Rest σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a Q) (hT : PrimePowerApproximation.isAdmissible2 sc)
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν) (hk : 3 ≤ k) (wi : ℤ)
    (hCoeffBound15 : ∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) (t : ℝ≥0) (ht : 1 ≤ t) (R : ℕ)
    (hR : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R)
    {st st' : σ → ℕ → ℝ → ℝ≥0} (hst : ∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i)))
    (coordMap8 : ∀ α, w.VanishingWeights sc (Q α) (st α)) (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α))
    (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ) (he : 54 * sc.e ≤ PrimePowerApproximation.lowDigitSum sc 1) :
    ControlledApprox (comap2 (e.ex a wi) (e.ex_balanced ha wi)
             (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
               comap2 (e.shearMatrix (ν v)) (e.shear_matrix_balanced (ν v)) (StructuralData.stack fun α => (coordMap8 α).toRationalApproximantFamily.toStructuralData)))
        (gluedFamily e ha (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (PrimePowerApproximation.lowDigitSum sc 1 + 30 / t)) := by
  classical
  set gradedFam : ∀ α, StructuralData w (ZMod (Q α)) := fun α => (coordMap8 α).toRationalApproximantFamily.toStructuralData with hJSpec3
  have hCardPlZero : Fintype.card Pl = 0 := Fintype.card_eq_zero
  have hσ : Fintype.card σ = Fintype.card Rest := by
    rw [← Fintype.card_congr e]; simp [Fintype.card_sum]
  have hFixBox : ∀ v : ℤ, ∀ X : Box Q, e.shearMatrix v X = X := by
    intro v X; funext α
    exact e.shear_matrix_of_not_upper v X α (fun ⟨π, _⟩ => isEmptyElim π)
  have hz : (fun v => comap2 (e.shearMatrix (ν v)) (e.shear_matrix_balanced (ν v)) (StructuralData.stack gradedFam)) = fun _ => StructuralData.stack gradedFam := by
    funext v
    apply ext_of_y_eq
    funext X
    show (StructuralData.stack gradedFam).Y (fun o => e.shearMatrix (ν v) (X o)) = (StructuralData.stack gradedFam).Y X
    simp only [hFixBox]
  rw [hz]
  intro X' hX'
  have hSqrtCardMulZero : Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) = 0 := by simp
  rw [hSqrtCardMulZero, zero_add]
  rcases Nat.eq_zero_or_pos (Fintype.card Rest) with hI | hI
  ·
    have hCardSigmaZero : Fintype.card σ = 0 := by rw [hσ, hI]
    have : IsEmpty σ := Fintype.card_eq_zero_iff.mp hCardSigmaZero
    have hFixed := eq_zero_of_fixed_subsingleton (Z := X')
      ((comap2 (e.ex a wi) (e.ex_balanced ha wi) (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => StructuralData.stack gradedFam)).fix X' hX')
      ((comap2 (e.ex a wi) (e.ex_balanced ha wi) (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => StructuralData.stack gradedFam)).mean X' hX')
    have hz2 := eq_zero_of_fixed_subsingleton (Z := X')
      ((gluedFamily e ha (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)).fix X' hX')
      ((gluedFamily e ha (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)).mean X' hX')
    rw [hFixed, hz2, dist_self, hCardSigmaZero]; simp
  · have hKPos : 0 < k := by omega
    have hTPosNN : (0 : ℝ≥0) < t := lt_of_lt_of_le zero_lt_one ht
    have hTPos2 : (0 : ℝ) < t := by exact_mod_cast hTPosNN
    have hG : 0 ≤ sc.G := le_trans (by linarith [sc.hundred_le_T]) sc.threshold_le_half
    have hCardMulLe : (Fintype.card σ : ℝ) * ((t : ℝ) * sc.G + 2) ≤ R := by
      refine le_trans ?_ hR
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      nlinarith
    have hStackBound : HasUniformBoundedApproximation (StructuralData.stack gradedFam) (R / t) (Fintype.card σ * sc.e) :=
      BalancedStackShift.balanced_comap_stack_filtered_shift           coordMap8 (⇑(Equiv.refl (Box Q))) (TransferCertificate.uniform_fibers_equiv _) hTPosNN hCardMulLe
    have hPairValid : admissiblePoint ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
      refine ⟨?_, fun v => ?_⟩
      · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
      · have := hCoeffBound15 v
        intro h
        apply this
        simp only at h
        linarith
    have hX : Uniform2 (fun o => e.ex a wi (X' o)) := nondegenerate_comp_balanced (e.ex_balanced ha wi) X' hX'
    have h1 := averaged_const_close          hν hPairValid hKPos hTPosNN (StructuralData.stack gradedFam) hStackBound _ hX
    have h2 : dist ((StructuralData.stack gradedFam).Y fun o => e.ex a wi (X' o))
        ((gluedFamily e ha (fun α   => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)).Y X') ≤
        20 * sc.e * Real.sqrt   (Fintype.card Rest) := by
      rw [stack_Y_eq_block_stack_Y e gradedFam _ hX, gluedFamily_Y_eq_block_stack_Y e ha _ _ X' hX']
      have hNondegX : Uniform2 fun o => splitScaledBlocks e a Q (X' o) :=
        nondegenerate_comp_balanced                 (TransferCertificate.uniform_fibers_equiv (scaledBoxBlockEquiv e a Q)) X' hX'
      have hU : Uniform2 fun o => splitBox e Q (e.ex a wi (X' o)) :=
        nondegenerate_comp_balanced                 (TransferCertificate.uniform_fibers_equiv (boxBlockEquiv e Q)) _ hX
      obtain ⟨hCoordNondegenerate, hNondegPart⟩ := nondegenerate_family_iff.mp hNondegX
      obtain ⟨hUc, -⟩ := nondegenerate_family_iff.mp hU
      set liftFamily := gluedBlockFamilies e ha (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData) with hFApplied
      have hx : ∀ β, Invariant2 (fun o => splitScaledBlocks e a Q (X' o) β)
          ((blockFamilies e gradedFam β).Y fun o => splitBox e Q (e.ex a wi (X' o)) β) ∧
          ((blockFamilies e gradedFam β).Y fun o => splitBox e Q (e.ex a wi (X' o)) β).mean2 = 0 := by
        rintro (π | i)
        · exact isEmptyElim π
        · refine ⟨((blockFamilies e gradedFam (.inr i)).fix _ (hUc _)).mono fun ω ω' h => ?_, (blockFamilies e gradedFam (.inr i)).mean _ (hUc _)⟩
          show splitBox e Q (e.ex a wi (X' ω)) (.inr i) = splitBox e Q (e.ex a wi (X' ω')) (.inr i)
          have h' : splitScaledBlocks e a Q (X' ω) (.inr i) = splitScaledBlocks e a Q (X' ω') (.inr i) := h
          rw [split_ex_rest, split_ex_rest, h']
      have hx' : ∀ β, Invariant2 (fun o => splitScaledBlocks e a Q (X' o) β) ((liftFamily β).Y fun o => splitScaledBlocks e a Q (X' o) β) ∧
          ((liftFamily β).Y fun o => splitScaledBlocks e a Q (X' o) β).mean2 = 0 :=
        fun β => ⟨(liftFamily β).fix _ (hCoordNondegenerate β), (liftFamily β).mean _ (hCoordNondegenerate β)⟩
      obtain ⟨hd, -, -⟩ := ZeroEstimates.independent_boxSum_identities w.A hNondegPart hx hx'
      have hDistLifts : ∀ β, dist ((blockFamilies e gradedFam β).Y fun o => splitBox e Q (e.ex a wi (X' o)) β)
          ((liftFamily β).Y fun o => splitScaledBlocks e a Q (X' o) β) ^ 2 ≤ (20 * sc.e) ^ 2 := by
        rintro (π | i)
        · exact isEmptyElim π
        · have hq : Q (e (Sum.inr i)) = e.scaledModuli a Q (e (Sum.inr i)) := by
            simp [PairDecomposition.scaledModuli]
          have hW : Uniform2 fun o => (splitScaledBlocks e a Q (X' o) (.inr i) : ZMod (e.scaledModuli a Q (e (Sum.inr i)))) := hCoordNondegenerate (.inr i)
          have hApprox := dist_weights_le_of_modulus_eq hq (hst i) (coordMap8 (e (Sum.inr i))) (J' (e (Sum.inr i))) hW
          have hLiftEq : (fun o => splitBox e Q (e.ex a wi (X' o)) (.inr i)) =
              fun o => (((splitScaledBlocks e a Q (X' o) (.inr i) : ZMod (e.scaledModuli a Q (e (Sum.inr i))))).val :
                ZMod (Q (e (Sum.inr i)))) := funext fun o => split_ex_rest e Q a wi (X' o) i
          have h0 := dist_nonneg (x := (blockFamilies e gradedFam (.inr i)).Y fun o => splitBox e Q (e.ex a wi (X' o)) (.inr i))
            (y := (liftFamily (.inr i)).Y fun o => splitScaledBlocks e a Q (X' o) (.inr i))
          have hle : dist ((blockFamilies e gradedFam (.inr i)).Y fun o => splitBox e Q (e.ex a wi (X' o)) (.inr i))
              ((liftFamily (.inr i)).Y fun o => splitScaledBlocks e a Q (X' o) (.inr i)) ≤ 20 * sc.e := by
            show dist ((coordMap8 (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.Y fun o => splitBox e Q (e.ex a wi (X' o)) (.inr i))
              ((J' (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.Y fun o => splitScaledBlocks e a Q (X' o) (.inr i)) ≤ 20 * sc.e
            rw [hLiftEq]
            exact hApprox
          exact pow_le_pow_left₀ h0 hle 2
      have hsum : dist ((StructuralData.stack (blockFamilies e gradedFam)).Y fun o => splitBox e Q (e.ex a wi (X' o)))
          ((StructuralData.stack liftFamily).Y fun o => splitScaledBlocks e a Q (X' o)) ^ 2 ≤ Fintype.card Rest * (20 * sc.e) ^ 2 := by
        calc _ = _ := hd
          _ ≤ ∑ _β : Pl ⊕ Rest, (20 * sc.e) ^ 2 := Finset.sum_le_sum fun β _ => hDistLifts β
          _ = _ := by simp [Fintype.card_sum]
      have hnn : 0 ≤ 20 * sc.e * Real.sqrt (Fintype.card Rest) := by
        have := sc.tPowInvPos; positivity
      rw [← Real.sqrt_sq dist_nonneg (x := _), show 20 * sc.e * Real.sqrt (Fintype.card Rest) =
        Real.sqrt (Fintype.card Rest * (20 * sc.e) ^ 2) by
          rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by have := sc.tPowInvPos; positivity)]; ring]
      exact Real.sqrt_le_sqrt hsum
    have hn1 : (1 : ℝ) ≤ Fintype.card Rest := by exact_mod_cast hI
    have hsn : Real.sqrt (Fintype.card Rest) ≤ Fintype.card Rest := by
      have h0 := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card Rest))
      have hOneLeSqrt : 1 ≤ Real.sqrt (Fintype.card Rest) := Real.one_le_sqrt.mpr hn1
      nlinarith
    have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
    calc dist _ _ ≤ dist ((averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun _ => StructuralData.stack gradedFam).Y fun o => e.ex a wi (X' o))
            ((StructuralData.stack gradedFam).Y fun o => e.ex a wi (X' o)) +
          dist ((StructuralData.stack gradedFam).Y fun o => e.ex a wi (X' o))
            ((gluedFamily e ha (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData)).Y X') :=
          dist_triangle _ _ _
      _ ≤ (2 * (Fintype.card σ * sc.e) + 22 / t) + 20 * sc.e * Real.sqrt (Fintype.card Rest) := add_le_add h1 h2
      _ ≤ Fintype.card σ * (PrimePowerApproximation.lowDigitSum sc 1 + 30 / t) := by
        rw [hσ]
        set n : ℝ := (Fintype.card Rest : ℝ)
        have k1_2 : 20 * sc.e * Real.sqrt n ≤ 20 * sc.e * n := mul_le_mul_of_nonneg_left hsn (by positivity)
        have k2 : n * (54 * sc.e) ≤ n * PrimePowerApproximation.lowDigitSum sc 1 := mul_le_mul_of_nonneg_left he (by positivity)
        have hLower8 : 22 / (t : ℝ) ≤ n * (30 / t) := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right hTPos2]; nlinarith
        nlinarith [mul_nonneg he0 (by positivity : (0 : ℝ) ≤ n)]


end ZetaTheory.PairedBoxDecomposition
