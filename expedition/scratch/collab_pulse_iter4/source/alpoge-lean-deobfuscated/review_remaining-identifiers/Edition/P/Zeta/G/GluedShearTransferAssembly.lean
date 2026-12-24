/- Reading edition
Combines shear, stacking and saturated-lift identities for marked model monodromy families
to prove an existence bound on glued transfer families, with errors controlled by √|Pl|
and |σ|.
-/

module

public import P.Zeta.B.BalancedProjectionsAndPrimeTests
public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.A.ApproximationWithoutPairedCoordinates

@[expose] public section

open scoped NNReal

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.GluedShearTransfer

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.WeightedStepFiberCompatibility.PairedProjectionTests
open ZetaTheory.PairedBoxDecomposition

private theorem saturated_lift_Y_congr {w : ZeroEstimates.Setup2} {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] {k : ℕ} {ν : Fin k → ℤ}
    (hν : Function.Injective ν) (pt : ℤ × ℤ) (t : ℝ≥0) (R : ℕ) {z : Fin k → StructuralData w Γ} {z' : Fin k → StructuralData w Γ'}
    {X : SampleDomain → Γ} {X' : SampleDomain → Γ'} (h : ∀ v, (z v).Y X = (z' v).Y X') :
    (averagedStructuralData hν pt t R z).Y X = (averagedStructuralData hν pt t R z').Y X' := by
  show averagedFiberValue hν pt t R z X = averagedFiberValue hν pt t R z' X'
  unfold averagedFiberValue truncatedChartData
  simp only [h]

private def zmodEquivUnitFun (q : ℕ) : ZMod q ≃ (Unit → ZMod q) where
  toFun x _ := x
  invFun f := f ()
  left_inv _ := rfl
  right_inv f := funext fun u => by cases u; rfl

private theorem tower_filtered_of_scale_le {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {s : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q s)
    {t : ℝ≥0} (ht : 0 < t) {R : ℕ} (hR : (t : ℝ) * sc.G + 2 ≤ R) : HasUniformBoundedApproximation J.toRationalApproximantFamily.toStructuralData (R / t) sc.e := by
  have h := ZetaTheory.WeightedStepFiberCompatibility.BalancedStackShift.balanced_comap_stack_filtered_shift (σ := Unit) (Q := fun _ => q) (fun _ => J)
    (zmodEquivUnitFun q) (PrimeCoordinates.uniform_fibers_equiv (zmodEquivUnitFun q)) ht (R := R) (by simpa using hR)
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  refine ⟨u, hu, ?_⟩
  have hY : (comap2 (zmodEquivUnitFun q) (PrimeCoordinates.uniform_fibers_equiv (zmodEquivUnitFun q)) (StructuralData.stack fun _ : Unit => J.toRationalApproximantFamily.toStructuralData)).Y X =
      J.toRationalApproximantFamily.toStructuralData.Y X := by
    show coneSum Finset.univ _ = _
    simp [coneSum, Finset.univ_unique, box_zero]
    rfl
  simpa [hY] using hd

private theorem nonempty_of_modulus_eq {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q q' : ℕ} [NeZero q] [NeZero q'] (h : q = q')
    {s : ℕ → ℝ → ℝ≥0} (J : w.VanishingWeights sc q s) : Nonempty (w.VanishingWeights sc q' s) := by
  subst h
  exact ⟨J⟩

private theorem scaled_modulus_rest2 {σ Pl Rest : Type} (e : PairDecomposition Pl Rest σ) (Q : σ → ℕ) (a : ℕ) (i : Rest) :
    e.scaledModuli a Q (e (Sum.inr i)) = Q (e (Sum.inr i)) := by
  simp [PairDecomposition.scaledModuli]


private theorem dist_box_right_le {w : ZeroEstimates.Setup2} (x x' y : w.A.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_box_eq_of_compatible x y x' y

private def gluedShearFamily {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest]
    (e : PairDecomposition Pl Rest σ) {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (Q : σ → ℕ) [∀ α, NeZero (Q α)]
    {st : σ → ℕ → ℝ → ℝ≥0} (coordMap8 : ∀ α, w.VanishingWeights sc (Q α) (st α)) (v : ℤ) : ∀ β, StructuralData w (SignedDigitExpansion e Q β)
  | .inl π => comap2 (e₂.shearMatrix v) (e₂.shear_matrix_balanced v) (StructuralData.stack fun α => (coordMap8 (inj e π α)).toRationalApproximantFamily.toStructuralData)
  | .inr i => (coordMap8 (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData

private theorem shear_stack_eq_block_stack {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype Rest] [DecidableEq Rest] (e : PairDecomposition Pl Rest σ) {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} (Q : σ → ℕ)
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (coordMap8 : ∀ α, w.VanishingWeights sc (Q α) (st α)) (v : ℤ) (X : SampleDomain → Box Q)
    (hX : Uniform2 X) :
    (comap2 (e.shearMatrix v) (e.shear_matrix_balanced v) (StructuralData.stack fun α => (coordMap8 α).toRationalApproximantFamily.toStructuralData)).Y X =
      (StructuralData.stack (gluedShearFamily e Q coordMap8 v)).Y fun o => splitBox e Q (X o) := by
  show (StructuralData.stack fun α => (coordMap8 α).toRationalApproximantFamily.toStructuralData).Y (fun o => e.shearMatrix v (X o)) = _
  rw [stack_Y_eq_block_stack_Y e _ _ (nondegenerate_comp_balanced (e.shear_matrix_balanced v) X hX)]
  show coneSum Finset.univ _ = coneSum Finset.univ _
  congr 1
  funext β
  cases β with
  | inl π =>
    show (StructuralData.stack fun α => (coordMap8 (inj e π α)).toRationalApproximantFamily.toStructuralData).Y _ =
      (StructuralData.stack fun α => (coordMap8 (inj e π α)).toRationalApproximantFamily.toStructuralData).Y _
    congr 1
    funext o
    exact split_shear_pair e Q v (X o) π
  | inr i =>
    show (coordMap8 (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.Y _ = (coordMap8 (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData.Y _
    congr 1
    funext o
    exact split_shear_rest e Q v (X o) i

theorem exists_glued_transfer_bound : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype Rest] (e : PairDecomposition Pl Rest σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] {a : ℕ} [∀ α, NeZero (e.scaledModuli a Q α)] (ha : e.AdmissibleScale a Q), a ≤ 2 →
    PrimePowerApproximation.isAdmissible2 sc → (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) →
    ∀ {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) → ∀ {Hn : ℝ},
    (∀ v, 1 ≤ ν v ∧ (ν v : ℝ) ≤ Hn) → ∀ wi : ℤ, 0 ≤ wi → (wi : ℝ) ≤ Hn →
    (∀ v, (a : ℤ) * (wi - ν v) + 1 ≠ 0) → Real.log Hn ≤ sc.T ^ (1 / 100 : ℝ) →
    (∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) → ∀ t : ℝ≥0, 1 ≤ t →
    ((t : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ → ∀ R : ℕ, (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R →
    ∀ {st st' : σ → ℕ → ℝ → ℝ≥0}, (∀ i, st' (e (Sum.inr i)) = st (e (Sum.inr i))) →
    ∀ (coordMap8 : ∀ α, w.VanishingWeights sc (Q α) (st α)) (J' : ∀ α, w.VanishingWeights sc (e.scaledModuli a Q α) (st' α))
      (hVanishing : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (st' (e.lo π))) (δ₀ : ℝ),
    (∀ π, PrimeInterpolationBound w sc ν a wi t (st (e.up π)) (st (e.lo π)) (st' (e.up π)) (st' (e.lo π)) δ₀) →
    sc.e ≤ (sc.T ^ c)⁻¹ →
      ControlledApprox (comap2 (e.ex a wi) (e.ex_balanced ha wi)
          (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
            comap2 (e.shearMatrix (ν v)) (e.shear_matrix_balanced (ν v)) (StructuralData.stack fun α => (coordMap8 α).toRationalApproximantFamily.toStructuralData)))
        (gluedFamily e ha (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData))
        (Real.sqrt (Fintype.card Pl) * (δ₀ + o₁ sc + 30 / t) + Fintype.card σ * (PrimePowerApproximation.lowDigitSum sc 1 + 30 / t)) := by
  obtain ⟨ch, hch⟩ := ZetaTheory.WeightedStepFiberCompatibility.PairDecomposition.exists_single_plane_expansion_bound (σ := hScale10)
  refine ⟨max ch 1, ?_⟩
  intro w sc σ Pl Rest _ _ _ _ _ e Q _ a _ ha hAAux hT hσ k ν hν hk hKLeT Hn hNuBounds wi hw0 hwH hPoint hH3 hQ t ht hΛ R hR
    st st' hst coordMap8 J' hVanishing δ₀ hDelta22 he
  classical
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hELeInvTPowOne : sc.e ≤ (sc.T ^ 1)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (le_max_right _ _)))
  have hEstT := error_mul_le_lowDigitSum_one hT hELeInvTPowOne
  rcases isEmpty_or_nonempty Pl with hPl | hPl
  · exact glued_approximation_of_isEmpty_pairs e ha hT hν hk wi hPoint t ht R hR hst coordMap8 J' hVanishing δ₀ hEstT
  have hELeInvTPowCh : sc.e ≤ (sc.T ^ ch)⁻¹ :=
    he.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT (le_max_left _ _)))
  have hOneLeTCast : (1 : ℝ) ≤ t := ht
  have hTCastPos : (0 : ℝ) < t := by linarith
  have htp : 0 < t := by exact_mod_cast hTCastPos
  have hTLeG : sc.T ≤ sc.G := sc.threshold_le_half
  have hTGTPowLeLambda : ((t : ℝ) * sc.G * sc.T) ^ ch ≤ sc.ω.Λ := by
    refine le_trans (pow_le_pow_right₀ ?_ (le_max_left ch 1)) hΛ
    have h1 : (1 : ℝ) ≤ (t : ℝ) * sc.G := by nlinarith
    nlinarith
  have hENonneg : 0 ≤ sc.e := sc.tPowInvPos.le
  have hCardSplit : Fintype.card σ = 2 * Fintype.card Pl + Fintype.card Rest := by
    rw [← Fintype.card_congr e]
    simp [Fintype.card_sum, Fintype.card_prod]
    ring
  have hCardSum : Fintype.card (Pl ⊕ Rest) = Fintype.card Pl + Fintype.card Rest := Fintype.card_sum
  have hP1 : 1 ≤ Fintype.card Pl := Fintype.card_pos
  set P := Fintype.card Pl with hPEq
  set I := Fintype.card Rest with hI3
  set n := P + I with hCardRest
  have hn : 0 < n := by omega
  set R' := R / n with hRPrimeDef2
  have hnR : n * R' ≤ R := Nat.mul_div_le R n
  have hxpos : (0 : ℝ) ≤ (t : ℝ) * (2 * sc.G + 1) + 4 := by nlinarith
  have hRPrimeLarge : (t : ℝ) * (2 * sc.G + 1) + 3 < R' := by
    have h1 : R < R / n * n + n := Nat.lt_div_mul_add hn
    have hRLtSuccMulN : (R : ℝ) < ((R' : ℝ) + 1) * n := by
      have : (R : ℝ) < ((R / n * n + n : ℕ) : ℝ) := by exact_mod_cast h1
      simpa [hRPrimeDef2, add_mul] using this
    have h2 : (n : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R := by
      have hNLeCardSigma : (n : ℝ) ≤ Fintype.card σ := by
        rw [hCardSplit]; push_cast; simp only [hCardRest]; push_cast; linarith [(Nat.cast_nonneg P : (0:ℝ) ≤ P)]
      exact le_trans (mul_le_mul_of_nonneg_right hNLeCardSigma hxpos) hR
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    nlinarith
  intro X' hX'
  set boxFamily : SampleDomain → Box Q := fun o => e.ex a wi (X' o) with hBoxDef
  have hXe : Uniform2 boxFamily := nondegenerate_comp_balanced (e.ex_balanced ha wi) X' hX'
  set Z : SampleDomain → ∀ β, SignedDigitExpansion e Q β := fun o => splitBox e Q (boxFamily o) with hZDef
  have hZNondeg2 : Uniform2 Z := nondegenerate_comp_balanced (PrimeCoordinates.uniform_fibers_equiv (boxBlockEquiv e Q)) boxFamily hXe
  set W : SampleDomain → ∀ β, scaledBlock e a Q β := fun o => splitScaledBlocks e a Q (X' o) with hCast2
  have hW : Uniform2 W := nondegenerate_comp_balanced (PrimeCoordinates.uniform_fibers_equiv (scaledBoxBlockEquiv e a Q)) X' hX'
  have hWFamilyNondeg := nondegenerate_family_iff.mp (show Uniform2 fun ω β => (fun β ω => W ω β) β ω from hW)
  have hZFamilyNondeg := nondegenerate_family_iff.mp (show Uniform2 fun ω β => (fun β ω => Z ω β) β ω from hZNondeg2)
  have hPairValid : admissiblePoint ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨?_, fun v => ?_⟩
    · exact Int.isCoprime_iff_gcd_eq_one.mp ⟨1, -wi, by ring⟩
    · intro h
      apply hPoint v
      simp only at h
      linarith
  have hKPos : 0 < k := by omega
  have hCardScaleEqTwo : (Fintype.card hScale10 : ℝ) = 2 := by simp [hScale10]
  have hShiftedTripleBound : ∀ v β, HasUniformBoundedApproximation (gluedShearFamily e Q coordMap8 (ν v) β) (R' / t) (2 * sc.e) := by
    intro v β
    cases β with
    | inl π =>
      have h := ZetaTheory.WeightedStepFiberCompatibility.BalancedStackShift.balanced_comap_stack_filtered_shift (σ := hScale10) (Q := AlgNumbers e Q π) (fun α => coordMap8 (inj e π α))
        (e₂.shearMatrix (ν v)) (e₂.shear_matrix_balanced (ν v)) htp (R := R') (by rw [hCardScaleEqTwo]; nlinarith)
      rw [hCardScaleEqTwo] at h
      exact h
    | inr i =>
      intro X hX
      obtain ⟨u, hu, hd⟩ := tower_filtered_of_scale_le (coordMap8 (e (Sum.inr i))) htp (R := R') (by nlinarith) X hX
      exact ⟨u, hu, hd.trans (by linarith)⟩
  have hpi := averaged_stack_close hν hPairValid hKPos htp (R := R) (R' := R') (by rw [hCardSum]; exact hnR)
    (fun v => gluedShearFamily e Q coordMap8 (ν v)) hShiftedTripleBound Z hZNondeg2
  set x : ∀ β, w.A.M.F := fun β =>
    (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => gluedShearFamily e Q coordMap8 (ν v) β).Y fun o => Z o β with hxDef
  set famJ : ∀ α, StructuralData w (ZMod (e.scaledModuli a Q α)) := fun α => (J' α).toRationalApproximantFamily.toStructuralData with hFamJDef
  set famV : ∀ π, StructuralData w (ZMod (Q (e.lo π))) := fun π => (hVanishing π).toRationalApproximantFamily.toStructuralData with hFamVDef
  set x' : ∀ β, w.A.M.F := fun β => (gluedBlockFamilies e ha famJ famV β).Y fun o => W o β with hXPrimeEq
  have hZW : ∀ β, ∀ o o', W o β = W o' β → Z o β = Z o' β := by
    intro β o o' h
    cases β with
    | inl π =>
      show splitBox e Q (e.ex a wi (X' o)) (.inl π) = splitBox e Q (e.ex a wi (X' o')) (.inl π)
      rw [split_ex_pair, split_ex_pair]
      exact congrArg _ h
    | inr i =>
      show splitBox e Q (e.ex a wi (X' o)) (.inr i) = splitBox e Q (e.ex a wi (X' o')) (.inr i)
      rw [split_ex_rest, split_ex_rest]
      exact congrArg _ (congrArg ZMod.val h)
  have hx : ∀ β, Invariant2 (fun o => W o β) (x β) ∧ (x β).mean2 = 0 := fun β =>
    ⟨((averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => gluedShearFamily e Q coordMap8 (ν v) β).fix _ (hZFamilyNondeg.1 β)).mono
      (hZW β), (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => gluedShearFamily e Q coordMap8 (ν v) β).mean _ (hZFamilyNondeg.1 β)⟩
  have hx' : ∀ β, Invariant2 (fun o => W o β) (x' β) ∧ (x' β).mean2 = 0 := fun β =>
    ⟨(gluedBlockFamilies e ha famJ famV β).fix _ (hWFamilyNondeg.1 β), (gluedBlockFamilies e ha famJ famV β).mean _ (hWFamilyNondeg.1 β)⟩
  have hDistanceAux := independent_boxSum_identities w.A hWFamilyNondeg.2 hx hx'
  set errorA : ℝ := δ₀ + o₁ sc + 30 / t + (28 * sc.e + 4 / t) with hAEq5
  set C : ℝ := 22 * sc.e + 22 / t with hCDef7
  set R'' : ℕ := max R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊ with hRDoublePrime
  have hR'' : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ R'' :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  have hInlDistLe : ∀ π, dist (x (.inl π)) (x' (.inl π)) ≤ errorA := by
    intro π
    have hq : e.scaledModuli a Q (e.up π) = e₂.scaledModuli a (AlgNumbers e Q π) (e₂.up ()) := complexify_add_inj e Q a π (.inl ((), 0))
    obtain ⟨localWitness⟩ := nonempty_of_modulus_eq hq (J' (e.up π))
    have hH := hch e₂ (Q := AlgNumbers e Q π) (admissibleScale_pair e ha π) hAAux hν hk hKLeT hNuBounds wi hw0 hwH hPoint hH3 (hQ π) t ht hTGTPowLeLambda
      R'' hR'' (fun α => coordMap8 (inj e π α)) localWitness (hVanishing π) δ₀ (hDelta22 π) hELeInvTPowCh
    have hWInlNondeg2 : Uniform2 fun o => W o (.inl π) := hWFamilyNondeg.1 (.inl π)
    have hZInlNondeg : Uniform2 fun o => Z o (.inl π) := hZFamilyNondeg.1 (.inl π)
    have d1 := averaged_close_of_radius_le hν hPairValid hKPos htp (le_max_left R' ⌈(t : ℝ) * (2 * sc.G + 1) + 4⌉₊)
      (fun v => gluedShearFamily e Q coordMap8 (ν v) (.inl π)) (fun v => hShiftedTripleBound v (.inl π)) _ hZInlNondeg
    have d2 := hH _ hWInlNondeg2
    have hex : (fun o => e₂.ex a wi (W o (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π)))) = fun o => Z o (.inl π) := by
      funext o
      exact (split_ex_pair e Q a wi (X' o) π).symm
    have hWInlNondeg : Uniform2 fun o => (W o (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) (.inl ((), 0)) :=
      (nondegenerate_family_iff.mp (show Uniform2 fun ω α => (fun α ω => (W ω (.inl π) : Box (e₂.scaledModuli a (AlgNumbers e Q π))) α) α ω
        from hWInlNondeg2)).1 _
    have d3 := dist_weights_le_of_modulus_eq hq rfl (J' (e.up π)) localWitness hWInlNondeg
    have hAddDistLe : dist ((add (comap2 (e₂.topCoordinate a) (e₂.topCoordinate_balanced (admissibleScale_pair e ha π)) localWitness.toRationalApproximantFamily.toStructuralData)
        (comap2 (e₂.mergedLowCoord a) (e₂.mergedLowCoord_balanced (admissibleScale_pair e ha π)) (hVanishing π).toRationalApproximantFamily.toStructuralData)).Y
          fun o => W o (.inl π)) (x' (.inl π)) ≤ 20 * sc.e := by
      refine (dist_box_right_le _ _ _).trans ?_
      rw [dist_comm]
      exact d3
    have hLiftDistLe : dist ((averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R'' fun v => gluedShearFamily e Q coordMap8 (ν v) (.inl π)).Y
        fun o => Z o (.inl π)) ((add (comap2 (e₂.topCoordinate a) (e₂.topCoordinate_balanced (admissibleScale_pair e ha π)) localWitness.toRationalApproximantFamily.toStructuralData)
        (comap2 (e₂.mergedLowCoord a) (e₂.mergedLowCoord_balanced (admissibleScale_pair e ha π)) (hVanishing π).toRationalApproximantFamily.toStructuralData)).Y
          fun o => W o (.inl π)) ≤ δ₀ + o₁ sc + 30 / t := by
      rw [← hex]
      exact d2
    calc dist (x (.inl π)) (x' (.inl π)) ≤ _ := dist_triangle4 _ _ _ _
      _ ≤ (4 * (2 * sc.e) + 4 / t) + (δ₀ + o₁ sc + 30 / t) + 20 * sc.e := add_le_add (add_le_add d1 hLiftDistLe) hAddDistLe
      _ = errorA := by rw [hAEq5]; ring
  have hInrDistLe : ∀ i, dist (x (.inr i)) (x' (.inr i)) ≤ C := by
    intro i
    have hZInrNondeg : Uniform2 fun o => Z o (.inr i) := hZFamilyNondeg.1 (.inr i)
    have hWInrNondeg : Uniform2 fun o => W o (.inr i) := hWFamilyNondeg.1 (.inr i)
    have d1 := averaged_const_close hν hPairValid hKPos htp ((coordMap8 (e (Sum.inr i))).toRationalApproximantFamily.toStructuralData)
      (tower_filtered_of_scale_le (coordMap8 (e (Sum.inr i))) htp (R := R') (by nlinarith)) _ hZInrNondeg
    have hZInrEqCastW : (fun o => Z o (.inr i)) = fun o =>
        (((W o (.inr i) : ZMod (e.scaledModuli a Q (e (Sum.inr i))))).val : ZMod (Q (e (Sum.inr i)))) := by
      funext o
      exact split_ex_rest e Q a wi (X' o) i
    have d2 := dist_weights_le_of_modulus_eq (scaled_modulus_rest2 e Q a i).symm (hst i) (coordMap8 (e (Sum.inr i))) (J' (e (Sum.inr i))) hWInrNondeg
    rw [← hZInrEqCastW] at d2
    calc dist (x (.inr i)) (x' (.inr i)) ≤ _ := dist_triangle _ _ _
      _ ≤ (2 * sc.e + 22 / t) + 20 * sc.e := add_le_add d1 d2
      _ = C := by rw [hCDef7]; ring
  have hsum : ∑ β, dist (x β) (x' β) ^ 2 ≤ P * errorA ^ 2 + I * C ^ 2 := by
    rw [Fintype.sum_sum_type]
    have h1 : ∑ π, dist (x (.inl π)) (x' (.inl π)) ^ 2 ≤ ∑ plIndex : Pl, errorA ^ 2 :=
      Finset.sum_le_sum fun π _ => pow_le_pow_left₀ dist_nonneg (hInlDistLe π) 2
    have h2 : ∑ i, dist (x (.inr i)) (x' (.inr i)) ^ 2 ≤ ∑ _i : Rest, C ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (hInrDistLe i) 2
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1 h2
    linarith
  obtain ⟨place⟩ := hPl
  have hErrorANonneg : 0 ≤ errorA := dist_nonneg.trans (hInlDistLe place)
  have hCNonneg : 0 ≤ C := by rw [hCDef7]; positivity
  have hBoxSumDistLe : dist (coneSum Finset.univ x) (coneSum Finset.univ x') ≤ Real.sqrt P * errorA + Real.sqrt I * C := by
    rw [← Real.sqrt_sq dist_nonneg, hDistanceAux.1]
    exact (Real.sqrt_le_sqrt hsum).trans (sqrt_weighted_sq_add_le (by positivity) (by positivity) hErrorANonneg hCNonneg)
  have hnum := combined_block_error_le P I hP1 hENonneg hTCastPos hEstT
  have hL : (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        comap2 (e.shearMatrix (ν v)) (e.shear_matrix_balanced (ν v)) (StructuralData.stack fun α => (coordMap8 α).toRationalApproximantFamily.toStructuralData)).Y boxFamily =
      (averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => StructuralData.stack (gluedShearFamily e Q coordMap8 (ν v))).Y Z :=
    saturated_lift_Y_congr hν _ t R fun v => shear_stack_eq_block_stack e Q coordMap8 (ν v) boxFamily hXe
  have hBoxFamilyAux := gluedFamily_Y_eq_block_stack_Y e ha famJ famV X' hX'
  have hmid : dist ((StructuralData.stack fun β => averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => gluedShearFamily e Q coordMap8 (ν v) β).Y Z)
      ((StructuralData.stack (gluedBlockFamilies e ha famJ famV)).Y W) ≤ Real.sqrt P * errorA + Real.sqrt I * C := hBoxSumDistLe
  have hcast : (Fintype.card σ : ℝ) = 2 * P + I := by rw [hCardSplit]; push_cast; ring
  have hCardSumCast : (Fintype.card (Pl ⊕ Rest) : ℝ) = P + I := by rw [hCardSum, hCardRest]; push_cast; ring
  have hStackDistLe : dist ((averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => StructuralData.stack (gluedShearFamily e Q coordMap8 (ν v))).Y Z)
      ((StructuralData.stack fun β => averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => gluedShearFamily e Q coordMap8 (ν v) β).Y Z) ≤
      (4 * sc.e + 22 / t) * (P + I) := by
    have h := hpi
    rw [hCardSumCast] at h
    have : (2 * (2 * sc.e) + 22 / (t : ℝ)) * (P + I) = (4 * sc.e + 22 / t) * (P + I) := by ring
    rw [← this]
    exact h
  show dist ((averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v =>
        comap2 (e.shearMatrix (ν v)) (e.shear_matrix_balanced (ν v)) (StructuralData.stack fun α => (coordMap8 α).toRationalApproximantFamily.toStructuralData)).Y boxFamily)
      ((gluedFamily e ha famJ famV).Y X') ≤ _
  rw [hL, hBoxFamilyAux, hcast]
  have hsplit : Real.sqrt P * errorA = Real.sqrt P * (δ₀ + o₁ sc + 30 / t) + Real.sqrt P * (28 * sc.e + 4 / t) := by
    rw [hAEq5]; ring
  have hDistTriangle := dist_triangle ((averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R fun v => StructuralData.stack (gluedShearFamily e Q coordMap8 (ν v))).Y Z)
    ((StructuralData.stack fun β => averagedStructuralData hν ((a : ℤ) * wi + 1, (a : ℤ)) t R' fun v => gluedShearFamily e Q coordMap8 (ν v) β).Y Z)
    ((StructuralData.stack (gluedBlockFamilies e ha famJ famV)).Y W)
  rw [hCDef7] at hmid
  linarith

end ZetaTheory.WeightedStepFiberCompatibility.GluedShearTransfer
