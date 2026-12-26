/- Reading edition
Establishes bijectivity of residue box translations, relates balanced pullbacks to chain
evaluation, and derives comparison bounds for three specified node choices.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.M.ModuliGrowthAndResidueActionBounds
public import P.Zeta.B.BinomialShiftCardinalityBound
public import P.Zeta.A.ActionComparisonCalculus

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Bounds5

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter ZetaTheory

section AuxLemmas4

variable {w : ZeroEstimates.Setup2}

theorem residue_box_translate_bijective {κ m N : ℕ} {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ} [∀ i, NeZero (Q i)]
    (b : ℤ) (x : weightedSimplex 𝓔 N) : Function.Bijective fun A : ResidueBox (κ := κ) Q => shiftModVector b A x := by
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun A A' h => ?_, rfl⟩
  funext α
  have := congrFun h α
  simpa [shiftModVector] using this

theorem chain_comap_apply {Γ Γ' : Type} [Fintype Γ] [Fintype Γ'] (f : Γ' → Γ) (hf : isBalancedMap f)
    (t : ℕ → StructuralData w Γ) (n : ℕ) (X : SampleDomain → Γ') :
    (ZetaTheory.BlockIndex3.ChainApproximation.chainPartialSum (fun i => TransferCertificate.comap2 f hf (t i)) n).Y X =
      (ZetaTheory.BlockIndex3.ChainApproximation.chainPartialSum t n).Y (fun o => f (X o)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (ZetaTheory.BlockIndex3.ChainApproximation.chainPartialSum (fun i => TransferCertificate.comap2 f hf (t i)) n).Y X ⊞₂ (t n).Y (fun o => f (X o)) =
      (ZetaTheory.BlockIndex3.ChainApproximation.chainPartialSum t n).Y (fun o => f (X o)) ⊞₂ (t n).Y (fun o => f (X o))
    rw [ih]

def nodePrefixImage {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (v : IntegralProjectivePoint) (i' : ℕ) (x : weightedSimplex 𝓔 N) :
    ↥(Finset.univ.image fun x : weightedSimplex 𝓔 N => prefixRows v i' (gridLiftInt 𝓔 N x)) :=
  ⟨prefixRows v i' (gridLiftInt 𝓔 N x), Finset.mem_image_of_mem _ (Finset.mem_univ x)⟩

def translate5 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (v : IntegralProjectivePoint) (i' : ℕ) (b : ℤ) (α : CoordIndex2 κ m)
    (θ : ↥(Finset.univ.image fun x : weightedSimplex 𝓔 N => prefixRows v i' (gridLiftInt 𝓔 N x))) : ℤ :=
  if h : (α.2 : ℕ) ≤ i' then b * θ.1 (α.1, ⟨α.2, h⟩) else 0

theorem residue_box_map_comparison {sc : InfiniteDepthScaling} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (CoordIndex2 κ m → ℤ)} {Q : Fin (m + 1) → ℕ}
    [∀ i, NeZero (Q i)] {q' : CoordIndex2 κ m → ℕ} [∀ α, NeZero (q' α)]
    (f : ResidueBox (κ := κ) Q → ∀ α, ZMod (q' α)) (hMapCondition2 : isBalancedMap f)
    (hLogCardLeT : Fintype.card (ResidueBox (κ := κ) Q) = Fintype.card (∀ α, ZMod (q' α)))
    (b : ℤ) (v : IntegralProjectivePoint) (st : CoordIndex2 κ m → ℕ → ℝ → ℝ≥0) (hVanishing10 : ∀ α, w.VanishingWeights sc (q' α) (st α))
    (hinj : ∀ (S : Finset (CoordIndex2 κ m)) x, Function.Injective fun A => partialActCoord f (shiftModVector (𝓔 := 𝓔) (N := N) b) S A x)
    {p : ℝ} (hp : p ≤ 1 / 4)
    (hPairErrorBound : ∀ (A : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N), Uniform2 (pair2 A X) → ∀ α,
      prob (fun o => lift2 (fun o => f (shiftModVector b (A o) (X o)) α) o ≠
        lift2 (fun o => f (A o) α + ((b * rowTransform v (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 : ℤ) : ZMod (q' α))) o) ≤ p)
    (hPairCondition : ∀ (A : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N), Uniform2 (pair2 A X) → ∀ α,
      prob (fun o => lift2 (fun o => f (A o) α + ((b * rowTransform v (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
        ZMod (q' α))) o ≠ b * rowTransform v (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 + lift2 (fun o => f (A o) α) o) ≤
        sc.τ / 4)
    (hrows : ∀ i', ((Finset.univ.image fun x : weightedSimplex 𝓔 N => prefixRows v i' (gridLiftInt 𝓔 N x)).card : ℝ) ≤
      Real.exp sc.T) :
    Le (shiftModVector (𝓔 := 𝓔) (N := N) b)
      (TransferCertificate.comap2 f hMapCondition2 (StructuralData.stack fun α => StructuralData.smul ((m : ℝ≥0) - (α.2 : ℕ)) (hVanishing10 α).toRationalApproximantFamily.toStructuralData))
      (filterFamily m v (gridLiftInt 𝓔 N))
      (m * (((κ * (m + 1) : ℕ) : ℝ) * (50 * sc.e + (20 * sc.e + 20 * entropyScale (2 * p + 2 * sc.τ) sc.T)))) := by
  classical
  set gradedFamily : ∀ α : CoordIndex2 κ m, StructuralData w (ZMod (q' α)) := fun α => (hVanishing10 α).toRationalApproximantFamily.toStructuralData with hKf
  set δ₁ : ℝ := 50 * sc.e + (20 * sc.e + 20 * entropyScale (2 * p + 2 * sc.τ) sc.T) with hδ₁
  have hDelta1Nonneg : 0 ≤ δ₁ := by
    have := sc.tPowInvPos
    have : 0 ≤ entropyScale (2 * p + 2 * sc.τ) sc.T := Real.sqrt_nonneg _
    positivity
  have hPrefixLe : ∀ i' < m, Le (shiftModVector (𝓔 := 𝓔) (N := N) b) (TransferCertificate.comap2 f hMapCondition2 (prefixStack gradedFamily i'))
      (ZetaTheory.BlockIndex3.ChainApproximation.fibreReweight 1 fun x => prefixRows v i' (gridLiftInt 𝓔 N x)) (((κ * (m + 1) : ℕ) : ℝ) * δ₁) := by
    intro i' _
    have h := comap_stack_le_of_shifts (sc := sc) f hMapCondition2 hLogCardLeT (shiftModVector b) (residue_box_translate_bijective b)
      (Finset.univ.filter fun α : CoordIndex2 κ m => (α.2 : ℕ) ≤ i')
      (fun α => if (α.2 : ℕ) ≤ i' then gradedFamily α else TransferCertificate.topPath)
      (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα])
      st hVanishing10 (fun α hα => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα; simp [hα, hKf]; rfl)
      (fun x => prefixRows v i' (gridLiftInt 𝓔 N x)) (nodePrefixImage 𝓔 v i')
      (fun x x' => by simp [nodePrefixImage])
      (by simpa using hrows i') (translate5 𝓔 v i' b) hp (hinj)
      (fun A X hAIdentity α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := hPairErrorBound A X hAIdentity α
        simpa [translate5, nodePrefixImage, hα, prefixRows] using this)
      (fun A X hAIdentity α hα => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hα
        have := hPairCondition A X hAIdentity α
        simpa [translate5, nodePrefixImage, hα, prefixRows] using this)
    refine TransferCertificate.le_mono_error2 h ?_
    have hc : ((Finset.univ.filter fun α : CoordIndex2 κ m => (α.2 : ℕ) ≤ i').card : ℝ) ≤ ((κ * (m + 1) : ℕ) : ℝ) := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp [Fintype.card_prod])
    exact mul_le_mul_of_nonneg_right hc hDelta1Nonneg
  have hch := ZetaTheory.BlockIndex3.ChainApproximation.le_compose_of_mostly_eq (residue_box_translate_bijective b) m hPrefixLe
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hch
  have hN1 : TransferCertificate.ControlledApprox (ZetaTheory.BlockIndex3.ChainApproximation.chainPartialSum (fun i' => TransferCertificate.comap2 f hMapCondition2 (prefixStack gradedFamily i')) m)
      (TransferCertificate.comap2 f hMapCondition2 (StructuralData.stack fun α => StructuralData.smul ((m : ℝ≥0) - (α.2 : ℕ)) (gradedFamily α))) 0 := by
    intro X hX
    rw [chain_comap_apply, dist_comm]
    exact weighted_stack_approx_prefix_chain gradedFamily _ (TransferCertificate.nondegenerate_comp_balanced hMapCondition2 X hX)
  have hN2 : TransferCertificate.ControlledApprox (ZetaTheory.BlockIndex3.ChainApproximation.chainPartialSum (fun i' => ZetaTheory.BlockIndex3.ChainApproximation.fibreReweight (w := w) 1
      fun x => prefixRows v i' (gridLiftInt 𝓔 N x)) m) (filterFamily (w := w) m v (gridLiftInt 𝓔 N)) 0 := by
    intro X hX
    rw [dist_comm]
    exact ZetaTheory.BlockIndex3.ChainApproximation.filterFamily_controlled_by_chain (w := w) m v (gridLiftInt 𝓔 N) X hX
  have h3 := TransferCertificate.le_of_close_right (TransferCertificate.le_of_close_left hch hN1) hN2
  simpa using h3

end AuxLemmas4

section Main

theorem node_translation_bound_aux : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (radius9 : ℝ),
      (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) →
      (κ : ℝ) * (m + 1) * (1 + Real.log radius9) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], isModuliDominated ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * radius9 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.VanishingWeights sc (Q i) (Cone.prefixProfile n' (𝒥.indicator 1))) (v : IntegralProjectivePoint),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (shiftModVector (𝓔 := 𝓔) (N := N) b) (placeModFamily (κ := κ) J v) (filterFamily m v (gridLiftInt 𝓔 N)) (PrimePowerApproximation.lowDigitSum sc 5) := by
  refine ⟨10, ?_⟩
  intro w sc g hE κ m N _ 𝓔 radius9 hRBound hRSpec Q _ hF _ b hb n' 𝒥 J v hWitness
  classical
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg (by linarith [sc.hundred_le_T]) _
  by_cases hAllZero : ∀ x α, b * gridLiftInt 𝓔 N x α = 0
  · refine ⟨residue_box_translate_bijective b, fun A X _ => ?_⟩
    have hApplyEqA : (fun o => shiftModVector (𝓔 := 𝓔) (N := N) b (A o) (X o)) = A := by
      funext o α
      simp [shiftModVector, hAllZero]
    rw [hApplyEqA, dist_self]
    exact hLowDigitSumNonneg
  push_neg at hAllZero
  obtain ⟨x0, α0, hx0Spec⟩ := hAllZero
  have hR1 : 1 ≤ radius9 := by
    have h1 : gridLiftInt 𝓔 N x0 α0 ≠ 0 := fun h => hx0Spec (by rw [h, mul_zero])
    have h2 : (1 : ℝ) ≤ |(gridLiftInt 𝓔 N x0 α0 : ℝ)| := by
      have : (1 : ℤ) ≤ |gridLiftInt 𝓔 N x0 α0| := Int.one_le_abs h1
      exact_mod_cast this
    exact h2.trans (hRBound x0 α0)
  have hOneLeKappa : 1 ≤ κ := Nat.pos_of_ne_zero fun h => by subst h; exact α0.1.elim0
  have hLogRNonneg : 0 ≤ Real.log radius9 := Real.log_nonneg hR1
  have hKappaLe5 : (κ : ℝ) * (m + 1) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h0 : 0 ≤ (κ : ℝ) * (m + 1) := by positivity
    nlinarith
  obtain ⟨hp, hMidBound, hSumLe⟩ := scaled_entropy_error_bounds (c := 10) le_rfl hE hOneLeKappa hKappaLe5
  have hTwoDivLeTauQuarter : 2 / (g.β * sc.T) ^ 10 ≤ sc.τ / 4 := by
    obtain ⟨⟨_, hInvBetaLeTau⟩, _, _, hTPowLeBeta, _⟩ := hE.width_params_exist
    have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
    have hOneLeBeta : 1 ≤ g.β := le_trans (one_le_pow₀ (by linarith)) hTPowLeBeta
    have hHundredBetaLe : 100 * g.β ≤ (g.β * sc.T) ^ 10 := by
      have h1 : 1 ≤ g.β * sc.T := by nlinarith
      calc 100 * g.β ≤ g.β * sc.T := by nlinarith
        _ = (g.β * sc.T) ^ 1 := (pow_one _).symm
        _ ≤ (g.β * sc.T) ^ 10 := pow_le_pow_right₀ h1 (by norm_num)
    have hBetaPos : 0 < g.β := by linarith
    have hPowPos : 0 < (g.β * sc.T) ^ 10 := by positivity
    rw [div_le_iff₀ hPowPos]
    have hTauNonneg : 0 ≤ sc.τ := sc.tauPos.le
    have h1 : g.β⁻¹ / 4 * (100 * g.β) ≤ sc.τ / 4 * (g.β * sc.T) ^ 10 :=
      mul_le_mul (by linarith) hHundredBetaLe (by positivity) (by positivity)
    have h2 : g.β⁻¹ / 4 * (100 * g.β) = 25 := by field_simp; norm_num
    linarith
  have hrows := fun v hWitness i' => card_truncated_encoding_image_le_exp hE.prime_power_scale_of_bounds 𝓔 hR1 hRBound hRSpec v hWitness i'
  have hMDivPowNonneg : 0 ≤ (m : ℝ) / (g.β * sc.T) ^ 10 := by positivity
  refine TransferCertificate.le_mono_error2 ?_ hSumLe
  rcases hWitness with rfl | rfl | rfl
  · exact residue_box_map_comparison (binomialShift (-1)) (is_balanced_map_of_bijective (binomial_shear_bijective (-1))) rfl b (some (-1))
      (fun _ => Cone.prefixProfile n' (𝒥.indicator 1)) (fun α => J α.2) (partial_binomial_act_injective (-1) b) hp
      (fun A X hAIdentity α => residue_binomial_error_bound hMidBound hF (-1) b (by norm_num) hRBound hb A X hAIdentity α)
      (fun A X hAIdentity α => (residue_binomial_shift_bound hMidBound hF (-1) b (by norm_num) hRBound hb A X hAIdentity α).trans hTwoDivLeTauQuarter)
      (hrows _ (Or.inl rfl))
  · exact residue_box_map_comparison (binomialShift (-2)) (is_balanced_map_of_bijective (binomial_shear_bijective (-2))) rfl b (some (-2))
      (fun _ => Cone.prefixProfile n' (𝒥.indicator 1)) (fun α => J α.2) (partial_binomial_act_injective (-2) b) hp
      (fun A X hAIdentity α => residue_binomial_error_bound hMidBound hF (-2) b (by norm_num) hRBound hb A X hAIdentity α)
      (fun A X hAIdentity α => (residue_binomial_shift_bound hMidBound hF (-2) b (by norm_num) hRBound hb A X hAIdentity α).trans hTwoDivLeTauQuarter)
      (hrows _ (Or.inr (Or.inl rfl)))
  · refine residue_box_map_comparison revModVector (is_balanced_map_of_bijective revModVector_bijective) (Fintype.card_of_bijective revModVector_bijective) b none
      (fun _ => Cone.prefixProfile n' (𝒥.indicator 1)) (fun α => J (Fin.rev α.2)) (partial_translation_act_injective b) hp
      (fun A X hAIdentity α => ?_)
      (fun A X hAIdentity α => (residue_unshifted_bound hMidBound hF b hRBound hb A X hAIdentity α).trans (le_trans (by
        rw [div_le_div_iff_of_pos_right (by positivity)] <;> norm_num) hTwoDivLeTauQuarter))
      (hrows _ (Or.inr (Or.inr rfl)))
    refine le_trans (le_of_eq ?_) hMDivPowNonneg
    unfold prob
    rw [show {o | lift2 (fun o => revModVector (shiftModVector (𝓔 := 𝓔) (N := N) b (A o) (X o)) α) o ≠
        lift2 (fun o => revModVector (A o) α + ((b * rowTransform none (fun l => gridLiftInt 𝓔 N (X o) (α.1, l)) α.2 : ℤ) :
          ZMod (Q (Fin.rev α.2)))) o} = ∅ from
      Set.eq_empty_of_forall_notMem fun o ho => ho (by simp [lift2, revModVector, shiftModVector, rowTransform])]
    simp

end Main

end ZetaTheory.Bounds5

namespace ZetaTheory.Filter.NodeTranslation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem node_translation_bound : ∃ c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ {κ m N : ℕ} [NeZero N] (𝓔 : Finset (CoordIndex2 κ m → ℤ)) (radius9 : ℝ),
      (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) →
      (κ : ℝ) * (m + 1) * (1 + Real.log radius9) ≤ sc.T ^ (1 / 2000 : ℝ) →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], isModuliDominated ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ b : ℤ, |(b : ℝ)| * radius9 * (g.β * sc.T) ^ c ≤ Q (Fin.last m) →
    ∀ (n' : ℕ) (𝒥 : Set ℝ) (J : ∀ i, w.VanishingWeights sc (Q i) (Cone.prefixProfile n' (𝒥.indicator 1))) (v : IntegralProjectivePoint),
      v = some (-1) ∨ v = some (-2) ∨ v = none →
      Le (shiftModVector (𝓔 := 𝓔) (N := N) b) (placeModFamily (κ := κ) J v) (filterFamily m v (gridLiftInt 𝓔 N)) (PrimePowerApproximation.lowDigitSum sc 5) :=
  ZetaTheory.Bounds5.node_translation_bound_aux

end ZetaTheory.Filter.NodeTranslation
