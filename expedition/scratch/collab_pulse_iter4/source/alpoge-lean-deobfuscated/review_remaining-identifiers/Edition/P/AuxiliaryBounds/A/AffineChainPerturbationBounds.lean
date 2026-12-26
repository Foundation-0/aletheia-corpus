/- Reading edition
Uses the perturbation distance hypothesis to compare two scaled chain approximations and
bound the displacement of the affine approximation under a prescribed renaming.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldChainCoordinatePerturbations
public import P.AuxiliaryBounds.C.ChainGluingIntoGoodPoints
public import P.AuxiliaryBounds.C.ChainGluingCoordinateReplacement
public import P.AuxiliaryBounds.G.GaloisRefinementTowerCombination
import P.AuxiliaryBounds.H.HeightAndRationalityTransfer
import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences
import P.ZeroEstimates.S.SmallDigitRenamingConstruction

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem dist_chain_affine_le_of_perturbation (hR : ZeroEstimates.Field.Quantitative2.PerturbationDistanceBound L) : ∃ c : ℕ, ∀ (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint)
    (p₀ : Place2 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet)
    (C : ImportedChain g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (shiftedFamily4 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.stepModulus k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
      (stepFamily2 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.M k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.reducedCopySum w (fun r τ' => (C.S r τ').toBoundedStep) stepFamily2))
          ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ≤
        G.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := exists_const_forall_dist_nu_le hR
  exact ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF shiftedFamily4 stepFamily2 => dist_nu_sum_le w G C hF G.largeRecursionAtLevel G.M shiftedFamily4 stepFamily2
    (fun j hj => G.reduce_level_nondegenerate hj.le) (fun j hj => G.integerLift_reduce_level hj.le)
    (fun k hk => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).1)⟩

theorem dist_rename_affine_le_of_perturbation (hR : ZeroEstimates.Field.Quantitative2.PerturbationDistanceBound L) : ∃ c : ℕ, ∀ (w : ZeroEstimates.Field.Quantitative2.Setup2 L) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint)
    (p₀ : Place2 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet)
    (C : ImportedChain g sc.n G.n τ₀ τ₁ (((G.q₀ : ℕ) : ℝ) * (1 - 1 / sc.T))) (G₀ e₀ ε₀ : ℝ),
    G.AdmissibleScale w c sc g p₀ τ₀ τ₁ G₀ e₀ ε₀ →
    ∀ (shiftedFamily4 : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.stepModulus k) sc.n (C.S r τ').toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
      (γ : RenamingGroup),
      (∀ k < G.n, rename2 γ (G.X k) = w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * w.galoisIntegerLift 1 G.R o) →
      dist ((w.stageFactor p₀).nu2 (g.β.toNNReal • (γ • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)))
          ((w.stageFactor p₀).nu2 (g.β.toNNReal • G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4)) ≤
        2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := exists_const_forall_dist_nu_le hR
  refine ⟨c, fun w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF shiftedFamily4 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos G.n with hnZero | hnpos
  · have h0 : G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4 = 0 := by simp [exists_renaming_shift_digit, hnZero, coneSum]
    rw [h0, action_zero]
    simp [hnZero]
  obtain ⟨γ₀, hGammaSpec, -, -, -, hGammaAux⟩ := G.exists_renaming_shift_top
  let ν : w.W.M.F → (w.stageFactor p₀).T.toMeasuredLattice.X := fun y => (w.stageFactor p₀).nu2 (g.β.toNNReal • y)
  have hNuEquivariant : ∀ (h : RenamingGroup) (y : w.W.M.F), ν (h • y) = (w.localAction p₀).actOnChains h (ν y) := by
    intro h y
    show (w.stageFactor p₀).nu2 (g.β.toNNReal • h • y) = (w.localAction p₀).actOnChains h ((w.stageFactor p₀).nu2 (g.β.toNNReal • y))
    rw [EquivariantModel.smul_eq_actOn, ← EquivariantModel.actOn_smul]
    exact w.toLocalExpansionData.nu_action p₀ h (g.β.toNNReal • y)
  let x₀ := G.exists_renaming_shift_digit w (fun r τ' => (C.S r τ').toBoundedStep) shiftedFamily4
  let S₀ := coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 : ℕ × (L ≃ₐ[ℚ] L) =>
    (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus indexAut2.1) (G.small (G.scaledTop 0) indexAut2.1 o)
  let S₁ := coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 : ℕ × (L ≃ₐ[ℚ] L) =>
    (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus indexAut2.1) (G.small (G.scaledTop 1) indexAut2.1 o)
  let P₁ := coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 : ℕ × (L ≃ₐ[ℚ] L) =>
    (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y (rename2 γ₀ (rename2 γ (G.X indexAut2.1)))
  have hSmallZero : G.small (G.scaledTop 0) = G.small (fun _ => 0) := by
    congr 1
    funext o
    simp [scaledTop]
  have hGammaX : γ₀ • x₀ = S₀ := by
    show γ₀ • coneSum _ _ = _
    rw [smul_finset_box_sum]
    refine finsetBoxSum_congr fun indexAut2 hIdxMem2 => ?_
    have hk' : indexAut2.1 < G.n := Finset.mem_range.1 (Finset.mem_product.1 hIdxMem2).1
    rw [(shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).eqv γ₀ (G.X indexAut2.1) (G.coordinate_nondegenerate hk'), hGammaSpec indexAut2.1 hk', hSmallZero]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • coneSum _ _ = _
    rw [smul_finset_box_sum, smul_finset_box_sum]
    refine finsetBoxSum_congr fun indexAut2 hIdxMem2 => ?_
    have hu := G.coordinate_nondegenerate (Finset.mem_range.1 (Finset.mem_product.1 hIdxMem2).1)
    rw [(shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).eqv γ (G.X indexAut2.1) hu, (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).eqv γ₀ _ (hu.rename2 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← hGammaX, hNuEquivariant γ₀ (γ • x₀), hNuEquivariant γ₀ x₀]
    exact (((w.localAction p₀).isometry_actOnChains γ₀).dist_eq _ _).symm
  have hDistBound : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 : ℕ × (L ≃ₐ[ℚ] L) =>
        (shiftedFamily4 (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.stepModulus indexAut2.1) (G.small (G.scaledTop c') indexAut2.1 o)))
        (ν x₀) ≤ G.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → SampleDomain → 𝓞 L := fun j =>
      if j = G.n then fun o => lift2 (w.galoisConjugateBasis 1) (G.R o) else G.small (G.scaledTop c') j
    have hSmallEq : ∀ j < G.n, v j = G.small (G.scaledTop c') j := fun j hj => if_neg (by omega)
    have key := dist_nu_sum_le w G C hF v G.stepModulus shiftedFamily4 shiftedFamily4
      (fun j hj => by rw [hSmallEq j hj]; exact G.nondegenerate_coordReduce_small hc' hj)
      (fun j hj => by rw [hSmallEq j hj]; exact G.integerLift_coordReduce_small hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g p₀ τ₀ τ₁ G C G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1
        (by rw [hSmallEq k hk] at h2; exact h2))
    rwa [finsetBoxSum_congr fun indexAut2 hIdxMem2 => by
      rw [hSmallEq indexAut2.1 (Finset.mem_range.1 (Finset.mem_product.1 hIdxMem2).1)]] at key
  have hMomentZero : ∀ y : w.W.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).mean2 = 0 := by
    rintro y (rfl | rfl) <;> rw [Filtration2.degree_smul, firstMoment_finsetBoxSum_eq_zero _ _ fun indexAut2 hIdxMem2 => ?_, mul_zero]
    · exact (shiftedFamily4 _ _ _).mean2 w (((G.coordinate_nondegenerate (Finset.mem_range.1 (Finset.mem_product.1 hIdxMem2).1)).rename2 γ).rename2 γ₀)
    · exact (shiftedFamily4 _ _ _).mean2 w (G.nondegenerate_coordReduce_small (Or.inr rfl) (Finset.mem_range.1 (Finset.mem_product.1 hIdxMem2).1))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos.le
  have hd : (1 : ℝ) ≤ Fintype.card w.D := by
    have := (w.galoisConjugateBasis 1).index_nonempty
    exact_mod_cast Fintype.card_pos
  have hNeAll : ∀ k < G.n, prob (fun o => w.galoisIntegerLift 1 (rename2 γ₀ (w.shiftByIntegralVector 1 (G.X k) fun o => G.piSuffixProd k * w.galoisIntegerLift 1 G.R o)) o ≠
      G.small (w.galoisIntegerLift 1 G.R) k o) ≤ 2 * (G.n : ℝ) * (Fintype.card w.D : ℝ) / (G.u : ℝ) := by
    intro k hk
    refine (hGammaAux k hk).trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have : (0 : ℝ) ≤ 2 * G.n := by positivity
    nlinarith
  have hDistLe : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.stageFactor p₀).center_properties (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    have hProjFix : ∀ y : w.W.M.F, y.mean2 = 0 → y.center2 = y := fun y hy => by
      unfold Filtration2.center2
      rw [hy, neg_zero, Filtration2.translate_zero]
    rw [hProjFix _ (hMomentZero _ (Or.inl rfl)), hProjFix _ (hMomentZero _ (Or.inr rfl)), MetricCone.dist_smul_smul, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (sum_defect_coordReduce_le w G C hF hnpos shiftedFamily4 γ γ₀ hγ hNeAll) g.beta_pos.le)
  have h1 := hDistBound 1 (Or.inr rfl)
  have h0 := hDistBound 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ G.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.tPowInvPos.le
  have hBetaNonneg : 0 ≤ g.β := g.beta_pos.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + G.n * g.β / sc.T + G.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * G.n * g.β / sc.T + 20 * G.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * G.n * sc.e * g.β := by nlinarith [mul_nonneg he hBetaNonneg]
        have e2 : 2 * G.n * g.β / sc.T = G.n * g.β / sc.T + G.n * g.β / sc.T := by ring
        linarith

end ZeroEstimates.Field.ChainGluingData
