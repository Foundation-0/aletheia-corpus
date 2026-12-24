/- Reading edition
Under a perturbation distance bound, shows the scaled image of a level data sum barely
moves when replacing summands by rational approximants or applying a renaming that shifts
each variable.
-/

module
public import P.AuxiliaryBounds.L.LevelDataCopySumsAndScales
public import P.AuxiliaryBounds.B.BandApproximantHypotheses
import P.AuxiliaryBounds.R.RefinementTowerCombination

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

namespace LevelData

theorem dist_chain_affine_le_of_perturbation (hR : PerturbationDistanceBound) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (Lp : ℕ) (t : TowerConstants2 g Lp)
    (L : LevelData) (G₀ e₀ ε₀ : ℝ), L.AdmissibleScale c sc g t G₀ e₀ ε₀ →
    ∀ (shiftedFamily4 : ∀ r k, w.RationalApproximantFamily sc.ω (L.stepModulus k) sc.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc.τ ε₀)
      (stepFamily2 : ∀ r k, w.RationalApproximantFamily sc.ω (L.M k) sc.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc.τ ε₀),
      dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.reducedCopySum w (fun r => (t.trunc r).toBoundedStep) stepFamily2))
          ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) ≤
        L.n * g.β / sc.T := by
  obtain ⟨c, hc⟩ := exists_level_perturbation_bound hR
  exact ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF shiftedFamily4 stepFamily2 => L.approximant_sum_replacement_bound w t hF L.largeRecursionAtLevel L.M shiftedFamily4 stepFamily2
    (fun j hj => L.reduce_level_nondegenerate hj.le) (fun j hj => L.integerLift_reduce_level hj.le)
    (fun k hk => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).1)⟩

theorem dist_rename_affine_le_of_perturbation (hR : PerturbationDistanceBound) : ∃ c : ℕ, ∀ (w : Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (Lp : ℕ) (t : TowerConstants2 g Lp)
    (L : LevelData) (G₀ e₀ ε₀ : ℝ), L.AdmissibleScale c sc g t G₀ e₀ ε₀ →
    ∀ (shiftedFamily4 : ∀ r k, w.RationalApproximantFamily sc.ω (L.stepModulus k) sc.n (t.trunc r).toBoundedStep G₀ G₀ e₀ sc.τ ε₀) (γ : RenamingGroup),
      (∀ k < L.n, rename2 γ (L.X k) = shift2 (L.X k) fun ω => (L.q₀ : ℤ) ^ (L.n - k) * lift2 L.R ω) →
      dist ((w.A.pl L.q₀).nu2 (g.β.toNNReal • (γ • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)))
          ((w.A.pl L.q₀).nu2 (g.β.toNNReal • L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4)) ≤
        2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
  obtain ⟨c, hc⟩ := exists_level_perturbation_bound hR
  refine ⟨c, fun w sc g Lp t L G₀ e₀ ε₀ hF shiftedFamily4 γ hγ => ?_⟩
  classical
  rcases Nat.eq_zero_or_pos L.n with hNZero | hnpos
  · have h0 : L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4 = 0 := by simp [exists_renaming_shift_digit, hNZero, coneSum]
    rw [h0, action_zero]
    simp [hNZero]
  obtain ⟨γ₀, hGammaSpec, -, -, -, hGammaAux⟩ := L.exists_renaming_small_digits
  let ν : w.A.M.F → w.A.X L.q₀ := fun y => (w.A.pl L.q₀).nu2 (g.β.toNNReal • y)
  have hNuEquivariant : ∀ (h : RenamingGroup) (y : w.A.M.F), ν (h • y) = h • ν y := by
    intro h y
    show (w.A.pl L.q₀).nu2 (g.β.toNNReal • h • y) = h • (w.A.pl L.q₀).nu2 (g.β.toNNReal • y)
    rw [(smul_comm h g.β.toNNReal y).symm]
    exact (w.A.placeData_actOn L.q₀ h (g.β.toNNReal • y) 0 ImportedChain.o).1
  let x₀ := L.exists_renaming_shift_digit w (fun r => (t.trunc r).toBoundedStep) shiftedFamily4
  let S₀ := coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (project2 (L.stepModulus k) (L.small (L.scaledTop 0) k))
  let S₁ := coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (project2 (L.stepModulus k) (L.small (L.scaledTop 1) k))
  let P₁ := coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (rename2 γ₀ (rename2 γ (L.X k)))
  have hSmallZeroEq : L.small (L.scaledTop 0) = L.small (fun _ => 0) := by
    congr 1
    funext ω
    simp [scaledTop]
  have hGammaX : γ₀ • x₀ = S₀ := by
    show γ₀ • coneSum _ _ = _
    rw [smul_finset_box_sum]
    refine finsetBoxSum_congr _ fun k hk => ?_
    have hk' := Finset.mem_range.1 hk
    rw [(shiftedFamily4 (L.n - k) k).eqv γ₀ (L.X k) (L.nondegenerate_X3 hk'), hGammaSpec k hk', hSmallZeroEq]
  have hP₁ : γ₀ • γ • x₀ = P₁ := by
    show γ₀ • γ • coneSum _ _ = _
    rw [smul_finset_box_sum, smul_finset_box_sum]
    refine finsetBoxSum_congr _ fun k hk => ?_
    have hu := L.nondegenerate_X3 (Finset.mem_range.1 hk)
    rw [(shiftedFamily4 (L.n - k) k).eqv γ (L.X k) hu, (shiftedFamily4 (L.n - k) k).eqv γ₀ _ (hu.rename2 γ)]
  have iso : dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := by
    rw [← hP₁, ← hGammaX, hNuEquivariant γ₀ (γ • x₀), hNuEquivariant γ₀ x₀, _root_.dist_smul]
  have hBinaryDistBound : ∀ c' : ℤ, (c' = 0 ∨ c' = 1) →
      dist (ν (coneSum (Finset.range L.n) fun k => (shiftedFamily4 (L.n - k) k).Y (project2 (L.stepModulus k) (L.small (L.scaledTop c') k))))
        (ν x₀) ≤ L.n * g.β / sc.T := by
    intro c' hc'
    let v : ℕ → SampleDomain → ℤ := fun j => if j = L.n then lift2 L.R else L.small (L.scaledTop c') j
    have hVEqSmallBelowN : ∀ j < L.n, v j = L.small (L.scaledTop c') j := fun j hj => if_neg (by omega)
    have key := L.approximant_sum_replacement_bound w t hF v L.stepModulus shiftedFamily4 shiftedFamily4
      (fun j hj => by rw [hVEqSmallBelowN j hj]; exact L.reduce_small_nondegenerate hc' hj)
      (fun j hj => by rw [hVEqSmallBelowN j hj]; exact L.integerLift_reduce_small hc' hj)
      (fun k hk x x' h1 h2 => (hc w sc g Lp t L G₀ e₀ ε₀ hF k hk).2 c' hc' x x' h1 (by rw [hVEqSmallBelowN k hk] at h2; exact h2))
    rwa [finsetBoxSum_congr (Finset.range L.n) fun k hk => by rw [hVEqSmallBelowN k (Finset.mem_range.1 hk)]] at key
  have hScaledComponentZero : ∀ y : w.A.M.F, y = P₁ ∨ y = S₁ → (g.β.toNNReal • y).mean2 = 0 := by
    rintro y (rfl | rfl) <;> rw [Filtration2.degree_smul, boxSum_firstMoment_zero _ _ fun k hk => ?_, mul_zero]
    · exact (shiftedFamily4 (L.n - k) k).mean _ ((L.nondegenerate_X3 (Finset.mem_range.1 hk)).rename2 γ |>.rename2 γ₀)
    · exact (shiftedFamily4 (L.n - k) k).mean _ (L.reduce_small_nondegenerate (Or.inr rfl) (Finset.mem_range.1 hk))
  have hβ : (g.β.toNNReal : ℝ) = g.β := Real.coe_toNNReal _ g.beta_pos.le
  have hDistLe : dist (ν P₁) (ν S₁) ≤ g.β * (20 * sc.e) := by
    have h1 := ((w.A.pl L.q₀).center_properties (g.β.toNNReal • P₁) (g.β.toNNReal • S₁)).1
    rw [centered_of_first_moment_zero (hScaledComponentZero _ (Or.inl rfl)), centered_of_first_moment_zero (hScaledComponentZero _ (Or.inr rfl)), MetricCone.dist_smul_smul, hβ] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (L.dist_renamed_boxSums_le w t hF hnpos shiftedFamily4 γ γ₀ hγ hGammaAux) g.beta_pos.le)
  have h1 := hBinaryDistBound 1 (Or.inr rfl)
  have h0 := hBinaryDistBound 0 (Or.inl rfl)
  have hn1 : (1 : ℝ) ≤ L.n := by exact_mod_cast hnpos
  have he : 0 ≤ sc.e := sc.tPowInvPos.le
  have hBetaNonneg : 0 ≤ g.β := g.beta_pos.le
  calc dist (ν (γ • x₀)) (ν x₀) = dist (ν P₁) (ν S₀) := iso
    _ ≤ dist (ν P₁) (ν S₁) + dist (ν S₁) (ν x₀) + dist (ν x₀) (ν S₀) := dist_triangle4 _ _ _ _
    _ ≤ g.β * (20 * sc.e) + L.n * g.β / sc.T + L.n * g.β / sc.T := by
        rw [dist_comm (ν x₀) (ν S₀)]
        gcongr
    _ ≤ 2 * L.n * g.β / sc.T + 20 * L.n * sc.e * g.β := by
        have : g.β * (20 * sc.e) ≤ 20 * L.n * sc.e * g.β := by nlinarith [mul_nonneg he hBetaNonneg]
        have e2 : 2 * L.n * g.β / sc.T = L.n * g.β / sc.T + L.n * g.β / sc.T := by ring
        linarith

end LevelData
end ZeroEstimates
