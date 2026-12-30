import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.MembershipStatement

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' tT kap kH gam' omH HomogenizeAtWeight homogenisingSubst StageDegree)

namespace KillOf

theorem null_le_null {ι κ φ : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (n k : ℕ)
    (r : Pt p κ (O K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ) (U : ℕ → φ → O K fun _ : ι => n)
    {j m : ℕ} (hjm : j ≤ m) : null p K n k r τ γ U j ≤ null p K n k r τ γ U m := by
  induction hjm with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_sup_left : _ ≤ null p K n k r τ γ U _ ⊔ _)

end KillOf

theorem killOf : KillOf := by
  intro hClaim hEnd ι κ _ _ n s k _ _ hn hnk hs τ γ u g p _ ρ E hτ hg hρ m z' hmz hkill
  have key : ∀ j ≤ s, ∀ F ∈ nullOver p n k ρ u g τ γ j,
      ev (JetTheory.Kb p) (fun _ : ι => n) (fun l => m ^ kap n k τ l * z' (Sum.inl l)) F = 0 := by
    intro j
    induction j with
    | zero =>
      intro _ F hF
      rw [(Submodule.mem_bot _).1 hF, map_zero]
    | succ j ih =>
      intro hj F hF
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
      rw [map_add, ih (by omega) a ha, zero_add]
      obtain ⟨hle, hnull⟩ := hClaim ι κ n s k hn hnk hs τ γ u g p ρ E hτ hg hρ j (by omega) b hb
      exact hEnd ι s n k hn τ p (StageDegree n k γ j) b hle m z' hmz
        (hkill _ (KillOf.null_le_null p _ n (kH k) _ _ _ _ (by omega : j + 1 ≤ s) hnull))
  exact key s le_rfl

end AbcNumberFields.DegreeFree.Homog
