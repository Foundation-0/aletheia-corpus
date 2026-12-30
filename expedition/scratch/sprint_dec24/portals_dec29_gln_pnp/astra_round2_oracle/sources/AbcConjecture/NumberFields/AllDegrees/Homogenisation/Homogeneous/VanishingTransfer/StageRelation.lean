import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Homogeneous.VanishingTransfer.MembershipStatement
import AbcConjecture.NumberFields.Effective.Homogenization.DecompositionOfOne
import AbcConjecture.NumberFields.Effective.Homogenization.DegreeOneRelationTerms

noncomputable section
namespace AbcNumberFields.DegreeFree.Homog
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcNumberFields.E.Homog (Tw' Rl' qT tT kH rNew rho' tFrobeniusPower oneDecomp deg_single_coeff_zero)

private theorem coeff_zero_pow_mem_null₀ {σ ι : Type} (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (m k' : ℕ)
    (hk : 1 ≤ k') (r : Pt p σ (O K fun _ : ι => m + 1)) (i : σ) :
    ((r i).coeff 0) ^ p ^ m ∈ null₀ p K (m + 1) k' r := by
  let v : Var (fun _ : σ => m + 1) := ⟨(i, 0), Nat.succ_pos m⟩
  have hsupp : (X v ^ p ^ m : O K (fun _ : σ => m + 1)).support = {Finsupp.single v (p ^ m)} := by
    classical
    rw [X_pow_eq_monomial]
    simp [support_monomial]
  have hdeg := deg_single_coeff_zero (σ := σ) p m v rfl
  refine Submodule.mem_map.2 ⟨X v ^ p ^ m, Submodule.mem_inf.2 ⟨?_, ?_⟩, ?_⟩
  · refine (mem_dGe (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    exact hdeg.ge
  · refine (mem_dLe (p := p)).2 fun a ha => ?_
    rw [hsupp, Finset.mem_singleton] at ha
    subst ha
    rw [hdeg]
    exact_mod_cast hk
  · simp only [AlgHom.toLinearMap_apply, map_pow, ev_X]
    rfl

private theorem relationVector_bezoutRelation {ι κ : Type} (n s k : ℕ) (τ : ι → ℝ) (u : ℕ → ι) (p : ℕ) [Fact p.Prime]
    (ρ : κ → MvPolynomial ι (Witt p)) (E : κ → ℕ) (j : Fin s) :
    relVec p n (relH n k τ E ρ u) (Sum.inr ((j, ()), 1)) =
      rNew (κ := Empty) (φ := Unit) (s := s) p n k τ Empty.elim (placePoly u) (Sum.inr ((j, ()), 1)) := by
  simp [relVec, relH, rNew, rho']

theorem bezoutRelationTermWitt_holds : BezoutRelationTermWitt := by
  intro ι κ _ _ n s k hn hk τ u p _ ρ E j
  refine ⟨?_, fun a G => ?_⟩
  · have hkH : 1 ≤ kH k := by
      have h8 := Nat.one_le_pow 8 k hk
      unfold kH
      omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simpa only [Nat.add_sub_cancel] using
      coeff_zero_pow_mem_null₀ p (JetTheory.Kb p) m (kH k) hkH (relVec p (m + 1) (relH (m + 1) k τ E ρ u))
        (Sum.inr ((j, ()), 1))
  · rw [relationVector_bezoutRelation]
    exact oneDecomp ι Empty Unit n s k hn τ Empty.elim (placePoly u) p j () a G

end AbcNumberFields.DegreeFree.Homog
