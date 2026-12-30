import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace RelationCuts

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι ι' κ κ' : Type} {n : ℕ}

theorem map_ev {S S' : Type} [CommRing S] [Algebra K S] [CommRing S'] [Algebra K S'] (ψ : S →ₐ[K] S')
    (r : Pt p κ S) (G : O K fun _ : κ => n) :
    ψ (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ => n) (fun i => WittVector.map ψ.toRingHom (r i)) G := by
  simp only [ev]
  rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
  congr 1

theorem renameLetters_eval (h₂ : MapOEv) (f : ι → ι') (e : κ → κ') (r : Pt p κ (O K fun _ : ι => n))
    (r' : Pt p κ' (O K fun _ : ι' => n)) (hr : ∀ i, r' (e i) = WittVector.map (renameLetters K n f).toRingHom (r i))
    (G : O K fun _ : κ => n) :
    renameLetters K n f (ev K (fun _ : κ => n) r G) = ev K (fun _ : κ' => n) r' (renameLetters K n e G) := by
  rw [h₂ p K (O K fun _ : ι' => n) κ κ' n e r' G, map_ev]
  have hre : (fun i => r' (e i)) = fun i => WittVector.map (renameLetters K n f).toRingHom (r i) := funext hr
  rw [hre]

end RelationCuts

open RelationCuts in
theorem relationCuts (h₁ : RenameCuts) (h₂ : MapOEv) : RelationCuts := by
  intro p _ K _ ι ι' κ κ' n k k' f e r r' hk hr
  rintro _ ⟨x, ⟨G, hG, rfl⟩, rfl⟩
  obtain ⟨hGe, hLe⟩ := hG
  refine ⟨renameLetters K n e G, ⟨?_, ?_⟩, (renameLetters_eval h₂ f e r r' hr G).symm⟩
  · have h := (h₁ p K κ κ' n e 1 1 1 1 zero_le_one fun _ => (one_mul _).symm).2 ⟨G, hGe, rfl⟩
    rwa [one_mul] at h
  · have h := (h₁ p K κ κ' n e 1 1 1 k zero_le_one fun _ => (one_mul _).symm).1 ⟨G, hLe, rfl⟩
    rw [one_mul] at h
    have hmono : weightedDegreeLE p (fun _ : κ' => n) K 1 (k : ℝ) ≤ weightedDegreeLE p (fun _ : κ' => n) K 1 (k' : ℝ) := by
      unfold weightedDegreeLE
      exact restrictSupport_mono K fun a (ha : deg p 1 a ≤ (k : ℝ)) => ha.trans (by exact_mod_cast hk)
    exact hmono h

end AbcNumberFields.DegreeFree.Homog.Balance
