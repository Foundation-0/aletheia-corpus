import AbcConjecture.NumberFields.AllDegrees.Homogenisation.Balancing.NullSpaceStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Homog.Balance
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial

namespace Kills

theorem dLe_mono (p : ℕ) {ι : Type} (dep : ι → ℕ) (K : Type) [CommRing K] (ω : ι → ℝ) {γ γ' : ℝ}
    (h : γ ≤ γ') : weightedDegreeLE p dep K ω γ ≤ weightedDegreeLE p dep K ω γ' :=
  restrictSupport_mono (R := K) fun _ ha => le_trans ha h

end Kills

theorem balanceKills (h₁ : NullMapOfCofactor) (h₂ : RenameCuts) (h₃ : RelationCuts) (h₄ : PlaceCofactor)
    (h₅ : MapOEv) (h₆ : MapOBar) (h₇ : RelPointRename) : BalanceKills := by
  intro p _ ι κ n s k k' z ρ u g τ γ U V m hn hk hm hg H G hG
  set ψ := renameLetters (JetTheory.Kb p) n (Sum.inl : ι → BalancedLetter ι s) with hψ
  have hkk : k ≤ k' := by omega
  have hd : (weightedDegreeLE p (fun _ : ι => n) (JetTheory.Kb p) 1 k).map ψ.toLinearMap ≤
      weightedDegreeLE p (fun _ : BalancedLetter ι s => n) (JetTheory.Kb p) 1 k := by
    have := (h₂ p (JetTheory.Kb p) ι (BalancedLetter ι s) n Sum.inl 1 1 1 k zero_le_one (fun _ => by simp)).1
    simpa using this
  have hd' : (weightedDegreeLE p (fun _ : ι => n) (JetTheory.Kb p) 1 k).map ψ.toLinearMap ≤
      weightedDegreeLE p (fun _ : BalancedLetter ι s => n) (JetTheory.Kb p) 1 k' :=
    hd.trans (Kills.dLe_mono p _ _ _ (by exact_mod_cast hkk))
  have hr : ∀ i, (fun i => eval₂ (WittVector.map C) (uni p (fun _ : BalancedLetter ι s => n) (JetTheory.Kb p))
      (balancedRelation ρ u m i)) (Sum.inl i) = WittVector.map ψ.toRingHom
        (eval₂ (WittVector.map C) (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ i)) := fun i =>
    h₇ p ι (BalancedLetter ι s) n Sum.inl (ρ i)
  have h0 := h₃ p (JetTheory.Kb p) ι (BalancedLetter ι s) κ (BalancedRelationIndex κ s) n k k' Sum.inl Sum.inl
    (fun i => eval₂ (WittVector.map C) (uni p (fun _ : ι => n) (JetTheory.Kb p)) (ρ i))
    (fun i => eval₂ (WittVector.map C) (uni p (fun _ : BalancedLetter ι s => n) (JetTheory.Kb p)) (balancedRelation ρ u m i))
    hkk hr
  have hmap := h₁ p (JetTheory.Kb p) ι (BalancedLetter ι s) κ (BalancedRelationIndex κ s) Unit n k k' s ψ _ _ τ (balancedWeight τ) γ
    (fun j => γ j / 2) (fun j _ => bar p _ _ (X (u j)) ^ g j)
    (fun j _ => bar p _ _ (X (balancedPlace u s j)) ^ g j) hd' ?_ h0 ?_
  · have hG' : ψ G ∈ nullOver p n k' (balancedRelation ρ u m) (balancedPlace u s) g (balancedWeight τ) (fun j => γ j / 2) s :=
      hmap (Submodule.mem_map_of_mem hG)
    have := H (ψ G) hG'
    rw [hψ, h₅] at this
    exact this
  · intro j _
    refine (Submodule.map_inf_le _).trans (le_inf (inf_le_left.trans hd') (inf_le_right.trans ?_))
    have := (h₂ p (JetTheory.Kb p) ι (BalancedLetter ι s) n Sum.inl τ (balancedWeight τ) (1 / 2) (γ j) (by norm_num)
      (fun l => by simp [balancedWeight]; ring)).1
    convert this using 2
    ring
  · intro j hj _
    have hU : ψ (bar p _ _ (X (u j)) ^ g j) = bar p (fun _ : BalancedLetter ι s => n) (JetTheory.Kb p)
        (X (Sum.inl (u j))) ^ g j := by
      rw [map_pow, hψ, h₆]
    rw [hU]
    refine (mul_le_mul' le_rfl hd).trans ?_
    have hb : balancedPlace u s j = Sum.inr (Sum.inl ⟨j, hj⟩) := by simp [balancedPlace, hj]
    rw [hb]
    refine h₄ p (BalancedLetter ι s) (BalancedRelationIndex κ s) n k k' (g j) _ (Sum.inr ⟨j, hj⟩) (m ⟨j, hj⟩) (Sum.inl (u j))
      (Sum.inr (Sum.inl ⟨j, hj⟩)) (Sum.inr (Sum.inr ⟨j, hj⟩)) hn (hm _) (hg j hj) hk ?_
    simp [balancedRelation]

end AbcNumberFields.DegreeFree.Homog.Balance
