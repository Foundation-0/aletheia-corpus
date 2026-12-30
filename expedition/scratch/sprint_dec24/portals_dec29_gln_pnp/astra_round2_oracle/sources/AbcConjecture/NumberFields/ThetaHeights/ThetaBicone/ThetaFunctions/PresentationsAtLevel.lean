module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

private lemma twistScalar_one_eq (hsc : TwistScalarFacts) (g M : ℕ) (hM : 0 < M) :
    (twistScalar M 1 : Characteristic g M → ℂ) = fun _ => 1 :=
  funext ((hsc g M hM 1).2.2)

theorem thetaPresentationsAtOf_holds : ThetaPresentationsAtOf := by
  intro hcyc hbij hsc hrefl g M hM N₁ hC hN hB τ hτ L _ _ i y hy hζ _
  refine ⟨L, inferInstance, inferInstance, Algebra.id L, i, RingHom.ext fun _ => rfl, ?_, ?_⟩
  · rw [Module.finrank_self]
    norm_num
  intro F _ _ ρ hρ
  have e : (algebraMap L L ∘ y) = y := funext fun _ => rfl
  rw [e]
  obtain ⟨m₀, H⟩ := hN τ hτ L i y hy hζ F ρ hρ
  refine ⟨m₀, ?_, ?_⟩
  · obtain ⟨κ₀, hκ₀⟩ := hy
    have hone := twistScalar_one_eq hsc g M hM
    have hker : RingHom.ker ρ =
        twistedThetaRelations L i τ M (Equiv.refl _) (twistScalar M 1) := by
      rw [hone, hrefl]
      exact hρ
    have hnull : (fun c => twistScalar M 1 c * thetaConstant M τ (Equiv.refl _ c)) =
        κ₀ • (i ∘ y) := by
      funext c
      rw [hone, one_mul, Equiv.refl_apply, hκ₀]
    have hdens := H i 1 (Nat.coprime_one_left M) (fun _ h => h) (Equiv.refl _)
      (fun c => ((hsc g M hM 1).2.1 c).symm) τ κ₀ hτ hker hnull
    rw [hone] at hdens
    exact hB τ hτ L i y κ₀ hκ₀ hζ F ρ hρ m₀ hdens
  · intro s
    obtain ⟨k, hk, hks⟩ := (hcyc M hM L i s hζ).2
    obtain ⟨σ, hσ⟩ := hbij g M hM k hk
    obtain ⟨τ', κ, hτ', hker, hnull⟩ := hC τ hτ L i y hy hζ F ρ hρ s k hk hks σ hσ
    exact ⟨τ', σ, twistScalar M k, κ, hτ', (hsc g M hM k).1, hker, hnull,
      H s k hk hks σ hσ τ' κ hτ' hker hnull⟩

end AbcNumberFields.ThetaHeights
