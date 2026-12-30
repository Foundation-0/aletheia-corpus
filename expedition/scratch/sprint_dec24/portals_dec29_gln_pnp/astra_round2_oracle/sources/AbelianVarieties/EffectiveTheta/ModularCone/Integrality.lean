import AbelianVarieties.EffectiveTheta.ModularCone.IntegralCoordinate
import AbelianVarieties.EffectiveTheta.ModularCone.Charts
import AbelianVarieties.EffectiveTheta.Fourier.Dependence
import AbelianVarieties.EffectiveTheta.Fourier.HeightTransfer

namespace ModularCone

theorem System.analyticOnNhd {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B) (s : S) :
    AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
  analyticAt_pi_iff.2 fun i => (X.cyclotomicFourierSeries s i).choose_spec.1.analyticOnNhd X.isOpen ξ hξ

theorem integrality : Integrality := by
  intro σ ι S κ _ _ _ _ B X y f hy hf
  obtain ⟨C, hC⟩ := System.exists_bound X.analyticOnNhd hf
  obtain ⟨G, h₁, h₂, h₃⟩ := exists_integral_relation (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := relationDegree B) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.exists_chart X.analyticOnNhd hy hf) (System.mem_subcone_of_mem_closure X.analyticOnNhd hf) hC
    (System.eval_eq_zero_of_eventually X.analyticOnNhd) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := dependence σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  exact ⟨G, h₁, h₂, fun p hp => h₃ _ ⟨p, hp, rfl⟩⟩

theorem heightTransfer : HeightTransfer := heightTransfer_of integrality

end ModularCone
