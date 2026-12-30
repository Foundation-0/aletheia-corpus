module
public import AbcConjecture.NumberFields.Vojta.WeakDiscriminant.Statement
public import AbcConjecture.NumberFields.Vojta.Bertini.Statement

@[expose] public section

namespace AbcNumberFields.V.Bertini

theorem logJac_eq {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι] (d : ι → Derivation ℚ K K)
    (u : ι → K) : logJac d u = logJacobian d u :=
  (Matrix.det_transpose _).symm

theorem val_coe {K F : Type} [Field K] [Field F] (z : Point K F) (x : z.A) : z.val x = z.φ x :=
  dite_eq_left x.2

theorem dualExists_of (h : DualDerivations) : DualExists := fun K _ _ κ s T hT => h K κ (Fin s) T hT

theorem contraction_of_framesBound (h : FramesBound) : AbcNumberFields.V.Contraction := by
  classical
  intro X K₀ _ _ fg₀ ι n der T₀ hT B _ u _ hJ
  obtain ⟨ψ, S, G, N, hψ, hS, hSG, H⟩ := h X.K X.κ K₀ fg₀ X.fg_base X.fg ι n X.s der T₀ X.D (hT ▸ X.basis)
    (hT ▸ ⟨X.vertical, X.dual⟩) B u
  refine ⟨ψ, S, insert ψ (insert ψ⁻¹ (G ∪ Finset.univ.image fun a => ι (logJac der (u a)))), N, hS,
    fun c hc => by simp [hSG hc], by simp, fun F _ z hG => ?_⟩
  have m₁ : ψ ∈ z.A := hG _ (by simp)
  have m₂ : ψ⁻¹ ∈ z.A := hG _ (by simp)
  have m₃ : ∀ a, ι (logJac der (u a)) ∈ z.A := fun a => hG _ (by simp)
  refine ⟨?_, fun w μ hμ hw a => ?_⟩
  · have one : (⟨ψ, m₁⟩ : z.A) * ⟨ψ⁻¹, m₂⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hψ)
    rw [val_coe z ⟨ψ, m₁⟩]
    exact left_ne_zero_of_mul_eq_one (by rw [← map_mul, one, map_one])
  · obtain ⟨e, x, y, hx, hy, ne, le₁, le₂⟩ := H z.A (fun g hg => hG g (by simp [hg])) F z.φ w μ hμ
      (fun c hc => val_coe z c ▸ hw c hc) a (logJac_eq der (u a) ▸ hJ a)
    have ex : z.val ψ * z.val (ι (logJac der (u a))) = z.φ x := by
      rw [val_coe z ⟨ψ, m₁⟩, val_coe z ⟨_, m₃ a⟩, ← map_mul]
      exact congrArg z.φ (Subtype.ext (by rw [hx, ← logJac_eq]; rfl))
    have ey : z.val (logJac X.D (ι ∘ u a ∘ e)) = z.φ y := by rw [logJac_eq, ← hy, val_coe]
    exact ⟨e, ey ▸ ne, by rw [ex, ey]; exact le₁, by rw [ex, ey]; exact le₂⟩

end AbcNumberFields.V.Bertini
