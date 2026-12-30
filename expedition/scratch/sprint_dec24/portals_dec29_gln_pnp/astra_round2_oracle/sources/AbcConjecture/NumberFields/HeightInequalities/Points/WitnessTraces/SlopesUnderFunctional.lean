import AbcConjecture.NumberFields.HeightInequalities.Points.WitnessTraces.SheetStatements
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetBaseChange

noncomputable section
namespace AbcNumberFields.Extra.Points.TraceWitnessOf
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.Four

namespace SlopeMaps

variable {F E γ σ : Type} [Field F] [Field E] [Algebra F E] [Fintype γ] [DecidableEq γ] [Fintype σ]
  [DecidableEq σ] {s r : ℕ} (𝒮 : Sheet γ s (σ ⊕ Fin r))

omit [Fintype σ] [DecidableEq σ] in
theorem map_logSlope (π : E →ₗ[F] F) (c : γ → F) (t : Fin s → F) (ϑ : F) (w : γ ⊕ Fin s → E)
    (l : σ ⊕ Fin r) :
    π (𝒮.logSlope (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w l) =
      𝒮.logSlope c t ϑ (π ∘ w) l := by
  rw [RationalWitnessSheet.logSlope_eq_sum, RationalWitnessSheet.logSlope_eq_sum (z := π ∘ w), map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : (Pi.single k 1 : γ ⊕ Fin s → E) = algebraMap F E ∘ Pi.single k 1 := by
    funext k'
    simp [Pi.single_apply, apply_ite (algebraMap F E)]
  rw [h, RationalWitnessSheet.logSlope_map, mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm,
    Function.comp_apply]

omit [DecidableEq σ] in
theorem tangential_map (π : E →ₗ[F] F) (ρ : Fin r → MvPolynomial (σ ⊕ Fin r) ℤ) {c : γ → F} {t : Fin s → F}
    {ϑ : F} (w : γ → E)
    (h : 𝒮.Tangential ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) w) :
    𝒮.Tangential ρ c t ϑ (π ∘ w) := by
  intro i
  have h' := congrArg π (h i)
  rw [map_zero, map_sum] at h'
  rw [← h']
  refine Finset.sum_congr rfl fun l _ => ?_
  have hc : 𝒮.coord (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) =
      fun l => (algebraMap F E).toIntAlgHom (𝒮.coord c t ϑ l) :=
    funext fun l => RationalWitnessSheet.coord_map 𝒮 _ c t ϑ l
  have hw : π ∘ Sum.elim w (0 : Fin s → E) = Sum.elim (π ∘ w) 0 := by
    funext k
    cases k <;> simp
  have hA : MvPolynomial.aeval (𝒮.coord (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ))
      (pderiv l (ρ i)) = algebraMap F E (MvPolynomial.aeval (𝒮.coord c t ϑ) (pderiv l (ρ i))) := by
    rw [hc]
    exact (MvPolynomial.comp_aeval_apply _ _ _).symm
  have hL : π (𝒮.logSlope (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim w 0) l) =
      𝒮.logSlope c t ϑ (Sum.elim (π ∘ w) 0) l := by
    rw [map_logSlope, hw]
  rw [hA, RationalWitnessSheet.coord_map, ← mul_assoc ((algebraMap F E) _), ← map_mul, ← Algebra.smul_def,
    map_smul, hL, smul_eq_mul, mul_assoc]

end SlopeMaps

theorem slopeMaps : SlopeMaps := fun _ _ _ _ _ _ _ _ _ _ _ _ _ 𝒮 ρ π c t ϑ =>
  ⟨fun w l => SlopeMaps.map_logSlope 𝒮 π c t ϑ w l, fun w h => SlopeMaps.tangential_map 𝒮 π ρ w h⟩

end AbcNumberFields.Extra.Points.TraceWitnessOf
