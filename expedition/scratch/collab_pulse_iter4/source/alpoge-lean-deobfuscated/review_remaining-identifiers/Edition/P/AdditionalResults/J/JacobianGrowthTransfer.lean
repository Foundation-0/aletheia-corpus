/- Reading edition
Shows the Jacobian of dual coordinates equals one and transports a growth function
property along an algebra map compatible with the embeddings, given finite generation and
a transcendence basis.
-/

import P.AdditionalResults.H.HeightBoundsAndBoundedSubmodules
import P.AdditionalResults.R.RestrictedValuationsAndAlgebraicity

set_option autoImplicit false
namespace UniformBounds2.TowerTransitivityReduction
open IntermediateField DerivationHeights.Frame2.J Set

theorem jacobianDet_eq_one2 {k K σ : Type} [Field k] [Field K] [Algebra k K] [Fintype σ] [DecidableEq σ] {D : σ → Derivation k K K} {z : σ → K}
    (h : ∀ a b, D a (z b) = if a = b then 1 else 0) : map_log_jacobian_det D z = 1 := by
  have e : (Matrix.of fun a b => D a (z b)) = 1 := Matrix.ext fun a b => (h a b).trans Matrix.one_apply.symm
  unfold map_log_jacobian_det
  rw [e, Matrix.det_one]

theorem growthFunction_map (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) {k Ω R L L' τ κ I I' : Type} [Field k] [CharZero k] [Field Ω] [Field R] [Field L] [Field L']
    [Algebra k Ω] [Algebra Ω R] [Algebra Ω L] [Algebra Ω L'] [Algebra k L] [Algebra k L'] [IsScalarTower k Ω L] [IsScalarTower k Ω L']
    [Fintype τ] [DecidableEq τ] [Fintype κ] [DecidableEq κ] [Fintype I] [DecidableEq I] [Fintype I'] [DecidableEq I']
    {t : τ → Ω} {y : κ → R} {ι : I → R →ₐ[Ω] L} {ι' : I' → R →ₐ[Ω] L'} (e : I ≃ I') (α : L →ₐ[Ω] L')
    (hα : ∀ i a, α (ι i a) = ι' (e i) a) (fg : FinitelyGeneratedExtension k L) (tb : IsTranscendenceBasis k (Z t y ι)) {m c l : ℕ} {b : Fin l → Ω} {g : L}
    (h : Good k t y ι m c b g) : Good k t y ι' m c b (α g) := by
  intro D' hD' O hO
  obtain ⟨D, hD, -⟩ := (hDualDerivations k L fg _ _ tb).1
  have := hD.sector_and_auxiliary_inputs
  obtain ⟨ε, hz⟩ : ∃ ε : τ ⊕ I × κ ≃ τ ⊕ I' × κ, ∀ a, α (Z t y ι a) = Z t y ι' (ε a) :=
    ⟨Equiv.sumCongr (Equiv.refl τ) (e.prodCongr (Equiv.refl κ)), fun a => by
      rcases a with a | ⟨i, a⟩
      · exact α.commutes _
      · exact hα i _⟩
  have key : ∀ u : τ ⊕ I × κ → L, map_log_jacobian_det D' (fun a => α (u (ε.symm a))) = α (map_log_jacobian_det D u) := by
    intro u
    have e1 : map_log_jacobian_det (D' ∘ ε) (α.restrictScalars k ∘ u) = map_log_jacobian_det D' (fun a => α (u (ε.symm a))) := by
      refine Eq.trans (congrArg Matrix.det ?_) (Matrix.det_submatrix_equiv_self ε _)
      ext a b
      exact congrArg (fun x => D' (ε a) (α (u x))) (ε.symm_apply_apply b).symm
    have e2 : map_log_jacobian_det (D' ∘ ε) (α.restrictScalars k ∘ Z t y ι) = 1 := jacobianDet_eq_one2 fun a b =>
      ((congrArg (D' (ε a)) (hz b)).trans (hD'.dual _ _)).trans (if_congr ε.apply_eq_iff_eq rfl rfl)
    rw [← e1, jacobian_comp_eq_mul (du := hD.dual) (j := α.restrictScalars k) (D' ∘ ε) u, e2, one_mul]
    rfl
  have ex : ∃ (u : τ ⊕ I × κ → L) (β a : L), (∀ i, α (u i) ∈ O) ∧ β ∈ insert 1 (range (algebraMap Ω L ∘ b)) ∧ α a ∈ O ∧
      a * (β ^ c * map_log_jacobian_det D u ^ m) = g := by
    rcases integral_or_comap_isDVR O hO.1 (α : L →+* L') with o | o
    · exact ⟨Z t y ι, 1, g, fun i => o _, mem_insert _ _, o _, by rw [jacobianDet_eq_one2 hD.dual, one_pow, one_pow, mul_one, mul_one]⟩
    · obtain ⟨u, hu, l⟩ := h D hD _ ⟨o, fun a => by
        show α.restrictScalars k (algebraMap k L a) ∈ O
        rw [AlgHom.commutes]
        exact hO.2 a⟩
      obtain ⟨β, m, -, eβ⟩ := exists_mem_valuation_eq_height (algebraMap Ω L ∘ b) (O.comap (α : L →+* L'))
      beta_reduce at l
      rw [← eβ, ← map_pow, ← map_pow, ← map_mul] at l
      obtain ⟨a, haEq⟩ := (ValuationSubring.valuation_le_iff _ _ _).1 l
      exact ⟨u, β, a, hu, m, a.2, haEq⟩
  obtain ⟨u, β, a, hu, hβ, ha, rfl⟩ := ex
  refine ⟨fun a => α (u (ε.symm a)), fun _ => hu _, ?_⟩
  have l : O.valuation (α β) ≤ ht (algebraMap Ω L' ∘ b) O := by
    rcases hβ with rfl | ⟨i, rfl⟩
    · rw [map_one, map_one]
      exact one_le_height7 _ _
    · exact (congrArg O.valuation (α.commutes (b i))).trans_le (valuation_le_inv_height (algebraMap Ω L' ∘ b) O i)
  rw [key, map_mul α, map_mul α, map_pow α, map_pow α, map_mul, map_mul, map_pow, map_pow]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 ha)).trans (mul_le_mul' (pow_le_pow_left' l c) le_rfl)

end UniformBounds2.TowerTransitivityReduction
