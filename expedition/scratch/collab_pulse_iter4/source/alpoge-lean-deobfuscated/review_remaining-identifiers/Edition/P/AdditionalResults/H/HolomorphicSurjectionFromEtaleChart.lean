/- Reading edition
Constructs a surjective additive complex parametrization from an étale identity chart,
with discrete kernel spanning the domain over ℝ and locally holomorphic section
evaluations.
-/

import P.AdditionalResults.A.AnalyticChartsForAbelianVarieties
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension

namespace Hypotheses.ComplexUniformization

open AbelianVarietyArithmetic Filter Topology CategoryTheory AlgebraicGeometry TorsionInertia ComplexPoints MonObj Matrix TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)

theorem exists_holomorphic_lattice_cover {F : Type} [Field F] {n : ℕ} {A : AbelianVariety3 F} (C : EtaleIdentityChart A n) (σ : F →+* ℂ) :
    ∃ u : (Fin n → ℂ) →+ CoordinateFamily A σ, Function.Surjective u ∧ DiscreteTopology u.ker ∧
      Submodule.span ℝ (u.ker : Set (Fin n → ℂ)) = ⊤ ∧ ∀ z (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
        ⊤ ≤ (u z).schemeHom ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ (u x).schemeHom ⁻¹ᵁ W) ∧
          DifferentiableAt ℂ (fun x => ev (u x).schemeHom W s) z := by
  let _ := σ.toAlgebra
  obtain ⟨o, hoEq⟩ : ∃ o : C.S →ₐ[F] ℂ, o = (Algebra.ofId F ℂ).comp C.o := ⟨_, rfl⟩
  have ho : 1 = translateWitt o ≫ C.θ := by rw [hoEq, specOverMap_comp, Category.assoc, ← C.one, MonObj.comp_one]
  obtain ⟨e₀, a1, a2, a3⟩ := exists_analytic_etale_chart (n := n) o
  have hE0Zero : e₀ o = 0 := funext fun l => (a2 o l).trans (sub_self _)
  have hSymmZero : e₀.symm 0 = o := by rw [← hE0Zero, e₀.left_inv a1]
  obtain ⟨e, e1, e2, hChart⟩ : ∃ e : OpenPartialHomeomorph (affineSpecOver F ℂ ⟶ A.X) (Fin n → ℂ), 1 ∈ e.source ∧
      (∀ w, e (translateWitt w ≫ C.θ) = e₀ w) ∧ ∀ x, e.symm x = translateWitt (e₀.symm x) ≫ C.θ :=
    ⟨e₀.lift_openEmbedding (openEmbedding_affine_chart C.θ), ⟨o, a1, ho.symm⟩,
      fun _ => e₀.lift_openEmbedding_apply (openEmbedding_affine_chart C.θ), fun _ => rfl⟩
  have hGeneral : ∀ {V T : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CommRing T] [Algebra F T]
      (h : affineSpecOver F T ⟶ A.X) (Z : V → T →ₐ[F] ℂ), (∀ s, AnalyticAt ℂ (fun x => Z x s) 0) →
      translateWitt (Z 0) ≫ h = 1 → AnalyticAt ℂ (fun x => e (translateWitt (Z x) ≫ h)) 0 := by
    intro V T _ _ _ _ h Z hZ h1
    obtain ⟨f, g, k, h0, -, h2⟩ := exists_local_chart_transition C.θ h (congrArg hasCompatibleGaloisLift (h1.trans ho))
    refine analyticAt_pi_iff.2 fun l => ((((hZ (g (algebraMap (MvPolynomial (Fin n) F) C.S (.X l)))).div ((hZ f).pow (k (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))
      (pow_ne_zero _ h0))).sub (analyticAt_const (v := o (algebraMap (MvPolynomial (Fin n) F) C.S (.X l))))).congr ?_
    filter_upwards [(hZ f).continuousAt.eventually_ne h0] with x hx
    obtain ⟨w, h3, h4⟩ := h2 _ hx
    rw [h3, e2, a2, h4]; rfl
  have hc : IsChart2 e := ⟨e1, by rw [ho, e2, hE0Zero], by
    simp only [hChart, mul_affine_points]
    refine hGeneral _ (fun x : (Fin n → ℂ) × (Fin n → ℂ) => productMap (e₀.symm x.1) (e₀.symm x.2))
      (fun s => ?_) (by rw [← mul_affine_points, Prod.fst_zero, Prod.snd_zero, hSymmZero, ← ho, _root_.mul_one])
    induction s using TensorProduct.induction_on with
    | zero => simpa using analyticAt_const
    | tmul a b =>
      exact ((a3 a).comp_of_eq analyticAt_fst rfl).mul ((a3 b).comp_of_eq analyticAt_snd rfl)
    | add a b h k => exact (h.add k).congr (.of_forall fun x => (map_add _ _ _).symm)⟩
  have := compact_space_of_proper (X := A.X)
  obtain ⟨-, -, -, hd, -⟩ := ComplexPoints.reduction_main A
  obtain ⟨u, u1, hLeMul, hTripleZero, ⟨k, hAdjointPairs, hKAddTwo, hLower⟩, -⟩ := exists_exponential_of_compact_group hc hd
  have hDiffAt : ∀ a, DifferentiableAt ℂ (fun x => e₀.symm (k x) a) 0 := fun a =>
    DifferentiableAt.comp (g := fun x => e₀.symm x a) 0 (by rw [hKAddTwo]; exact (a3 a).differentiableAt)
      hLower.differentiableAt
  have key : ∀ (z : Fin n → ℂ) (W : A.X.left.Opens) (s : Γ(A.X.left, W)),
      ⊤ ≤ hasCompatibleGaloisLift (u z).toMul ⁻¹ᵁ W → (∀ᶠ x in 𝓝 z, ⊤ ≤ hasCompatibleGaloisLift (u x).toMul ⁻¹ᵁ W) ∧
        DifferentiableAt ℂ (fun x => ev (hasCompatibleGaloisLift (u x).toMul) W s) z := fun z W s hz => by
    obtain ⟨R, _, _, κ, _, w, hw⟩ := exists_affine_chart_at_point (u z).toMul
    have hEventuallyEq : ∀ᶠ x in 𝓝 0, hasCompatibleGaloisLift (u (z + x)).toMul = specMapOfRingHom (productMap w (e₀.symm (k x))).toRingHom ≫
        hasCompatibleGaloisLift ((translateWitt includeLeft ≫ κ) * (translateWitt includeRight ≫ C.θ)) := hAdjointPairs.mono fun x hx => by
      rw [map_add, toMul_add, hx, hw, hChart, mul_affine_points]; rfl
    obtain ⟨hEventMem, hEvalDiff⟩ := eventually_mem_and_eval_diff_at_zero (V := W) (Z := fun x => (productMap w (e₀.symm (k x))).toRingHom) _
      (fun a => by
        induction a using TensorProduct.induction_on with
        | zero => simp
        | tmul a b => exact (hDiffAt b).const_mul _
        | add a b h k => simpa only [map_add] using h.fun_add k)
      (by rw [← hEventuallyEq.self_of_nhds, add_zero]; exact hz) s
    have hTendsto : Tendsto (fun x => x - z) (𝓝 z) (𝓝 0) :=
      (continuous_sub_right z).tendsto' z 0 (sub_self z)
    refine ⟨(hTendsto.eventually (hEventuallyEq.and hEventMem)).mono fun x hx => by
      have := hx.1 ▸ hx.2
      rwa [add_sub_cancel] at this, ?_⟩
    refine (DifferentiableAt.comp z ((sub_self z).symm ▸ hEvalDiff)
      (differentiableAt_id.sub_const z)).congr_of_eventuallyEq
      ((hTendsto.eventually hEventuallyEq).mono fun x hx => ?_)
    rw [add_sub_cancel] at hx
    exact congrArg (ev · W s) hx
  exact ⟨u, u1, hLeMul, hTripleZero, key⟩

end Hypotheses.ComplexUniformization
