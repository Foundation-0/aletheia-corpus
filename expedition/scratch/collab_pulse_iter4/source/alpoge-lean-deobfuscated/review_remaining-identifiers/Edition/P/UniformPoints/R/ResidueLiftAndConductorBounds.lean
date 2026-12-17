/- Reading edition
Constructs a lift compatible with a residue field derivation expression and derives a
height conductor bound under alternative valuation inequalities.
-/

import P.AdditionalResults.J.JacobianMembershipUnderGrowth
set_option autoImplicit false

namespace UniformPoints2.DerivationRatioBounds.C
open UniformBounds2 UniformBounds2.LocalChartRetraction IntermediateField Set DerivationHeights.Frame2.J BoundContext Submodule Filter UniformBounds2.ValuationDescent2.ForwardStep
open DerivationHeights.ModPReduction (boundedStrip ValuationFamily IntegralChangeOfBasis)
open Coordinates4 (Qbar)
theorem exists_residue_lift_with_height_bound (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hLocalJacobian : UniformBounds2.localJacobianBoundProperties) (lim : UniformBounds2.ExistsGrowthSubmodule) (hres : UniformBounds2.ModPReductionGrowth) {L S σ σ' : Type} [Field L] [Field S] [Algebra Qbar L]
    [Algebra Qbar S] [Fintype σ] [DecidableEq σ] [Fintype σ'] [DecidableEq σ'] {O : ValuationSubring L} {φ : O →+* S} {i : σ}
    (ε : {j // j ≠ i} ≃ σ') {u : σ → L} {E : σ → Derivation Qbar L L} {w : σ' → S} {Δ : σ' → Derivation Qbar S S} (hSurj21 : Function.Surjective φ)
    (lo : IsLocalHom φ) (cs : ∀ c : Qbar, LevelFunction φ (algebraMap Qbar L c) (algebraMap Qbar S c)) (f : TranscendenceBasisWithDualDerivations u E) (coordWeight : IsValuationAdaptedBasis Qbar O u i) (un : IsValuationUniformizer O (u i))
    (hw : ∀ j, LevelFunction φ (u j.1) (w (ε j))) (f' : TranscendenceBasisWithDualDerivations w Δ) {v : σ' → S} {P : MvPolynomial σ' Qbar} {A : S} {n r : ℕ} {g η : L} (z : map_log_jacobian_det Δ v ≠ 0)
    (n0 : 0 < n) (hRMod : r % n = 1 % n) {γ : σ' →₀ ℕ} (hγ : γ ∈ P.support) (hg : LevelFunction φ g ((A * ∏ i, v i) ^ n))
    (hη : LevelFunction φ (u i * η) ((A * ∏ i, v i) ^ r * MvPolynomial.aeval v P / (∏ i, v i ^ (γ i + 1)) * map_log_jacobian_det Δ v)) :
    ∃ m, LevelFunction φ (u i * m) (A * map_log_jacobian_det Δ v) ∧ ∀ U, IsDiscreteValuationRingOver Qbar U → ∀ β ≠ (0 : L), U.valuation g < U.valuation β ^ n ∨
      U.valuation g ≤ U.valuation β ^ n ∧ HasLogJacobianValuationBound E U 1 η (U.valuation β ^ r) → HasLogJacobianValuationBound E U 1 m (U.valuation β) := by
  obtain ⟨W, red⟩ := DerivationHeights.ModPReduction.definingMatrixHeightBound_holds (k := Qbar)
  have := hFlatRep f.fg
  have := hFlatRep f'.fg
  obtain ⟨M, hMSpec2, hMSpec, -, l⟩ := lim W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) E f
  obtain ⟨d, hDSpec, -⟩ := hAdaptedBasisProps Qbar L f.fg σ O u i coordWeight
  have hSpanMul : ∀ a b, a * b ∈ O → ∀ b' ∈ span Qbar {b}, a * b' ∈ O := fun a b m b' q => by
    obtain ⟨c, rfl⟩ := mem_span_singleton.1 q
    rw [mul_smul_comm, Algebra.smul_def]
    exact mul_mem (d.2 c) m
  have hMulMem : ∀ m ∈ M, u i * m ∈ O := fun m q => exists_prime_valuation_of_not_integral hLocalJacobian f d coordWeight un (l O d 0 _ (inv_ne_zero un.1) (.inl ⟨1, by
    rw [map_inv₀]
    exact one_lt_pow₀ ((one_lt_inv₀ ((Valuation.pos_iff _).2 un.1)).2 un.2.1) n0.ne', of_mem_span ⟨u, hDSpec, ((O.valuation_le_one_iff g).2 hg.1).trans_eq
      (by rw [mul_zero, pow_zero, one_mul])⟩ d.2⟩) m q)
  obtain ⟨N, fN, hN⟩ := commutant_bound_of_pow_sub cs hMSpec2 hMulMem
  have hRes := hres W red L σ u n r _ _ n0 (fg_span_singleton g) (fg_span_singleton η) S O i φ (w ∘ ε) M coordWeight un hSurj21 lo cs hw hMSpec2
      (fun b q => one_mul b ▸ hSpanMul 1 g (mul_mem (one_mem O) hg.1) b q) (fun b q => by
        obtain ⟨a, p, a', p', rfl⟩ := Submodule.mem_sup.1 q
        rw [mul_add]
        exact add_mem (hSpanMul _ _ hη.1 a p) (hMulMem a' p')) hMSpec
  obtain ⟨m, q, e⟩ := (hN _).1 (jacobian_mul_mem_of_growthFunction (A := A) (h := v) (U := endoRange φ ((u i * ·) '' M)) (G := span Qbar (endoRange φ (span Qbar {g} : Submodule Qbar L)))
    (H := span Qbar (endoRange φ ((u i * ·) '' (span Qbar {η} : Submodule Qbar L)))) red f' fN
    (fun b ⟨a, ⟨m, q, e⟩, e'⟩ => (hN b).2 ⟨m, q, hMulMem m q, (congrArg φ (Subtype.ext e)).trans e'⟩)
    (growthFunction_of_comp_equiv ε hRes) z n0 hRMod hγ (subset_span ⟨⟨g, hg.1⟩, mem_span_singleton_self g, hg.2⟩)
    (subset_span ⟨⟨_, hη.1⟩, ⟨η, mem_span_singleton_self η, rfl⟩, hη.2⟩))
  have z0 : ∀ (U : ValuationSubring L) (γ : U.ValueGroup), U.valuation g ≤ γ → HasLogJacobianValuationBound E U (n * 0) g γ := fun U γ x =>
    ⟨0, fun _ => zero_mem U, by rwa [mul_zero, pow_zero, mul_one]⟩
  exact ⟨m, e, fun U hUMem β hBetaSpec x => l U hUMem 0 β hBetaSpec (x.imp (fun x => ⟨_, x, of_mem_span (z0 U _ le_rfl) hUMem.2⟩)
    fun x => ⟨of_mem_span (z0 U _ x.1) hUMem.2, of_mem_span x.2 hUMem.2⟩) m q⟩

end UniformPoints2.DerivationRatioBounds.C
