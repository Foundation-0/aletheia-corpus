/- Reading edition
Combines an adapted profile condition and finite logarithmic Jacobian witnesses with
analytic and valuation coordinate hypotheses to obtain the adapted profile scheme.
-/

import P.AdditionalResults.V.ValuationTransportAndLogJacobianProducts
import P.AdditionalResults.V.ValuationDominatedWronskianSpaces

set_option autoImplicit false
noncomputable section
namespace PartialHomomorphisms.AdaptedProfileReduction
open IntermediateField BoundContext UniformBounds2 GT Set DerivationHeights.Frame2.J
open Fintype (card)

theorem model_of_poleOrder (hPartialHom : PartialHomomorphisms.AdaptedProfileCondition) (finite_log_jacobian_witnesses : PartialHomomorphisms.FiniteLogJacobianWitnesses) (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) : PartialHomomorphisms.AdaptedProfileScheme := by
  intro Ω R _ _ _ _ ι _ J x hx hJ _ _ _ q t n y D _ tb co _
  refine ⟨fun I I' L L' _ _ _ _ _ e' e α O _ => ?_, ?_, hPartialHom Ω R ι J x hx hJ n y D co, fun m m0 r g hg => ?_⟩
  · refine congrArg (fun P : Prop => @ite ℕ P (Classical.propDecidable P) 1 0) (propext ⟨fun h i => ?_, fun h i => ?_⟩)
    · obtain ⟨i, rfl⟩ := e.surjective i
      exact (is_adapted_comap_iff (α : L →+* L') O J (e' (e i) ∘ x)).2 (h i)
    · exact (is_adapted_comap_iff (α : L →+* L') O J (e' (e i) ∘ x)).1 (h (e i))
  · obtain ⟨j, hj, x0⟩ := hx
    refine ⟨_, (fun i => x i / x j) ∘ (Fintype.equivFin ι).symm, fun O _ h => ?_⟩
    have o : IsAdapted J O.valuation x := ⟨j, hj, fun i => (valuation_le_iff_div_mem2 O x0).2 (by simpa using h (Fintype.equivFin ι i))⟩
    exact if_pos fun _ => o
  choose U T h using fun i => finite_log_jacobian_witnesses Ω R n y D co ι J x hx m m0 (g i) (hg i).1 (hg i).2
  obtain ⟨l, b, -, hb⟩ := ((finite_range t).union (finite_iUnion fun i => (T i).finite_toSet)).fin_param
  refine ⟨l, b, fun I _ _ => ⟨card I + card (Fin q) * m + m, fun L _ _ _ _ e _ K D' homogeneous_coefficients O o π p => ?_⟩⟩
  obtain ⟨β, -, -, hβ⟩ := exists_mem_valuation_eq_height (algebraMap Ω L ∘ b) O
  have H1 := one_le_height7 (algebraMap Ω L ∘ b) O
  have hc : ∀ c ∈ range t ∪ ⋃ i, (T i : Set Ω), O.valuation (algebraMap Ω L c) ≤ UniformBounds2.ht (algebraMap Ω L ∘ b) O := fun c hc => by
    obtain ⟨i, rfl⟩ := hb.ge hc
    exact valuation_le_inv_height (algebraMap Ω L ∘ b) O i
  have hT : ∀ i, ∀ c ∈ T i, O.valuation (algebraMap Ω L c) ≤ UniformBounds2.ht (algebraMap Ω L ∘ b) O := fun i c m => hc c (.inr (mem_iUnion.2 ⟨i, m⟩))
  choose u _ hu hu' using fun i => h (K i) (O.comap (e i : R →+* L))
  have dg : (Matrix.of fun a b => D' (.inl a) (algebraMap Ω L (t b))) = 1 := by
    ext a b
    exact (homogeneous_coefficients.dual (.inl a) (.inl b)).trans (by simp [Matrix.one_apply])
  have hDual := (UniformBounds2.WronskianHeightBounds.det_sum_elim_eq_mul_prod tb co.homogeneous_coefficients e homogeneous_coefficients.dual).2.2 t u
  rw [dg, Matrix.det_one, one_mul] at hDual
  obtain ⟨a, a'⟩ := height_conductor_bound_prod hDualDerivations hJacobianOrBasis hAdaptedBasisProps homogeneous_coefficients o p (m := m) (algebraMap Ω L ∘ t) (fun i b => e i (u i b)) (fun i => e i (map_log_jacobian_det D (u i))) (fun i => e i (g (K i))) hDual
    (fun a => ⟨(map_ne_zero _).2 (tb.1.ne_zero a), hc _ (.inl ⟨a, rfl⟩)⟩) fun i => by
      have r := translateWitt (e i) O H1 (hT _) (hu i)
      rwa [log_jacobian_eq_det_div_prod, map_div₀, map_prod] at r
  refine eq_zero_of_zsmul_eq_zero p hβ H1 a fun h1 off => a' h1 fun i c => valuation_map_eq_one_of_comap2 (e i : R →+* L) O (hu' i (fun c m => ?_) ((is_adapted_comap_iff _ O J x).2 (off i)) c)
  exact (O.valuation_le_one_iff _).1 ((congrArg O.valuation ((e i).commutes c)).trans_le ((hT _ c m).trans_eq h1))
end PartialHomomorphisms.AdaptedProfileReduction
