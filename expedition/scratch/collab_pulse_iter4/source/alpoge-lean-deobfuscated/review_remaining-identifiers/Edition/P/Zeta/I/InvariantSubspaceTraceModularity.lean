/- Reading edition
Proves trace invariance under intertwining equivalences and the inclusion–exclusion
identity for traces on sums and intersections of invariant subspaces.
-/

module

public import P.Zeta.R.RegularActionAndFixedSubspaces
public import P.Zeta.T.TraceDecompositionAlongSubspaces
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace ZetaTheory.ZetaQuotients

namespace SubspaceTraceIdentities

theorem trace_eq_of_intertwining_equiv {M N : Type*} [AddCommGroup M] [Module ℂ M]
    [FiniteDimensional ℂ M] [AddCommGroup N] [Module ℂ N] [FiniteDimensional ℂ N]
    (e : M ≃ₗ[ℂ] N) (g : M →ₗ[ℂ] M) (h : N →ₗ[ℂ] N) (he : ∀ x, e (g x) = h (e x)) :
    LinearMap.trace ℂ M g = LinearMap.trace ℂ N h := by
  have hc : h = e.conj g := by
    ext y
    rw [LinearEquiv.conj_apply]
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [he, LinearEquiv.apply_symm_apply]
  rw [hc, LinearMap.trace_conj']

theorem subspace_trace_eq_trace_restrict {X : Type*} [AddCommGroup X] [Module ℂ X] (f : X →ₗ[ℂ] X)
    (U : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) :
    subspaceTrace U f = LinearMap.trace ℂ U (f.restrict hU) := by
  unfold subspaceTrace
  rw [dif_pos hU]

end SubspaceTraceIdentities

open SubspaceTraceIdentities in
theorem subspace_trace_sup_add_inf {X : Type*} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (f : X →ₗ[ℂ] X) (U V : Submodule ℂ X) (hU : ∀ x ∈ U, f x ∈ U) (hV : ∀ x ∈ V, f x ∈ V) :
    subspaceTrace (U ⊔ V) f + subspaceTrace (U ⊓ V) f = subspaceTrace U f + subspaceTrace V f := by
  rw [sup_comm U V, inf_comm U V]
  have hW : ∀ x ∈ V ⊔ U, f x ∈ V ⊔ U := by
    intro x hx
    obtain ⟨v, hvMem, u, hu, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (hV v hvMem) (hU u hu)
  have hI : ∀ x ∈ V ⊓ U, f x ∈ V ⊓ U := fun x hx =>
    Submodule.mem_inf.2 ⟨hV x (Submodule.mem_inf.1 hx).1, hU x (Submodule.mem_inf.1 hx).2⟩
  have hU₁ : ∀ x ∈ Submodule.comap (V ⊔ U).subtype U,
      f.restrict hW x ∈ Submodule.comap (V ⊔ U).subtype U := fun x hx => hU x.1 hx
  have hInter : ∀ x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U,
      f.restrict hV x ∈ Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U :=
    fun x hx => Submodule.mem_inf.2
      ⟨hV x.1 (Submodule.mem_inf.1 hx).1, hU x.1 (Submodule.mem_inf.1 hx).2⟩
  have hTraceSplitW := trace_eq_restrict_add_quotient (f.restrict hW) _ hU₁
  have hTraceSplitV := trace_eq_restrict_add_quotient (f.restrict hV) _ hInter
  have t1 := trace_eq_of_intertwining_equiv (Submodule.comapSubtypeEquivOfLe (le_sup_right : U ≤ V ⊔ U))
    ((f.restrict hW).restrict hU₁) (f.restrict hU) (fun x => Subtype.ext rfl)
  have t2 := trace_eq_of_intertwining_equiv
    ((LinearEquiv.ofEq (Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U)
      (Submodule.comap V.subtype (V ⊓ U)) (Submodule.comap_inf V U V.subtype).symm).trans
      (Submodule.comapSubtypeEquivOfLe (inf_le_left : V ⊓ U ≤ V)))
    ((f.restrict hV).restrict hInter) (f.restrict hI) (fun x => Subtype.ext rfl)
  have hQuotEq := trace_eq_of_intertwining_equiv (LinearMap.quotientInfEquivSupQuotient V U)
    ((Submodule.comap V.subtype V ⊓ Submodule.comap V.subtype U).mapQ _ (f.restrict hV) hInter)
    ((Submodule.comap (V ⊔ U).subtype U).mapQ _ (f.restrict hW) hU₁) (by
      intro q
      obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rfl)
  rw [subspace_trace_eq_trace_restrict f _ hW, subspace_trace_eq_trace_restrict f _ hI, subspace_trace_eq_trace_restrict f _ hU, subspace_trace_eq_trace_restrict f _ hV]
  linear_combination hTraceSplitW - hTraceSplitV + t1 - t2 - hQuotEq

end ZetaTheory.ZetaQuotients
