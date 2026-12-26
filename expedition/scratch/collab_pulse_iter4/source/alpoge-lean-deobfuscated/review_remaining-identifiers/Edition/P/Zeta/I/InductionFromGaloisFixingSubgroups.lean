/- Reading edition
Proves surjectivity of Galois restriction maps and relates induced representations to
invariant dimensions and one-dimensional characters of fixing subgroups.
-/

module

public import P.Zeta.I.InducedRestrictedCharacter

@[expose] public section

namespace ZetaTheory.GaloisInduction

open NumberField

variable {K L M : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]
  [Algebra K L] [Algebra K M] [Algebra L M] [IsScalarTower K L M] [IsGalois K L] [IsGalois K M]
  {V : Type} [AddCommGroup V] [Module ℂ V]

namespace FixingSubgroupInduction

variable (L M) in
noncomputable def restrictGaloisHom2 : fixingSubgroup3 K M →* Gal(L/K) :=
  (AlgEquiv.restrictNormalHom L).comp toRelativeGalHom

theorem to_relative_gal_hom_surjective : Function.Surjective (toRelativeGalHom (K := K) (L := M)) := by
  intro σ
  refine ⟨⟨AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (fun q => ?_), fun x => σ.commutes x⟩, ?_⟩
  · rw [eq_ratCast (algebraMap ℚ M) q]
    exact map_ratCast σ.toRingEquiv q
  · ext x
    rfl

theorem fixing_restriction_surjective : Function.Surjective (restrictGaloisHom2 (K := K) L M) := by
  intro g
  obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := L) M g
  obtain ⟨h, rfl⟩ := to_relative_gal_hom_surjective (K := K) (M := M) σ
  exact ⟨h, rfl⟩

theorem trace_eq_det_of_finrank_one (h1 : Module.finrank ℂ V = 1) (φ : V →ₗ[ℂ] V) :
    LinearMap.trace ℂ V φ = LinearMap.det φ := by
  haveI : Module.Finite ℂ V := Module.finite_of_finrank_eq_succ h1
  let b := Module.finBasisOfFinrankEq ℂ V h1
  rw [LinearMap.trace_eq_matrix_trace ℂ b, ← LinearMap.det_toMatrix b, Matrix.trace_fin_one,
    Matrix.det_fin_one]

end FixingSubgroupInduction

open FixingSubgroupInduction

theorem exists_induced_rep_same_invariants (hI : inducedRepresentationExists) [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ' : Representation ℂ Gal(M/ℚ) W),
      (∀ g, ρ'.character g = inducedRestrictedCharacter M ρ g) ∧
        Module.finrank ℂ ρ'.invariants = Module.finrank ℂ ρ.invariants := by
  let τ : Representation ℂ (fixingSubgroup3 K M) V := MonoidHom.comp ρ (restrictGaloisHom2 L M)
  have hinv : τ.invariants = ρ.invariants := by
    ext v
    simp only [Representation.mem_invariants]
    constructor
    · intro h g
      obtain ⟨x, rfl⟩ := fixing_restriction_surjective (K := K) (L := L) (M := M) g
      exact h x
    · intro h x
      exact h (restrictGaloisHom2 L M x)
  obtain ⟨W, instAddCommGroupW, instModuleW, instFiniteDimensionalW, ρ', hch, hdim⟩ := hI Gal(M/ℚ) (fixingSubgroup3 K M) V τ
  refine ⟨W, instAddCommGroupW, instModuleW, instFiniteDimensionalW, ρ', fun g => ?_, ?_⟩
  · rw [hch]
    rfl
  · rw [hdim, hinv]

theorem induced_char_eq_of_finrank_one [FiniteDimensional ℂ V] (ρ : Representation ℂ Gal(L/K) V)
    (h1 : Module.finrank ℂ V = 1) :
    ∃ ψ : fixingSubgroup3 K M →* ℂˣ, ∀ g, inducedRestrictedCharacter M ρ g = inducedCharacter (fixingSubgroup3 K M) ψ g := by
  refine ⟨(Units.map (LinearMap.det : (V →ₗ[ℂ] V) →* ℂ)).comp
    ((Representation.asGroupHom ρ).comp (restrictGaloisHom2 L M)), fun g => ?_⟩
  refine congrArg (fun F => inducedFunction2 (fixingSubgroup3 K M) F g) (funext fun h => ?_)
  simp only [pullbackClassFunction, representationTrace, MonoidHom.comp_apply, Units.coe_map,
    Representation.asGroupHom_apply]
  exact trace_eq_det_of_finrank_one h1 _

end ZetaTheory.GaloisInduction
