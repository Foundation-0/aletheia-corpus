import Mathlib
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.G.EtaleDerivationAndModularRelation

open KaehlerDifferential

theorem deriv_eq_of_unramified (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyUnramified A B] (D₁ D₂ : Derivation R B B)
    (h : ∀ a : A, D₁ (algebraMap A B a) = D₂ (algebraMap A B a)) : D₁ = D₂ := by
  let E : Derivation A B B :=
    { toFun := fun x => D₁ x - D₂ x
      map_add' := fun x y => by simp only [map_add]; abel
      map_smul' := fun a x => by
        simp only [Algebra.smul_def, RingHom.id_apply, Derivation.leibniz, h a]
        simp only [Algebra.algebraMap_self, RingHom.id_apply]
        ring
      map_one_eq_zero' := by simp
      leibniz' := fun x y => by
        simp only [Derivation.leibniz, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk]
        ring }
  ext x
  have hE : E x = 0 := by
    rw [← Derivation.liftKaehlerDifferential_comp_D E x, Subsingleton.elim (D A B x) 0, map_zero]
  exact sub_eq_zero.mp hE

theorem deriv_exists_of_etale (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyEtale A B] (D : Derivation R A A) :
    ∃ D' : Derivation R B B, ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a) := by
  let f : Ω[A⁄R] →ₗ[A] B := Algebra.linearMap A B ∘ₗ D.liftKaehlerDifferential
  let g : Ω[B⁄R] →ₗ[B] B :=
    f.liftBaseChange B ∘ₗ (tensorKaehlerEquivOfFormallyEtale R A B).symm.toLinearMap
  refine ⟨g.compDer (KaehlerDifferential.D R B), fun a => ?_⟩
  simp [g, f, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem deriv_unique_of_etale (R A B : Type) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
    [Algebra.FormallyEtale A B] (D : Derivation R A A) :
    ∃! D' : Derivation R B B, ∀ a : A, D' (algebraMap A B a) = algebraMap A B (D a) := by
  obtain ⟨D', hD'⟩ := deriv_exists_of_etale R A B D
  exact ⟨D', hD', fun D'' h'' =>
    deriv_eq_of_unramified R A B D'' D' fun a => by rw [h'', hD']⟩

end IsogenyEstimate.G.EtaleDerivationAndModularRelation

namespace IsogenyEstimate.G

theorem G1i_holds : IsogenyEstimate.G.G1i := by
  unfold IsogenyEstimate.G.G1i
  intro R A B _ _ _ _ _ _ _ M _ D
  have := Algebra.FormallyEtale.of_isLocalization (Rₘ := B) M
  exact EtaleDerivationAndModularRelation.deriv_unique_of_etale R A B D

theorem derivationExtendsUniquely_holds : IsogenyEstimate.G.DerivationExtendsUniquely := by
  unfold IsogenyEstimate.G.DerivationExtendsUniquely
  intro R K L _ _ _ _ _ _ _ _ _ D
  have : Algebra.IsSeparable K L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have := Algebra.FormallyEtale.of_isSeparable K L
  exact EtaleDerivationAndModularRelation.deriv_unique_of_etale R K L D

end IsogenyEstimate.G
