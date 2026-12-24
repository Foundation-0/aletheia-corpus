/- Reading edition
Derives a further uniform statement from the group-structure hypothesis and an auxiliary
input by enlarging the constant by three.
-/

import P.PureShimura.G.GaloisTransportOfWittFamilies
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.A
open Matrix Datum2 K
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex SubFamily inSomeLocalChart GaussianRayAgreement)
section
variable {n l m : ℕ} {H : Transfer4.WeightedLieData n l} {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
end
variable {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q P' Q' : CoordinateFamily e} {y y' : Vec2 D.n ℝ}
  {a u η : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {c : GaussianRayAgreement e.w C e.s 3} {h : SquareMatrix e.s.N ℂ} {τ τ₂ : ℂ ≃+* ℂ} {τ' τ₂' : e.w.V →+* e.w.V}
variable (h3 : 3 < p) (fn : GaloisTransportOfHomomorphisms) (G : TaggedIndex e τ τ')
include h3 fn G
omit h3 fn G
theorem derived_statement_of_group (grp : GroupStructureAndHeckeTori) (fn : GaloisTransportOfHomomorphisms) : FrobeniusTransportCompatible := fun D C g selectionMatrix => by
  obtain ⟨c1, -, grp⟩ := grp D C g selectionMatrix
  refine ⟨c1 + 3, by omega, fun p _ e he hc f P => ?_⟩
  obtain ⟨-, G2, hG2Mem, hG2Bound, -⟩ := grp p e he (by omega)
  have h3 : 3 < p := by omega
  obtain ⟨⟨_, G'⟩, G⟩ := exists_taggedIndex_pow h3 fn hG2Bound
  obtain ⟨τ', G⟩ := G f
  have co : ∀ (f : ℕ) a, ((e.σ ^ f : e.K ≃+* e.K) a : ℂ) = (e.v.σ ^ f : ℂ ≃+* ℂ) a := fun f a => by
    induction f with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ f ih => rw [pow_succ', pow_succ']; exact (e.hK.1 _).trans (congrArg e.v.σ ih)
  exact ⟨fun c x h u => (exists_transport_of_chartPoint h3 fn G u).imp fun _ t => t.1, fun P' s => ⟨fun Q Q' s' =>
    ⟨eq_of_eq_source h3 fn G s s', rel_of_transport h3 fn G s s', formAlgebra_of_transport h3 fn G s s'⟩, fun η g => transport_mul_right h3 fn G (liftCondition_of_denominator_bounds hG2Mem) s (G2 g),
    transport_left_mul s _ (co f), fun P'' s' => by rw [pow_succ']; exact transport_comp2 h3 fn G G' s s', fun h b => maskIndex_of_transport h3 fn G s _ (co f) fun a =>
      RingEquiv.congr_fun ((pow_succ e.σ f).symm.trans (pow_succ' e.σ f)) a⟩⟩
end PureShimura2.LatticeModel.A
