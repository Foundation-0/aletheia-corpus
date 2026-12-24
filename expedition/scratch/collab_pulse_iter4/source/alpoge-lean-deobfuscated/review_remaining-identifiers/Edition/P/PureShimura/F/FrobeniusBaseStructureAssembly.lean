/- Reading edition
Upgrades the core structure using Frobenius lift existence and deformation uniqueness, and
proves a transport statement along covers for points satisfying the adjusted-degree
transfer property.
-/

import P.PureShimura.P.PowerSeriesFrobeniusForwardSteps
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LeveledPairNormalFormStatements
import P.PureShimura.F.FrameMatrixTranslationStability
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
section
variable {n l p : ℕ} {H : Transfer4.WeightedLieData n l} {μ : Fin l → ℤ} {A B : Type} [CommRing A] [CommRing B] {X' Y G G₁ k : SquareMatrix n A}
end
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p}
theorem base_structure_of_frobenius (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) KeyAssumptions) (power_series_lift_properties : PowerSeriesLiftProperties) (frobenius_power_series_extension : FrobeniusDeformationUnique) : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 5)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) LiftingHypothesesWithPairs := PureShimura2.LatticeModel.X.LevelledUniform.up ( (k.conj2 ((lift_from_weight_family frobenius_power_series_extension).conj2 (lift_from_weight_family (leveled_pair_projection_bound power_series_lift_properties)))).mono
  fun _ ⟨κ, ⟨_, v⟩, _, u⟩ => ⟨κ, power_series_lift_properties, v, fun r N 𝔞 => let ⟨_, _, _, w, w', _, s, t, _⟩ := 𝔞.ok
    let ⟨h1, h2, h3, _⟩ := (u _ _ N _ _ _ κ.hasFrobenius s).2.2 1 _ _ _ _ r.scale2.1 t; ⟨h1, h2 ▸ w, h3 ▸ w'⟩⟩)
variable {L L' N d : ℕ} {r : IsRegularCoweight e.toLoc} {𝔞 : firstCoordsSubmodule r N} {P P' Q Q' : CoordinateFamily e}
namespace LiftingHypothesesWithPairs
variable (κ : LiftingHypothesesWithPairs e)
include κ
section
variable {a : GaussianRayAgreement e.w 𝒞 e.s L} (ha : a ∈ e.𝒜 L) {G k : SquareMatrix e.s.N (FormalCoordinateData 1 e.W)} {f : a.R →+* FormalCoordinateData 1 e.W}
include ha
end
variable {a a' c : GaussianRayAgreement e.w 𝒞 e.s (3 * L)} {x : a.R →+* e.W} {x' : a'.R →+* e.W}
theorem over_transport_of_adjusted_degree (hBase77 : holdsAt (rfl : AdjustedDegreeOverTransfer = LevelledUniform (degree18 := _) (Sₜ := _) _) e) (cp : L.Coprime p) (hc : c ∈ e.𝒜 _) {η g x'' E} (o : Over c a' η g 1)
    (w : c.On2 (e.ι.comp x'') Q.y E) (s : 𝔞.ForwardStep a a' x (x''.comp η) P Q) : 𝔞.ForwardStep a c x x'' P Q := by
  obtain ⟨ha, ha', hE, mQ, f, k, f', k', rfl, e', T, ⟨F', W'⟩, z, Y, t, ψ⟩ := s
  have c1 := Nat.coprime_one_left p
  have hThreeDvd := dvd_mul_right 3 L
  have wn := gateInput_map2 (κ.transcendenceRank2 r N 𝔞).1.wn.2 (r.φ₁ ^ N : _ →+* _)
  have hConstantCoeff := frobeniusGauge_map F' constantCoeff (frobenius_comp_constantCoeff r)
  rw [e'] at hConstantCoeff W'
  obtain ⟨⟨f₁, k₁⟩, ⟨F₁, rfl, e₁⟩, -⟩ := κ.existsUnique_lift2 (r := r) hc wn ((κ.frobeniusGauge_pullback_iff hc κ.hasFrobenius κ.lift13 ha' c1 absoluteHeight_self o).2 hConstantCoeff)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((κ.existsUnique_lift2 ha' wn hConstantCoeff).unique (y₁ := (_, _)) (y₂ := (_, _))
    ⟨κ.frobeniusGauge_pullback hc κ.pS (κ.hLift25 r) ha' c1 absoluteHeight_self o F₁, rfl, Matrix.map_mul.trans ((congrArg (· * _) e₁).trans
      ((mul_assoc _ _ _).trans ((congrArg _ (map_mul_inv_eq_one2 _)).trans (mul_one _))))⟩ ⟨F', e', rfl⟩)
  have pd := κ.posDef_succ_smul_sub_of_form_le r.of_boundedStrip.1
  obtain ⟨z, m, rfl⟩ := κ.main_bound_of_auxiliary_inputs hc (x := r.ι.comp f₁) pd ha' o (t (.id _)).1
  obtain ⟨Y₁, t₁⟩ := κ.exists_lift8 hc pd m
  obtain rfl := κ.transport_unique ha' pd (t (.id _)).1 (κ.transport_pullback hc pd m ha' o t₁) t
  obtain ⟨_, _, _, -, -, -, -, -, hs, -⟩ := 𝔞.ok
  obtain ⟨G₁, fr, u⟩ := κ.exists_unit_weightMinor_twist ha T.1 hs
  refine ⟨ha, hc, hE, mQ, f, k, f₁, k₁, rfl, rfl, T, ⟨F₁, e₁ ▸ thetaData_over_pullback κ.monic_relation_bound hThreeDvd hThreeDvd o w W'⟩, z, Y₁, t₁,
    hBase77 L cp a ha _ _ _ (of_boundedStrip r) N a' ha' c hc η g _ _ G₁ z _ o fr u (κ.prob hc w pd m) ?_⟩
  convert ψ using 1
  have i := map_inv_mul_eq_one (g := g) (r.ι.comp f₁)
  simp only [Matrix.mul_inv_rev, inv_eq_left_inv (map_mul_inv_eq_one2 (g := g) f₁), Matrix.map_mul, mul_assoc]
  exact congrArg (fun M => g.1.map z * (Y₁ * M)) ((mul_assoc _ _ _).symm.trans ((congrArg (· * _) i).trans (one_mul _))).symm
end LiftingHypothesesWithPairs
end PureShimura2.LatticeModel.X
