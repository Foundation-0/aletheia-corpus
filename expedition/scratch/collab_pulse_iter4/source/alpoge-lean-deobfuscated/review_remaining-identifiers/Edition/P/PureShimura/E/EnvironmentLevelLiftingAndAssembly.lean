/- Reading edition
Provides lifting lemmas turning quantified statements over indices, weights, local data,
and environments into environment-level properties, then combines uniqueness inputs to
build the core structure and deduce compatibility over covers.
-/

import P.PureShimura.F.FrobeniusLiftingTransportFacts
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.ChevalleyRelationsWithScaleBound
import P.PureShimura.C.CrystallinePairRelationAxioms
import P.PureShimura.T.TransportPackageFromTopInputs
import P.PureShimura.L.LevelledUniformPrimeBounds
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over)
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] {e : Environment D 𝒞 p}
theorem lift_from_index_family {degreeBound24 : ℕ} {kernelBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q : ∀ {n l : ℕ}, Transfer4.WeightedLieData n l → ℕ → FiniteGrowthAlgebra.AuxVar2 l → Prop} (h : FiniteGrowthAlgebra.boundedConstantStatement (degree18 := degreeBound24) (Sₜ := kernelBounds) Q) : LevelledUniform (degree18 := (Nat.mul 30 (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) degreeBound24))) (Sₜ := kernelBounds) fun {_ _ p _} e => ∃ c, c < p ∧ Q e.H c ⊤ :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h _ _ g.H g.hH.1; ⟨c, h0, fun _ _ _ t l => by subst t; exact ⟨c, l, u ⊤⟩⟩
theorem lift_from_weight_family {degreeBound24 : ℕ} {kernelBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q : ∀ (_ : ℕ) {n l : ℕ}, Transfer4.WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop} (h : forAllLargePrimesWeight (degree18 := degreeBound24) (Sₜ := kernelBounds) Q) :
    LevelledUniform (degree18 := (Nat.mul 810000 (Nat.add (PureShimuraBounds2.Y.affineLineGrading 2) degreeBound24))) (Sₜ := kernelBounds) fun {_ _ p _} e => ∃ c, Q p e.H e.μ ⊤ c := PureShimura2.LatticeModel.X.LevelledUniform.up ( (lift_from_index_family h).mono fun e ⟨c, l, u⟩ => ⟨c, u _ _ fact_prime l (abs_weight_dot_le_one e.toTaggedSlotIndex)⟩)
theorem lift_from_loc_family {degreeBound24 : ℕ} {kernelBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : forAllLargePrimesLoc (degree18 := degreeBound24) (Sₜ := kernelBounds) Q) : LevelledUniform (degree18 := (Nat.mul 30 (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) degreeBound24))) (Sₜ := kernelBounds) fun e => ∃ c, Q e.toLoc c :=
  fun _ _ g _ => let (.intro (b := _) c ⟨h0, u⟩) := h g.toTaggedSlotIndex; ⟨c, h0, fun _ _ e t l => by subst t; exact ⟨c, u _ e.toLoc rfl l⟩⟩
theorem lift_from_env_family {degreeBound24 : ℕ} {kernelBounds : PureShimuraBounds2.Y.KernelTestBounds} {Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop} (h : forAllLargePrimesEnv (degree18 := degreeBound24) (Sₜ := kernelBounds) Q) : LevelledUniform (degree18 := (Nat.mul 30 (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) degreeBound24))) (Sₜ := kernelBounds) fun e => ∃ c, Q e c :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := h D C g s; ⟨c, h0, fun p _ e t l => ⟨c, u p e t l⟩⟩
theorem core_structure_of_uniqueness (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (w : boundedFiberWitnesses) : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) KeyAssumptions := PureShimura2.LatticeModel.X.LevelledUniform.up ( ((lift_from_weight_family (Witness.core_structure_of_uniqueness ty nat hgZero2)).conj2 ((lift_from_weight_family fb).conj2
  (lift_from_index_family FiniteGrowthAlgebra.chevalley_relations_holds))).mono fun _ ⟨⟨_, k⟩, ⟨_, f⟩, _, l, r⟩ => ⟨k, f, w, fun F _ A j h => (r F A (withinBounds_of_map w l j h)).2.1⟩)
variable {L L' d : ℕ} {a : GaussianRayAgreement e.w 𝒞 e.s L} {b : GaussianRayAgreement e.w 𝒞 e.s L'} {A B : Type} [CommRing A] [CommRing B] {I : Ideal A} {π : A}
  {x x' x'' : a.R →+* A} {Y Y' G G' k : SquareMatrix e.s.N A} {φ : A →+* A} {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {α : SquareMatrix D.n ℚ}
namespace KeyAssumptions
variable (κ : KeyAssumptions e)
include κ
variable (ha : a ∈ e.𝒜 L)
include ha
section
variable (P : isChartPlace p I π) (m : AsympMonotone (Ideal.span {π}) x x')
include P m
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end
section
variable (P : TorsionApproximation p A) (l : Lift p φ)
include P l
variable (hb : b ∈ e.𝒜 L') (c : d.Coprime p) (h : IsBoundedIsogeny D D d α) (o : Over a b η g α)
include hb c h o
end
variable (hb : b ∈ e.𝒜 L') (o : Over a b η g α)
include hb o
end KeyAssumptions
theorem over_compatibility_of_structure (k : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 4)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) KeyAssumptions) : OverCompatibility := PureShimura2.LatticeModel.forAllLargePrimesEnv.up ( k.mono fun _ κ _ _ _ ha _ hb _ _ _ _ c h o _ _ _ =>
  ⟨fun _ _ _ P l => κ.frobeniusGauge_pullback_iff ha P l hb c h o, fun _ _ _ _ P m => κ.transport_pullback ha P m hb o⟩)
end PureShimura2.LatticeModel.X
