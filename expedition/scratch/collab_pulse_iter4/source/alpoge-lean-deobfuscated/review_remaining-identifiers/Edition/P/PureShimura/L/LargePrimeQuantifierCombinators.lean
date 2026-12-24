/- Reading edition
Provides combinators for statements holding for all sufficiently large primes, including
introduction from pointwise proofs, modus ponens between two such statements, and transfer
from local and weight-level versions.
-/

import P.PureShimura.P.PadicChartAndGaugeBasicLemmas
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.CrystalChartTransportAxioms
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer
open Matrix LatticeModel LatticeModel.K LatticeModel.A LatticeModel.TriBits Datum2
open Lie (isAutomorphismMatrix)
open Transfer4 (WeightedLieData)
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex Over PreservesIntegralityOnKernel)
open Ideal (mem_span_singleton)
section
variable {P : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → ℕ → Prop}
  {Q : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime], Environment D C p → Prop}
theorem forAllLargePrimesEnv_of_forall (h : ∀ D C p [Fact p.Prime] (e : Environment D C p), Top.IsVariableOrZero D → 3 < p → Q e) : forAllLargePrimesEnv (degree18 := (Nat.mul 30 (PureShimuraBounds2.Y.affineLineGrading 1))) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => Q e :=
  fun D C _ s => ⟨3, three_pos, fun p _ e _ l => h D C p e s l⟩
theorem forAllLargePrimesEnv_mp {baseLevel2 otherLevel : ℕ} {kernelBounds otherKernelBounds : PureShimuraBounds2.Y.KernelTestBounds} (h : forAllLargePrimesEnv (degree18 := baseLevel2) (Sₜ := kernelBounds) P) (k : forAllLargePrimesEnv (degree18 := otherLevel) (Sₜ := otherKernelBounds) fun e _ => ∀ c, P e c → Q e) : forAllLargePrimesEnv (degree18 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) baseLevel2) otherLevel))) (Sₜ := (kernelBounds).conj2 (otherKernelBounds)) fun e _ => Q e := fun D C g s =>
  let (.intro (b := _) c ⟨_, h⟩) := h D C g s
  let (.intro (b := _) c' ⟨_, k⟩) := k D C g s
  ⟨c + c', by omega, fun p _ e u l => k p e u (by omega) c (h p e u (by omega))⟩
end
theorem forAllLargePrimesEnv_of_loc {baseLevel2 : ℕ} {kernelBounds : PureShimuraBounds2.Y.KernelTestBounds} {P : ∀ {p : ℕ}, Loc p → ℕ → Prop} (h : forAllLargePrimesLoc (degree18 := baseLevel2) (Sₜ := kernelBounds) P) : forAllLargePrimesEnv (degree18 := (Nat.mul 30 (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) baseLevel2))) (Sₜ := kernelBounds) fun e c => P e.toLoc c := fun _ _ g _ =>
  (h g.toTaggedSlotIndex).imp_of_const fun _ h => ⟨h.1, fun p _ e u l => h.2 p e.toLoc (congrArg DominatesLogIterates.toTaggedSlotIndex u) l⟩
theorem forAllLargePrimes_of_weight {baseLevel2 : ℕ} {kernelBounds : PureShimuraBounds2.Y.KernelTestBounds} {P : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop} (h : forAllLargePrimesWeight (degree18 := baseLevel2) (Sₜ := kernelBounds) P) :
    forAllLargePrimesLoc (degree18 := (Nat.mul 30 (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) baseLevel2))) (Sₜ := kernelBounds) fun {p} e c => P p e.H e.μ ⊤ c := fun s => (h _ _ s.H s.hH.1).imp_of_const fun c h => ⟨h.1, fun p e u l => by
  subst u
  exact h.2 ⊤ p e.μ e.v.hp.1 l (abs_weight_dot_le_one2 e.toTaggedSlotIndex)⟩
variable {p : ℕ}
section
variable {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V V' T : degreeFactor2 p W m}
variable (w : IsPadicHenselRing p W)
include w
end
section
variable {n l m m' : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B]
  {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {g g' G G' G'' : SquareMatrix n A} {φ : A →+* A}
end
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} [Fact p.Prime] {e : Environment D 𝒞 p} {α β : SquareMatrix D.n ℚ} {d L L' N : ℕ} {A B : Type} [CommRing A] [CommRing B]
  {a a' : LevelStructure2 e L} {b : LevelStructure2 e L'} {κ : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {y : Vec2 D.n ℝ}
end PureShimura2.FrobeniusChartsAndTransfer
