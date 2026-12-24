/- Reading edition
Defines a levelled variant of uniform statements over sufficiently large primes, with
monotonicity and conjunction rules, and shows the prime exceeds three at the lowest level.
-/

import P.PureShimura.C.CongruenceRelationsAndFrameOverMaps
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.X
open Matrix Datum2 K TriBits IsLocalRing
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement Over inSomeLocalChart)
open Transfer4 (queryKey)
abbrev LevelledUniform (degree18 : ℕ) (Sₜ : PureShimuraBounds2.Y.KernelTestBounds) (P : EnvironmentProperty) : Prop := forAllLargePrimesEnv (degree18 := degree18) (Sₜ := Sₜ) fun e _ => P e
theorem LevelledUniform.up {sourceLevel degree18 targetLevel : ℕ} {Sₜ sourceBounds : PureShimuraBounds2.Y.KernelTestBounds} {P} (hSource2 : LevelledUniform (degree18 := sourceLevel) (Sₜ := sourceBounds) P) [approachInst : PureShimuraBounds2.Y.Control Sₜ sourceBounds targetLevel]
    [PureShimuraBounds2.Y.Le (Nat.add sourceLevel targetLevel) degree18] : LevelledUniform (degree18 := degree18) (Sₜ := Sₜ) P := PureShimura2.LatticeModel.forAllLargePrimesEnv.up hSource2
theorem LevelledUniform.conj2 {degreeBound24 otherLevel2 : ℕ} {kernelBounds otherKernelBounds2 : PureShimuraBounds2.Y.KernelTestBounds} {P Q : EnvironmentProperty} (a : LevelledUniform (degree18 := degreeBound24) (Sₜ := kernelBounds) P) (b : LevelledUniform (degree18 := otherLevel2) (Sₜ := otherKernelBounds2) Q) : LevelledUniform (degree18 := (Nat.mul 30 (Nat.add (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) degreeBound24) otherLevel2))) (Sₜ := (kernelBounds).conj2 (otherKernelBounds2)) fun e => P e ∧ Q e := fun D C g s =>
  let (.intro (b := _) c ⟨h, u⟩) := a D C g s; let (.intro (b := _) c' ⟨_, v⟩) := b D C g s
  ⟨c + c', by omega, fun p _ e t l => ⟨u p e t (by omega), v p e t (by omega)⟩⟩
theorem LevelledUniform.mono {degreeBound24 : ℕ} {kernelBounds : PureShimuraBounds2.Y.KernelTestBounds} {P Q : EnvironmentProperty} (a : LevelledUniform (degree18 := degreeBound24) (Sₜ := kernelBounds) P) (h : ∀ {D : Datum2} {C : D.ThetaFamilyData} {p : ℕ} [Fact p.Prime] (e : Environment D C p), P e → Q e) : LevelledUniform (degree18 := (Nat.mul 30 (Nat.add (PureShimuraBounds2.Y.affineLineGrading 1) degreeBound24))) (Sₜ := kernelBounds) Q :=
  fun D C g s => let (.intro (b := _) c ⟨h0, u⟩) := a D C g s; ⟨c, h0, fun p _ e t l => h e (u p e t l)⟩
theorem levelled_prime_gt_three : LevelledUniform (degree18 := (PureShimuraBounds2.Y.affineLineGrading 1)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ _ p _} _ => 3 < p := fun _ _ _ _ => ⟨3, three_pos, fun _ _ _ _ l => l⟩
section
variable {R R' A B : Type} [CommRing R] [CommRing R'] [CommRing A] [CommRing B] {I J : Ideal A} {x y z : R →+* A}
end
variable {D : Datum2} {𝒞 : D.ThetaFamilyData} {p : ℕ}
variable {L L' M d d' : ℕ} {α β : SquareMatrix D.n ℚ} {y y' : Vec2 D.n ℝ} {γ : IntGL D.n}
variable [Fact p.Prime] {e : Environment D 𝒞 p} {a : GaussianRayAgreement e.w 𝒞 e.s L} {b : GaussianRayAgreement e.w 𝒞 e.s L'} {x x' : a.R →+* e.w.V} {E E' : EnvironmentMatrix e}
  {η : b.R →+* a.R} {g : GL (Fin e.s.N) a.R} {P Q T : CoordinateFamily e}
variable (h3 : 3 < p)
include h3
end PureShimura2.LatticeModel.X
