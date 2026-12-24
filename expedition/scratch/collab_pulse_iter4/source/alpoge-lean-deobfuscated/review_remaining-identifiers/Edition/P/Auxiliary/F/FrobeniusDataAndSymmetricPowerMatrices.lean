/- Reading edition
Defines integer-step filtrations, symmetric-power matrices from linear forms of two-by-two
matrices, truncation and selection matrices, and Frobenius data with identity and
perfect-field instances plus iterated maps on the projective line.
-/

module

public import P.Analytic.L.LibraryRootAggregator

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

def IsFiltration.toFiltration3 {L : Type*} [CompleteValuedLattice L] {f : ℝ → L} (h : IsFiltration f) : Filtration2 L := Filtration2.of_dist_le2 f h
@[simp] theorem IsFiltration.toFiltration_step {L : Type*} [CompleteValuedLattice L] {f : ℝ → L} (h : IsFiltration f) (a : ℝ) :
    h.toFiltration3.step a = f a := rfl
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

open Classical in
def productSub {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).comap2 fun (_ : Unit) i => if i = j then 1 else 0
def IsIntegerStep (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
def normalizeTrunc (R : ℕ) (z : M.F) : M.F := (z.truncate2 R).discretize 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
def linearForm (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
def symPowMatrix (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A :=
  fun i j =>
  (linearForm g 0 ^ (j : ℕ) * linearForm g 1 ^ (e - 1 - j)).coeff i
def evalRow (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A :=
  fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
def multMatrix (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A :=
  fun r i => (q * X ^ (i : ℕ)).coeff r
def shiftMatrix (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A :=
  fun i j => if (i : ℕ) = j then 1 else 0
def coord2 (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A :=
  fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
def kernelVector (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
def chartMatrix (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K :=
  s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def point2 (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def truncInvSymPow (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K :=
  trunc K q e * (symPowMatrix g e)⁻¹

structure FrobeniusData (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  hPointwiseEq3 : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace FrobeniusData
def one2 (K : Type) [Field K] : FrobeniusData K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def iterateFrobenius2 (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : FrobeniusData K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : FrobeniusData K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
def onePointInverseIterate (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem qpow_pos (f : ℕ) : 0 < Λ.Q f :=
  Nat.cast_pos.2 (pow_pos Λ.q_pos f)
@[simp] theorem one_qpow (f : ℕ) : (one2 K).Q f = 1 := by
  simp [Q, one2]
end FrobeniusData

end LocalModels
end AuxiliaryTheory
