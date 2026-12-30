module

public import AbcConjecture.Foundations.HadamardValuedLattices

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

def IsFil.fil {L : Type*} [RkLat L] {f : ℝ → L} (h : IsFil f) : Fil L := Fil.of f h
@[simp] theorem IsFil.fil_step {L : Type*} [RkLat L] {f : ℝ → L} (h : IsFil f) (a : ℝ) : h.fil.step a = f a := rfl

namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

open Classical in
def directSumSub {J : Type} [Fintype J] (A : J → M.Sub Unit) : M.Sub J :=
  ⨅ j, (A j).comap fun (_ : Unit) i => if i = j then 1 else 0
def IsIntegerLabel (z : M.F) (R : ℕ) : Prop :=
  (∀ a, z.step a = z.step (⌈a⌉ : ℤ)) ∧ z.step (-R) = ⊤ ∧ z.step (R + 1) = ⊥
def intPart (R : ℕ) (z : M.F) : M.F := (z.clip R).round 1 0 one_pos

section Ring
variable {A : Type} [CommRing A] {B : Type} [CommRing B]
def rowLinearForm (g : Matrix (Fin 2) (Fin 2) A) (i : Fin 2) : A[X] := C (g i 0) * X + C (g i 1)
def formMat (g : Matrix (Fin 2) (Fin 2) A) (e : ℕ) : Matrix (Fin e) (Fin e) A := fun i j =>
  (rowLinearForm g 0 ^ (j : ℕ) * rowLinearForm g 1 ^ (e - 1 - j)).coeff i
def evRow (p : A × A) (e : ℕ) : Matrix Unit (Fin e) A := fun _ i => p.1 ^ (i : ℕ) * p.2 ^ (e - 1 - i)
def mulBy (q : A[X]) (e e' : ℕ) : Matrix (Fin e') (Fin e) A := fun r i => (q * X ^ (i : ℕ)).coeff r
def mulLin (α β : A) (e : ℕ) : Matrix (Fin (e + 1)) (Fin e) A := fun i j =>
  (if (i : ℕ) = j + 1 then α else 0) + if (i : ℕ) = j then β else 0
def trunc (A : Type) [CommRing A] (q e : ℕ) : Matrix (Fin q) (Fin e) A := fun i j => if (i : ℕ) = j then 1 else 0
def coord (A : Type) [CommRing A] (e i : ℕ) : Matrix Unit (Fin e) A := fun _ j => if (j : ℕ) = i then 1 else 0
end Ring
def zeroPt (g : Matrix (Fin 2) (Fin 2) K) : K × K := (-g 0 1, g 0 0)
def nodeMat (s : OnePoint K) : Matrix (Fin 2) (Fin 2) K := s.elim !![0, 1; -1, 0] fun a => !![1, -a; 0, 1]
def pt (s : OnePoint K) : K × K := s.elim (1, 0) fun a => (a, 1)

def jetMat (g : Matrix (Fin 2) (Fin 2) K) (q e : ℕ) : Matrix (Fin q) (Fin e) K := trunc K q e * (formMat g e)⁻¹

structure Lev (K : Type) [Field K] where
  q : ℕ
  q_pos : 0 < q
  φ : K ≃+* K
  φ_eq : ∀ x, φ x = x ^ q
  poly : ∀ s, (X - C s) ^ q = X ^ q - C (φ s)
namespace Lev
def one (K : Type) [Field K] : Lev K := ⟨1, one_pos, RingEquiv.refl K, by simp, by simp⟩
def frob (K : Type) [Field K] (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] : Lev K :=
  ⟨p, (Fact.out : p.Prime).pos, frobeniusEquiv K p, fun _ => rfl, fun s => by
    rw [sub_pow_char, ← C_pow]; rfl⟩
variable (Λ : Lev K)
def Q (f : ℕ) : ℝ≥0 := (Λ.q ^ f : ℕ)
def up (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ^[f]
def root (f : ℕ) : OnePoint K → OnePoint K := OnePoint.map Λ.φ.symm^[f]
theorem Q_pos (f : ℕ) : 0 < Λ.Q f := by
  unfold Q; exact_mod_cast pow_pos Λ.q_pos f
@[simp] theorem one_Q (f : ℕ) : (one K).Q f = 1 := by simp [Q, one]
end Lev

end HarderNarasimhan
end AbcFoundations
