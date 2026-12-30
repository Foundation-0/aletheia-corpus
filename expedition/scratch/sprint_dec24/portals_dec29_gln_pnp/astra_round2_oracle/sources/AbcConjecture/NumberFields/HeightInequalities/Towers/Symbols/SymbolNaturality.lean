module
public import AbcConjecture.NumberFields.TorusDescent.Saturation

@[expose] public section

noncomputable section
namespace AbcNumberFields.TorusTowers
open Polynomial

namespace SymbolNaturality

variable {R S : Type} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]

theorem monicDerivative_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    monicDerivative n (g.map (φ : R →+* S)) = (monicDerivative n g).map (φ : R →+* S) := by
  ext i
  simp [monicDerivative, Polynomial.coeff_smul, coeff_derivative, coeff_map, map_mul]

theorem companion_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    companion n (g.map (φ : R →+* S)) = (companion n g).map φ := by
  ext i j
  simp only [companion, Matrix.of_apply, Matrix.map_apply, coeff_map]
  split_ifs <;> simp

omit [Algebra ℚ R] [Algebra ℚ S] in
theorem aeval_map_matrix (φ : R →+* S) {n : ℕ} (M : Matrix (Fin n) (Fin n) R) (p : R[X]) :
    aeval (M.map φ) (p.map φ) = (aeval M p).map φ := by
  have hc : (algebraMap S (Matrix (Fin n) (Fin n) S)).comp φ =
      φ.mapMatrix.comp (algebraMap R (Matrix (Fin n) (Fin n) R)) := by
    ext r i j
    simp only [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.algebraMap_eq_diagonal, Matrix.map_apply,
      Matrix.diagonal_apply, Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    split_ifs <;> simp
  rw [aeval_def, aeval_def, eval₂_map, hc, ← RingHom.mapMatrix_apply]
  exact (hom_eval₂ p _ φ.mapMatrix M).symm

theorem criticalValues_map (φ : R →ₐ[ℚ] S) (n k : ℕ) (g : R[X]) :
    criticalValues n k (g.map (φ : R →+* S)) = (criticalValues n k g).map (φ : R →+* S) := by
  rw [criticalValues, criticalValues, monicDerivative_map, companion_map, hasseDeriv_map,
    ← Matrix.charpoly_map]
  congr 1
  exact aeval_map_matrix (φ : R →+* S) _ _

theorem symbols_map (φ : R →ₐ[ℚ] S) (n : ℕ) (g : R[X]) :
    symbols n (g.map (φ : R →+* S)) = (symbols n g).map φ := by
  induction n generalizing g with
  | zero => simp [symbols]
  | succ n ih =>
    simp only [symbols, List.map_append, List.map_map, List.map_flatMap, monicDerivative_map, ih,
      criticalValues_map]
    have hc : (g.map (φ : R →+* S)).coeff = φ ∘ g.coeff := funext fun i => coeff_map _ _
    rw [hc]

theorem length_symbols (n : ℕ) (g : R[X]) : (symbols n g).length + 1 = (n + 1).factorial := by
  induction n generalizing g with
  | zero => simp [symbols]
  | succ n ih =>
    obtain ⟨m, hm⟩ : ∃ m, (n + 1).factorial = m + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.factorial_pos _)).symm⟩
    have h : ∀ q : R[X], (symbols n q).length = m := fun q => by have := ih q; omega
    simp only [symbols, List.length_append, List.length_map, List.length_range, List.length_flatMap, h,
      List.map_const', List.sum_replicate, smul_eq_mul]
    rw [Nat.factorial_succ (n + 1), hm]
    ring

theorem ofCoeff_map (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    ofCoeff (φ ∘ t) = (ofCoeff t).map (φ : R →+* S) := by
  simp [ofCoeff, Polynomial.map_add, Polynomial.map_sum]

theorem rootSymbols_map (φ : R →ₐ[ℚ] S) {d : ℕ} (t : Fin d → R) :
    rootSymbols (φ ∘ t) = (rootSymbols t).map φ := by
  have h2 : (-1) ^ d * (ofCoeff (φ ∘ t)).comp (1 - X) =
      ((-1) ^ d * (ofCoeff t).comp (1 - X)).map (φ : R →+* S) := by
    simp [ofCoeff_map, Polynomial.map_mul, Polynomial.map_comp]
  rw [rootSymbols, rootSymbols, h2, ofCoeff_map, symbols_map, symbols_map, List.map_append]

theorem length_rootSymbols_le {d : ℕ} (t : Fin d → R) : (rootSymbols t).length ≤ 2 * (d + 1).factorial := by
  have h1 := length_symbols d (ofCoeff t)
  have h2 := length_symbols d ((-1) ^ d * (ofCoeff t).comp (1 - X))
  rw [rootSymbols, List.length_append]
  omega

end SymbolNaturality
end AbcNumberFields.TorusTowers
