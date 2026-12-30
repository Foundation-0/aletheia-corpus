module

public import AbcConjecture.NumberFields.BinaryForm.AlgebraAtPrime.HigherStagesStatement
import AbcConjecture.Foundations.WittJets.WittPolynomials.DiagonalLocus.BinaryForms

public section

noncomputable section
namespace AbcNumberFields.BinaryForm.AlgebraAtPrime
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality AbcNumberFields.BinaryForm
open AbcFoundations.WittJets.WittPolynomials.DiagonalLocus (forms_X)

namespace LevelZeroForms

variable {K : Type} [Field K] {d r : ℕ}

theorem totalDegree_le_of_isHomogeneous {σ : Type} {φ : MvPolynomial σ K} {n : ℕ}
    (hφ : φ.IsHomogeneous n) : φ.totalDegree ≤ n := by
  by_cases h0 : φ = 0
  · simp [h0]
  · exact (hφ.totalDegree h0).le

theorem totalDegree_sum_le {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ K) (n : ℕ)
    (hf : ∀ j ∈ s, (f j).totalDegree ≤ n) : (∑ j ∈ s, f j).totalDegree ≤ n :=
  (totalDegree_finsetSum _ _).trans (Finset.sup_le hf)

theorem totalDegree_natCast {σ : Type} (n : ℕ) : ((n : MvPolynomial σ K)).totalDegree = 0 := by
  rw [← map_natCast (C : K →+* MvPolynomial σ K) n]
  exact totalDegree_C _

def letterMap (r : ℕ) (i : Fin d) : Fin 2 → Letter r × Fin d := ![(Letter.denom, i), (Letter.numer, i)]

def swapped (h : MvPolynomial (Fin 2) K) : MvPolynomial (Fin 2) K := rename (Equiv.swap (0 : Fin 2) 1) h

theorem swapped_ne_zero {h : MvPolynomial (Fin 2) K} (h0 : h ≠ 0) : swapped h ≠ 0 := by
  intro e
  apply h0
  exact rename_injective _ (Equiv.swap (0 : Fin 2) 1).injective (by rw [map_zero]; exact e)

theorem swapped_isHomogeneous {h : MvPolynomial (Fin 2) K} {δ : ℕ} (hh : h.IsHomogeneous δ) :
    (swapped h).IsHomogeneous δ :=
  hh.rename_isHomogeneous

theorem rename_swapped (h : Fin d → MvPolynomial (Fin 2) K) (i : Fin d) :
    rename (letterMap r i) (swapped (h i)) = binFormAt K d r h i := by
  have e : (rename (letterMap r i) : MvPolynomial (Fin 2) K →ₐ[K] _).comp
      (rename (Equiv.swap (0 : Fin 2) 1)) = aeval ![X (Letter.numer, i), X (Letter.denom, i)] :=
    algHom_ext fun j => by fin_cases j <;> simp [letterMap]
  exact DFunLike.congr_fun e (h i)

def linearForm (r : ℕ) (i : Fin d) : MvPolynomial (Letter r × Fin d) K :=
  X (Letter.bezoutA, i) * X (Letter.numer, i) + X (Letter.bezoutB, i) * X (Letter.denom, i)

def binomialWeight (r : ℕ) (i : Fin d) (G k : ℕ) : MvPolynomial (Letter r × Fin d) K :=
  X (Letter.bezoutA, i) ^ k * X (Letter.bezoutB, i) ^ (G - k) * (G.choose k : MvPolynomial (Letter r × Fin d) K)

def geomCofactor (r : ℕ) (i : Fin d) (c : K) (G : ℕ) : MvPolynomial (Letter r × Fin d) K :=
  ∑ j ∈ Finset.range G, linearForm r i ^ j * C c ^ (G - 1 - j)

theorem linearForm_totalDegree (i : Fin d) :
    (linearForm (K := K) r i).totalDegree ≤ 2 := by
  unfold linearForm
  refine (totalDegree_add _ _).trans (max_le ?_ ?_) <;>
    refine (totalDegree_mul _ _).trans ?_ <;> simp

theorem binomialWeight_totalDegree (i : Fin d) {G k : ℕ} (hk : k ≤ G) :
    (binomialWeight (K := K) r i G k).totalDegree ≤ G := by
  unfold binomialWeight
  have h1 := totalDegree_mul (X (Letter.bezoutA, i) ^ k * X (Letter.bezoutB, i) ^ (G - k) :
    MvPolynomial (Letter r × Fin d) K) (G.choose k : MvPolynomial (Letter r × Fin d) K)
  have h2 := totalDegree_mul (X (Letter.bezoutA, i) ^ k : MvPolynomial (Letter r × Fin d) K)
    (X (Letter.bezoutB, i) ^ (G - k))
  rw [totalDegree_natCast] at h1
  simp only [totalDegree_X_pow] at h2
  omega

theorem geomCofactor_totalDegree (i : Fin d) (c : K) (G : ℕ) :
    (geomCofactor r i c G).totalDegree ≤ 2 * G := by
  refine totalDegree_sum_le _ _ _ fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 := totalDegree_mul (linearForm (K := K) r i ^ j) (C c ^ (G - 1 - j))
  have h2 := totalDegree_pow (linearForm (K := K) r i) j
  have h3 := Nat.mul_le_mul_left j (linearForm_totalDegree (K := K) (r := r) i)
  have h4 : (C c ^ (G - 1 - j) : MvPolynomial (Letter r × Fin d) K).totalDegree = 0 := by
    rw [← map_pow, totalDegree_C]
  omega

theorem exists_linearForm_pow (h : Fin d → MvPolynomial (Fin 2) K) (δ G : ℕ) (i : Fin d) (h0 : h i ≠ 0)
    (hh : (h i).IsHomogeneous δ) :
    ∃ Q₁ Q₂ : MvPolynomial (Letter r × Fin d) K, Q₁.totalDegree ≤ 2 * G ∧ Q₂.totalDegree ≤ G + δ ∧
      binFormAt K d r h i * Q₁ + X (Letter.numer, i) ^ G * Q₂ =
        X (Letter.numer, i) ^ δ * linearForm r i ^ G := by
  have key : ∀ k : ℕ, ∃ q₁ q₂ : MvPolynomial (Fin 2) K, q₁.IsHomogeneous G ∧ q₂.IsHomogeneous δ ∧
      (k ≤ G → X 1 ^ δ * (X 1 ^ k * X 0 ^ (G - k)) = swapped (h i) * q₁ + X 1 ^ G * q₂) := by
    intro k
    by_cases hk : k ≤ G
    · have hF : (X 1 ^ k * X 0 ^ (G - k) : MvPolynomial (Fin 2) K).IsHomogeneous G := by
        have := (isHomogeneous_X_pow (R := K) (1 : Fin 2) k).mul (isHomogeneous_X_pow (R := K) (0 : Fin 2) (G - k))
        convert this using 1
        omega
      obtain ⟨q₁, q₂, h₁, h₂, e⟩ := forms_X (swapped_ne_zero h0) (swapped_isHomogeneous hh) hF (G := G) le_rfl
      exact ⟨q₁, q₂, h₁, by convert h₂ using 1; omega, fun _ => e⟩
    · exact ⟨0, 0, isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, fun h' => absurd h' hk⟩
  choose q₁ q₂ h₁ h₂ e using key
  refine ⟨∑ k ∈ Finset.range (G + 1), binomialWeight r i G k * rename (letterMap r i) (q₁ k),
    ∑ k ∈ Finset.range (G + 1), binomialWeight r i G k * rename (letterMap r i) (q₂ k), ?_, ?_, ?_⟩
  · refine totalDegree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomialWeight_totalDegree i hk')
      ((totalDegree_rename_le _ _).trans (totalDegree_le_of_isHomogeneous (h₁ k)))).trans (by omega))
  · refine totalDegree_sum_le _ _ _ fun k hk => ?_
    have hk' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (totalDegree_mul _ _).trans ((add_le_add (binomialWeight_totalDegree i hk')
      ((totalDegree_rename_le _ _).trans (totalDegree_le_of_isHomogeneous (h₂ k)))).trans (by omega))
  · rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, linearForm, add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have ek := congrArg (rename (letterMap r i)) (e k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
    have f0 : letterMap r i 0 = (Letter.denom, i) := rfl
    have f1 : letterMap r i 1 = (Letter.numer, i) := rfl
    simp only [map_mul, map_add, map_pow, rename_X, rename_swapped, f0, f1] at ek
    unfold binomialWeight
    simp only [mul_pow]
    linear_combination (-(X (Letter.bezoutA, i) ^ k * X (Letter.bezoutB, i) ^ (G - k) *
      (G.choose k : MvPolynomial (Letter r × Fin d) K))) * ek

end LevelZeroForms

open LevelZeroForms in
theorem levelZeroForms : LevelZeroForms := by
  intro K _ d r h δ G c i h0 hh _
  obtain ⟨Q₁, Q₂, hQ₁, hQ₂, hsum⟩ := exists_linearForm_pow (r := r) h (δ i) G i h0 hh
  refine ⟨Q₁, Q₂, -(X (Letter.numer, i) ^ δ i * geomCofactor r i c G), hQ₁, hQ₂, ?_, ?_⟩
  · rw [totalDegree_neg]
    have := totalDegree_mul (X (Letter.numer, i) ^ δ i : MvPolynomial (Letter r × Fin d) K)
      (geomCofactor r i c G)
    have := geomCofactor_totalDegree (r := r) i c G
    simp only [totalDegree_X_pow] at *
    omega
  · have hg : geomCofactor r i c G * (linearForm r i - C c) = linearForm r i ^ G - C c ^ G :=
      geom_sum₂_mul _ _ _
    have hb : bezoutAt K d r c i = linearForm r i - C c := rfl
    rw [hb]
    linear_combination (-1 : MvPolynomial (Letter r × Fin d) K) * hsum + X (Letter.numer, i) ^ δ i * hg

end AbcNumberFields.BinaryForm.AlgebraAtPrime
