module
public import AbcConjecture.NumberFields.Vojta.Statement

@[expose] public section

namespace AbcVojtaHyperbolicity.Pair

open MvPolynomial

variable (P : Pair)

def away (g : MvPolynomial (Fin (P.M + 1)) ℚ) : Subalgebra ℚ P.K :=
  Algebra.adjoin ℚ (insert (aeval P.x g)⁻¹ (Set.range P.x))

theorem x_mem_away (g : MvPolynomial (Fin (P.M + 1)) ℚ) (i : Fin (P.M + 1)) : P.x i ∈ P.away g :=
  Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

theorem inv_mem_away (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (aeval P.x g)⁻¹ ∈ P.away g :=
  Algebra.subset_adjoin (Set.mem_insert _ _)

theorem away_fg (g : MvPolynomial (Fin (P.M + 1)) ℚ) : (P.away g).FG := by
  classical
  refine ⟨insert (aeval P.x g)⁻¹ (Finset.univ.image P.x), ?_⟩
  simp [away]

def DenseOpen.ofAway {N : ℕ} {f : Fin N → P.K} (g : MvPolynomial (Fin (P.M + 1)) ℚ)
    (hf : ∀ i, f i ∈ P.away g) : P.DenseOpen f where
  A := P.away g
  fg := P.away_fg g
  x_mem := P.x_mem_away g
  f_mem := hf

end AbcVojtaHyperbolicity.Pair
