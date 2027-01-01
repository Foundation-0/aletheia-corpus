import Ising.Shared.Anisotropic.Poles.TransversePole
import Ising.Shared.Anisotropic.Poles.CatWitness

/-!
# The first pole of the transverse coefficients at every root of unity

Proposition `aniso:first-pole` (equation `eq:intro-first-poles`) of the combined manuscript, for
every order `r ≥ 2` (the packaged `TransversePoles` of `ADETransverse.lean` covers primes only).
Let `ζ` be a primitive `r`-th root of unity and `T_n` the coefficient of `uⁿ` in the
equal-transverse germ `F(q, u)`.

* `transverseCoeff_regAt`: `T_n` is regular at `ζ` for `n < 2r - 1`.
* `transverseCoeff_residue`: `(1 - q^r) T_{2r-1}` is regular at `ζ`, with value the sum of the
  squares `A_S(ζ)²` of the real tree amplitudes of the anchored `2r`-subsets `S`.
* `exists_caterpillar_witness`: the caterpillar is a set of `2r` sites with a unique all-odd
  spanning tree whose amplitude does not vanish at `ζ`; an anchored translate of it makes the
  sum of squares strictly positive (`combS_residue_ne_zero`).

Hence `T_{2r-1}` has a simple pole at `ζ` with nonzero residue
(`comb_transverseCoeff_first_pole`).
-/

open scoped PowerSeries Polynomial LaurentSeries

namespace Ising3D

/-- If some anchored `2r`-subset `S` of the `(N + 1) × (N + 1)` cross-section (`N ≥ 2n`,
`n = 2r - 1`) has nonzero tree amplitude `A_S(ζ)`, then the residue of `T_n` at the primitive
`r`-th root of unity `ζ` does not vanish: `((1 - q^r) R)(ζ) ≠ 0` for every rational function `R`
with expansion `T_n`. -/
theorem combS_residue_ne_zero {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {n N : ℕ}
    (hn : n + 1 = 2 * r) (hN : 2 * n ≤ N)
    (hS : ∃ S ∈ anchoredSets N (2 * r), treeAmp ζ S ≠ 0) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * R) ≠ 0 := by
  obtain ⟨S₀, hS₀, hne⟩ := hS
  rw [(transverseCoeff_residue_eq_ofReal hζ hn hN R hR).1, Complex.ofReal_ne_zero]
  have hre : (treeAmp ζ S₀).re ≠ 0 := by
    intro h0
    apply hne
    rw [← Complex.conj_eq_iff_re.mp (conj_treeAmp hζ (mem_anchoredSets.mp hS₀).2.1), h0,
      Complex.ofReal_zero]
  exact (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨S₀, hS₀, by positivity⟩).ne'

/-- For `r ≥ 1` and a primitive `r`-th root of unity `ζ`, an anchored translate of the
caterpillar is an anchored `2r`-subset of the `(4r - 1) × (4r - 1)` cross-section with nonzero
tree amplitude at `ζ`. -/
theorem combS_exists_anchored_treeAmp_ne_zero {ζ : ℂ} {r : ℕ} (hr : 1 ≤ r)
    (hζ : IsPrimitiveRoot ζ r) :
    ∃ S ∈ anchoredSets (2 * (2 * r - 1)) (2 * r), treeAmp ζ S ≠ 0 := by
  obtain ⟨S, J, hplane, hcard, hJ, huniq, hne⟩ := exists_caterpillar_witness hr hζ
  have hA : treeAmp ζ S ≠ 0 := by
    rw [treeAmp_eq_of_unique ζ hJ huniq]
    exact hne
  obtain ⟨a, ha⟩ := exists_image_add_mem_anchoredSets (N := 2 * (2 * r - 1)) hJ hplane
    (by omega)
  rw [hcard] at ha
  refine ⟨_, ha, ?_⟩
  rw [treeAmp_image_add]
  exact hA

/-- **A1 (Proposition `aniso:first-pole`, equation `eq:intro-first-poles`).** For every `r ≥ 2`
(not only primes) and every primitive `r`-th root of unity `ζ`: the coefficients `T_n`,
`n < 2r - 1`, are regular at `ζ`, and `T_{2r-1}` has a simple pole at `ζ` with nonzero residue
(`(1 - q^r) T_{2r-1}` is regular at `ζ` with nonzero value, and `T_{2r-1}` is not regular). -/
theorem comb_transverseCoeff_first_pole {r : ℕ} (hr : 2 ≤ r) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    (∀ n < 2 * r - 1, ∀ R : RatFunc ℚ,
      (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩) → R ∈ regAt ζ) ∧
    ∀ R : RatFunc ℚ, (R : ℚ⸨X⸩) = ((transverseCoeff (2 * r - 1) : ℚ⟦X⟧) : ℚ⸨X⸩) →
      R ∉ regAt ζ ∧ (1 - (RatFunc.X : RatFunc ℚ) ^ r) * R ∈ regAt ζ ∧
        ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * R) ≠ 0 := by
  have hn : 2 * r - 1 + 1 = 2 * r := by omega
  refine ⟨fun n hn' R hR ↦ transverseCoeff_regAt hζ (by omega) R hR, fun R hR ↦ ?_⟩
  have hS := combS_exists_anchored_treeAmp_ne_zero (by omega) hζ
  exact ⟨transverseCoeff_notMem_regAt hζ hn le_rfl hS R hR,
    (transverseCoeff_residue hζ hn le_rfl R hR).1, combS_residue_ne_zero hζ hn le_rfl hS R hR⟩

end Ising3D
