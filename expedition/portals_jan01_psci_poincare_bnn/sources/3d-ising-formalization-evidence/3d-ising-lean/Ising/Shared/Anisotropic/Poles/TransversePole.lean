import Ising.Shared.Strips.Bonds.BondStripBridge
import Ising.Shared.Strips.Bonds.BondNormalForm
import Ising.Shared.Anisotropic.Poles.TreeAmp
import Ising.Shared.Anisotropic.Poles.RealAmplitude

/-!
# Poles of the transverse coefficients `T_n` at roots of unity (L7, L8 of the notes)

Let `ζ` be a primitive `r`-th root of unity and let `T_n` be the coefficient of `u^n` in the
equal-transverse germ `F(q, u) = f(q, u, u)`; it is the expansion of a rational function of `q`.

* `transRat n N` is that rational function, written as the mixed difference over the four
  cross-sections `(N + 1 - ε₀) × (N + 1 - ε₁)` of the equal-transverse coefficients
  `bondRho W W' (2n)` of `log λ` of the per-bond strips (`coe_transRat`, valid for `N ≥ 2n`).
* (T-reg) `transverseCoeff_regAt`: `T_n` is regular at `ζ` for `n < 2r - 1`.
* (T-res) `transverseCoeff_residue`: for `n = 2r - 1` the pole at `ζ` is at most simple and
  `((1 - q^r) T_n)(ζ) = Σ_S A_S(ζ)²`, the sum over the anchored `2r`-subsets `S` of the
  `(N + 1) × (N + 1)` cross-section, `A_S = treeAmp ζ S` the sum of the creation amplitudes of
  the all-odd spanning trees of `S`.
* (T-real) `conj_treeAmp`, `treeAmp_sq_eq_ofReal`: every `A_S(ζ)` is real, so the residue is
  a sum of squares of real numbers.
* (T-pole) `transverseCoeff_notMem_regAt`, `transverseCoeff_notMem_regAt_of_tree`: if some
  anchored `S` has `A_S(ζ) ≠ 0` (for instance a planar set with a unique all-odd spanning tree
  `J` with `a_J(ζ) ≠ 0`), then `T_{2r-1}` has a pole at `ζ`.
-/

open scoped Polynomial PowerSeries LaurentSeries

namespace Ising3D

/-! ### `T_n` as a rational function -/

/-- The sum of the coefficients of `log λ` of the per-bond strip with cross-section `Ω` (and all
bonds of `Ω`) at the exponents of total degree `N`: the coefficient of `Y^N` after putting all
bond variables equal to `Y`. -/
noncomputable def bondLogSum (Ω : Finset Site) (N : ℕ) : RatFunc ℚ :=
  PowerSeries.coeff N (bondTrans (bonds Ω) (bondLogLam Ω (bonds Ω)))

/-- `bondLogSum` as a finite sum of coefficients of `log λ`. -/
theorem bondLogSum_eq_sum (Ω : Finset Site) (N : ℕ) :
    bondLogSum Ω N =
      ∑ μ ∈ (bonds Ω).finsuppAntidiag N, MvPowerSeries.coeff μ (bondLogLam Ω (bonds Ω)) :=
  coeff_bondTrans _ _ _

/-- `ρ_N(W, W')`: the equal-transverse coefficient of degree `N` of `log λ` of the per-bond
strip with cross-section `W × W'`. -/
noncomputable def bondRho (W W' N : ℕ) : RatFunc ℚ := bondLogSum (crossSection W W') N

/-- The expansion at `q = 0` of `ρ_N(W, W')` is the even contraction of the transverse slice of
degree `N` of `log (stripRatio W W')`. -/
theorem coe_bondRho (W W' N : ℕ) :
    ((bondRho W W' N : RatFunc ℚ) : ℚ⸨X⸩) =
      ((evenContract (transSlice
        ((PowerSeries.log ℚ).subst (stripRatio W W' - 1)) N) : ℚ⟦X⟧) : ℚ⸨X⸩) :=
  coe_coeff_bondTrans_bondLogLam W W' N

/-- The rational function `T_n`: the mixed difference over the cross-sections
`(N + 1 - ε₀) × (N + 1 - ε₁)` of `ρ_{2n}`. (It is `T_n` as soon as `N ≥ 2n`.) -/
noncomputable def transRat (n N : ℕ) : RatFunc ℚ :=
  ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2,
    (-1 : RatFunc ℚ) ^ (ε₀ + ε₁) * bondRho (N + 1 - ε₀) (N + 1 - ε₁) (2 * n)

/-- **(B3)** For `N ≥ 2n` the expansion at `q = 0` of `transRat n N` is `T_n`. -/
theorem coe_transRat (n N : ℕ) (hN : 2 * n ≤ N) :
    ((transRat n N : RatFunc ℚ) : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩) := by
  rw [transverseCoeff_eq_strip n N hN, transRat]
  simp only [map_sum, map_mul, map_pow, map_neg, map_one, coe_bondRho]

/-- Every rational function with expansion `T_n` is `transRat n N` (`N ≥ 2n`). -/
theorem eq_transRat_of_coe_eq {n N : ℕ} (hN : 2 * n ≤ N) {R : RatFunc ℚ}
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) : R = transRat n N :=
  coe_ratFunc_injective (hR.trans (coe_transRat n N hN).symm)

/-- `T_n` is the expansion at `q = 0` of a rational function of `q`. -/
theorem transverseCoeff_rational (n : ℕ) :
    ∃ R : RatFunc ℚ, (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩) :=
  ⟨transRat n (2 * n), coe_transRat n (2 * n) (le_refl _)⟩

/-! ### Regularity below `n = 2r - 1` -/

/-- The equal-transverse coefficient of degree `N < 4r - 2` of `log λ` is regular at a
primitive `r`-th root of unity. -/
theorem bondLogSum_mem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    {N : ℕ} (hN : N + 2 < 4 * r) : bondLogSum Ω N ∈ regAt ζ := by
  rw [bondLogSum_eq_sum]
  refine Subring.sum_mem _ fun μ hμ ↦ bondLogLam_seriesRegBelow hζ _ _ μ ?_
  rw [degree_eq_of_mem_finsuppAntidiag hμ]
  omega

/-- `ρ_N(W, W')` is regular at a primitive `r`-th root of unity for `N < 4r - 2`. -/
theorem bondRho_mem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (W W' : ℕ) {N : ℕ}
    (hN : N + 2 < 4 * r) : bondRho W W' N ∈ regAt ζ :=
  bondLogSum_mem_regAt hζ _ hN

/-- `transRat n N` is regular at a primitive `r`-th root of unity for `n < 2r - 1`. -/
theorem transRat_mem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {n : ℕ}
    (hn : n + 1 < 2 * r) (N : ℕ) : transRat n N ∈ regAt ζ :=
  Subring.sum_mem _ fun _ _ ↦ Subring.sum_mem _ fun _ _ ↦ Subring.mul_mem _
    (Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) _)
    (bondRho_mem_regAt hζ _ _ (by omega))

/-- **(T-reg)** For `n < 2r - 1` the transverse coefficient `T_n` is regular at every primitive
`r`-th root of unity `ζ`: every rational function `R` whose expansion at `q = 0` is `T_n` lies
in `regAt ζ`. -/
theorem transverseCoeff_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {n : ℕ}
    (hn : n + 1 < 2 * r) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) : R ∈ regAt ζ := by
  rw [eq_transRat_of_coe_eq (le_refl (2 * n)) hR]
  exact transRat_mem_regAt hζ hn _

/-! ### The residue at `n = 2r - 1` -/

/-- The polar part of the equal-transverse coefficient of degree `4r - 2` of `log λ` at a
primitive `r`-th root of unity `ζ`: at most a simple pole, with residue
`Σ_{S ⊆ Ω, |S| = 2r} A_S(ζ)²`. -/
theorem bondLogSum_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (Ω : Finset Site)
    {N : ℕ} (hN : N + 2 = 4 * r) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * bondLogSum Ω N ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * bondLogSum Ω N) =
        ∑ S ∈ Ω.powersetCard (2 * r), treeAmp ζ S ^ 2 := by
  have h : ∀ μ ∈ (bonds Ω).finsuppAntidiag N,
      (1 - (RatFunc.X : RatFunc ℚ) ^ r) * MvPowerSeries.coeff μ (bondLogLam Ω (bonds Ω)) ∈
          regAt ζ ∧
        ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) *
          MvPowerSeries.coeff μ (bondLogLam Ω (bonds Ω))) =
          (stripResidue Ω (bonds Ω) r ζ).coeff μ := by
    intro μ hμ
    have hd : μ.degree + 2 = 4 * r := by rw [degree_eq_of_mem_finsuppAntidiag hμ, hN]
    exact bondLogLam_residue hζ _ _ hd
  rw [bondLogSum_eq_sum, Finset.mul_sum]
  refine ⟨Subring.sum_mem _ fun μ hμ ↦ (h μ hμ).1, ?_⟩
  rw [ratEval_sum _ _ fun μ hμ ↦ (h μ hμ).1]
  exact (Finset.sum_congr rfl fun μ hμ ↦ (h μ hμ).2).trans
    (sum_coeff_stripResidue_bonds Ω r ζ hN)

/-- The polar part of `ρ_{4r-2}(W, W')` at a primitive `r`-th root of unity `ζ`: at most a
simple pole, with `((1 - q^r) ρ)(ζ) = Σ_{S ⊆ Ω, |S| = 2r} A_S(ζ)²`. -/
theorem bondRho_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (W W' : ℕ) {N : ℕ}
    (hN : N + 2 = 4 * r) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * bondRho W W' N ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * bondRho W W' N) =
        ∑ S ∈ (crossSection W W').powersetCard (2 * r), treeAmp ζ S ^ 2 :=
  bondLogSum_residue hζ _ hN

/-- The polar part of `transRat (2r - 1) N` at a primitive `r`-th root of unity `ζ`: at most a
simple pole, and the residue is the sum of `A_S(ζ)²` over the anchored `2r`-subsets of the
`(N + 1) × (N + 1)` cross-section. -/
theorem transRat_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {n : ℕ}
    (hn : n + 1 = 2 * r) (N : ℕ) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * transRat n N ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * transRat n N) =
        ∑ S ∈ anchoredSets N (2 * r), treeAmp ζ S ^ 2 := by
  have hN2 : 2 * n + 2 = 4 * r := by omega
  have key : (1 - (RatFunc.X : RatFunc ℚ) ^ r) * transRat n N =
      ∑ ε₀ ∈ Finset.range 2, ∑ ε₁ ∈ Finset.range 2, (-1 : RatFunc ℚ) ^ (ε₀ + ε₁) *
        ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * bondRho (N + 1 - ε₀) (N + 1 - ε₁) (2 * n)) := by
    rw [transRat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ε₁ _ ↦ by ring
  have hm : ∀ k : ℕ, (-1 : RatFunc ℚ) ^ k ∈ regAt ζ := fun k ↦
    Subring.pow_mem _ (Subring.neg_mem _ (Subring.one_mem _)) k
  have hv : ∀ k : ℕ, ratEval ζ ((-1 : RatFunc ℚ) ^ k) = (-1 : ℂ) ^ k := fun k ↦ by
    rw [ratEval_pow (Subring.neg_mem _ (Subring.one_mem _)), ratEval_neg (Subring.one_mem _),
      ratEval_one]
  have hb := fun ε₀ ε₁ : ℕ ↦ bondRho_residue hζ (N + 1 - ε₀) (N + 1 - ε₁) hN2
  have hmem : ∀ ε₀ ε₁ : ℕ, (-1 : RatFunc ℚ) ^ (ε₀ + ε₁) *
      ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * bondRho (N + 1 - ε₀) (N + 1 - ε₁) (2 * n)) ∈
        regAt ζ := fun ε₀ ε₁ ↦ Subring.mul_mem _ (hm _) (hb ε₀ ε₁).1
  rw [key]
  refine ⟨Subring.sum_mem _ fun ε₀ _ ↦ Subring.sum_mem _ fun ε₁ _ ↦ hmem ε₀ ε₁, ?_⟩
  rw [ratEval_sum _ _ fun ε₀ _ ↦ Subring.sum_mem _ fun ε₁ _ ↦ hmem ε₀ ε₁,
    ← sum_mixedDifference_powersetCard N (2 * r) fun S ↦ treeAmp ζ S ^ 2]
  refine Finset.sum_congr rfl fun ε₀ _ ↦ ?_
  rw [ratEval_sum _ _ fun ε₁ _ ↦ hmem ε₀ ε₁]
  refine Finset.sum_congr rfl fun ε₁ _ ↦ ?_
  rw [ratEval_mul (hm _) (hb ε₀ ε₁).1, hv, (hb ε₀ ε₁).2]

/-- **(T-res)** For `n = 2r - 1` the transverse coefficient `T_n` has at most a simple pole at
every primitive `r`-th root of unity `ζ`, and its residue is a sum over anchored sets: for
every rational function `R` whose expansion at `q = 0` is `T_n` and every `N ≥ 2n`,
`(1 - q^r) R` is regular at `ζ` with value `Σ_S A_S(ζ)²`, the sum over the `2r`-subsets `S` of
the `(N + 1) × (N + 1)` cross-section that meet both far faces, where `A_S(ζ) = treeAmp ζ S` is
the sum of the creation amplitudes `a_J(ζ)` of the all-odd spanning trees `J` of `S`. -/
theorem transverseCoeff_residue {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {n N : ℕ}
    (hn : n + 1 = 2 * r) (hN : 2 * n ≤ N) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    (1 - (RatFunc.X : RatFunc ℚ) ^ r) * R ∈ regAt ζ ∧
      ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * R) =
        ∑ S ∈ anchoredSets N (2 * r), treeAmp ζ S ^ 2 := by
  rw [eq_transRat_of_coe_eq hN hR]
  exact transRat_residue hζ hn N

/-! ### Reality and positivity -/

/-- **(T-real)** At a primitive `r`-th root of unity `ζ`, the tree amplitude `A_S(ζ)` of a set
of `2r` sites is real. -/
theorem conj_treeAmp {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {S : Finset Site}
    (hS : S.card = 2 * r) : (starRingEnd ℂ) (treeAmp ζ S) = treeAmp ζ S := by
  classical
  rw [treeAmp, map_sum]
  exact Finset.sum_congr rfl fun J hJ ↦
    conj_ratEval_bondAmp hζ (Finset.mem_filter.mp hJ).2 hS

/-- The tree amplitude of a set of `2r` sites has no imaginary part. -/
theorem treeAmp_im {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {S : Finset Site}
    (hS : S.card = 2 * r) : (treeAmp ζ S).im = 0 :=
  Complex.conj_eq_iff_im.mp (conj_treeAmp hζ hS)

/-- `A_S(ζ)²` is the square of a real number. -/
theorem treeAmp_sq_eq_ofReal {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {S : Finset Site}
    (hS : S.card = 2 * r) : treeAmp ζ S ^ 2 = (((treeAmp ζ S).re ^ 2 : ℝ) : ℂ) := by
  have h := Complex.conj_eq_iff_re.mp (conj_treeAmp hζ hS)
  rw [Complex.ofReal_pow, h]

/-- The residue of `T_{2r-1}` at `ζ` is a sum of squares of real numbers. -/
theorem sum_anchoredSets_treeAmp_sq {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) (N : ℕ) :
    ∑ S ∈ anchoredSets N (2 * r), treeAmp ζ S ^ 2 =
      ((∑ S ∈ anchoredSets N (2 * r), (treeAmp ζ S).re ^ 2 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun S hS ↦ treeAmp_sq_eq_ofReal hζ (mem_anchoredSets.mp hS).2.1

/-- **(T-real), residue form.** For `n = 2r - 1` and every rational function `R` with expansion
`T_n`, the value of `(1 - q^r) R` at `ζ` is the non-negative real number
`Σ_S (Re A_S(ζ))²` (sum over the anchored `2r`-subsets). -/
theorem transverseCoeff_residue_eq_ofReal {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {n N : ℕ}
    (hn : n + 1 = 2 * r) (hN : 2 * n ≤ N) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) :
    ratEval ζ ((1 - (RatFunc.X : RatFunc ℚ) ^ r) * R) =
        ((∑ S ∈ anchoredSets N (2 * r), (treeAmp ζ S).re ^ 2 : ℝ) : ℂ) ∧
      0 ≤ ∑ S ∈ anchoredSets N (2 * r), (treeAmp ζ S).re ^ 2 :=
  ⟨(transverseCoeff_residue hζ hn hN R hR).2.trans (sum_anchoredSets_treeAmp_sq hζ N),
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _⟩

/-! ### The pole -/

/-- **(T-pole)** If some anchored `2r`-subset `S` of the `(N + 1) × (N + 1)` cross-section
(`N ≥ 2n`, `n = 2r - 1`) has non-zero tree amplitude `A_S(ζ)`, then `T_{2r-1}` has a pole at
the primitive `r`-th root of unity `ζ`: no rational function with expansion `T_n` is regular at
`ζ`. -/
theorem transverseCoeff_notMem_regAt {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {n N : ℕ}
    (hn : n + 1 = 2 * r) (hN : 2 * n ≤ N)
    (hS : ∃ S ∈ anchoredSets N (2 * r), treeAmp ζ S ≠ 0) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) : R ∉ regAt ζ := by
  obtain ⟨S₀, hS₀, hne⟩ := hS
  refine notMem_regAt_of_residue_ne_zero hζ ?_
  rw [(transverseCoeff_residue_eq_ofReal hζ hn hN R hR).1, Complex.ofReal_ne_zero]
  have hre : (treeAmp ζ S₀).re ≠ 0 := by
    intro h0
    apply hne
    rw [← Complex.conj_eq_iff_re.mp (conj_treeAmp hζ (mem_anchoredSets.mp hS₀).2.1), h0,
      Complex.ofReal_zero]
  exact (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨S₀, hS₀, by positivity⟩).ne'

/-- **(T-pole), position-free form.** If some set `S` of `2r` sites in the plane `x 0 = 0` has
non-zero tree amplitude `A_S(ζ)`, then `T_{2r-1}` has a pole at the primitive `r`-th root of
unity `ζ`. (The position of `S` is irrelevant: it has an anchored translate, and the tree
amplitude is translation invariant.) -/
theorem transverseCoeff_notMem_regAt_of_treeAmp {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r)
    {n : ℕ} (hn : n + 1 = 2 * r) {S : Finset Site} (hplane : ∀ x ∈ S, x 0 = 0)
    (hcard : S.card = 2 * r) (hA : treeAmp ζ S ≠ 0) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) : R ∉ regAt ζ := by
  classical
  obtain ⟨J, hJ, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero hA
  obtain ⟨a, ha⟩ := exists_image_add_mem_anchoredSets (N := 2 * n) (Finset.mem_filter.mp hJ).2
    hplane (by omega)
  rw [hcard] at ha
  refine transverseCoeff_notMem_regAt hζ hn (le_refl (2 * n)) ⟨_, ha, ?_⟩ R hR
  rw [treeAmp_image_add]
  exact hA

/-- The witness needed for a pole of `T_{2r-1}` at `ζ`: a set `S` of `2r` sites in the plane
`x 0 = 0` with an all-odd spanning tree `J` that is its only all-odd spanning tree and whose
creation amplitude does not vanish at `ζ`. -/
def OddTreeWitness (r : ℕ) (ζ : ℂ) : Prop :=
  ∃ (S : Finset Site) (J : Finset Bond), (∀ x ∈ S, x 0 = 0) ∧ S.card = 2 * r ∧
    IsOddSpanTree J S ∧ (∀ J' ⊆ bonds S, IsOddSpanTree J' S → J' = J) ∧
    ratEval ζ (bondAmp J) ≠ 0

/-- **(T-pole), witness form.** To prove that `T_{2r-1}` has a pole at the primitive `r`-th
root of unity `ζ` it suffices to exhibit one tree: `OddTreeWitness r ζ`. -/
theorem transverseCoeff_notMem_regAt_of_tree {ζ : ℂ} {r : ℕ} (hζ : IsPrimitiveRoot ζ r) {n : ℕ}
    (hn : n + 1 = 2 * r) (hT : OddTreeWitness r ζ) (R : RatFunc ℚ)
    (hR : (R : ℚ⸨X⸩) = ((transverseCoeff n : ℚ⟦X⟧) : ℚ⸨X⸩)) : R ∉ regAt ζ := by
  obtain ⟨S, J, hplane, hcard, hJ, huniq, hne⟩ := hT
  refine transverseCoeff_notMem_regAt_of_treeAmp hζ hn hplane hcard ?_ R hR
  rw [treeAmp_eq_of_unique ζ hJ huniq]
  exact hne

end Ising3D
