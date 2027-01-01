import Ising.Shared.Foundations.Prelude

/-!
# The finite-minor argument for transcendental specialisations (proof of `lt:cor:slices`)

The proof of Corollary `lt:cor:slices` of `manuscript/ising_obstructions_combined.tex`
(l.1329-1335, audit entry LSp) specialises a family of series with coefficients in `ℚ[Q]` at a
transcendental number `Q₀`:

* the expressions are linearly independent before specialisation;
* "their coefficient matrix, with rows indexed by `N ≥ 0`, has entries in `ℚ[Q]`. Column
  independence implies that some finite square minor of full column size has nonzero determinant
  `Δ(Q) ∈ ℚ[Q]`: otherwise all finite initial row matrices would have deficient rank, and their
  nested kernels in a fixed finite-dimensional vector space would have a nonzero common vector"
  (`combQI_exists_minor`);
* "a nonzero rational-coefficient polynomial cannot vanish at a transcendental number"
  (`combQI_aeval_ne_zero_of_transcendental`);
* "thus `Δ(Q₀) ≠ 0`, excluding the specialised relation, even with arbitrary complex
  coefficients" (`combQI_specialize_linearIndependent`); evaluation commutes with coefficient
  extraction because the specialisation is applied coefficientwise.

The library proves the corollary by base change along an embedding `ℚ(Q) → ℂ`
(`lowTC_evalSlice_eq_map`, `LowTCorSlice.lean`), which "replaces the finite-minor formulation";
this file states and proves the finite-minor formulation itself.

In `combQI_exists_minor` the nested-kernel argument is carried out on the row space: if the rows
did not span `K^n`, a nonzero linear form would vanish on all of them, i.e. the columns would be
dependent; a basis extracted from the rows gives the minor.
-/

set_option autoImplicit false

open scoped Polynomial PowerSeries

namespace Ising3D

/-- **Column independence gives a nonzero finite minor** (l.1335). Let `M` be a matrix over a
field `K` with rows indexed by `ℕ` and `n` columns. If the columns are linearly independent (no
nonzero `c ∈ K^n` is orthogonal to every row), then some `n` rows `r 0, …, r (n-1)` form a
square matrix with nonzero determinant. -/
theorem combQI_exists_minor {K : Type*} [Field K] {n : ℕ} (M : ℕ → Fin n → K)
    (hM : ∀ c : Fin n → K, (∀ N, ∑ j, M N j * c j = 0) → c = 0) :
    ∃ r : Fin n → ℕ, (Matrix.of fun i j ↦ M (r i) j).det ≠ 0 := by
  classical
  -- the rows span `K^n`
  have htop : Submodule.span K (Set.range M) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne)
      inferInstance
    have hfx : ∀ x ∈ Submodule.span K (Set.range M), f x = 0 := fun x hx ↦
      (Submodule.eq_bot_iff _).mp hf _ ⟨x, hx, rfl⟩
    set c : Fin n → K := fun i ↦ f fun j ↦ if i = j then 1 else 0 with hc
    have hrow : ∀ N, ∑ j, M N j * c j = 0 := by
      intro N
      have h1 := LinearMap.pi_apply_eq_sum_univ f (M N)
      rw [hfx _ (Submodule.subset_span ⟨N, rfl⟩)] at h1
      rw [h1]
      rfl
    have hc0 := hM c hrow
    apply hf0
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.pi_apply_eq_sum_univ f x]
    have : ∀ i, f (fun j ↦ if i = j then (1 : K) else 0) = 0 := fun i ↦ congrFun hc0 i
    simp [this]
  -- a basis among the rows
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K (Set.range M)
  have hfin : b.Finite := hbli.setFinite
  have := hfin.fintype
  have hcard : Fintype.card b = n := by
    have h1 := finrank_span_eq_card hbli
    rw [Subtype.range_coe, hbspan, htop, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  have hrows : ∀ x : b, ∃ N, M N = x := fun x ↦ hbsub x.2
  choose ρ hρ using hrows
  set e : Fin n ≃ b := (Fintype.equivFinOfCardEq hcard).symm with he
  refine ⟨fun i ↦ ρ (e i), ?_⟩
  have hli : LinearIndependent K (Matrix.of fun i j ↦ M (ρ (e i)) j).row := by
    have h1 := hbli.comp e e.injective
    convert h1 using 1
    funext i
    exact hρ (e i)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_row_iff_isUnit.mp hli)).ne_zero

/-- **A nonzero rational polynomial does not vanish at a transcendental number** (l.1335). -/
theorem combQI_aeval_ne_zero_of_transcendental {Q₀ : ℂ} (hQ : Transcendental ℚ Q₀) {Δ : ℚ[X]}
    (hΔ : Δ ≠ 0) : Polynomial.aeval Q₀ Δ ≠ 0 :=
  fun h ↦ hΔ (transcendental_iff.mp hQ Δ h)

/-- **Specialisation at a transcendental number keeps linear independence** (l.1329-1335,
audit LSp). Let `g_1, …, g_n` be power series in `V` with coefficients in `ℚ[Q]`, linearly
independent over `ℚ[Q]` (equivalently over `ℚ(Q)` or `ℂ(Q)`): no relation `Σ_j p_j(Q) g_j = 0`
with `p_j ∈ ℚ[Q]` not all zero (the hypothesis is spelled out with constant series
`PowerSeries.C (p j)`, because `ℚ[X]` also acts on `ℚ[X]⟦X⟧` through the series variable). For
transcendental `Q₀ ∈ ℂ` the specialised series `g_j(Q₀, V) ∈ ℂ⟦V⟧` are linearly independent
over `ℂ`: a full-size minor `Δ(Q) ∈ ℚ[Q]` of the coefficient matrix is nonzero, so
`Δ(Q₀) ≠ 0`. -/
theorem combQI_specialize_linearIndependent {n : ℕ} (g : Fin n → PowerSeries ℚ[X])
    (hg : ∀ p : Fin n → ℚ[X], ∑ j, PowerSeries.C (p j) * g j = 0 → ∀ j, p j = 0)
    {Q₀ : ℂ} (hQ : Transcendental ℚ Q₀) :
    LinearIndependent ℂ fun j ↦
      PowerSeries.map ((Polynomial.aeval Q₀ : ℚ[X] →ₐ[ℚ] ℂ) : ℚ[X] →+* ℂ) (g j) := by
  classical
  -- column independence over `ℚ(Q)` of the coefficient matrix
  have hcol : ∀ c : Fin n → RatFunc ℚ,
      (∀ N, ∑ j, algebraMap ℚ[X] (RatFunc ℚ) (PowerSeries.coeff N (g j)) * c j = 0) →
        c = 0 := by
    intro c hc
    obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℚ[X]) c
    have hd' : ∀ j, ∃ q : ℚ[X], algebraMap ℚ[X] (RatFunc ℚ) q = (d : ℚ[X]) • c j :=
      fun j ↦ RingHom.mem_rangeS.mp (hd j)
    choose p hp using hd'
    have hrel : ∑ j, PowerSeries.C (p j) * g j = 0 := by
      refine PowerSeries.ext fun N ↦ ?_
      apply IsFractionRing.injective ℚ[X] (RatFunc ℚ)
      rw [map_sum, map_zero, map_sum]
      have h1 : ∀ j, algebraMap ℚ[X] (RatFunc ℚ)
          (PowerSeries.coeff N (PowerSeries.C (p j) * g j)) =
          (d : ℚ[X]) • (algebraMap ℚ[X] (RatFunc ℚ) (PowerSeries.coeff N (g j)) * c j) := by
        intro j
        rw [PowerSeries.coeff_C_mul, map_mul, hp, Algebra.smul_def, Algebra.smul_def]
        ring
      simp only [h1, ← Finset.smul_sum, hc N, smul_zero, map_zero]
    have hp0 := hg p hrel
    funext j
    have h2 := hp j
    rw [hp0 j, map_zero, eq_comm, Algebra.smul_def, mul_eq_zero] at h2
    rcases h2 with h2 | h2
    · exact absurd ((map_eq_zero_iff _ (IsFractionRing.injective ℚ[X] (RatFunc ℚ))).mp h2)
        (nonZeroDivisors.coe_ne_zero d)
    · exact h2
  -- the minor `Δ(Q)`
  obtain ⟨r, hr⟩ := combQI_exists_minor
    (fun N j ↦ algebraMap ℚ[X] (RatFunc ℚ) (PowerSeries.coeff N (g j))) hcol
  set A : Matrix (Fin n) (Fin n) ℚ[X] := Matrix.of fun i j ↦ PowerSeries.coeff (r i) (g j)
    with hA
  have hdet : A.det ≠ 0 := by
    intro h0
    apply hr
    have h1 : (Matrix.of fun i j ↦
        algebraMap ℚ[X] (RatFunc ℚ) (PowerSeries.coeff (r i) (g j))) =
        (algebraMap ℚ[X] (RatFunc ℚ)).mapMatrix A := by
      ext i j
      rfl
    rw [h1, ← RingHom.map_det, h0, map_zero]
  set φ : ℚ[X] →+* ℂ := ((Polynomial.aeval Q₀ : ℚ[X] →ₐ[ℚ] ℂ) : ℚ[X] →+* ℂ) with hφ
  have hdet' : (φ.mapMatrix A).det ≠ 0 := by
    rw [← RingHom.map_det]
    exact combQI_aeval_ne_zero_of_transcendental hQ hdet
  -- the specialised relation
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hmul : (φ.mapMatrix A).mulVec c = 0 := by
    funext i
    have h1 := congrArg (PowerSeries.coeff (r i)) hc
    rw [map_sum, map_zero] at h1
    rw [Pi.zero_apply, ← h1, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [PowerSeries.coeff_smul, PowerSeries.coeff_map, smul_eq_mul, mul_comm]
    rfl
  have hc0 := Matrix.eq_zero_of_mulVec_eq_zero hdet' hmul
  exact fun j ↦ congrFun hc0 j

end Ising3D
