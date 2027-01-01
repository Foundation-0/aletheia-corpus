import Ising.PaperII.DifferentialAlgebra.Layers.Kernels

set_option autoImplicit false

/-!
# Paper II, Appendix I: the minor argument

Source: App. I l.273-293 (proof of cor:fieldext) and l.302-309 (proof of
cor:transcendental-y).

In `P2QKernels.lean` both corollaries are deduced from the descent of differential
algebraicity along a field extension. The paper argues with minors; its steps are stated and
proved here.

* `p2Q_diffMon G (j, β) = ξ^j ∏_i (∂^i G)^{β_i}`: the differential monomials (eq:monomials).
* `p2Q_DAlg_iff_dependent`: "clearing denominators converts a putative equation into a linear
  dependence among finitely many distinct differential monomials": `G` is differentially
  algebraic over `R[ξ]` if and only if its differential monomials are linearly dependent
  over the ring of constants `R`.
* `p2Q_finite_rows`, `p2Q_exists_minor`: independence of finitely many series over a field can
  be tested on finitely many rows (coefficients), and some maximal minor is nonzero;
  `p2Q_independent_of_minor` is the converse.
* `p2Q_minor` (audit I.34): for `𝓕` and `𝓑` and every finite list of monomials there is a
  minor `Δ ∈ ℚ[y]`, `Δ ≠ 0`, which stays nonzero in every extension `E' ⊇ k(y)` and proves
  independence of the columns there.
* `p2Q_minor_at` (audit I.36): the same minor at a complex `y₀` transcendental over `ℚ`, the
  independence of the specialised columns over `ℂ`, and the conclusion on differential
  equations.
-/

open PowerSeries
open scoped Polynomial

namespace Ising3D

noncomputable section

/-! ## Differential monomials -/

/-- The differential monomial `X^j ∏_i (∂^i G)^{β_i}` of (eq:monomials), `m = (j, β)`. -/
def p2Q_diffMon {R : Type*} [CommRing R] (G : R⟦X⟧) (m : ℕ × (ℕ →₀ ℕ)) : R⟦X⟧ :=
  X ^ m.1 * m.2.prod fun i e ↦ spread_iterDeriv i G ^ e

/-- Differential monomials commute with a change of the ring of constants. -/
theorem p2Q_diffMon_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (G : R⟦X⟧)
    (m : ℕ × (ℕ →₀ ℕ)) :
    p2Q_diffMon (PowerSeries.map φ G) m = PowerSeries.map φ (p2Q_diffMon G m) := by
  rw [p2Q_diffMon, p2Q_diffMon, map_mul, map_pow, PowerSeries.map_X, map_finsuppProd]
  congr 1
  refine Finsupp.prod_congr fun i _ ↦ ?_
  rw [map_pow, spread_iterDeriv_map]

/-- **An algebraic differential equation is a linear dependence among differential monomials**
(App. I l.274-281). `G ∈ R⟦X⟧` is differentially algebraic over `R[X]` if and only if the
family of all differential monomials `X^j ∏_i (∂^i G)^{β_i}` is linearly dependent over `R`. -/
theorem p2Q_DAlg_iff_dependent {R : Type*} [CommRing R] (G : R⟦X⟧) :
    p2Q_DAlg G ↔ ¬ LinearIndependent R (p2Q_diffMon G) := by
  classical
  let B : Module.Basis (ℕ × (ℕ →₀ ℕ)) R (MvPolynomial ℕ R[X]) :=
    (Polynomial.basisMonomials R).smulTower (MvPolynomial.basisMonomials ℕ R[X])
  let L : MvPolynomial ℕ R[X] →ₗ[R] R⟦X⟧ :=
    (MvPolynomial.aeval (R := R[X]) fun k ↦ spread_iterDeriv k G).toLinearMap.restrictScalars R
  have hLB : ∀ m, L (B m) = p2Q_diffMon G m := by
    rintro ⟨j, β⟩
    have h1 : B (j, β) = MvPolynomial.monomial β (Polynomial.monomial j 1 : R[X]) := by
      rw [Module.Basis.smulTower_apply, MvPolynomial.coe_basisMonomials,
        Polynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
    change MvPolynomial.aeval (R := R[X]) (fun k ↦ spread_iterDeriv k G) (B (j, β)) = _
    rw [h1, MvPolynomial.aeval_monomial, spread_algebraMap_coe, p2Q_diffMon,
      Polynomial.monomial_one_right_eq_X_pow, Polynomial.coe_pow, Polynomial.coe_X]
  have hcomb : Finsupp.linearCombination R (p2Q_diffMon G) =
      L ∘ₗ (B.repr.symm : ((ℕ × (ℕ →₀ ℕ)) →₀ R) →ₗ[R] MvPolynomial ℕ R[X]) := by
    refine Finsupp.lhom_ext fun m a ↦ ?_
    rw [Finsupp.linearCombination_single, LinearMap.comp_apply, LinearEquiv.coe_coe,
      Module.Basis.repr_symm_single, map_smul, hLB]
  have hinj : LinearIndependent R (p2Q_diffMon G) ↔ Function.Injective L := by
    rw [linearIndependent_iff_injective_finsuppLinearCombination, hcomb, LinearMap.coe_comp]
    exact EquivLike.injective_comp B.repr.symm L
  rw [hinj, injective_iff_map_eq_zero]
  push Not
  constructor
  · rintro ⟨P, hP0, hP⟩
    exact ⟨P, hP, hP0⟩
  · rintro ⟨P, hP, hP0⟩
    exact ⟨P, hP0, hP⟩

/-- **Each candidate equation involves one finite list of monomials** (App. I l.305-306): `G`
is differentially transcendental if and only if every finite family of differential monomials
is linearly independent over the ring of constants. -/
theorem p2Q_not_DAlg_iff_finset {R : Type*} [CommRing R] (G : R⟦X⟧) :
    ¬ p2Q_DAlg G ↔ ∀ S : Finset (ℕ × (ℕ →₀ ℕ)),
      LinearIndependent R fun m : S ↦ p2Q_diffMon G m := by
  rw [p2Q_DAlg_iff_dependent, not_not, linearIndependent_iff_finset_linearIndependent]
  rfl

/-! ## Independence tested on finitely many rows -/

/-- **A nonzero maximal minor** (App. I l.282-291). If finitely many power series `v_b` over a
field `K` are linearly independent over `K`, then for some choice of rows `n_a` (powers of the
variable) the square matrix `([X^{n_a}] v_b)_{a, b}` has nonzero determinant. -/
theorem p2Q_exists_minor {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι] (v : ι → K⟦X⟧)
    (hv : LinearIndependent K v) :
    ∃ rows : ι → ℕ, (Matrix.of fun a b : ι ↦ PowerSeries.coeff (rows a) (v b)).det ≠ 0 := by
  classical
  let row : ℕ → ι → K := fun n b ↦ PowerSeries.coeff n (v b)
  have hspan : Submodule.span K (Set.range row) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hne)
    have hfx : ∀ x : ι → K, f x = ∑ b, x b * f (Pi.single b 1) := by
      intro x
      conv_lhs => rw [pi_eq_sum_univ' x]
      rw [map_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [map_smul, smul_eq_mul]
    have hsum : ∑ b, f (Pi.single b 1) • v b = 0 := by
      ext n
      have h1 : f (row n) = 0 := hf (Submodule.subset_span ⟨n, rfl⟩)
      rw [hfx] at h1
      rw [map_sum, map_zero, ← h1]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [PowerSeries.coeff_smul, smul_eq_mul, mul_comm]
    have hzero := Fintype.linearIndependent_iff.mp hv _ hsum
    refine hf0 (LinearMap.ext fun x ↦ ?_)
    rw [hfx, LinearMap.zero_apply]
    exact Finset.sum_eq_zero fun b _ ↦ by rw [hzero b, mul_zero]
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' K row
  rw [hspan] at hsp
  let e : ι ≃ κ := (Pi.basisFun K ι).indexEquiv (Module.Basis.mk hli hsp.ge)
  refine ⟨a ∘ e, ?_⟩
  have hli' : LinearIndependent K fun i : ι ↦ row (a (e i)) := hli.comp e e.injective
  have hunit := (Matrix.linearIndependent_row_iff_isUnit
    (A := Matrix.of fun i b : ι ↦ PowerSeries.coeff ((a ∘ e) i) (v b))).mp hli'
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- **The converse**: a nonzero minor proves the independence of the columns. -/
theorem p2Q_independent_of_minor {R ι : Type*} [CommRing R] [IsDomain R] [Fintype ι]
    [DecidableEq ι] (v : ι → R⟦X⟧) (rows : ι → ℕ)
    (h : (Matrix.of fun a b : ι ↦ PowerSeries.coeff (rows a) (v b)).det ≠ 0) :
    LinearIndependent R v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h1 : (Matrix.of fun a b : ι ↦ PowerSeries.coeff (rows a) (v b)).mulVec c = 0 := by
    funext a
    have h2 := congrArg (PowerSeries.coeff (rows a)) hc
    rw [map_sum, map_zero] at h2
    rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h2]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Matrix.of_apply, PowerSeries.coeff_smul, smul_eq_mul, mul_comm]
  exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero h h1)

/-- **Independence can be tested on finitely many rows** (App. I l.282-288). The kernels of the
matrices formed by the first `N` rows (the coefficients of `X^n`, `n < N`) are a descending
chain of subspaces of `K^ι`; for independent columns one of them is already zero. -/
theorem p2Q_finite_rows {K ι : Type*} [Field K] [Fintype ι] (v : ι → K⟦X⟧)
    (hv : LinearIndependent K v) :
    ∃ N : ℕ, ∀ c : ι → K, (∀ n < N, ∑ b, c b * PowerSeries.coeff n (v b) = 0) → c = 0 := by
  classical
  obtain ⟨rows, hdet⟩ := p2Q_exists_minor v hv
  refine ⟨Finset.univ.sup rows + 1, fun c hc ↦ Matrix.eq_zero_of_mulVec_eq_zero hdet ?_⟩
  funext a
  have h1 := hc (rows a) (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ a)))
  rw [Matrix.mulVec, dotProduct, Pi.zero_apply, ← h1]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Matrix.of_apply, mul_comm]

/-! ## The minors of `𝓕` and `𝓑` -/

/-- The minor of the differential monomials in `S` on the rows `rows`: the determinant of the
matrix of the coefficients `[X^{rows a}]` of the monomials `b ∈ S`. -/
def p2Q_minorDet {R : Type*} [CommRing R] (G : R⟦X⟧) (S : Finset (ℕ × (ℕ →₀ ℕ)))
    (rows : S → ℕ) : R :=
  (Matrix.of fun a b : S ↦ PowerSeries.coeff (rows a) (p2Q_diffMon G b)).det

/-- Minors commute with a change of the ring of constants. -/
theorem p2Q_minorDet_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (G : R⟦X⟧)
    (T : Finset (ℕ × (ℕ →₀ ℕ))) (rows : T → ℕ) :
    p2Q_minorDet (PowerSeries.map φ G) T rows = φ (p2Q_minorDet G T rows) := by
  rw [p2Q_minorDet, p2Q_minorDet, RingHom.map_det]
  congr 1
  ext a b
  rw [Matrix.of_apply, p2Q_diffMon_map, PowerSeries.coeff_map]
  rfl

/-- For a differentially transcendental series over a domain, every finite list of differential
monomials has a nonzero maximal minor. -/
theorem p2Q_exists_minorDet {R : Type*} [CommRing R] [IsDomain R] {G : R⟦X⟧}
    (hG : ¬ p2Q_DAlg G) (S : Finset (ℕ × (ℕ →₀ ℕ))) :
    ∃ rows : S → ℕ, p2Q_minorDet G S rows ≠ 0 := by
  classical
  have h1 : ¬ p2Q_DAlg (PowerSeries.map (algebraMap R (FractionRing R)) G) := fun h ↦
    hG ((p2Q_DAlg_fraction_iff R (FractionRing R) G).mp h)
  obtain ⟨rows, hrows⟩ := p2Q_exists_minor _ ((p2Q_not_DAlg_iff_finset _).mp h1 S)
  refine ⟨rows, fun h0 ↦ hrows ?_⟩
  have h2 := p2Q_minorDet_map (algebraMap R (FractionRing R)) G S rows
  rw [h0, map_zero] at h2
  exact h2

/-- The two generating functions over `ℚ[y]` are differentially transcendental. -/
theorem p2Q_generating_transcendental {G : ℚ[X]⟦X⟧} (hG : G = p2C_Fser ∨ G = p2C_Bser) :
    ¬ p2Q_DAlg G := by
  have h := p2Q_kernels_transcendental (p2Q_transcendental_X ℚ)
  rw [p2Q_calF_eq_map, p2Q_calB_eq_map, p2Q_DAlg_at_iff (p2Q_transcendental_X ℚ),
    p2Q_DAlg_at_iff (p2Q_transcendental_X ℚ)] at h
  rcases hG with rfl | rfl
  · exact h.1
  · exact h.2

/-- **The minor argument for cor:fieldext** (audit I.34; App. I l.273-293). Let `G` be `𝓕` or
`𝓑`, as a series in `ξ` with coefficients in `ℚ[y]`, and `S` a finite list of differential
monomials `ξ^j ∏ (∂_ξ^i G)^{β_i}` (eq:monomials). Their coefficients are in `ℚ[y]`, and there
are finitely many rows on which the maximal minor `Δ(y) ∈ ℚ[y]` is nonzero. Under the
inclusion into any extension field `E' ⊇ k(y)` (`k = ℂ` in the paper) the corresponding minor
of the series over `E'` is the image of `Δ`, it remains nonzero, and the monomials are linearly
independent over `E'`. -/
theorem p2Q_minor {G : ℚ[X]⟦X⟧} (hG : G = p2C_Fser ∨ G = p2C_Bser)
    (S : Finset (ℕ × (ℕ →₀ ℕ))) :
    ∃ (rows : S → ℕ) (Δ : ℚ[X]), Δ ≠ 0 ∧ p2Q_minorDet G S rows = Δ ∧
      ∀ (k : Type*) [Field k] [CharZero k] (E' : Type*) [Field E'] [Algebra (RatFunc k) E'],
        let ι : ℚ[X] →+* E' := (algebraMap (RatFunc k) E').comp (p2Q_at RatFunc.X)
        p2Q_minorDet (PowerSeries.map ι G) S rows = ι Δ ∧ ι Δ ≠ 0 ∧
          LinearIndependent E' fun m : S ↦ p2Q_diffMon (PowerSeries.map ι G) m := by
  classical
  obtain ⟨rows, hrows⟩ := p2Q_exists_minorDet (p2Q_generating_transcendental hG) S
  refine ⟨rows, p2Q_minorDet G S rows, hrows, rfl, fun k _ _ E' _ _ ↦ ?_⟩
  intro ι
  have hinj : Function.Injective ι :=
    (algebraMap (RatFunc k) E').injective.comp
      (p2Q_at_injective (p2Q_transcendental_ratFuncX k))
  have h1 : p2Q_minorDet (PowerSeries.map ι G) S rows = ι (p2Q_minorDet G S rows) :=
    p2Q_minorDet_map ι G S rows
  have h2 : ι (p2Q_minorDet G S rows) ≠ 0 := fun h0 ↦
    hrows (hinj (h0.trans (map_zero ι).symm))
  refine ⟨h1, h2, p2Q_independent_of_minor _ rows ?_⟩
  rw [← h1] at h2
  exact h2

/-- **The minor argument for cor:transcendental-y** (audit I.36; App. I l.302-308). Let `G` be
`𝓕` or `𝓑` and `y₀ ∈ ℂ` transcendental over `ℚ`. For each finite list `S` of differential
monomials, the evaluation at `y₀` preserves the nonzero minor `Δ ∈ ℚ[y]`: the minor of the
specialised series is `Δ(y₀) ≠ 0`, so the specialised columns are linearly independent over
`ℂ`. As every algebraic differential equation involves one such finite list, `G(ξ, y₀)` is not
differentially algebraic. -/
theorem p2Q_minor_at {G : ℚ[X]⟦X⟧} (hG : G = p2C_Fser ∨ G = p2C_Bser) (y₀ : ℂ)
    (hy : Transcendental ℚ y₀) :
    (∀ S : Finset (ℕ × (ℕ →₀ ℕ)), ∃ (rows : S → ℕ) (Δ : ℚ[X]), Δ ≠ 0 ∧
      p2Q_minorDet G S rows = Δ ∧
      p2Q_minorDet (PowerSeries.map (p2Q_at y₀) G) S rows = Polynomial.aeval y₀ Δ ∧
      Polynomial.aeval y₀ Δ ≠ 0 ∧
      LinearIndependent ℂ fun m : S ↦ p2Q_diffMon (PowerSeries.map (p2Q_at y₀) G) m) ∧
    ¬ p2Q_DAlg (PowerSeries.map (p2Q_at y₀) G) := by
  classical
  have key : ∀ S : Finset (ℕ × (ℕ →₀ ℕ)), ∃ (rows : S → ℕ) (Δ : ℚ[X]), Δ ≠ 0 ∧
      p2Q_minorDet G S rows = Δ ∧
      p2Q_minorDet (PowerSeries.map (p2Q_at y₀) G) S rows = Polynomial.aeval y₀ Δ ∧
      Polynomial.aeval y₀ Δ ≠ 0 ∧
      LinearIndependent ℂ fun m : S ↦ p2Q_diffMon (PowerSeries.map (p2Q_at y₀) G) m := by
    intro S
    obtain ⟨rows, hrows⟩ := p2Q_exists_minorDet (p2Q_generating_transcendental hG) S
    have h1 := p2Q_minorDet_map (p2Q_at y₀) G S rows
    have h2 : p2Q_at y₀ (p2Q_minorDet G S rows) ≠ 0 := fun h0 ↦
      hrows (p2Q_at_injective hy (h0.trans (map_zero _).symm))
    refine ⟨rows, p2Q_minorDet G S rows, hrows, rfl, h1, h2,
      p2Q_independent_of_minor _ rows ?_⟩
    rw [← h1] at h2
    exact h2
  refine ⟨key, (p2Q_not_DAlg_iff_finset _).mpr fun S ↦ ?_⟩
  obtain ⟨_, _, _, _, _, _, h⟩ := key S
  exact h

end

end Ising3D
