import Ising.Shared.Consequences.Correlations.MayerForm
import Ising.Shared.Pressure.Anisotropic.Poly

/-!
# Integrality of the Mayer coefficients (upstream T2-LC-v1 (c), integrality part)

Upstream claim T2-KS-LC, part T2-LC-v1 (c): "Every `J_n` has degree at most `n` in each
directional variable, and `n J_n` belongs to `ℤ[x_1, …, x_d]`", where `x_j = e^{-4K_j}` and `J_n`
is the coefficient of `zⁿ` of the bulk pressure in a field (in the library: `mayerCoeff n K`
in the isotropic case and `anisoBS_mayerCoeff n K` for directional couplings).

The library has the rational forms `mayerCoeff_form` (`b_n(K) = e^{-12Kn} B_n(e^{4K})`,
`B_n ∈ ℚ[X]`) and `anisoBS_mayerCoeff_poly` (`J_n(K) = B_n(e^{-4K_0}, e^{-4K_1}, e^{-4K_2})`,
`B_n ∈ ℚ[x_0, x_1, x_2]`). Here the integrality is proved structurally.

* `quickLc_derivative_log_subst_mul`: for `g` without constant term, `(log (1 + g))' (1 + g) = g'`.
* `quickLc_coeff_log_subst_map`: if `q ∈ R⟦z⟧` has no constant term and `ψ : R →+* A` is a ring
  hom into a `ℚ`-algebra, then `(n + 1) [z^{n+1}] log (1 + ψ q) = ψ ([zⁿ] q' (1 + q)⁻¹)`; so
  `n [zⁿ] log (1 + q)` lies in the coefficient ring `R` (for instance `R = ℤ[X]`) although
  `log` itself needs denominators.
* `quickLc_coeff_mem_graded`: the same element lies in the grade `n + 1` of any multiplicative
  grading of `R` for which `[zᵐ] q` has grade `m` (used for the degree bounds).
* The cluster formula `mayerCoeff_eq_clusterSum` (a finite Möbius sum of such logarithms) then
  gives the main statements:
  - `quickLc_mayerCoeff_int`: `n b_n(K) = e^{-12Kn} P_n(e^{4K})` with `P_n ∈ ℤ[X]` and
    `deg P_n ≤ 3n`, for every real `K`;
  - `quickLc_mayerCoeff_int_neg`: equivalently `n b_n(K) = Q_n(e^{-4K})` with `Q_n ∈ ℤ[X]`,
    `deg Q_n ≤ 3n` (the isotropic case of the upstream wording);
  - `quickLc_anisoMayerCoeff_int`: for directional couplings,
    `n J_n(K) = P_n(e^{-4K_0}, e^{-4K_1}, e^{-4K_2})` with `P_n ∈ ℤ[x_0, x_1, x_2]` of degree at
    most `n` in each variable (the upstream wording for `d = 3`).

The degree bounds come from the bulk cut formula: a set `S` has at most `3|S|` internal bonds,
and at most `|S|` sites `x ∈ S` with `x + e_d ∉ S`. For instance `1·b_1 = e^{-12K}`,
`2 b_2 = 6 e^{-20K} - 7 e^{-24K}` and `3 b_3 = 45 e^{-28K} - 108 e^{-32K} + 64 e^{-36K}`
(`MayerValuesMain.lean`).
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-! ### The logarithmic derivative and integrality of `n [zⁿ] log` -/

open PowerSeries in
/-- For a power series `g` without constant term over a `ℚ`-algebra, the formal logarithm
`L = log (1 + g)` satisfies `L' · (1 + g) = g'`. -/
theorem quickLc_derivative_log_subst_mul {A : Type*} [CommRing A] [Algebra ℚ A] {g : A⟦X⟧}
    (hg : constantCoeff g = 0) :
    d⁄dX ((log A).subst g : A⟦X⟧) * (1 + g) = d⁄dX g := by
  have hs : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  have h1 := congrArg (substAlgHom hs (R := A)) (derivative_log_mul_one_add_X (A := A))
  rw [map_mul, map_add, map_one, coe_substAlgHom, subst_X hs] at h1
  rw [derivative_subst hs]
  calc (d⁄dX (log A)).subst g * d⁄dX g * (1 + g)
      = ((d⁄dX (log A)).subst g * (1 + g)) * d⁄dX g := by ring
    _ = d⁄dX g := by rw [h1, one_mul]

open PowerSeries in
/-- **Integrality of `n [zⁿ] log`.** Let `q ∈ R⟦z⟧` have no constant term and let
`ψ : R →+* A` be a ring hom into a `ℚ`-algebra. Then
`(n + 1) [z^{n+1}] log (1 + ψ q) = ψ ([zⁿ] q' (1 + q)⁻¹)`, an element of the image of `R`. -/
theorem quickLc_coeff_log_subst_map {R A : Type*} [CommRing R] [CommRing A] [Algebra ℚ A]
    (ψ : R →+* A) {q : R⟦X⟧} (hq : constantCoeff q = 0) (n : ℕ) :
    coeff (n + 1) ((log A).subst (map ψ q) : A⟦X⟧) * ((n : A) + 1) =
      ψ (coeff n (d⁄dX q * invOfUnit (1 + q) 1)) := by
  have hq' : constantCoeff (map ψ q) = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hq,
      map_zero]
  have hu : (1 + q) * invOfUnit (1 + q) 1 = 1 := mul_invOfUnit _ _ (by simp [hq])
  have hu' : (1 + map ψ q) * map ψ (invOfUnit (1 + q) 1) = 1 := by
    rw [← map_one (map ψ), ← map_add, ← map_mul, hu, map_one]
  have hder : d⁄dX (map ψ q) = map ψ (d⁄dX q) := by
    ext m
    simp [coeff_derivative, coeff_map]
  have key : d⁄dX ((log A).subst (map ψ q) : A⟦X⟧) =
      map ψ (d⁄dX q * invOfUnit (1 + q) 1) := by
    calc d⁄dX ((log A).subst (map ψ q) : A⟦X⟧)
        = d⁄dX ((log A).subst (map ψ q) : A⟦X⟧) *
            ((1 + map ψ q) * map ψ (invOfUnit (1 + q) 1)) := by rw [hu', mul_one]
      _ = (d⁄dX ((log A).subst (map ψ q) : A⟦X⟧) * (1 + map ψ q)) *
            map ψ (invOfUnit (1 + q) 1) := by ring
      _ = _ := by rw [quickLc_derivative_log_subst_mul hq', hder, map_mul]
  rw [← coeff_derivative, key, coeff_map]

open PowerSeries in
/-- **Graded integrality.** Let `G : ℕ → AddSubgroup R` be a multiplicative grading
(`1 ∈ G 0` and `G a · G b ⊆ G (a + b)`). If `q` has no constant term and `[zᵐ] q ∈ G m` for
every `m`, then `[zⁿ] q' (1 + q)⁻¹ ∈ G (n + 1)`. -/
theorem quickLc_coeff_mem_graded {R : Type*} [CommRing R] (G : ℕ → AddSubgroup R)
    (hone : (1 : R) ∈ G 0)
    (hmul : ∀ a b : ℕ, ∀ x y : R, x ∈ G a → y ∈ G b → x * y ∈ G (a + b))
    {q : R⟦X⟧} (hq0 : constantCoeff q = 0) (hq : ∀ m, coeff m q ∈ G m) (n : ℕ) :
    coeff n (d⁄dX q * invOfUnit (1 + q) 1) ∈ G (n + 1) := by
  have h1q : ∀ m, coeff m (1 + q) ∈ G m := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [map_add, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hq0,
        add_zero, map_one]
      exact hone
    · rw [map_add, coeff_one, ite_eq_right fun h ↦ absurd h hm.ne', zero_add]
      exact hq m
  have hinv : ∀ m, coeff m (invOfUnit (1 + q) 1) ∈ G m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rw [coeff_invOfUnit]
      split_ifs with hm
      · subst hm
        simpa using hone
      · simp only [inv_one, Units.val_one, neg_mul, one_mul]
        refine neg_mem (sum_mem fun x hx ↦ ?_)
        split_ifs with hlt
        · have h := hmul _ _ _ _ (h1q x.1) (ih x.2 hlt)
          rwa [Finset.HasAntidiagonal.mem_antidiagonal.mp hx] at h
        · exact zero_mem _
  have hder : ∀ m, coeff m (d⁄dX q) ∈ G (m + 1) := by
    intro m
    rw [coeff_derivative, show ((m : R) + 1) = ((m + 1 : ℕ) : R) by push_cast; ring,
      mul_comm, ← nsmul_eq_mul]
    exact AddSubgroup.nsmul_mem _ (hq _) _
  rw [coeff_mul]
  refine sum_mem fun x hx ↦ ?_
  have h := hmul _ _ _ _ (hder x.1) (hinv x.2)
  have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rwa [show x.1 + 1 + x.2 = n + 1 by omega] at h

/-! ### The isotropic coefficients -/

/-- The additive subgroup of integer polynomials of degree at most `3N`. -/
def quickLc_degGrade (N : ℕ) : AddSubgroup ℤ[X] where
  carrier := {p | p.natDegree ≤ 3 * N}
  zero_mem' := by simp
  add_mem' := fun ha hb ↦ (Polynomial.natDegree_add_le _ _).trans (max_le ha hb)
  neg_mem' := fun ha ↦ by simpa using ha

/-- Membership in `quickLc_degGrade N`. -/
theorem quickLc_mem_degGrade {N : ℕ} {p : ℤ[X]} :
    p ∈ quickLc_degGrade N ↔ p.natDegree ≤ 3 * N := Iff.rfl

/-- `quickLc_degGrade` is multiplicative. -/
theorem quickLc_degGrade_mul (a b : ℕ) (x y : ℤ[X]) (hx : x ∈ quickLc_degGrade a)
    (hy : y ∈ quickLc_degGrade b) : x * y ∈ quickLc_degGrade (a + b) := by
  rw [quickLc_mem_degGrade] at *
  exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- A finite set of sites has at most `3|S|` internal bonds. -/
theorem quickLc_card_bonds_le (S : Finset Site) : (bonds S).card ≤ 3 * S.card := by
  rw [bonds]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The integer lattice-gas series of `T'` in the bulk, in the variable `y = e^{4K}` after
removing the factor `e^{-12K|S|}`: `Σ_{S ⊆ T'} z^{|S|} y^{|bonds S|}`. -/
noncomputable def quickLc_bulkSeries (T' : Finset Site) : ℤ[X]⟦X⟧ :=
  ∑ S ∈ T'.powerset, PowerSeries.monomial S.card (Polynomial.X ^ (bonds S).card)

/-- The constant coefficient of `quickLc_bulkSeries T' - 1` is `0`. -/
theorem quickLc_constantCoeff_bulkSeries (T' : Finset Site) :
    PowerSeries.constantCoeff (quickLc_bulkSeries T' - 1) = 0 := by
  rw [map_sub, map_one, sub_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    quickLc_bulkSeries, map_sum, Finset.sum_eq_single ∅]
  · simp [bonds]
  · intro S _ hS
    rw [PowerSeries.coeff_monomial,
      ite_eq_right fun h ↦ hS (Finset.card_eq_zero.mp h.symm)]
  · exact fun h ↦ absurd (Finset.empty_mem_powerset T') h

/-- The coefficient of `zᵐ` of `quickLc_bulkSeries T' - 1` has degree at most `3m`. -/
theorem quickLc_coeff_bulkSeries_mem (T' : Finset Site) (m : ℕ) :
    PowerSeries.coeff m (quickLc_bulkSeries T' - 1) ∈ quickLc_degGrade m := by
  rw [map_sub]
  refine sub_mem ?_ ?_
  · rw [quickLc_bulkSeries, map_sum]
    refine sum_mem fun S _ ↦ ?_
    rw [PowerSeries.coeff_monomial]
    split_ifs with h
    · rw [quickLc_mem_degGrade, Polynomial.natDegree_X_pow, h]
      exact quickLc_card_bonds_le S
    · exact zero_mem _
  · rw [PowerSeries.coeff_one]
    split_ifs with h
    · subst h
      simp [quickLc_mem_degGrade]
    · exact zero_mem _

/-- **Integral form of a bulk cluster coefficient.** For every finite `T` and every `n`,
`n [zⁿ] w_K(T) = e^{-12Kn} P(e^{4K})` with `P ∈ ℤ[X]` of degree at most `3n`, for every real
`K`. -/
theorem quickLc_exists_intPoly_coeff_bulkWeight (T : Finset Site) (n : ℕ) :
    ∃ P : ℤ[X], P.natDegree ≤ 3 * n ∧ ∀ K : ℝ,
      (n : ℝ) * PowerSeries.coeff n (bulkWeight K T) =
        Real.exp (-12 * K * n) * (P.map (Int.castRingHom ℝ)).eval (Real.exp (4 * K)) := by
  rcases n with _ | m
  · exact ⟨0, by simp, fun K ↦ by simp⟩
  set q : Finset Site → ℤ[X]⟦X⟧ := fun T' ↦ quickLc_bulkSeries T' - 1 with hqdef
  set c : Finset Site → ℤ[X] := fun T' ↦
    PowerSeries.coeff m (d⁄dX (q T') * PowerSeries.invOfUnit (1 + q T') 1) with hcdef
  have hcmem : ∀ T', c T' ∈ quickLc_degGrade (m + 1) := fun T' ↦
    quickLc_coeff_mem_graded quickLc_degGrade (by simp [quickLc_mem_degGrade])
      quickLc_degGrade_mul (quickLc_constantCoeff_bulkSeries T')
      (quickLc_coeff_bulkSeries_mem T') m
  refine ⟨∑ T' ∈ T.powerset, (-1 : ℤ[X]) ^ (T \ T').card * c T', ?_, fun K ↦ ?_⟩
  · have hmem : ∑ T' ∈ T.powerset, (-1 : ℤ[X]) ^ (T \ T').card * c T' ∈
        quickLc_degGrade (m + 1) := by
      refine sum_mem fun T' _ ↦ ?_
      rcases neg_one_pow_eq_or ℤ[X] (T \ T').card with h | h <;> rw [h]
      · rw [one_mul]
        exact hcmem T'
      · rw [neg_one_mul]
        exact neg_mem (hcmem T')
    exact hmem
  set φ : ℤ[X] →+* ℝ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) (Real.exp (4 * K))
    with hφ
  have hpoly : ∀ T' ⊆ T, ((subGasPoly (nbhd T) K T' : ℝ[X]) : ℝ⟦X⟧) - 1 =
      PowerSeries.rescale (Real.exp (-12 * K)) (PowerSeries.map φ (q T')) := by
    intro T' hT'
    rw [hqdef, map_sub, map_one, map_sub, map_one]
    congr 1
    ext j
    rw [Polynomial.coeff_coe, subGasPoly, Polynomial.finsetSum_coeff, PowerSeries.coeff_rescale,
      PowerSeries.coeff_map, quickLc_bulkSeries, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [PowerSeries.coeff_monomial]
    by_cases hj : S.card = j
    · subst hj
      have hc := cutCount_nbhd_add_two_mul T S ((Finset.mem_powerset.mp hS).trans hT')
      have hc' : (cutCount (nbhd T) S : ℝ) = 6 * S.card - 2 * (bonds S).card := by
        have := congrArg (Nat.cast (R := ℝ)) hc
        push_cast at this
        linarith
      simp only [Polynomial.coeff_monomial_same, ite_true, hφ, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X_pow]
      rw [hc', ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
      congr 1
      ring
    · simp [Ne.symm hj]
  have hq0 : ∀ T', PowerSeries.constantCoeff (PowerSeries.map φ (q T')) = 0 := by
    intro T'
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, quickLc_constantCoeff_bulkSeries, map_zero]
  have hlog : ∀ T' ⊆ T, ((m + 1 : ℕ) : ℝ) *
      PowerSeries.coeff (m + 1) (subGasLog (nbhd T) K T') =
        Real.exp (-12 * K) ^ (m + 1) * φ (c T') := by
    intro T' hT'
    rw [subGasLog, hpoly T' hT']
    have h1 := coeff_log_subst_rescale_map (RingHom.id ℝ) (Real.exp (-12 * K))
      (PowerSeries.map φ (q T')) (hq0 T') (m + 1)
    simp only [PowerSeries.map_id, id_eq, RingHom.id_apply] at h1
    rw [h1, ← quickLc_coeff_log_subst_map φ (quickLc_constantCoeff_bulkSeries T') m]
    push_cast
    ring
  have hexp : Real.exp (-12 * K * ((m + 1 : ℕ) : ℝ)) = Real.exp (-12 * K) ^ (m + 1) := by
    rw [← Real.exp_natCast_mul]
    ring_nf
  rw [Polynomial.eval_map, ← Polynomial.coe_eval₂RingHom, ← hφ, map_sum, hexp, Finset.mul_sum,
    bulkWeight, gasClusterWeight, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' hT' ↦ ?_
  rw [map_rat_smul, Rat.smul_def, map_mul, map_pow, map_neg, map_one, ← mul_assoc,
    mul_comm (((m + 1 : ℕ) : ℝ)), mul_assoc, hlog T' (Finset.mem_powerset.mp hT')]
  push_cast
  ring

/-- **T2-LC-v1 (c), integrality, isotropic form.** For every `n`, `n b_n(K) = e^{-12Kn} P_n(e^{4K})`
for a polynomial `P_n ∈ ℤ[X]` of degree at most `3n`, for every real `K`. -/
theorem quickLc_mayerCoeff_int (n : ℕ) :
    ∃ P : ℤ[X], P.natDegree ≤ 3 * n ∧ ∀ K : ℝ,
      (n : ℝ) * mayerCoeff n K =
        Real.exp (-12 * K * n) * (P.map (Int.castRingHom ℝ)).eval (Real.exp (4 * K)) := by
  choose P hPdeg hP using fun T : Finset Site ↦ quickLc_exists_intPoly_coeff_bulkWeight T n
  refine ⟨∑ T ∈ normClusters n, P T, ?_, fun K ↦ ?_⟩
  · have hmem : ∑ T ∈ normClusters n, P T ∈ quickLc_degGrade n :=
      sum_mem fun T _ ↦ hPdeg T
    exact hmem
  have hlim : mayerCoeff n K =
      ∑ T ∈ normClusters n, PowerSeries.coeff n (bulkWeight K T) :=
    (tendsto_gasLogCoeff_box_div K n).limUnder_eq
  rw [hlim, Finset.mul_sum, Polynomial.map_sum,
    Polynomial.eval_finsetSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun T _ ↦ hP T K

/-- **T2-LC-v1 (c), integrality, in the variable `x = e^{-4K}`.** For every `n`,
`n b_n(K) = Q_n(e^{-4K})` for a polynomial `Q_n ∈ ℤ[X]` of degree at most `3n` (the reflection
of `P_n` of `quickLc_mayerCoeff_int`), for every real `K`. -/
theorem quickLc_mayerCoeff_int_neg (n : ℕ) :
    ∃ Q : ℤ[X], Q.natDegree ≤ 3 * n ∧ ∀ K : ℝ,
      (n : ℝ) * mayerCoeff n K = (Q.map (Int.castRingHom ℝ)).eval (Real.exp (-4 * K)) := by
  obtain ⟨P, hPdeg, hP⟩ := quickLc_mayerCoeff_int n
  refine ⟨P.reflect (3 * n), Polynomial.natDegree_reflect_le.trans (max_le le_rfl hPdeg),
    fun K ↦ ?_⟩
  let _ : Invertible (Real.exp (4 * K)) := invertibleOfNonzero (Real.exp_pos _).ne'
  have h := Polynomial.eval₂_reflect_mul_pow (Int.castRingHom ℝ) (Real.exp (4 * K)) (3 * n) P
    hPdeg
  have hx : ⅟(Real.exp (4 * K)) = Real.exp (-4 * K) := by
    rw [invOf_eq_inv, ← Real.exp_neg]
    ring_nf
  rw [hx, ← Real.exp_natCast_mul] at h
  rw [hP K, Polynomial.eval_map, Polynomial.eval_map, ← h, ← mul_assoc, mul_comm (Real.exp _),
    mul_assoc, ← Real.exp_add, show (-12 * K * n + ((3 * n : ℕ) : ℝ) * (4 * K)) = 0 by
      push_cast; ring, Real.exp_zero, mul_one]

/-! ### The anisotropic coefficients -/

/-- The additive subgroup of integer polynomials in `x_0, x_1, x_2` of degree at most `N` in
the variable `x_d`. -/
def quickLc_varGrade (d : Fin 3) (N : ℕ) : AddSubgroup (MvPolynomial (Fin 3) ℤ) where
  carrier := {p | p.degreeOf d ≤ N}
  zero_mem' := by simp
  add_mem' := fun ha hb ↦ (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le ha hb)
  neg_mem' := fun ha ↦ by simpa [MvPolynomial.degreeOf_neg] using ha

/-- Membership in `quickLc_varGrade d N`. -/
theorem quickLc_mem_varGrade {d : Fin 3} {N : ℕ} {p : MvPolynomial (Fin 3) ℤ} :
    p ∈ quickLc_varGrade d N ↔ p.degreeOf d ≤ N := Iff.rfl

/-- `quickLc_varGrade d` is multiplicative. -/
theorem quickLc_varGrade_mul (d : Fin 3) (a b : ℕ) (x y : MvPolynomial (Fin 3) ℤ)
    (hx : x ∈ quickLc_varGrade d a) (hy : y ∈ quickLc_varGrade d b) :
    x * y ∈ quickLc_varGrade d (a + b) := by
  rw [quickLc_mem_varGrade] at *
  exact (MvPolynomial.degreeOf_mul_le _ _ _).trans (by omega)

/-- The number `m_d(S)` of sites `x ∈ S` with `x + e_d ∉ S`. -/
def quickLc_exitCount (S : Finset Site) (d : Fin 3) : ℕ :=
  (S.filter fun x ↦ x + unitVec d ∉ S).card

/-- The integer anisotropic lattice-gas series of `T'` in the bulk, in the variables
`x_d = e^{-4K_d}`: `Σ_{S ⊆ T'} z^{|S|} ∏_d x_d^{m_d(S)}`. -/
noncomputable def quickLc_anisoBulkSeries (T' : Finset Site) : (MvPolynomial (Fin 3) ℤ)⟦X⟧ :=
  ∑ S ∈ T'.powerset, PowerSeries.monomial S.card
    (∏ d : Fin 3, MvPolynomial.X d ^ quickLc_exitCount S d)

/-- The constant coefficient of `quickLc_anisoBulkSeries T' - 1` is `0`. -/
theorem quickLc_constantCoeff_anisoBulkSeries (T' : Finset Site) :
    PowerSeries.constantCoeff (quickLc_anisoBulkSeries T' - 1) = 0 := by
  rw [map_sub, map_one, sub_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    quickLc_anisoBulkSeries, map_sum, Finset.sum_eq_single ∅]
  · simp [quickLc_exitCount]
  · intro S _ hS
    rw [PowerSeries.coeff_monomial,
      ite_eq_right fun h ↦ hS (Finset.card_eq_zero.mp h.symm)]
  · exact fun h ↦ absurd (Finset.empty_mem_powerset T') h

/-- The monomial `∏_{d'} x_{d'}^{m_{d'}(S)}` has degree at most `|S|` in each variable. -/
theorem quickLc_degreeOf_prod_le (S : Finset Site) (d : Fin 3) :
    (∏ d' : Fin 3, (MvPolynomial.X d' : MvPolynomial (Fin 3) ℤ) ^ quickLc_exitCount S d').degreeOf
      d ≤ S.card := by
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ?_
  have h : ∀ d' : Fin 3, ((MvPolynomial.X d' : MvPolynomial (Fin 3) ℤ) ^
      quickLc_exitCount S d').degreeOf d ≤ if d = d' then quickLc_exitCount S d' else 0 := by
    intro d'
    refine (MvPolynomial.degreeOf_pow_le _ _ _).trans ?_
    rw [MvPolynomial.degreeOf_X]
    split_ifs <;> simp
  refine (Finset.sum_le_sum fun d' _ ↦ h d').trans ?_
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.card_filter_le _ _

/-- The coefficient of `zᵐ` of `quickLc_anisoBulkSeries T' - 1` has degree at most `m` in each
variable. -/
theorem quickLc_coeff_anisoBulkSeries_mem (T' : Finset Site) (d : Fin 3) (m : ℕ) :
    PowerSeries.coeff m (quickLc_anisoBulkSeries T' - 1) ∈ quickLc_varGrade d m := by
  rw [map_sub]
  refine sub_mem ?_ ?_
  · rw [quickLc_anisoBulkSeries, map_sum]
    refine sum_mem fun S _ ↦ ?_
    rw [PowerSeries.coeff_monomial]
    split_ifs with h
    · rw [quickLc_mem_varGrade, h]
      exact quickLc_degreeOf_prod_le S d
    · exact zero_mem _
  · rw [PowerSeries.coeff_one]
    split_ifs with h
    · subst h
      simp [quickLc_mem_varGrade]
    · exact zero_mem _

/-- **Integral form of an anisotropic bulk cluster coefficient.** For every finite `T` and every
`n`, `n [zⁿ] w_K(T) = P(e^{-4K_0}, e^{-4K_1}, e^{-4K_2})` with `P ∈ ℤ[x_0, x_1, x_2]` of degree at
most `n` in each variable, for every real coupling triple `K`. -/
theorem quickLc_exists_intPoly_coeff_anisoBulkWeight (T : Finset Site) (n : ℕ) :
    ∃ P : MvPolynomial (Fin 3) ℤ, (∀ d, P.degreeOf d ≤ n) ∧ ∀ K : Fin 3 → ℝ,
      (n : ℝ) * PowerSeries.coeff n (anisoBS_bulkWeight K T) =
        MvPolynomial.eval (fun j ↦ Real.exp (-4 * K j)) (P.map (Int.castRingHom ℝ)) := by
  rcases n with _ | m
  · exact ⟨0, by simp, fun K ↦ by simp⟩
  set q : Finset Site → (MvPolynomial (Fin 3) ℤ)⟦X⟧ := fun T' ↦ quickLc_anisoBulkSeries T' - 1
    with hqdef
  set c : Finset Site → MvPolynomial (Fin 3) ℤ := fun T' ↦
    PowerSeries.coeff m (d⁄dX (q T') * PowerSeries.invOfUnit (1 + q T') 1) with hcdef
  have hcmem : ∀ T' d, c T' ∈ quickLc_varGrade d (m + 1) := fun T' d ↦
    quickLc_coeff_mem_graded (quickLc_varGrade d) (by simp [quickLc_mem_varGrade])
      (quickLc_varGrade_mul d) (quickLc_constantCoeff_anisoBulkSeries T')
      (quickLc_coeff_anisoBulkSeries_mem T' d) m
  refine ⟨∑ T' ∈ T.powerset, (-1 : MvPolynomial (Fin 3) ℤ) ^ (T \ T').card * c T',
    fun d ↦ ?_, fun K ↦ ?_⟩
  · have hmem : ∑ T' ∈ T.powerset, (-1 : MvPolynomial (Fin 3) ℤ) ^ (T \ T').card * c T' ∈
        quickLc_varGrade d (m + 1) := by
      refine sum_mem fun T' _ ↦ ?_
      rcases neg_one_pow_eq_or (MvPolynomial (Fin 3) ℤ) (T \ T').card with h | h <;> rw [h]
      · rw [one_mul]
        exact hcmem T' d
      · rw [neg_one_mul]
        exact neg_mem (hcmem T' d)
    exact hmem
  set φ : MvPolynomial (Fin 3) ℤ →+* ℝ :=
    MvPolynomial.eval₂Hom (Int.castRingHom ℝ) (fun j ↦ Real.exp (-4 * K j)) with hφ
  have hpoly : ∀ T' ⊆ T, ((anisoBS_subGasPoly (nbhd T) K T' : ℝ[X]) : ℝ⟦X⟧) - 1 =
      PowerSeries.map φ (q T') := by
    intro T' hT'
    rw [hqdef, map_sub, map_one]
    congr 1
    ext j
    rw [anisoBS_coeff_subGasPoly, PowerSeries.coeff_map, quickLc_anisoBulkSeries, map_sum,
      map_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [PowerSeries.coeff_monomial]
    by_cases hj : S.card = j
    · subst hj
      rw [anisoBS_exp_cutEnergy_nbhd K T S ((Finset.mem_powerset.mp hS).trans hT')]
      simp [hφ, quickLc_exitCount]
    · simp [hj, Ne.symm hj]
  have hq0 : ∀ T', PowerSeries.constantCoeff (q T') = 0 := fun T' ↦
    quickLc_constantCoeff_anisoBulkSeries T'
  have hlog : ∀ T' ⊆ T, ((m + 1 : ℕ) : ℝ) *
      PowerSeries.coeff (m + 1) (anisoBS_subGasLog (nbhd T) K T') = φ (c T') := by
    intro T' hT'
    rw [anisoBS_subGasLog, hpoly T' hT', ← quickLc_coeff_log_subst_map φ (hq0 T') m]
    push_cast
    ring
  rw [MvPolynomial.eval_map, ← MvPolynomial.coe_eval₂Hom, ← hφ, map_sum, anisoBS_bulkWeight,
    anisoBS_clusterWeight, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T' hT' ↦ ?_
  rw [map_rat_smul, Rat.smul_def, map_mul, map_pow, map_neg, map_one, ← mul_assoc,
    mul_comm (((m + 1 : ℕ) : ℝ)), mul_assoc, hlog T' (Finset.mem_powerset.mp hT')]
  push_cast
  ring

/-- **T2-LC-v1 (c), integrality, anisotropic form (`d = 3`).** For every `n` there is a polynomial
`P_n ∈ ℤ[x_0, x_1, x_2]` of degree at most `n` in each variable with
`n J_n(K) = P_n(e^{-4K_0}, e^{-4K_1}, e^{-4K_2})` for every real coupling triple `K`; so for
`n ≥ 1`, `J_n = P_n / n` has degree at most `n` in each directional variable and `n J_n` has
integer coefficients. -/
theorem quickLc_anisoMayerCoeff_int (n : ℕ) :
    ∃ P : MvPolynomial (Fin 3) ℤ, (∀ d, P.degreeOf d ≤ n) ∧ ∀ K : Fin 3 → ℝ,
      (n : ℝ) * anisoBS_mayerCoeff n K =
        MvPolynomial.eval (fun j ↦ Real.exp (-4 * K j)) (P.map (Int.castRingHom ℝ)) := by
  choose P hPdeg hP using fun T : Finset Site ↦ quickLc_exists_intPoly_coeff_anisoBulkWeight T n
  refine ⟨∑ T ∈ normClusters n, P T, fun d ↦ ?_, fun K ↦ ?_⟩
  · have hmem : ∑ T ∈ normClusters n, P T ∈ quickLc_varGrade d n :=
      sum_mem fun T _ ↦ hPdeg T d
    exact hmem
  rw [anisoBS_mayerCoeff_eq_clusterSum, Finset.mul_sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ hP T K

end Ising3D
