import Ising.Shared.Pressure.Anisotropic.LeeYang
import Ising.Shared.Pressure.BoundarySeries.Taper

/-!
# Lee–Yang polynomials: zeros on the unit circle and the coefficients of the logarithm

A real polynomial `P` is a *Lee–Yang polynomial of size `v`* (`anisoBS_IsLeeYangPoly P v`) when
`P(0) = 1`, its coefficients are nonnegative, `deg P ≤ v`, it is palindromic at degree `v` and
it has no zero in the open unit disc. The lattice-gas polynomial of every finite ferromagnetic
graph is of this kind (`anisoBS_setPoly_isLeeYangPoly` reduces this to the Lee–Yang property).
For such a polynomial:

* `P = Π_{i < v} (1 - c_i z)` with all `|c_i| = 1` (`anisoBS_poly_exists_roots`);
* `[zⁿ] log P = -(1/n) Σ_i Re(c_iⁿ)`, so `|[zⁿ] log P| ≤ v / n`
  (`anisoBS_poly_logCoeff_eq`, `anisoBS_poly_abs_logCoeff_le`);
* `log P(x) = Σ_n ([zⁿ] log P) xⁿ` for `0 ≤ x < 1` (`anisoBS_poly_hasSum_logCoeff`);
* `log P(1) = Σ_i log ‖1 - c_i‖`, no `c_i` equals `1`;
* (radial constraint) `Σ_i (1 - ρ²) / ‖1 - ρ c_i‖² ≤ v` for `0 < ρ < 1`
  (`anisoBS_poly_poisson_le`).

These are the statements of `BoundarySeriesRoots.lean`, with the isotropic lattice-gas
polynomial replaced by an arbitrary Lee–Yang polynomial.
-/

open scoped Polynomial PowerSeries

namespace Ising3D

/-- `P` is a Lee–Yang polynomial of size `v`: constant term `1`, nonnegative coefficients,
degree at most `v`, palindromic at degree `v`, and no zero in the open unit disc. -/
def anisoBS_IsLeeYangPoly (P : ℝ[X]) (v : ℕ) : Prop :=
  P.coeff 0 = 1 ∧ (∀ k, 0 ≤ P.coeff k) ∧ P.natDegree ≤ v ∧ P.reflect v = P ∧
    ∀ z : ℂ, ‖z‖ < 1 → Polynomial.aeval z P ≠ 0

/-! ## Generating polynomials of set weights -/

/-- The constant coefficient of `Σ_{S ⊆ Λ} W(S) z^{|S|}` is `W(∅)`. -/
theorem anisoBS_setPoly_coeff_zero {α : Type*} (Λ : Finset α) (W : Finset α → ℝ) :
    (anisoBS_setPoly Λ W).coeff 0 = W ∅ := by
  classical
  rw [anisoBS_setPoly, Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    refine Polynomial.coeff_monomial_of_ne _ fun h ↦ hS ?_
    exact Finset.card_eq_zero.mp h.symm
  · exact fun h ↦ absurd (Finset.empty_mem_powerset Λ) h

/-- The coefficients of `Σ_{S ⊆ Λ} W(S) z^{|S|}` are nonnegative when `W ≥ 0`. -/
theorem anisoBS_setPoly_coeff_nonneg {α : Type*} (Λ : Finset α) (W : Finset α → ℝ)
    (hW : ∀ S ⊆ Λ, 0 ≤ W S) (k : ℕ) : 0 ≤ (anisoBS_setPoly Λ W).coeff k := by
  rw [anisoBS_setPoly, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun S hS ↦ ?_
  rw [Polynomial.coeff_monomial_apply]
  split_ifs
  · exact hW S (Finset.mem_powerset.1 hS)
  · exact le_rfl

/-- `Σ_{S ⊆ Λ} W(S) z^{|S|}` has degree at most `|Λ|`. -/
theorem anisoBS_setPoly_natDegree_le {α : Type*} (Λ : Finset α) (W : Finset α → ℝ) :
    (anisoBS_setPoly Λ W).natDegree ≤ Λ.card := by
  rw [anisoBS_setPoly]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S hS ↦ ?_
  exact (Polynomial.natDegree_monomial_le _).trans
    (Finset.card_le_card (Finset.mem_powerset.mp hS))

/-- Palindromy: if the weight is invariant under complementation `S ↦ Λ \ S`, the polynomial
`Σ_{S ⊆ Λ} W(S) z^{|S|}` is its own reflection at degree `|Λ|`. -/
theorem anisoBS_setPoly_reflect {α : Type*} [DecidableEq α] (Λ : Finset α) (W : Finset α → ℝ)
    (hWc : ∀ S ⊆ Λ, W (Λ \ S) = W S) :
    (anisoBS_setPoly Λ W).reflect Λ.card = anisoBS_setPoly Λ W := by
  ext k
  rw [Polynomial.coeff_reflect]
  rcases le_or_gt k Λ.card with hk | hk
  · rw [Polynomial.revAt_le hk, anisoBS_setPoly, Polynomial.finsetSum_coeff,
      Polynomial.finsetSum_coeff]
    refine Finset.sum_nbij' (fun S ↦ Λ \ S) (fun S ↦ Λ \ S) (fun S _ ↦ ?_) (fun S _ ↦ ?_)
      (fun S hS ↦ ?_) (fun S hS ↦ ?_) (fun S hS ↦ ?_)
    · exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · exact Finset.sdiff_sdiff_eq_self (Finset.mem_powerset.mp hS)
    · have hS' := Finset.mem_powerset.mp hS
      have hc := Finset.card_le_card hS'
      rw [Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply, hWc S hS',
        Finset.card_sdiff_of_subset hS']
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
  · rw [Polynomial.revAt_eq_self_of_lt hk]

/-- The generating polynomial of a nonnegative, complement-invariant set weight with `W(∅) = 1`
and no zero in the open unit disc is a Lee–Yang polynomial of size `|Λ|`. -/
theorem anisoBS_setPoly_isLeeYangPoly {α : Type*} [DecidableEq α] (Λ : Finset α)
    (W : Finset α → ℝ) (hW0 : W ∅ = 1) (hWnn : ∀ S ⊆ Λ, 0 ≤ W S)
    (hWc : ∀ S ⊆ Λ, W (Λ \ S) = W S)
    (hLY : ∀ z : ℂ, ‖z‖ < 1 → Polynomial.aeval z (anisoBS_setPoly Λ W) ≠ 0) :
    anisoBS_IsLeeYangPoly (anisoBS_setPoly Λ W) Λ.card :=
  ⟨(anisoBS_setPoly_coeff_zero Λ W).trans hW0, anisoBS_setPoly_coeff_nonneg Λ W hWnn,
    anisoBS_setPoly_natDegree_le Λ W, anisoBS_setPoly_reflect Λ W hWc, hLY⟩

/-! ## Positivity -/

/-- A polynomial with constant term `1` and nonnegative coefficients is positive on
`[0, ∞)`. -/
theorem anisoBS_poly_eval_pos {P : ℝ[X]} (h0 : P.coeff 0 = 1) (hnn : ∀ k, 0 ≤ P.coeff k)
    {y : ℝ} (hy : 0 ≤ y) : 0 < P.eval y := by
  rw [Polynomial.eval_eq_sum_range]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun k _ ↦ mul_nonneg (hnn k) (pow_nonneg hy k)) (Finset.mem_range.2 (Nat.succ_pos _)))
  simp [h0]

/-- The derivative of a polynomial with nonnegative coefficients is nonnegative on
`[0, ∞)`. -/
theorem anisoBS_poly_eval_derivative_nonneg {P : ℝ[X]} (hnn : ∀ k, 0 ≤ P.coeff k) {y : ℝ}
    (hy : 0 ≤ y) : 0 ≤ (Polynomial.derivative P).eval y := by
  rw [Polynomial.eval_eq_sum_range]
  refine Finset.sum_nonneg fun k _ ↦ mul_nonneg ?_ (pow_nonneg hy k)
  rw [Polynomial.coeff_derivative]
  exact mul_nonneg (hnn _) (by positivity)

/-- A Lee–Yang polynomial is positive on `[0, ∞)`. -/
theorem anisoBS_poly_eval_pos_of_isLeeYangPoly {P : ℝ[X]} {v : ℕ}
    (hP : anisoBS_IsLeeYangPoly P v) {y : ℝ} (hy : 0 ≤ y) : 0 < P.eval y :=
  anisoBS_poly_eval_pos hP.1 hP.2.1 hy

/-! ## The factorisation -/

/-- **Lee–Yang factorisation.** A Lee–Yang polynomial of size `v` is `Π_{i < v} (1 - c_i X)`
over `ℂ` with all `c_i` on the unit circle. -/
theorem anisoBS_poly_exists_roots {P : ℝ[X]} {v : ℕ} (hP : anisoBS_IsLeeYangPoly P v) :
    ∃ c : Fin v → ℂ, (∀ i, ‖c i‖ = 1) ∧
      P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X) := by
  obtain ⟨h0, -, hdegle, hpal, hLY⟩ := hP
  set Q : ℂ[X] := P.map (algebraMap ℝ ℂ) with hQ
  have hdeg : P.natDegree = v := by
    refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdegle ?_
    rw [← hpal, Polynomial.coeff_reflect, Polynomial.revAt_le le_rfl, Nat.sub_self, h0]
    exact one_ne_zero
  have hcard : Multiset.card Q.roots = v := by
    rw [IsAlgClosed.card_roots_eq_natDegree, hQ, Polynomial.natDegree_map, hdeg]
  have hQ0 : Q.eval 0 = 1 := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.coeff_map, h0, map_one]
  have hroot : ∀ ζ ∈ Q.roots, Polynomial.aeval ζ P = 0 := fun ζ hζ ↦ by
    have h1 := (Polynomial.mem_roots'.mp hζ).2
    rwa [Polynomial.IsRoot, hQ, Polynomial.eval_map_algebraMap] at h1
  have hne : ∀ ζ ∈ Q.roots, ζ ≠ 0 := fun ζ hζ h ↦ by
    have h1 := (Polynomial.mem_roots'.mp hζ).2
    rw [Polynomial.IsRoot, h, hQ0] at h1
    exact one_ne_zero h1
  have hnorm : ∀ ζ ∈ Q.roots, ‖ζ‖ = 1 := by
    intro ζ hζ
    have h1 : 1 ≤ ‖ζ‖ := not_lt.mp fun h ↦ hLY ζ h (hroot ζ hζ)
    have h2 : Polynomial.aeval ζ⁻¹ P = 0 := by
      let _ : Invertible ζ := invertibleOfNonzero (hne ζ hζ)
      have h3 := (Polynomial.eval₂_reflect_eq_zero_iff (algebraMap ℝ ℂ) ζ v P hdeg.le).mpr
        (by rw [← Polynomial.aeval_def]; exact hroot ζ hζ)
      rwa [hpal, invOf_eq_inv, ← Polynomial.aeval_def] at h3
    have h3 : 1 ≤ ‖ζ⁻¹‖ := not_lt.mp fun h ↦ hLY ζ⁻¹ h h2
    rw [norm_inv, one_le_inv₀ (norm_pos_iff.mpr (hne ζ hζ))] at h3
    exact le_antisymm h3 h1
  have hpoly : Q = ((Q.roots.map fun ζ ↦ ζ⁻¹).map
      fun c ↦ (1 - Polynomial.C c * Polynomial.X : ℂ[X])).prod := by
    apply Polynomial.coe_injective
    rw [coe_eq_prod_one_sub_inv_roots Q hQ0, ← Polynomial.coeToPowerSeries.ringHom_apply,
      map_multiset_prod]
    congr 1
    conv_rhs => rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun c _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  obtain ⟨l, hl⟩ : ∃ l : List ℂ, (l : Multiset ℂ) = Q.roots.map fun ζ ↦ ζ⁻¹ :=
    ⟨_, Multiset.coe_toList _⟩
  have hlen : l.length = v := by
    rw [← hcard, ← Multiset.card_map (fun ζ ↦ ζ⁻¹) Q.roots, ← hl, Multiset.coe_card]
  have key : ∃ (w : ℕ) (c : Fin w → ℂ), w = v ∧ (∀ i, ‖c i‖ = 1) ∧
      Q = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X) := by
    refine ⟨l.length, fun i ↦ l[i.val], hlen, fun i ↦ ?_, ?_⟩
    · have hmem : l[i.val] ∈ (l : Multiset ℂ) := by
        rw [Multiset.mem_coe]
        exact List.getElem_mem i.isLt
      rw [hl] at hmem
      obtain ⟨ζ, hζ, h⟩ := Multiset.mem_map.mp hmem
      show ‖l[i.val]‖ = 1
      rw [← h, norm_inv, hnorm ζ hζ, inv_one]
    · rw [hpoly, ← hl, Multiset.map_coe, Multiset.prod_coe]
      exact (Fin.prod_univ_fun_getElem l _).symm
  obtain ⟨w, c, rfl, hc, hfac⟩ := key
  exact ⟨c, hc, hfac⟩

/-- Evaluating the factorisation at a real point: `P(x) = Π_i (1 - c_i x)`. -/
theorem anisoBS_poly_eval_eq_prod {P : ℝ[X]} {v : ℕ} {c : Fin v → ℂ}
    (hfac : P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) (x : ℝ) :
    ((P.eval x : ℝ) : ℂ) = ∏ i, (1 - c i * (x : ℂ)) := by
  have h := congrArg (Polynomial.eval (algebraMap ℝ ℂ x)) hfac
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply, Polynomial.eval_prod] at h
  simpa using h

/-- A polynomial of the form `Π_i (1 - c_i X)` has constant term `1`. -/
theorem anisoBS_poly_coeff_zero_of_fac {P : ℝ[X]} {v : ℕ} {c : Fin v → ℂ}
    (hfac : P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) :
    P.coeff 0 = 1 := by
  have h := anisoBS_poly_eval_eq_prod hfac 0
  simp only [Complex.ofReal_zero, mul_zero, sub_zero, Finset.prod_const_one] at h
  rw [Polynomial.coeff_zero_eq_eval_zero]
  exact_mod_cast h

/-- No inverse zero sits at `1` when `P(1) ≠ 0`. -/
theorem anisoBS_poly_roots_ne_one {P : ℝ[X]} {v : ℕ} {c : Fin v → ℂ}
    (hfac : P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X))
    (h1 : P.eval 1 ≠ 0) (i : Fin v) : c i ≠ 1 := by
  intro hi
  have h := anisoBS_poly_eval_eq_prod hfac 1
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), Complex.ofReal_eq_zero] at h
  exact h1 h

/-- `log P(1) = Σ_i log ‖1 - c_i‖` when `P(1) > 0`. -/
theorem anisoBS_poly_log_eval_one {P : ℝ[X]} {v : ℕ} {c : Fin v → ℂ}
    (hfac : P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X))
    (h1 : 0 < P.eval 1) : Real.log (P.eval 1) = ∑ i, Real.log ‖1 - c i‖ := by
  have h := congrArg norm (anisoBS_poly_eval_eq_prod hfac 1)
  rw [Complex.norm_real, Real.norm_of_nonneg h1.le, norm_prod] at h
  rw [h, Real.log_prod fun i _ ↦ ?_]
  · simp
  · simpa [sub_eq_zero] using (anisoBS_poly_roots_ne_one hfac h1.ne' i).symm

/-! ## The coefficients of the logarithm -/

/-- The constant coefficient of `log P` vanishes when `P(0) = 1`. -/
theorem anisoBS_logCoeff_zero {P : ℝ[X]} (h0 : P.coeff 0 = 1) : anisoBS_logCoeff P 0 = 0 := by
  have h : PowerSeries.constantCoeff ((P : ℝ[X]) : ℝ⟦X⟧) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, h0]
  rw [anisoBS_logCoeff, PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.logOf_eq]
  exact PowerSeries.constantCoeff_logOf h

/-- The coefficients of `log P` are the power sums of the `c_i`:
`[zⁿ] log P = -(1/n) Σ_i Re(c_iⁿ)` for `n ≥ 1`. -/
theorem anisoBS_poly_logCoeff_eq {P : ℝ[X]} {v : ℕ} {c : Fin v → ℂ}
    (hfac : P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) (n : ℕ)
    (hn : 1 ≤ n) : anisoBS_logCoeff P n = -(∑ i, ((c i) ^ n).re) / n := by
  have h0 := anisoBS_poly_coeff_zero_of_fac hfac
  set Q : ℂ[X] := P.map (algebraMap ℝ ℂ) with hQ
  have hprod : (Q : ℂ⟦X⟧) = ((Finset.univ.val.map c).map
      fun c ↦ 1 - PowerSeries.C c * PowerSeries.X).prod := by
    rw [hfac, ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod,
      Finset.prod_eq_multiset_prod, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun i _ ↦ ?_
    simp [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C, Polynomial.coe_X]
  have hP1 : PowerSeries.HasSubst (((P : ℝ[X]) : ℝ⟦X⟧) - 1) := by
    refine PowerSeries.HasSubst.of_constantCoeff_zero' ?_
    rw [map_sub, map_one, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      Polynomial.coeff_coe, h0, sub_self]
  have hc : PowerSeries.map (algebraMap ℝ ℂ) (((P : ℝ[X]) : ℝ⟦X⟧) - 1) = (Q : ℂ⟦X⟧) - 1 := by
    ext m
    simp [hQ, Polynomial.coeff_coe, PowerSeries.coeff_map, PowerSeries.coeff_one]
  have hmap : ((anisoBS_logCoeff P n : ℝ) : ℂ) = -(∑ i, (c i) ^ n) / n := by
    have h1 : PowerSeries.map (algebraMap ℝ ℂ) ((PowerSeries.log ℝ).subst
        (((P : ℝ[X]) : ℝ⟦X⟧) - 1)) = (PowerSeries.log ℂ).subst
          (PowerSeries.map (algebraMap ℝ ℂ) (((P : ℝ[X]) : ℝ⟦X⟧) - 1)) := by
      rw [← PowerSeries.map_log (algebraMap ℝ ℂ)]
      exact PowerSeries.map_subst hP1 _
    have h2 := congrArg (PowerSeries.coeff n) h1
    rw [PowerSeries.coeff_map, hc] at h2
    have h3 := coeff_logOf_multiset_prod (Finset.univ.val.map c) n hn
    rw [← hprod, PowerSeries.logOf_eq, ← h2, Multiset.map_map] at h3
    rw [Finset.sum_eq_multiset_sum]
    exact h3
  have h := congrArg Complex.re hmap
  rw [Complex.ofReal_re, Complex.div_natCast_re, Complex.neg_re, Complex.re_sum] at h
  exact h

/-- **Lee–Yang coefficient bound.** For a Lee–Yang polynomial of size `v`,
`|[zⁿ] log P| ≤ v / n` for `n ≥ 1`. -/
theorem anisoBS_poly_abs_logCoeff_le {P : ℝ[X]} {v : ℕ} (hP : anisoBS_IsLeeYangPoly P v)
    (n : ℕ) (hn : 1 ≤ n) : |anisoBS_logCoeff P n| ≤ (v : ℝ) / n := by
  obtain ⟨c, hc, hfac⟩ := anisoBS_poly_exists_roots hP
  rw [anisoBS_poly_logCoeff_eq hfac n hn, abs_div, abs_neg, Nat.abs_cast]
  gcongr
  calc |∑ i, ((c i) ^ n).re| ≤ ∑ i, |((c i) ^ n).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin v, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦
        (Complex.abs_re_le_norm _).trans (by rw [norm_pow, hc i, one_pow])
    _ = v := by simp

/-- For `0 ≤ x < 1`, `log P(x)` is the sum of its formal power series (termwise sum of the
logarithmic series of the factors `1 - c_i x`). -/
theorem anisoBS_poly_hasSum_logCoeff_of_fac {P : ℝ[X]} {v : ℕ} {c : Fin v → ℂ}
    (hc : ∀ i, ‖c i‖ = 1)
    (hfac : P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X)) {x : ℝ}
    (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ anisoBS_logCoeff P n * x ^ n) (Real.log (P.eval x)) := by
  have hnorm : ∀ i, ‖c i * (x : ℂ)‖ < 1 := fun i ↦ by
    rw [norm_mul, hc i, one_mul, Complex.norm_real, Real.norm_of_nonneg hx0]
    exact hx1
  have h1 : ∀ i, HasSum (fun n : ℕ ↦ ((c i * (x : ℂ)) ^ n / n).re)
      (-Real.log ‖1 - c i * (x : ℂ)‖) := fun i ↦ by
    have h := Complex.hasSum_re (Complex.hasSum_taylorSeries_neg_log (hnorm i))
    rwa [Complex.neg_re, Complex.log_re] at h
  have h2 := (hasSum_sum (s := Finset.univ) fun i _ ↦ h1 i).neg
  have hne : ∀ i, ‖1 - c i * (x : ℂ)‖ ≠ 0 := fun i h ↦ by
    have h3 : c i * (x : ℂ) = 1 := (sub_eq_zero.mp (norm_eq_zero.mp h)).symm
    have h4 := hnorm i
    rw [h3, norm_one] at h4
    exact lt_irrefl _ h4
  have hval : -∑ i, -Real.log ‖1 - c i * (x : ℂ)‖ = Real.log (P.eval x) := by
    rw [Finset.sum_neg_distrib, neg_neg, ← Real.log_prod fun i _ ↦ hne i, ← norm_prod,
      ← anisoBS_poly_eval_eq_prod hfac x, Complex.norm_real, Real.norm_eq_abs, Real.log_abs]
  rw [hval] at h2
  refine h2.congr_fun fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [anisoBS_logCoeff_zero (anisoBS_poly_coeff_zero_of_fac hfac)]
  · rw [anisoBS_poly_logCoeff_eq hfac n hn, neg_div, neg_mul, neg_inj, Finset.sum_div,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← Complex.ofReal_pow, Complex.div_natCast_re, Complex.re_mul_ofReal]
    ring

/-- For a Lee–Yang polynomial and `0 ≤ x < 1`, `log P(x) = Σ_n ([zⁿ] log P) xⁿ`. -/
theorem anisoBS_poly_hasSum_logCoeff {P : ℝ[X]} {v : ℕ} (hP : anisoBS_IsLeeYangPoly P v)
    {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    HasSum (fun n : ℕ ↦ anisoBS_logCoeff P n * x ^ n) (Real.log (P.eval x)) := by
  obtain ⟨c, hc, hfac⟩ := anisoBS_poly_exists_roots hP
  exact anisoBS_poly_hasSum_logCoeff_of_fac hc hfac hx0 hx1

/-! ## The radial constraint -/

/-- **Radial constraint.** If `P = Π_i (1 - c_i X)` with `|c_i| = 1` has nonnegative
coefficients, then for `0 < ρ < 1` the Poisson kernels of the `c_i` sum to at most their
number: `Σ_i (1 - ρ²) / ‖1 - ρ c_i‖² = v - 2ρ P'(ρ) / P(ρ) ≤ v`. -/
theorem anisoBS_poly_poisson_le {P : ℝ[X]} {v : ℕ} {c : Fin v → ℂ} (hc : ∀ i, ‖c i‖ = 1)
    (hfac : P.map (algebraMap ℝ ℂ) = ∏ i, (1 - Polynomial.C (c i) * Polynomial.X))
    (hnn : ∀ k, 0 ≤ P.coeff k) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑ i, (1 - ρ ^ 2) / ‖1 - (ρ : ℂ) * c i‖ ^ 2 ≤ (v : ℝ) := by
  have h0 := anisoBS_poly_coeff_zero_of_fac hfac
  set f : Fin v → ℝ → ℂ := fun i x ↦ 1 - c i * (x : ℂ) with hf
  have hfne : ∀ i, f i ρ ≠ 0 := by
    intro i h
    have h1 : c i * (ρ : ℂ) = 1 := (sub_eq_zero.mp h).symm
    have h2 := congrArg norm h1
    rw [norm_mul, hc i, Complex.norm_real, Real.norm_of_nonneg hρ0.le, one_mul, norm_one] at h2
    linarith
  have hfd : ∀ i, HasDerivAt (f i) (-c i) ρ := by
    intro i
    have h1 : HasDerivAt (fun x : ℝ ↦ c i * (x : ℂ)) (c i) ρ := by
      simpa using (hasDerivAt_id ρ).ofReal_comp.const_mul (c i)
    exact h1.const_sub 1
  have hprod : (∏ i, f i) = fun x : ℝ ↦ ((P.eval x : ℝ) : ℂ) := by
    funext x
    rw [Finset.prod_apply, anisoBS_poly_eval_eq_prod hfac x]
  have hlog := logDeriv_prod (s := Finset.univ) (f := f) (x := ρ) (fun i _ ↦ hfne i)
    (fun i _ ↦ (hfd i).differentiableAt)
  have hder : deriv (fun x : ℝ ↦ ((P.eval x : ℝ) : ℂ)) ρ =
      (((Polynomial.derivative P).eval ρ : ℝ) : ℂ) :=
    (P.hasDerivAt ρ).ofReal_comp.deriv
  rw [hprod, logDeriv_apply, hder] at hlog
  have hterm : ∀ i, logDeriv (f i) ρ = -c i / (1 - c i * (ρ : ℂ)) := fun i ↦ by
    rw [logDeriv_apply, (hfd i).deriv]
  simp only [hterm] at hlog
  have hre := congrArg Complex.re hlog
  rw [← Complex.ofReal_div, Complex.ofReal_re, Complex.re_sum] at hre
  have hpos : 0 ≤ (Polynomial.derivative P).eval ρ / P.eval ρ :=
    div_nonneg (anisoBS_poly_eval_derivative_nonneg hnn hρ0.le)
      (anisoBS_poly_eval_pos h0 hnn hρ0.le).le
  rw [Finset.sum_congr rfl fun i _ ↦ boundarySeries_poisson_eq (hc i) hρ0.le hρ1,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← hre]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  nlinarith

end Ising3D
