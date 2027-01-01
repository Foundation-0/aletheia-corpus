import Ising.Shared.Pressure.Anisotropic.ClusterLimit
import Ising.Shared.HighField.LatticeGas.GasBulkForm

/-!
# The anisotropic Mayer coefficients are polynomials in `e^{-4K_d}` (stage B10)

Module ANISO (prefix `anisoBS`), stage B10: the anisotropic twin of `GasBulkForm.lean` and
`ChallengeMayerForm.lean`. For every real coupling triple `K : Fin 3 → ℝ`:

* `anisoBS_cutEnergy_nbhd` (bulk cut formula): for `S ⊆ T`, in the region `nbhd T` the set `S`
  cuts, in direction `d`, exactly `2 m_d(S)` bonds, where `m_d(S)` is the number of sites `x`
  of `S` with `x + e_d ∉ S`; hence the weight of `S` is the monomial
  `∏_d (e^{-4K_d})^{m_d(S)}` (`anisoBS_exp_cutEnergy_nbhd`);
* `anisoBS_exists_poly_coeff_bulkWeight`: every coefficient of a bulk cluster weight is a
  rational polynomial in `x_d = e^{-4K_d}`;
* `anisoBS_mayerCoeff_eq_clusterSum`: `J_n(K) = Σ_{T ∈ normClusters n} [zⁿ] w_K(T)`;
* **B10** `anisoBS_mayerCoeff_poly`: `J_n(K) = B_n(e^{-4K_0}, e^{-4K_1}, e^{-4K_2})` with
  `B_n ∈ ℚ[x_0, x_1, x_2]`.

In contrast with the isotropic statement `mayerCoeff_form`, which uses the variable `e^{4K}`
and needs the prefactor `e^{-12Kn}`, the variables `e^{-4K_d}` give a polynomial without
prefactor (for instance `J_1 = x_0 x_1 x_2`).
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

/-- Bulk cut formula: for `S ⊆ T`, every site of `S` lies on two bonds of `nbhd T` in each
direction, so the cut energy of `S` in `nbhd T` is `Σ_d K_d · 2 m_d(S)`, where `m_d(S)` is the
number of sites `x ∈ S` with `x + e_d ∉ S`. -/
theorem anisoBS_cutEnergy_nbhd (K : Fin 3 → ℝ) (T S : Finset Site) (hS : S ⊆ T) :
    anisoBS_cutEnergy (nbhd T) K S =
      ∑ d : Fin 3, K d * (2 * ((S.filter fun x ↦ x + unitVec d ∉ S).card : ℝ)) := by
  have hmem : ∀ x ∈ S, x ∈ nbhd T := fun x hx ↦ mem_nbhd_of_mem (hS hx)
  have hnb : ∀ x ∈ S, ∀ d : Fin 3, x + unitVec d ∈ nbhd T ∧ x - unitVec d ∈ nbhd T :=
    fun x hx d ↦ ⟨add_unitVec_mem_nbhd (hS hx) d, sub_unitVec_mem_nbhd (hS hx) d⟩
  have hsplit : anisoBS_cutEnergy (nbhd T) K S =
      ∑ b ∈ (bonds (nbhd T)).filter (fun b ↦ b.1 ∈ S), K b.2 +
        ∑ b ∈ (bonds (nbhd T)).filter (fun b ↦ b.1 + unitVec b.2 ∈ S), K b.2 -
        2 * ∑ b ∈ (bonds (nbhd T)).filter (fun b ↦ b.1 ∈ S ∧ b.1 + unitVec b.2 ∈ S),
          K b.2 := by
    simp only [anisoBS_cutEnergy, Finset.sum_filter, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases hA : b.1 ∈ S <;> by_cases hB : b.1 + unitVec b.2 ∈ S <;> simp [hA, hB]
    ring
  have hboth : ((bonds (nbhd T)).filter fun b ↦ b.1 ∈ S ∧ b.1 + unitVec b.2 ∈ S) =
      bonds S := by
    ext b
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨-, h1, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨hmem _ h1, hmem _ h2⟩, h1, h2⟩
  have hfst : ((bonds (nbhd T)).filter fun b ↦ b.1 ∈ S) = S ×ˢ Finset.univ := by
    ext b
    simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨-, h⟩
      exact h
    · intro h
      exact ⟨⟨hmem _ h, (hnb _ h _).1⟩, h⟩
  have hsnd : ∑ b ∈ (bonds (nbhd T)).filter (fun b ↦ b.1 + unitVec b.2 ∈ S), K b.2 =
      ∑ p ∈ S ×ˢ (Finset.univ : Finset (Fin 3)), K p.2 := by
    refine Finset.sum_nbij' (fun b ↦ (b.1 + unitVec b.2, b.2))
      (fun b ↦ (b.1 - unitVec b.2, b.2)) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      rw [Finset.mem_filter] at hb
      simp [hb.2]
    · intro b hb
      simp only [Finset.mem_product, Finset.mem_univ, and_true] at hb
      simp only [bonds, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true,
        sub_add_cancel]
      exact ⟨⟨(hnb _ hb _).2, hmem _ hb⟩, hb⟩
    · intro b _
      simp
    · intro b _
      simp
    · intro b _
      rfl
  have hbonds : ∑ b ∈ bonds S, K b.2 =
      ∑ x ∈ S, ∑ d : Fin 3, if x + unitVec d ∈ S then K d else 0 := by
    rw [bonds, Finset.sum_filter, Finset.sum_product]
  have hrhs : ∑ d : Fin 3, K d * (2 * ((S.filter fun x ↦ x + unitVec d ∉ S).card : ℝ)) =
      ∑ x ∈ S, ∑ d : Fin 3, if x + unitVec d ∉ S then 2 * K d else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hsplit, hboth, hfst, hsnd, hbonds, hrhs, Finset.sum_product, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  split_ifs <;> simp_all <;> ring

/-- In the bulk the weight of a set `S ⊆ T` is the monomial `∏_d (e^{-4K_d})^{m_d(S)}`, where
`m_d(S)` is the number of sites `x ∈ S` with `x + e_d ∉ S`. -/
theorem anisoBS_exp_cutEnergy_nbhd (K : Fin 3 → ℝ) (T S : Finset Site) (hS : S ⊆ T) :
    Real.exp (-2 * anisoBS_cutEnergy (nbhd T) K S) =
      ∏ d : Fin 3, Real.exp (-4 * K d) ^ (S.filter fun x ↦ x + unitVec d ∉ S).card := by
  rw [anisoBS_cutEnergy_nbhd K T S hS, Finset.mul_sum, Real.exp_sum]
  refine Finset.prod_congr rfl fun d _ ↦ ?_
  rw [← Real.exp_natCast_mul]
  congr 1
  ring

/-- In the bulk the weight of a set `S` is a monomial in `x_d = e^{-4K_d}`, so the coefficient
of `zⁿ` in an anisotropic bulk cluster weight is `B(x_0, x_1, x_2)` with
`B ∈ ℚ[x_0, x_1, x_2]`. -/
theorem anisoBS_exists_poly_coeff_bulkWeight (T : Finset Site) (n : ℕ) :
    ∃ B : MvPolynomial (Fin 3) ℚ, ∀ K : Fin 3 → ℝ,
      PowerSeries.coeff n (anisoBS_bulkWeight K T) =
        MvPolynomial.eval (fun j ↦ Real.exp (-4 * K j)) (B.map (algebraMap ℚ ℝ)) := by
  set Q : Finset Site → (MvPolynomial (Fin 3) ℚ)⟦X⟧ := fun T' ↦
    ∑ S ∈ T'.powerset, PowerSeries.monomial S.card
      (∏ d : Fin 3, MvPolynomial.X d ^ (S.filter fun x ↦ x + unitVec d ∉ S).card) with hQ
  have hQ0 : ∀ T', PowerSeries.constantCoeff (Q T' - 1) = 0 := by
    intro T'
    rw [map_sub, map_one, sub_eq_zero, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ,
      map_sum, Finset.sum_eq_single ∅]
    · simp
    · intro S _ hS
      rw [PowerSeries.coeff_monomial,
        ite_eq_right fun h ↦ hS (Finset.card_eq_zero.mp h.symm)]
    · exact fun h ↦ absurd (Finset.empty_mem_powerset T') h
  refine ⟨∑ T' ∈ T.powerset, (-1 : ℚ) ^ (T \ T').card •
    PowerSeries.coeff n ((PowerSeries.log (MvPolynomial (Fin 3) ℚ)).subst (Q T' - 1)),
    fun K ↦ ?_⟩
  set φ : MvPolynomial (Fin 3) ℚ →+* ℝ :=
    (MvPolynomial.eval fun j ↦ Real.exp (-4 * K j)).comp
      (MvPolynomial.map (algebraMap ℚ ℝ)) with hφ
  have hpoly : ∀ T' ⊆ T, ((anisoBS_subGasPoly (nbhd T) K T' : ℝ[X]) : ℝ⟦X⟧) - 1 =
      PowerSeries.rescale 1 (PowerSeries.map φ (Q T' - 1)) := by
    intro T' hT'
    rw [map_sub, map_one, map_sub, map_one]
    congr 1
    ext m
    rw [anisoBS_coeff_subGasPoly, PowerSeries.coeff_rescale, PowerSeries.coeff_map, hQ,
      map_sum, map_sum, one_pow, one_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [PowerSeries.coeff_monomial]
    by_cases hm : S.card = m
    · subst hm
      rw [anisoBS_exp_cutEnergy_nbhd K T S ((Finset.mem_powerset.mp hS).trans hT')]
      simp [hφ]
    · simp [hm, Ne.symm hm]
  have hlog : ∀ T' ⊆ T, PowerSeries.coeff n (anisoBS_subGasLog (nbhd T) K T') =
      φ (PowerSeries.coeff n
        ((PowerSeries.log (MvPolynomial (Fin 3) ℚ)).subst (Q T' - 1))) := by
    intro T' hT'
    rw [anisoBS_subGasLog, hpoly T' hT', coeff_log_subst_rescale_map φ _ _ (hQ0 T') n,
      one_pow, one_mul]
  change _ = φ _
  rw [anisoBS_bulkWeight, anisoBS_clusterWeight, map_sum, map_sum]
  refine Finset.sum_congr rfl fun T' hT' ↦ ?_
  rw [map_rat_smul, map_rat_smul, hlog T' (Finset.mem_powerset.mp hT')]

/-- For every real coupling triple, the anisotropic Mayer coefficient `J_n(K)` is the sum of the
coefficients of `zⁿ` of the bulk cluster weights of the normalised clusters. -/
theorem anisoBS_mayerCoeff_eq_clusterSum (n : ℕ) (K : Fin 3 → ℝ) :
    anisoBS_mayerCoeff n K =
      ∑ T ∈ normClusters n, PowerSeries.coeff n (anisoBS_bulkWeight K T) :=
  (anisoBS_tendsto_gasLogCoeff_box_div K n).limUnder_eq

set_option linter.unusedVariables false in
/-- **Stage B10 (optional: polynomial form, T2-LC-v1 / OJ-v2 type).** For `n ≥ 1`,
`J_n(K) = B_n(e^{-4K_0}, e^{-4K_1}, e^{-4K_2})` for a polynomial `B_n` with rational
coefficients, for every real `K` (bulk cluster weights; the library's isotropic analogue is
`mayerCoeff_form`). -/
theorem anisoBS_mayerCoeff_poly (n : ℕ) (hn : 1 ≤ n) :
    ∃ B : MvPolynomial (Fin 3) ℚ, ∀ K : Fin 3 → ℝ,
      anisoBS_mayerCoeff n K =
        MvPolynomial.eval (fun j ↦ Real.exp (-4 * K j)) (B.map (algebraMap ℚ ℝ)) := by
  choose BT hBT using fun T : Finset Site ↦ anisoBS_exists_poly_coeff_bulkWeight T n
  refine ⟨∑ T ∈ normClusters n, BT T, fun K ↦ ?_⟩
  rw [anisoBS_mayerCoeff_eq_clusterSum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun T _ ↦ hBT T K

end Ising3D
