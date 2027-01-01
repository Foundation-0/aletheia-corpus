import Ising.Shared.Lattice.PeriodicBoxes.GraphTorusCount
import Ising.Shared.Lattice.Series.TorusHtMain
import Ising.Shared.Lattice.Determinants.Definitions

/-!
# The even-subgraph polynomial of a periodic box with arbitrary sides

Let `D_n(z)` be the even-subgraph polynomial of the periodic box
`(ℤ/n₀) × (ℤ/n₁) × (ℤ/n₂)`, `n_i ≥ 3`, and `G(z) = E(z²)` the bulk high-temperature series,
`E ∈ 1 + t ℤ⟦t⟧` with `exp p = E` for the isotropic series `p`. Then

`[z^k] D_n(z) = [z^k] G(z)^{n₀ n₁ n₂}` for every `k < min n_i`  (`combR_gtor_coeff_eq`).

The proof is that of `TorusHtMain` for the cubic torus, with the sides `n_i` in place of `L`:
by Möbius inversion `log D_X = Σ_{K ⊆ X} w(K)` (`TorusHtGraph`); every box with sides
`n_d - ε_d` embeds at each of the `n₀ n₁ n₂` translates, a cluster `K` with `[z^j] w(K) ≠ 0` is
connected with at most `j` edges, and for such a cluster the signed number of embedded boxes
containing it is `1` (`combR_gtor_mult_eq_one`). Hence
`[z^j] log D_n = n₀ n₁ n₂ Σ_ε (-1)^{|ε|} [z^j] log D_{box(n - ε)} = n₀ n₁ n₂ [z^j] p(z²)` by the
eight-box mixed-difference formula `coeff_isotropicSeries_eq_mixedDifference`, and
exponentiating gives the claim.
-/

open PowerSeries

namespace Ising3D

/-- The even-subgraph enumerator over `ℤ`, read in `ℚ⟦z⟧`, is the even-subgraph series. -/
theorem combR_gtor_map_evenDetEnum {V : Type*} [Fintype V] [DecidableEq V]
    (K : Finset (Sym2 V)) :
    PowerSeries.map (Int.castRingHom ℚ) ((evenDetEnum ℤ K : Polynomial ℤ) : PowerSeries ℤ) =
      torusHtGraphSeries K := by
  classical
  have h : ((evenDetEnum ℤ K : Polynomial ℤ) : PowerSeries ℤ) =
      ∑ S ∈ K.powerset.filter (fun S ↦ ∀ v : V, Even (S.filter (fun e ↦ v ∈ e)).card),
        (X : ℤ⟦X⟧) ^ S.card := by
    rw [evenDetEnum, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]
  rw [h, map_sum, torusHtGraphSeries]
  refine Finset.sum_congr (Finset.filter_congr fun S _ ↦ Iff.rfl) fun S _ ↦ ?_
  rw [map_pow, PowerSeries.map_X]

/-- **The bulk series as a mixed difference, arbitrary sides.** For `j < n_d` in every
direction, the eight-box mixed difference of the coefficients of `z^j` in `log D_B(z)`, over the
boxes `B` with sides `n_d - ε_d`, is the coefficient of `z^j` in `p(z²)`. -/
theorem combR_gtor_mixedDifference (n : Fin 3 → ℕ) (j : ℕ) (hj : ∀ d, j < n d) :
    ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
        coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ n d - (ε d : ℕ)))) =
      coeff j (PowerSeries.expand 2 two_ne_zero isotropicSeries) := by
  simp only [torusHt_coeff_graphLog_latticeEdges]
  rw [PowerSeries.coeff_expand]
  split_ifs with h
  · rw [coeff_isotropicSeries_eq_mixedDifference (j / 2) n (fun d ↦ by have := hj d; omega)]
  · simp

/-- **The logarithm of the periodic box below order `min n_d`.** For sides `n_d ≥ 3` and
`j < n_d` in every direction, the coefficient of `z^j` in `log D_n` is `n₀ n₁ n₂` times the
eight-box mixed difference of the coefficients of `z^j` in `log D_B`, over the boxes `B` of
`ℤ³` with sides `n_d - ε_d`. -/
theorem combR_gtor_coeff_graphLog {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (hn : ∀ i, 3 ≤ n i)
    (j : ℕ) (hj : ∀ d, j < n d) :
    coeff j (torusHtGraphLog (Finset.univ.image (combR_gtor_bond n))) =
      (Fintype.card (combR_gtor_Site n) : ℚ) * ∑ ε : Fin 3 → Fin 2,
        (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
          coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ n d - (ε d : ℕ)))) := by
  -- `m K ε`: the number of boxes with sides `n_d - ε_d` embedded in the periodic box that
  -- contain `K`
  obtain ⟨m, hm⟩ : ∃ m : Finset (Sym2 (combR_gtor_Site n)) → (Fin 3 → Fin 2) → ℚ, ∀ K ε,
      m K ε = ∑ a : combR_gtor_Site n,
        (if K ⊆ combR_gtor_boxEdges n a (fun d ↦ n d - (ε d : ℕ)) then (1 : ℚ) else 0) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hbox : ∀ ε : Fin 3 → Fin 2,
      (Fintype.card (combR_gtor_Site n) : ℚ) *
        coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ n d - (ε d : ℕ)))) =
        ∑ K ∈ (Finset.univ.image (combR_gtor_bond n)).powerset,
          coeff j (torusHtGraphWeight K) * m K ε := by
    intro ε
    have hle : ∀ d, n d - (ε d : ℕ) ≤ n d := fun d ↦ Nat.sub_le _ _
    have h1 : ∀ a : combR_gtor_Site n,
        coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ n d - (ε d : ℕ)))) =
          ∑ K ∈ (Finset.univ.image (combR_gtor_bond n)).powerset,
            coeff j (torusHtGraphWeight K) *
              (if K ⊆ combR_gtor_boxEdges n a (fun d ↦ n d - (ε d : ℕ)) then (1 : ℚ)
                else 0) := by
      intro a
      rw [← combR_gtor_graphLog_boxEdges a hle, torusHtGraphLog_eq_sum_weight, map_sum]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext K
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.trans (combR_gtor_boxEdges_subset n a _), h⟩, fun h ↦ h.2⟩
    have h2 : (Fintype.card (combR_gtor_Site n) : ℚ) *
        coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ n d - (ε d : ℕ)))) =
          ∑ _a : combR_gtor_Site n,
            coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ n d - (ε d : ℕ)))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [h2, Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [hm, Finset.mul_sum]
  have hmult : ∀ K ∈ (Finset.univ.image (combR_gtor_bond n)).powerset,
      coeff j (torusHtGraphWeight K) ≠ 0 →
        ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) * m K ε = 1 := by
    intro K hK h0
    rw [Finset.mem_powerset] at hK
    obtain ⟨P, rfl⟩ : ∃ P : Finset (combR_gtor_Site n × Fin 3),
        P.image (combR_gtor_bond n) = K := by
      classical
      refine ⟨Finset.univ.filter fun p ↦ combR_gtor_bond n p ∈ K, ?_⟩
      ext e
      constructor
      · intro he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
        exact (Finset.mem_filter.1 hp).2
      · intro he
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hK he)
        exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hw : torusHtGraphWeight (P.image (combR_gtor_bond n)) ≠ 0 :=
      fun h ↦ h0 (by rw [h, map_zero])
    have hcard : ∀ d, P.card < n d := by
      intro d
      by_contra hcon
      refine h0 (torusHt_coeff_graphWeight_eq_zero _ j ?_)
      rw [Finset.card_image_of_injective _ (combR_gtor_bond_injective n hn)]
      have := hj d
      omega
    simp only [hm]
    exact combR_gtor_mult_eq_one hn P hw hcard
  calc coeff j (torusHtGraphLog (Finset.univ.image (combR_gtor_bond n)))
      = ∑ K ∈ (Finset.univ.image (combR_gtor_bond n)).powerset,
          coeff j (torusHtGraphWeight K) := by
        rw [torusHtGraphLog_eq_sum_weight, map_sum]
    _ = ∑ K ∈ (Finset.univ.image (combR_gtor_bond n)).powerset,
          coeff j (torusHtGraphWeight K) *
            ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) * m K ε := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        by_cases h0 : coeff j (torusHtGraphWeight K) = 0
        · rw [h0, zero_mul]
        · rw [hmult K hK h0, mul_one]
    _ = ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
          ∑ K ∈ (Finset.univ.image (combR_gtor_bond n)).powerset,
            coeff j (torusHtGraphWeight K) * m K ε := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
        ring
    _ = (Fintype.card (combR_gtor_Site n) : ℚ) * ∑ ε : Fin 3 → Fin 2,
          (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
            coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ n d - (ε d : ℕ)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [← hbox ε]
        ring

/-- **The periodic box below order `min n_d`, over `ℚ`.** For sides `n_d ≥ 3` and `k < n_d` in
every direction, the coefficient of `z^k` in the even-subgraph series of the periodic box is
that of `E(z²)^{|V|}`. -/
theorem combR_gtor_coeff_graphSeries {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (hn : ∀ i, 3 ≤ n i)
    (E : PowerSeries ℤ) (hE1 : PowerSeries.constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E)
    (k : ℕ) (hk : ∀ d, k < n d) :
    coeff k (torusHtGraphSeries (Finset.univ.image (combR_gtor_bond n))) =
      coeff k ((PowerSeries.expand 2 two_ne_zero (PowerSeries.map (Int.castRingHom ℚ) E)) ^
        Fintype.card (combR_gtor_Site n)) := by
  set N := Fintype.card (combR_gtor_Site n)
  obtain ⟨b, hb⟩ : ∃ b : ℚ⟦X⟧, b = PowerSeries.expand 2 two_ne_zero isotropicSeries :=
    ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ F : ℚ⟦X⟧,
      F = PowerSeries.expand 2 two_ne_zero (PowerSeries.map (Int.castRingHom ℚ) E) := ⟨_, rfl⟩
  have hb0 : constantCoeff b = 0 := by
    rw [hb, PowerSeries.constantCoeff_expand, constantCoeff_isotropicSeries]
  have hFb : F = (exp ℚ).subst b := by
    rw [hF, ← hE, hb]
    exact PowerSeries.expand_subst 2 two_ne_zero
      (HasSubst.of_constantCoeff_zero' constantCoeff_isotropicSeries) (exp ℚ)
  have hF1 : constantCoeff F = 1 := by
    rw [hF, PowerSeries.constantCoeff_expand, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, hE1, map_one]
  have hlogF : (log ℚ).subst (F - 1) = b := by
    rw [hFb]
    exact log_subst_exp_subst_sub_one hb0
  have hlogpow : (log ℚ).subst (F ^ N - 1) = N • b := by
    have h := log_subst_prod (Finset.range N) (fun _ ↦ F) (fun _ _ ↦ hF1)
    rw [Finset.prod_const, Finset.card_range, Finset.sum_const, Finset.card_range, hlogF] at h
    exact h
  have hFpow1 : constantCoeff (F ^ N) = 1 := by rw [map_pow, hF1, one_pow]
  have hlog : ∀ j ≤ k, coeff j (torusHtGraphLog (Finset.univ.image (combR_gtor_bond n))) =
      coeff j (N • b) := by
    intro j hj
    have hj' : ∀ d, j < n d := fun d ↦ lt_of_le_of_lt hj (hk d)
    rw [combR_gtor_coeff_graphLog hn j hj', combR_gtor_mixedDifference n j hj', hb, map_nsmul,
      nsmul_eq_mul]
  rw [← hF, ← exp_subst_log_subst _ (torusHt_constantCoeff_graphSeries _),
    ← exp_subst_log_subst (F ^ N) hFpow1, hlogpow]
  exact torusHt_coeff_exp_subst_congr _ _ (torusHt_constantCoeff_graphLog _)
    (by rw [map_nsmul, hb0, smul_zero]) k hlog

/-- **Periodic boxes and the bulk series.** For sides `n_d ≥ 3` and `k < n_d` in every
direction, the coefficient of `z^k` in the even-subgraph polynomial of the periodic box
`(ℤ/n₀) × (ℤ/n₁) × (ℤ/n₂)` equals that of `G(z)^{n₀ n₁ n₂}`, `G(z) = E(z²)`. -/
theorem combR_gtor_coeff_eq {n : Fin 3 → ℕ} [∀ i, NeZero (n i)] (hn : ∀ i, 3 ≤ n i)
    (E : PowerSeries ℤ) (hE1 : PowerSeries.constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E)
    (k : ℕ) (hk : ∀ d, k < n d) :
    (evenDetEnum ℤ (Finset.univ.image (combR_gtor_bond n))).coeff k =
      PowerSeries.coeff k ((E.subst (PowerSeries.X ^ 2 : PowerSeries ℤ)) ^ (n 0 * n 1 * n 2)) := by
  have hmain := combR_gtor_coeff_graphSeries hn E hE1 hE k hk
  have hcard : Fintype.card (combR_gtor_Site n) = n 0 * n 1 * n 2 := by
    rw [Fintype.card_pi]
    simp [ZMod.card, Fin.prod_univ_three]
  rw [hcard, ← combR_gtor_map_evenDetEnum, PowerSeries.coeff_map, Polynomial.coeff_coe,
    ← PowerSeries.map_expand, ← map_pow, PowerSeries.coeff_map, eq_intCast, eq_intCast,
    PowerSeries.expand_apply] at hmain
  exact Int.cast_injective hmain

end Ising3D
