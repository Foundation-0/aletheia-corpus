import Ising.Shared.Lattice.Series.TorusHtBridge
import Ising.Shared.Lattice.Series.TorusHtCount
import Ising.Shared.Analysis.PowerSeries.ExpSubstLog

/-!
# The even-subgraph polynomial of the periodic cubic box below order `L`

Let `D_L(z) = Σ_S z^{|S|}` be the even-subgraph polynomial of the torus `(ℤ/L)³`
(`torusHtPoly L`), and let `G(z) = E(z²)` be the bulk high-temperature series of the 3D Ising
model, where `E ∈ 1 + t ℤ⟦t⟧` is the integral series with `exp p = E` for the isotropic series
`p` (`exp_isotropicSeries_integral`). Then, for `L ≥ 3`,

`[z^k] D_L(z) = [z^k] G(z)^{L³}` for every `k < L`  (`torusHt_coeff_eq`).

This is the statement "periodic cubic boxes give the same limit" of the report: the threshold
`k < L` is sharp, because a straight cycle winding once around the torus has `L` edges.

## Proof

By Möbius inversion `log D_X = Σ_{K ⊆ X} w(K)` for every finite graph `X`, where the cluster
weight `w(K)` has order at least `|K|` in `z` and vanishes when `K` is disconnected
(`TorusHtGraph`). Apply this to the torus and to the boxes with sides `L - ε_d`, `ε ∈ {0,1}³`,
embedded in the torus at the `L³` positions `a` (`TorusHtBox`): an embedded box has the series of
the box of `ℤ³`, so

`L³ Σ_ε (-1)^{|ε|} [z^j] log D_{box(L - ε)} = Σ_K [z^j] w(K) · Σ_ε (-1)^{|ε|} #{a | K ⊆ box_a}`.

For `j < L` a cluster `K` with `[z^j] w(K) ≠ 0` is connected with fewer than `L` edges, and for
such a cluster the signed number of embedded boxes containing it is `1`
(`torusHt_mult_eq_one`, file `TorusHtCount`). Hence the right-hand side is `[z^j] log D_L`
(`torusHt_coeff_graphLog_infraEdges`). The left-hand side is `L³ [z^j] p(z²)` by the eight-box
mixed-difference formula for the bulk series (`torusHt_mixedDifference_latticeEdges`, file
`TorusHtBridge`). Exponentiating gives the claim.
-/

open PowerSeries

namespace Ising3D

/-- The even-subgraph polynomial of the torus `(ℤ/L)³`. -/
noncomputable def torusHtPoly (L : ℕ) [NeZero L] : Polynomial ℤ :=
  ∑ S ∈ (infraEdges L).powerset.filter
      (fun S ↦ ∀ v : InfraSite L, Even (S.filter (fun e ↦ v ∈ e)).card),
    (Polynomial.X : Polynomial ℤ) ^ S.card

/-- The even-subgraph polynomial of the torus, with rational coefficients, is the
even-subgraph series of the graph `infraEdges L`. -/
theorem torusHt_map_poly (L : ℕ) [NeZero L] :
    PowerSeries.map (Int.castRingHom ℚ) (torusHtPoly L : PowerSeries ℤ) =
      torusHtGraphSeries (infraEdges L) := by
  classical
  have h : (torusHtPoly L : PowerSeries ℤ) =
      ∑ S ∈ (infraEdges L).powerset.filter
          (fun S ↦ ∀ v : InfraSite L, Even (S.filter (fun e ↦ v ∈ e)).card),
        (X : ℤ⟦X⟧) ^ S.card := by
    rw [torusHtPoly, ← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_pow, Polynomial.coe_X]
  rw [h, map_sum, torusHtGraphSeries]
  refine Finset.sum_congr (Finset.filter_congr fun S _ ↦ Iff.rfl) fun S _ ↦ ?_
  rw [map_pow, PowerSeries.map_X]

/-- **The logarithm of the torus series below order `L`.** For `L ≥ 3` and `j < L`, the
coefficient of `z^j` in `log D_L` is `L³` times the eight-box mixed difference of the
coefficients of `z^j` in `log D_B`, over the boxes `B` of `ℤ³` with sides `L - ε_d`. -/
theorem torusHt_coeff_graphLog_infraEdges {L : ℕ} [NeZero L] (hL : 3 ≤ L) (j : ℕ)
    (hj : j < L) :
    coeff j (torusHtGraphLog (infraEdges L)) =
      (L : ℚ) ^ 3 * ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
        coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ L - (ε d : ℕ)))) := by
  -- `m K ε`: the number of boxes with sides `L - ε_d` embedded in the torus that contain `K`
  obtain ⟨m, hm⟩ : ∃ m : Finset (Sym2 (InfraSite L)) → (Fin 3 → Fin 2) → ℚ, ∀ K ε, m K ε =
      ∑ a : InfraSite L,
        (if K ⊆ torusHtBoxEdges L a (fun d ↦ L - (ε d : ℕ)) then (1 : ℚ) else 0) :=
    ⟨_, fun _ _ ↦ rfl⟩
  have hbox : ∀ ε : Fin 3 → Fin 2,
      (L : ℚ) ^ 3 * coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ L - (ε d : ℕ)))) =
        ∑ K ∈ (infraEdges L).powerset, coeff j (torusHtGraphWeight K) * m K ε := by
    intro ε
    have hn : ∀ d, L - (ε d : ℕ) ≤ L := fun d ↦ Nat.sub_le L _
    have h1 : ∀ a : InfraSite L,
        coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ L - (ε d : ℕ)))) =
          ∑ K ∈ (infraEdges L).powerset, coeff j (torusHtGraphWeight K) *
            (if K ⊆ torusHtBoxEdges L a (fun d ↦ L - (ε d : ℕ)) then (1 : ℚ) else 0) := by
      intro a
      rw [← torusHtGraphLog_boxEdges a hn, torusHtGraphLog_eq_sum_weight, map_sum]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext K
      simp only [Finset.mem_powerset, Finset.mem_filter]
      exact ⟨fun h ↦ ⟨h.trans (torusHtBoxEdges_subset L a _), h⟩, fun h ↦ h.2⟩
    have h2 : (L : ℚ) ^ 3 *
        coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ L - (ε d : ℕ)))) =
          ∑ _a : InfraSite L,
            coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ L - (ε d : ℕ)))) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      simp [ZMod.card]
    rw [h2, Finset.sum_congr rfl fun a _ ↦ h1 a, Finset.sum_comm]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [hm, Finset.mul_sum]
  have hmult : ∀ K ∈ (infraEdges L).powerset, coeff j (torusHtGraphWeight K) ≠ 0 →
      ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) * m K ε = 1 := by
    intro K hK h0
    rw [Finset.mem_powerset, torusHt_infraEdges_eq] at hK
    obtain ⟨P, rfl⟩ : ∃ P : Finset (InfraSite L × Fin 3), P.image (torusHtBond L) = K := by
      classical
      refine ⟨Finset.univ.filter fun p ↦ torusHtBond L p ∈ K, ?_⟩
      ext e
      constructor
      · intro he
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 he
        exact (Finset.mem_filter.1 hp).2
      · intro he
        obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (hK he)
        exact Finset.mem_image.2 ⟨p, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩, rfl⟩
    have hw : torusHtGraphWeight (P.image (torusHtBond L)) ≠ 0 :=
      fun h ↦ h0 (by rw [h, map_zero])
    have hcard : P.card < L := by
      by_contra hcon
      refine h0 (torusHt_coeff_graphWeight_eq_zero _ j ?_)
      rw [Finset.card_image_of_injective _ (torusHtBond_injective L hL)]
      omega
    simp only [hm]
    exact torusHt_mult_eq_one hL P hw hcard
  calc coeff j (torusHtGraphLog (infraEdges L))
      = ∑ K ∈ (infraEdges L).powerset, coeff j (torusHtGraphWeight K) := by
        rw [torusHtGraphLog_eq_sum_weight, map_sum]
    _ = ∑ K ∈ (infraEdges L).powerset, coeff j (torusHtGraphWeight K) *
          ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) * m K ε := by
        refine Finset.sum_congr rfl fun K hK ↦ ?_
        by_cases h0 : coeff j (torusHtGraphWeight K) = 0
        · rw [h0, zero_mul]
        · rw [hmult K hK h0, mul_one]
    _ = ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
          ∑ K ∈ (infraEdges L).powerset, coeff j (torusHtGraphWeight K) * m K ε := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ε _ ↦ Finset.sum_congr rfl fun K _ ↦ ?_
        ring
    _ = (L : ℚ) ^ 3 * ∑ ε : Fin 3 → Fin 2, (-1 : ℚ) ^ (∑ d, (ε d : ℕ)) *
          coeff j (torusHtGraphLog (latticeEdges (box fun d ↦ L - (ε d : ℕ)))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ε _ ↦ ?_
        rw [← hbox ε]
        ring

/-- For `L ≥ 3` and `j < L`, the coefficient of `z^j` in `log D_L` is `L³` times the
coefficient of `z^j` in `p(z²)`, where `p` is the isotropic series. -/
theorem torusHt_coeff_graphLog_eq {L : ℕ} [NeZero L] (hL : 3 ≤ L) (j : ℕ) (hj : j < L) :
    coeff j (torusHtGraphLog (infraEdges L)) =
      coeff j ((L ^ 3) • PowerSeries.expand 2 two_ne_zero isotropicSeries) := by
  rw [torusHt_coeff_graphLog_infraEdges hL j hj, torusHt_mixedDifference_latticeEdges L j hj,
    map_nsmul, nsmul_eq_mul, Nat.cast_pow]

/-- The coefficients of `exp a` up to order `k` depend only on the coefficients of `a` up to
order `k`, for power series in one variable without constant term. -/
theorem torusHt_coeff_exp_subst_congr (a b : ℚ⟦X⟧) (ha : constantCoeff a = 0)
    (hb : constantCoeff b = 0) (k : ℕ) (h : ∀ j ≤ k, coeff j a = coeff j b) :
    coeff k ((exp ℚ).subst a) = coeff k ((exp ℚ).subst b) := by
  refine coeff_exp_subst_congr a b ha hb k (fun m hm ↦ ?_) (Finsupp.single () k)
    (by rw [Finsupp.degree_single])
  obtain ⟨j, rfl⟩ : ∃ j, m = Finsupp.single () j := ⟨m (), Finsupp.unique_single m⟩
  rw [Finsupp.degree_single] at hm
  exact h j hm

/-- **The torus series below order `L`, over `ℚ`.** For `L ≥ 3` and `k < L`, the coefficient
of `z^k` in the even-subgraph series of the torus `(ℤ/L)³` is that of `E(z²)^{L³}`. -/
theorem torusHt_coeff_graphSeries_infraEdges {L : ℕ} [NeZero L] (hL : 3 ≤ L)
    (E : PowerSeries ℤ) (hE1 : PowerSeries.constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E)
    (k : ℕ) (hk : k < L) :
    coeff k (torusHtGraphSeries (infraEdges L)) =
      coeff k ((PowerSeries.expand 2 two_ne_zero (PowerSeries.map (Int.castRingHom ℚ) E)) ^
        (L ^ 3)) := by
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
  have hlogpow : (log ℚ).subst (F ^ (L ^ 3) - 1) = (L ^ 3) • b := by
    have h := log_subst_prod (Finset.range (L ^ 3)) (fun _ ↦ F) (fun _ _ ↦ hF1)
    rw [Finset.prod_const, Finset.card_range, Finset.sum_const, Finset.card_range, hlogF] at h
    exact h
  have hFpow1 : constantCoeff (F ^ (L ^ 3)) = 1 := by rw [map_pow, hF1, one_pow]
  have hlog : ∀ j ≤ k, coeff j (torusHtGraphLog (infraEdges L)) = coeff j ((L ^ 3) • b) := by
    intro j hj
    rw [hb]
    exact torusHt_coeff_graphLog_eq hL j (by omega)
  rw [← hF, ← exp_subst_log_subst _ (torusHt_constantCoeff_graphSeries (infraEdges L)),
    ← exp_subst_log_subst (F ^ (L ^ 3)) hFpow1, hlogpow]
  exact torusHt_coeff_exp_subst_congr _ _ (torusHt_constantCoeff_graphLog _)
    (by rw [map_nsmul, hb0, smul_zero]) k hlog

/-- **Periodic cubic boxes and the bulk series.** Let `E ∈ ℤ⟦t⟧` be the integral series with
constant coefficient `1` and `exp p = E`, `p` the isotropic high-temperature series of the 3D
Ising model, so that the bulk series in `z` is `G(z) = E(z²)`. For `L ≥ 3` and every `k < L`,
the coefficient of `z^k` in the even-subgraph polynomial of the torus `(ℤ/L)³` equals the
coefficient of `z^k` in `G(z)^{L³}`. -/
theorem torusHt_coeff_eq (L : ℕ) [NeZero L] (hL : 3 ≤ L) (E : PowerSeries ℤ)
    (hE1 : PowerSeries.constantCoeff E = 1)
    (hE : (PowerSeries.exp ℚ).subst isotropicSeries = PowerSeries.map (Int.castRingHom ℚ) E)
    (k : ℕ) (hk : k < L) :
    (torusHtPoly L).coeff k = PowerSeries.coeff k ((E.subst (PowerSeries.X ^ 2)) ^ (L ^ 3)) := by
  have hmain := torusHt_coeff_graphSeries_infraEdges hL E hE1 hE k hk
  rw [← torusHt_map_poly, PowerSeries.coeff_map, Polynomial.coeff_coe,
    ← PowerSeries.map_expand, ← map_pow, PowerSeries.coeff_map, eq_intCast, eq_intCast,
    PowerSeries.expand_apply] at hmain
  exact Int.cast_injective hmain

end Ising3D
