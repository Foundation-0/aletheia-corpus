import Ising.PaperII.Virial.Shells.Shell

set_option autoImplicit false

/-!
# The virial shell identity and the central-inversion join, part 8 of 9: `VirSBulk`

Statements designed on 17 December 2026 for the order-34 pipeline of the hand-off repository
(lemmas L1 and L6 of the research note `report/supporting/numerics_2026_12_17`); the plan is in the
evidence folder `paper2_2026_12_17/design_virial`. Conventions (from the first part):
see `VirSFix`.
-/

open Polynomial

namespace Ising3D

noncomputable section

/-! ## §5 The bulk side: the library's `G_m`, the torus, Lagrange inversion -/

section bulk

/-- **The code's `H_m(q) = -q^{3m} G_m(1/q)`**, `G_m = exAE_q m` (`deg G_m ≤ 3m`,
`exAE_q_natDegree_le`, so the reflection is the substitution `y = 1/q` times `q^{3m}`). -/
def virS_Hq (m : ℕ) : ℤ[X] := -(exAE_q m).reflect (3 * m)

/-- The bulk density `ρ(z) = Σ_{m ≥ 1} H_m(q) z^m` over `ℚ[q]`. -/
def virS_rhoSer : PowerSeries ℚ[X] :=
  PowerSeries.mk fun m ↦ if m = 0 then 0 else (virS_Hq m).map (Int.castRingHom ℚ)

/-- `v(ρ) = z(ρ)/ρ` for the bulk: `v(0) = 1` and `ρ(ρ v(ρ)) = ρ`. -/
def virS_IsBulkAct (v : PowerSeries ℚ[X]) : Prop :=
  PowerSeries.constantCoeff v = 1 ∧ virS_rhoSer.subst (PowerSeries.X * v) = PowerSeries.X

/-- The bulk activity at fixed density (the compositional inverse of `ρ(z)`, divided by `ρ`). -/
def virS_bulkAct : PowerSeries ℚ[X] := Classical.epsilon virS_IsBulkAct

/-- **The bulk free energy at fixed density** `f(ρ) = ρ log ρ + Σ_k φ_k ρ^k`: `φ_1 = -1` and
`k φ_k = [ρ^{k-1}] log(z(ρ)/ρ)` for `k ≥ 2` (`f'(ρ) = log z(ρ)`). -/
def virS_phi (k : ℕ) : ℚ[X] :=
  if k = 0 then 0 else if k = 1 then -1 else
    ((k : ℚ)⁻¹) • PowerSeries.coeff (k - 1) (PowerSeries.logOf virS_bulkAct)

/-- `H_1 = 1` (from `exAE_q 1 = -y³`). -/
theorem virS_Hq_one : virS_Hq 1 = 1 := by
  rw [virS_Hq, p2V_G_mayer.1]
  simp [Polynomial.reflect_neg, Polynomial.reflect_monomial]

/-- `H_2 = 6q - 7` (from `exAE_q 2 = 7y⁶ - 6y⁵`): the pair term `3q - 7/2` of the pressure. -/
theorem virS_Hq_two : virS_Hq 2 = 6 * X - 7 := by
  rw [virS_Hq, p2V_G_mayer.2.1]
  have h1 : (7 * X ^ 6 : ℤ[X]) = C 7 * X ^ 6 := by simp
  have h2 : (6 * X ^ 5 : ℤ[X]) = C 6 * X ^ 5 := by simp
  rw [h1, h2, reflect_sub, reflect_C_mul_X_pow, reflect_C_mul_X_pow]
  simp [revAt_le]

/-- The bulk activity exists and is unique (`PowerSeries.substInvOfIsUnit`, `H_1 = 1`). -/
theorem virS_bulkAct_existsUnique : ∃! v, virS_IsBulkAct v := by
  have hP0 : PowerSeries.constantCoeff virS_rhoSer = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, virS_rhoSer, PowerSeries.coeff_mk]
    simp
  have hP1 : PowerSeries.coeff 1 virS_rhoSer = 1 := by
    rw [virS_rhoSer, PowerSeries.coeff_mk]
    simp [virS_Hq_one]
  have hU : IsUnit (PowerSeries.coeff 1 virS_rhoSer) := by rw [hP1]; exact isUnit_one
  set Q := virS_rhoSer.substInvOfIsUnit hU with hQ
  have hQ0 : PowerSeries.constantCoeff Q = 0 := PowerSeries.constantCoeff_substInvOfIsUnit _ hU
  have hQ1 : PowerSeries.coeff 1 Q = 1 := by
    rw [hQ, PowerSeries.coeff_one_substInvOfIsUnit]
    simp [hP1]
  obtain ⟨v, hv⟩ := PowerSeries.X_dvd_iff.2 hQ0
  have hv0 : PowerSeries.constantCoeff v = 1 := by
    rw [← hQ1, hv, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  refine ⟨v, ⟨hv0, ?_⟩, fun w ⟨_, hw⟩ ↦ ?_⟩
  · rw [← hv, hQ]
    exact PowerSeries.subst_substInvOfIsUnit_right _ hP0 hU
  · have hs : PowerSeries.HasSubst (PowerSeries.X * w) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
    have h := PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ hP0 hU hs hw
    rw [← hQ, hv] at h
    refine PowerSeries.ext fun n ↦ ?_
    have := congrArg (PowerSeries.coeff (n + 1)) h
    rwa [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul] at this

/-- The coefficient of `X^j` in `F(P) S` only involves the coefficients of `F` of order `≤ j`
(a copy of the library's `IsingGalois.chRc_aux_coeff_subst_mul`). -/
private theorem virS_aux_bulk_coeff_subst_mul {R : Type*} [CommRing R] {P : PowerSeries R}
    (hP : PowerSeries.constantCoeff P = 0) (F S : PowerSeries R) (j : ℕ) :
    PowerSeries.coeff j (F.subst P * S) = ∑ k ∈ Finset.range (j + 1),
      PowerSeries.coeff k F * PowerSeries.coeff j (P ^ k * S) := by
  have hs : PowerSeries.HasSubst P := PowerSeries.HasSubst.of_constantCoeff_zero' hP
  obtain ⟨G, hG⟩ : (PowerSeries.X : PowerSeries R) ^ (j + 1) ∣
      F - (PowerSeries.trunc (j + 1) F : PowerSeries R) :=
    PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ by simp [PowerSeries.coeff_trunc, hm]
  have hF : F = (PowerSeries.trunc (j + 1) F : PowerSeries R) +
      PowerSeries.X ^ (j + 1) * G := by rw [← hG]; ring
  obtain ⟨P', rfl⟩ := PowerSeries.X_dvd_iff.2 hP
  have h0 : PowerSeries.coeff j ((PowerSeries.X * P') ^ (j + 1) *
      G.subst (PowerSeries.X * P') * S) = 0 := by
    rw [mul_pow, mul_assoc, mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_right (by omega)]
  conv_lhs => rw [hF]
  rw [PowerSeries.subst_add hs, PowerSeries.subst_mul hs, PowerSeries.subst_pow hs,
    PowerSeries.subst_X hs, PowerSeries.subst_coe hs,
    Polynomial.aeval_eq_sum_range' (PowerSeries.natDegree_trunc_lt F j), add_mul, map_add, h0,
    add_zero, Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [smul_mul_assoc, PowerSeries.coeff_smul, PowerSeries.coeff_trunc,
    ite_eq_left (Finset.mem_range.1 hk), smul_eq_mul]

/-- `[X^j] F(P)` only depends on `P` modulo `X^{j+1}`. -/
private theorem virS_aux_bulk_coeff_subst_congr {R : Type*} [CommRing R] (F : PowerSeries R)
    {P P' : PowerSeries R} (hP : PowerSeries.constantCoeff P = 0)
    (hP' : PowerSeries.constantCoeff P' = 0) (j : ℕ)
    (h : (PowerSeries.X : PowerSeries R) ^ (j + 1) ∣ P - P') :
    PowerSeries.coeff j (F.subst P) = PowerSeries.coeff j (F.subst P') := by
  have h1 := virS_aux_bulk_coeff_subst_mul hP F 1 j
  have h2 := virS_aux_bulk_coeff_subst_mul hP' F 1 j
  rw [mul_one] at h1 h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk := PowerSeries.X_pow_dvd_iff.1 (h.trans (sub_dvd_pow_sub_pow P P' k)) j
    (Nat.lt_succ_self j)
  rw [map_sub, sub_eq_zero] at hk
  rw [mul_one, mul_one, hk]

open Classical in
/-- The torus partition polynomial in the code convention, `Σ_S q^{e_T(S)} z^{|S|}`. -/
def virS_QT {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (q : R) : R[X] :=
  ∑ S : Finset (InfraSite L), monomial S.card (q ^ p2B_edgesIn (p2J_torus L) S)

/-- The reflection in Laurent form: `toLaurent (q^N f(1/q)) = T^N f(T⁻¹)` for `deg f ≤ N`. -/
private theorem virS_aux_bulk_toLaurent_reflect (N : ℕ) (f : ℤ[X]) (hf : f.natDegree ≤ N) :
    Polynomial.toLaurent (f.reflect N) = LaurentPolynomial.T (N : ℤ) *
      Polynomial.eval₂ (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
        (LaurentPolynomial.T (-1)) f := by
  let _ : Invertible (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) :=
    ⟨LaurentPolynomial.T 1, by rw [← LaurentPolynomial.T_add]; simp,
      by rw [← LaurentPolynomial.T_add]; simp⟩
  have h := Polynomial.eval₂_reflect_mul_pow (LaurentPolynomial.C : ℤ →+* LaurentPolynomial ℤ)
    (LaurentPolynomial.T (-1)) N f hf
  have hι : (Polynomial.toLaurent : ℤ[X] →+* LaurentPolynomial ℤ) =
      Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · rw [Polynomial.toLaurent_C, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
    · rw [Polynomial.toLaurent_X, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
  have h1 : Polynomial.toLaurent (f.reflect N) = Polynomial.eval₂ LaurentPolynomial.C
      (⅟(LaurentPolynomial.T (-1) : LaurentPolynomial ℤ)) (f.reflect N) := by
    rw [hι]
    rfl
  rw [← h, h1, mul_comm, mul_assoc, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
  simp

/-- The torus polynomial has constant term one. -/
private theorem virS_aux_bulk_QT_coeff_zero {R : Type*} [CommRing R] (L : ℕ) [NeZero L]
    (q : R) : (virS_QT L q).coeff 0 = 1 := by
  classical
  rw [virS_QT, finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp [p2B_edgesIn]
  · intro S _ hS
    rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_right]
    intro h
    exact hS (Finset.card_eq_zero.1 h)
  · simp

open Classical in
/-- The first torus Newton sum: `H_1[Q_T] = L³` (the singletons). -/
private theorem virS_aux_bulk_QT_H_one (L : ℕ) [NeZero L] :
    p2B_H (virS_QT L (X : ℤ[X])) 1 = (L : ℤ[X]) ^ 3 := by
  rw [p2B_H_rec _ (virS_aux_bulk_QT_coeff_zero L _), Finset.Ico_self, Finset.sum_empty,
    sub_zero, Nat.cast_one, one_mul, virS_QT, finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial, Finsupp.single_apply]
  rw [← Finset.sum_filter]
  have h1 : ∀ S ∈ (Finset.univ : Finset (Finset (InfraSite L))).filter (fun S ↦ S.card = 1),
      (X : ℤ[X]) ^ p2B_edgesIn (p2J_torus L) S = 1 := by
    intro S hS
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 (Finset.mem_filter.1 hS).2
    rw [p2V_edgesIn_single, pow_zero]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.powerset_univ,
    ← Finset.powersetCard_eq_filter, Finset.card_powersetCard, Finset.card_univ,
    exAH_card_torus, Nat.choose_one_right]
  push_cast
  rfl

/-- **L1.19, bridge to the library.** On the torus of side `L ≥ 2m`,
`[z^m] z ∂_z log Q_T = L³ H_m(q)` in `ℤ[q]` (from `p2B_H_torus` in the `(t, y)` convention by
`t = z q^{-3}`, `y = 1/q`: `p2B_H` is homogeneous of weight `m`). -/
theorem virS_QT_H (L m : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    p2B_H (virS_QT L (X : ℤ[X])) m = (L : ℤ[X]) ^ 3 * virS_Hq m := by
  rcases Nat.lt_or_ge m 2 with hm1 | hm2
  · obtain rfl : m = 1 := by omega
    rw [virS_aux_bulk_QT_H_one, virS_Hq_one, mul_one]
  set ψ : ℤ[X] →+* LaurentPolynomial ℤ :=
    Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1)) with hψ
  have hQ0 : (exAH_Q L).coeff 0 = 1 := by
    have h := exAH_Q_constantCoeff L
    rwa [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe] at h
  have hQψ0 : ((exAH_Q L).map ψ).coeff 0 = 1 := by rw [coeff_map, hQ0, map_one]
  have hstep : (virS_QT L (X : ℤ[X])).map Polynomial.toLaurent =
      ((exAH_Q L).map ψ).comp (C (LaurentPolynomial.T 3) * X) := by
    rw [virS_QT, exAH_Q, Polynomial.map_sum, Polynomial.map_sum, Polynomial.comp,
      Polynomial.eval₂_finsetSum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have hw := p2J_wt_torus L (by omega) S
    have hle := p2J_edgesIn_torus_le L S
    rw [Polynomial.map_monomial, Polynomial.map_monomial, Polynomial.eval₂_monomial,
      Polynomial.toLaurent_X_pow, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
      Polynomial.C_mul_X_pow_eq_monomial]
    congr 1
    change _ = ψ (exAH_cW (infraUnit L) S) * _
    rw [← hw, p2J_wt, p2J_gwt, map_pow, hψ, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X,
      LaurentPolynomial.T_pow, LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    congr 1
    push_cast [hle]
    ring
  apply Polynomial.toLaurent_injective
  have h1 := p2B_H_map Polynomial.toLaurent _ (virS_aux_bulk_QT_coeff_zero L (X : ℤ[X])) m
  rw [hstep, p2B_H_comp_C_mul_X _ hQψ0, p2B_H_map ψ _ hQ0, p2B_H_torus L m hm hL] at h1
  rw [← h1, map_mul, map_pow, map_natCast, virS_Hq, map_neg, map_neg,
    virS_aux_bulk_toLaurent_reflect _ _ (exAE_q_natDegree_le m), map_mul, map_pow,
    map_natCast, LaurentPolynomial.T_pow]
  change _ = _ * -(_ * ψ (exAE_q m))
  rw [show ((3 * m : ℕ) : ℤ) = (m : ℤ) * 3 by push_cast; ring]
  ring

/-- Translations are automorphisms of the torus graph. -/
private theorem virS_aux_bulk_torus_adj_add (L : ℕ) (x u v : InfraSite L) :
    (p2J_torus L).Adj (u + x) (v + x) ↔ (p2J_torus L).Adj u v := by
  simp only [p2J_torus, SimpleGraph.fromRel_adj, exAH_cAdj, ne_eq, add_left_inj]
  constructor
  · rintro ⟨h, ⟨d, hd⟩ | ⟨d, hd⟩⟩
    · exact ⟨h, Or.inl ⟨d, by rw [add_right_comm] at hd; exact add_right_cancel hd⟩⟩
    · exact ⟨h, Or.inr ⟨d, by rw [add_right_comm] at hd; exact add_right_cancel hd⟩⟩
  · rintro ⟨h, ⟨d, rfl⟩ | ⟨d, rfl⟩⟩
    · exact ⟨h, Or.inl ⟨d, by rw [add_right_comm]⟩⟩
    · exact ⟨h, Or.inr ⟨d, by rw [add_right_comm]⟩⟩

open Classical in
/-- The lattice-gas weight of the torus is translation invariant. -/
private theorem virS_aux_bulk_wt_torus_add {R : Type*} [CommRing R] (L : ℕ) (q : R)
    (x : InfraSite L) (S : Finset (InfraSite L)) :
    virS_wt (p2J_torus L) q (S.image (· + x)) = virS_wt (p2J_torus L) q S := by
  rw [virS_wt, virS_wt, p2J_edgesIn_image (p2J_torus L) (p2J_torus L) (· + x) S
    (add_left_injective x).injOn fun u _ v _ ↦ virS_aux_bulk_torus_adj_add L x u v]

open Classical in
/-- **L1.17a.** The fixed-density activities on the torus are uniform (translations are
automorphisms; uniqueness, `virS_act_eq`). -/
theorem virS_torus_uniform {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (q : R)
    (x : InfraSite L) :
    virS_act (virS_wt (p2J_torus L) q) (fun _ ↦ 1) Finset.univ x =
      virS_act (virS_wt (p2J_torus L) q) (fun _ ↦ 1) Finset.univ 0 := by
  have h := virS_act_image (virS_wt (p2J_torus L) q) (virS_wt (p2J_torus L) q)
    (virS_wt_empty _ q) (virS_wt_single _ q) (virS_wt_empty _ q) (virS_wt_single _ q)
    (fun _ ↦ 1) (fun _ ↦ 1) (· + x) Finset.univ (add_left_injective x).injOn
    (fun S _ ↦ virS_aux_bulk_wt_torus_add L q x S) (fun _ _ ↦ rfl) (Finset.mem_univ 0)
  rwa [Finset.image_univ_of_surjective (add_right_surjective x), zero_add] at h

/-- Double counting of rooted subsets: `Σ_i Σ_{T ⊆ W ∖ {i}} f(T ∪ {i}) = Σ_S |S| f(S)`. -/
private theorem virS_aux_bulk_sum_rooted {W : Type*} [Fintype W] [DecidableEq W] {M : Type*}
    [AddCommMonoid M] (f : Finset W → M) :
    ∑ i, ∑ T ∈ (Finset.univ.erase i).powerset, f (insert i T) =
      ∑ S ∈ (Finset.univ : Finset W).powerset, S.card • f S := by
  have h1 : ∀ i : W, ∑ T ∈ (Finset.univ.erase i).powerset, f (insert i T) =
      ∑ S ∈ (Finset.univ : Finset W).powerset, if i ∈ S then f S else 0 := by
    intro i
    have h := Finset.sum_powerset_insert (Finset.notMem_erase i Finset.univ)
      (fun S ↦ if i ∈ S then f S else 0)
    rw [Finset.insert_erase (Finset.mem_univ i)] at h
    have h0 : ∑ T ∈ (Finset.univ.erase i).powerset, (if i ∈ T then f T else 0) = 0 :=
      Finset.sum_eq_zero fun T hT ↦
        ite_eq_right fun hi ↦ Finset.notMem_erase i _ (Finset.mem_powerset.1 hT hi)
    rw [h, h0, zero_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [ite_eq_left (Finset.mem_insert_self i T)]
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_comm]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const]

open Classical in
/-- **L1.17b, the torus density relation.** With `ζ = ρ v` the uniform activity,
`ζ Q_T'(ζ) = L³ ρ Q_T(ζ)` (sum the equations `u_i R_i = Q` over the sites: Euler's identity). -/
theorem virS_torus_density {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (q : R) :
    (PowerSeries.X * virS_act (virS_wt (p2J_torus L) q) (fun _ ↦ 1) Finset.univ 0) *
        Polynomial.aeval (PowerSeries.X *
          virS_act (virS_wt (p2J_torus L) q) (fun _ ↦ 1) Finset.univ 0)
          (derivative (virS_QT L q)) =
      ((L : PowerSeries R) ^ 3 * PowerSeries.X) *
        Polynomial.aeval (PowerSeries.X *
          virS_act (virS_wt (p2J_torus L) q) (fun _ ↦ 1) Finset.univ 0) (virS_QT L q) := by
  set ω := virS_wt (p2J_torus L) q with hω
  set u := virS_act ω (fun _ ↦ (1 : R)) Finset.univ with hudef
  set ζ := PowerSeries.X * u 0 with hζ
  obtain ⟨-, -, heq⟩ := virS_act_spec ω (virS_wt_empty _ q) (virS_wt_single _ q)
    (fun _ ↦ (1 : R)) Finset.univ
  have hu : ∀ i, u i = u 0 := virS_torus_uniform L q
  have hz : virS_z (fun _ ↦ (1 : R)) u = fun _ ↦ ζ := by
    funext j
    rw [virS_z, hu j, map_one, mul_one]
  set f : Finset (InfraSite L) → PowerSeries R := fun S ↦
    algebraMap R (PowerSeries R) (ω S) * ζ ^ S.card with hf
  have hQ : virS_Q ω Finset.univ (virS_z (fun _ ↦ (1 : R)) u) =
      Polynomial.aeval ζ (virS_QT L q) := by
    rw [hz, virS_Q, virS_QT, map_sum, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Polynomial.aeval_monomial, Finset.prod_const]
    rfl
  have hQd : ∀ i, ζ * virS_Qd ω Finset.univ (virS_z (fun _ ↦ (1 : R)) u) i =
      ∑ T ∈ (Finset.univ.erase i).powerset, f (insert i T) := by
    intro i
    rw [hz, virS_Qd, Finset.mul_sum]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have hiT : i ∉ T := fun h ↦ Finset.notMem_erase i _ (Finset.mem_powerset.1 hT h)
    simp only [hf]
    rw [Finset.prod_const, Finset.card_insert_of_notMem hiT, pow_succ]
    ring
  have hD : ζ * Polynomial.aeval ζ (derivative (virS_QT L q)) =
      ∑ S ∈ (Finset.univ : Finset (InfraSite L)).powerset, S.card • f S := by
    rw [virS_QT, derivative_sum, map_sum, Finset.mul_sum, Finset.powerset_univ]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [derivative_monomial, Polynomial.aeval_monomial]
    simp only [hf]
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · rw [h0]
      simp
    · obtain ⟨n, hn⟩ : ∃ n, S.card = n + 1 := ⟨S.card - 1, by omega⟩
      rw [hn, Nat.add_sub_cancel, map_mul, map_natCast, nsmul_eq_mul, pow_succ]
      simp only [hω, virS_wt]
      ring
  rw [hD, ← virS_aux_bulk_sum_rooted, ← hQ]
  simp_rw [← hQd]
  have hX : ∀ i, ζ * virS_Qd ω Finset.univ (virS_z (fun _ ↦ (1 : R)) u) i =
      PowerSeries.X * virS_Q ω Finset.univ (virS_z (fun _ ↦ (1 : R)) u) := by
    intro i
    rw [hζ, ← hu i, mul_assoc, heq i (Finset.mem_univ i)]
  rw [Finset.sum_congr rfl fun i _ ↦ hX i, Finset.sum_const, Finset.card_univ,
    exAH_card_torus, nsmul_eq_mul]
  push_cast
  ring

open Classical in
/-- The torus density relation in the form `Σ_m H_m[Q_T] ζ^m = L³ ρ`, `ζ = ρ v` the uniform torus
activity (`virS_torus_density` divided by `Q_T(ζ)`, `p2B_logDer_spec`). -/
private theorem virS_aux_bulk_torus_subst {R : Type*} [CommRing R] (L : ℕ) [NeZero L] (q : R) :
    (PowerSeries.mk (p2B_H (virS_QT L q))).subst
      (PowerSeries.X * virS_act (virS_wt (p2J_torus L) q) (fun _ ↦ 1) Finset.univ 0) =
      (L : PowerSeries R) ^ 3 * PowerSeries.X := by
  have hd := virS_torus_density L q
  set ζ := PowerSeries.X * virS_act (virS_wt (p2J_torus L) q) (fun _ ↦ 1) Finset.univ 0 with hζ
  have hζ0 : PowerSeries.constantCoeff ζ = 0 := by simp [hζ]
  have hs : PowerSeries.HasSubst ζ := PowerSeries.HasSubst.of_constantCoeff_zero' hζ0
  have hQ0 := virS_aux_bulk_QT_coeff_zero L q
  have hspec := p2B_logDer_spec (virS_QT L q) hQ0
  rw [p2B_logDer_eq_mk] at hspec
  have h2 := congrArg (PowerSeries.subst ζ) hspec
  rw [PowerSeries.subst_mul hs, PowerSeries.subst_coe hs, PowerSeries.subst_coe hs, map_mul,
    Polynomial.aeval_X, hd] at h2
  have hc : PowerSeries.constantCoeff (Polynomial.aeval ζ (virS_QT L q)) = 1 := by
    have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := R) hζ0
      (virS_QT L q : PowerSeries R)
    have h3 : PowerSeries.constantCoeff (virS_QT L q : PowerSeries R) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, hQ0]
    rw [PowerSeries.subst_coe hs, h3, map_one] at h
    exact h
  have hu : IsUnit (Polynomial.aeval ζ (virS_QT L q)) :=
    PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hc]; exact isUnit_one)
  exact hu.mul_left_cancel (h2.trans (by ring))

open Classical in
/-- **L1.18, the torus cluster sum.** For `1 ≤ k` and `L ≥ 2k`,
`[ρ^k] F_T = L³ φ^C_k` (clusters with `|A| ≤ k` lift uniquely: `p2J_torus_supports`,
`p2J_card_placements`, `virS_V_image`). -/
theorem virS_torus_F {R : Type*} [CommRing R] [Algebra ℚ R] (L k : ℕ) [NeZero L] (q : R)
    (hk : 1 ≤ k) (hL : 2 * k ≤ L) :
    PowerSeries.coeff k (virS_Fg (p2J_torus L) q Finset.univ) = (L : R) ^ 3 * virS_phiC q k := by
  have hplace : ∀ A ∈ p2J_classes 3 k, ∀ B ∈ p2J_placements L A,
      PowerSeries.coeff k (virS_Vg (p2J_torus L) q B) =
        PowerSeries.coeff k (virS_Vg (p2J_lat 3) q A) := by
    intro A hA B hB
    obtain ⟨hc, hcard, -⟩ := p2J_mem_classes.1 hA
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hB
    obtain ⟨-, hinj, hadj, -⟩ := p2J_reduce L k (by omega) A hc hcard x
    rw [virS_Vg, virS_Vg, p2J_place, virS_V_image (virS_wt (p2J_lat 3) q)
      (virS_wt (p2J_torus L) q) (virS_wt_empty _ q) (virS_wt_single _ q) (virS_wt_empty _ q)
      (virS_wt_single _ q) (fun _ ↦ 1) (fun _ ↦ 1) _ A hinj (fun S hS ↦ ?_) (fun _ _ ↦ rfl)]
    rw [virS_wt, virS_wt, p2J_edgesIn_image (p2J_lat 3) (p2J_torus L) _ S
      (hinj.mono (Finset.coe_subset.2 hS)) fun u hu v hv ↦ hadj u (hS hu) v (hS hv)]
  have hsupp : ∀ B ∈ (Finset.univ : Finset (InfraSite L)).powerset,
      PowerSeries.coeff k (virS_Vg (p2J_torus L) q B) ≠ 0 →
        p2J_conn (p2J_torus L) B ∧ 1 ≤ B.card ∧ B.card ≤ k := by
    intro B _ hB
    by_cases hc : p2J_conn (p2J_torus L) B
    · refine ⟨hc, p2J_conn_card_pos hc, ?_⟩
      by_contra hlt
      exact hB (virS_V_coeff_of_lt_card _ (virS_wt_empty _ q) (virS_wt_single _ q) _ B k
        (by omega))
    · exact absurd (by rw [virS_V_eq_zero_of_not_biconn _ q B fun h ↦ hc h.1, map_zero]) hB
  rw [virS_Fg, virS_F_eq_sum_V, map_sum, ← Finset.sum_filter_of_ne hsupp,
    p2J_torus_supports L k hk hL, Finset.sum_biUnion, virS_phiC, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun A hA ↦ ?_
    rw [Finset.sum_congr rfl (hplace A hA), Finset.sum_const,
      p2J_card_placements L k hk hL A hA, nsmul_eq_mul]
    push_cast
    rfl
  · intro A hA A' hA' hne
    exact p2J_placements_disjoint L k hk hL A A' hA hA' hne

open Classical in
/-- The torus Newton sums over `ℚ[q]`: `H_m[Q_T] = L³ H_m` for `1 ≤ m`, `2m ≤ L`. -/
private theorem virS_aux_bulk_QT_H_rat (L m : ℕ) [NeZero L] (hm : 1 ≤ m) (hL : 2 * m ≤ L) :
    p2B_H (virS_QT L (X : ℚ[X])) m =
      (L : ℚ[X]) ^ 3 * (virS_Hq m).map (Int.castRingHom ℚ) := by
  have hmap : virS_QT L (X : ℚ[X]) =
      (virS_QT L (X : ℤ[X])).map (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
    rw [virS_QT, virS_QT, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Polynomial.map_monomial, Polynomial.coe_mapRingHom, Polynomial.map_pow, Polynomial.map_X]
  rw [hmap, p2B_H_map _ _ (virS_aux_bulk_QT_coeff_zero L _), virS_QT_H L m hm hL, map_mul,
    map_pow, map_natCast, Polynomial.coe_mapRingHom]

open Classical in
/-- The uniform torus activity inverts the bulk density through order `k`:
`ρ(ζ) ≡ ρ` modulo `ρ^{k+1}` on the torus of side `L ≥ 2k`. -/
private theorem virS_aux_bulk_torus_rho (L k : ℕ) [NeZero L] (hL : 2 * k ≤ L) :
    (PowerSeries.X : PowerSeries ℚ[X]) ^ (k + 1) ∣ virS_rhoSer.subst (PowerSeries.X *
      virS_act (virS_wt (p2J_torus L) (X : ℚ[X])) (fun _ ↦ 1) Finset.univ 0) -
        PowerSeries.X := by
  have h1 := virS_aux_bulk_torus_subst L (X : ℚ[X])
  set ζ := PowerSeries.X * virS_act (virS_wt (p2J_torus L) (X : ℚ[X])) (fun _ ↦ 1)
    Finset.univ 0 with hζ
  have hζ0 : PowerSeries.constantCoeff ζ = 0 := by simp [hζ]
  have hs : PowerSeries.HasSubst ζ := PowerSeries.HasSubst.of_constantCoeff_zero' hζ0
  have hD : (PowerSeries.X : PowerSeries ℚ[X]) ^ (k + 1) ∣
      PowerSeries.mk (p2B_H (virS_QT L (X : ℚ[X]))) - (L : PowerSeries ℚ[X]) ^ 3 * virS_rhoSer := by
    refine PowerSeries.X_pow_dvd_iff.2 fun m hm ↦ ?_
    rw [map_sub, ← map_natCast (PowerSeries.C (R := ℚ[X])), ← map_pow, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_mk, virS_rhoSer, PowerSeries.coeff_mk]
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · simp [p2B_H_zero]
    · rw [ite_eq_right (by omega), virS_aux_bulk_QT_H_rat L m hm0 (by omega), sub_self]
  obtain ⟨G, hG⟩ := hD
  have hmk : PowerSeries.mk (p2B_H (virS_QT L (X : ℚ[X]))) =
      (L : PowerSeries ℚ[X]) ^ 3 * virS_rhoSer + PowerSeries.X ^ (k + 1) * G := by
    rw [← hG]; ring
  rw [hmk, ← PowerSeries.coe_substAlgHom hs, map_add, map_mul, map_mul, map_pow, map_pow,
    map_natCast, PowerSeries.coe_substAlgHom hs, PowerSeries.subst_X hs] at h1
  have hcu : IsUnit ((L : PowerSeries ℚ[X]) ^ 3) := by
    refine IsUnit.pow 3 (PowerSeries.isUnit_iff_constantCoeff.2 ?_)
    rw [map_natCast, ← map_natCast Polynomial.C]
    exact (IsUnit.mk0 (L : ℚ) (Nat.cast_ne_zero.2 (NeZero.ne L))).map Polynomial.C
  have e : (L : PowerSeries ℚ[X]) ^ 3 * (virS_rhoSer.subst ζ - PowerSeries.X) =
      -(ζ ^ (k + 1) * G.subst ζ) := by
    linear_combination h1
  have hdv : (PowerSeries.X : PowerSeries ℚ[X]) ^ (k + 1) ∣
      (L : PowerSeries ℚ[X]) ^ 3 * (virS_rhoSer.subst ζ - PowerSeries.X) := by
    rw [e, hζ, mul_pow]
    exact dvd_neg.2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left dvd_rfl _) _)
  exact hcu.dvd_mul_left.1 hdv

/-- If `ρ(ρ w) ≡ ρ` modulo `ρ^{k+1}` and `w(0) = 1`, then `w ≡ v` modulo `ρ^k`, `v` the bulk
activity (compose with the compositional inverse `ρ v` of `ρ(z)`). -/
private theorem virS_aux_bulk_act_congr (k : ℕ) (w : PowerSeries ℚ[X])
    (h : (PowerSeries.X : PowerSeries ℚ[X]) ^ (k + 1) ∣
      virS_rhoSer.subst (PowerSeries.X * w) - PowerSeries.X) :
    ∀ j < k, PowerSeries.coeff j w = PowerSeries.coeff j virS_bulkAct := by
  have hP0 : PowerSeries.constantCoeff virS_rhoSer = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, virS_rhoSer, PowerSeries.coeff_mk]
    simp
  have hP1 : PowerSeries.coeff 1 virS_rhoSer = 1 := by
    rw [virS_rhoSer, PowerSeries.coeff_mk]
    simp [virS_Hq_one]
  have hU : IsUnit (PowerSeries.coeff 1 virS_rhoSer) := by rw [hP1]; exact isUnit_one
  obtain ⟨-, hrel⟩ : virS_IsBulkAct virS_bulkAct :=
    Classical.epsilon_spec virS_bulkAct_existsUnique.exists
  have hsX : ∀ f : PowerSeries ℚ[X], PowerSeries.HasSubst (PowerSeries.X * f) :=
    fun f ↦ PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  have hv := PowerSeries.eq_substInvOfIsUnit_of_subst_eq_X _ hP0 hU (hsX _) hrel
  have hQl := PowerSeries.subst_substInvOfIsUnit_left _ hP0 hU
  set Q := virS_rhoSer.substInvOfIsUnit hU
  have hA0 : PowerSeries.constantCoeff (virS_rhoSer.subst (PowerSeries.X * w)) = 0 := by
    have h0 := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := ℚ[X])
      (show PowerSeries.constantCoeff (PowerSeries.X * w) = 0 by simp) virS_rhoSer
    rw [hP0, map_zero] at h0
    exact h0
  have hw : PowerSeries.X * w = Q.subst (virS_rhoSer.subst (PowerSeries.X * w)) := by
    rw [← PowerSeries.subst_comp_subst_apply (PowerSeries.HasSubst.of_constantCoeff_zero' hP0)
      (hsX w), hQl, PowerSeries.subst_X (hsX w)]
  intro j hj
  have hc := virS_aux_bulk_coeff_subst_congr Q hA0 (by simp) (j + 1)
    ((pow_dvd_pow _ (by omega)).trans h)
  rw [← hw, PowerSeries.X_subst, ← hv, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul] at hc
  exact hc

open Classical in
/-- The envelope identity on the torus (`virS_F_derivative` with uniform activities):
`k [ρ^k] F_T = L³ ([ρ^{k-1}] log w - δ_{k,1})`. -/
private theorem virS_aux_bulk_torus_env {R : Type*} [CommRing R] [Algebra ℚ R] (L : ℕ)
    [NeZero L] (q : R) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff k (virS_Fg (p2J_torus L) q Finset.univ) * k = (L : R) ^ 3 *
      (PowerSeries.coeff (k - 1) (PowerSeries.logOf
        (virS_act (virS_wt (p2J_torus L) q) (fun _ ↦ 1) Finset.univ 0)) -
        if k = 1 then 1 else 0) := by
  have hd := virS_F_derivative (virS_wt (p2J_torus L) q) (virS_wt_empty _ q)
    (virS_wt_single _ q) (fun _ ↦ (1 : R)) Finset.univ
  have hu := virS_torus_uniform L q
  simp only [hu, map_one, one_mul, Finset.sum_const, Finset.card_univ, exAH_card_torus] at hd
  have h := congrArg (PowerSeries.coeff (k - 1)) hd
  rw [PowerSeries.coeff_derivative, Nat.sub_add_cancel hk, map_nsmul, map_sub, nsmul_eq_mul,
    PowerSeries.coeff_one] at h
  have e1 : ((k - 1 : ℕ) : R) + 1 = k := by rw [Nat.cast_sub hk, Nat.cast_one, sub_add_cancel]
  rw [e1] at h
  rw [virS_Fg, h, Nat.cast_pow]
  simp only [show k - 1 = 0 ↔ k = 1 from by omega]

/-- **L1.20, the bulk virial coefficients are the cluster sums**: `φ_k = φ^C_k`, `k ≥ 1`
(on the torus of side `L ≥ 2k`: `virS_F_derivative`, `virS_torus_density`, `virS_QT_H`,
`virS_torus_F`). -/
theorem virS_phi_eq_phiC (k : ℕ) (hk : 1 ≤ k) : virS_phi k = virS_phiC (X : ℚ[X]) k := by
  classical
  have : NeZero (2 * k) := ⟨by omega⟩
  have hF := virS_torus_F (R := ℚ[X]) (2 * k) k (X : ℚ[X]) hk le_rfl
  have hE := virS_aux_bulk_torus_env (2 * k) (X : ℚ[X]) k hk
  rw [hF] at hE
  set w := virS_act (virS_wt (p2J_torus (2 * k)) (X : ℚ[X])) (fun _ ↦ 1) Finset.univ 0 with hw
  have hL : ((2 * k : ℕ) : ℚ[X]) ^ 3 ≠ 0 := by
    refine pow_ne_zero 3 ?_
    rw [← map_natCast Polynomial.C, Ne, Polynomial.C_eq_zero]
    exact Nat.cast_ne_zero.2 (by omega)
  have hE' : virS_phiC (X : ℚ[X]) k * k = PowerSeries.coeff (k - 1) (PowerSeries.logOf w) -
      if k = 1 then 1 else 0 := mul_left_cancel₀ hL (by rw [← hE]; ring)
  have hcong := virS_aux_bulk_act_congr k w (virS_aux_bulk_torus_rho (2 * k) k le_rfl)
  obtain ⟨hv0, -⟩ : virS_IsBulkAct virS_bulkAct :=
    Classical.epsilon_spec virS_bulkAct_existsUnique.exists
  have hw0 : PowerSeries.constantCoeff w = 1 := by
    rw [hw]
    exact (virS_act_spec _ (virS_wt_empty _ _) (virS_wt_single _ _) _ _).1 0
  have hlog : PowerSeries.coeff (k - 1) (PowerSeries.logOf w) =
      PowerSeries.coeff (k - 1) (PowerSeries.logOf virS_bulkAct) := by
    rw [PowerSeries.logOf_eq, PowerSeries.logOf_eq]
    refine virS_aux_bulk_coeff_subst_congr _ (by rw [map_sub, hw0, map_one, sub_self])
      (by rw [map_sub, hv0, map_one, sub_self]) (k - 1) (PowerSeries.X_pow_dvd_iff.2 ?_)
    intro j hj
    rw [sub_sub_sub_cancel_right, map_sub, hcong j (by omega), sub_self]
  rw [hlog] at hE'
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · obtain rfl : k = 1 := by omega
    rw [virS_phi, ite_eq_right one_ne_zero, ite_eq_left rfl]
    rw [ite_eq_left rfl, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_logOf hv0, Nat.cast_one, mul_one] at hE'
    rw [hE', zero_sub]
  · rw [virS_phi, ite_eq_right (by omega), ite_eq_right (by omega)]
    rw [ite_eq_right (by omega), sub_zero] at hE'
    rw [← hE', mul_comm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]

/-- **L1-weak (first milestone): the virial identity on the fugacity shell** `S = N + 2`
(the library's boxes and weights of `p2J_shell`). Needs only L1.6 and connectivity, not
2-connectivity or the extent lemma; it is useless for computation (the boxes are those of the
fugacity shell) but certifies the bulk chain L1.16 - L1.20. -/
theorem virS_shell_weak (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    ∑ p ∈ p2J_shellBoxes N, (p2J_omega N p.1 p.2.1 p.2.2 : ℚ[X]) *
      virS_eBox (X : ℚ[X]) p.1 p.2.1 p.2.2 k = virS_phi k := by
  rcases Nat.lt_or_ge N 2 with hN | hN
  · obtain rfl : N = 1 := by omega
    obtain rfl : k = 1 := by omega
    have h := virS_Phi_one (X : ℚ[X]) 0
    rw [virS_Phi] at h
    rw [h, virS_phi, ite_eq_right one_ne_zero, ite_eq_left rfl]
  · have h := virS_shell_phiC (X : ℚ[X]) (2 * N - 2) k hk (by omega)
    rw [virS_Phi, show (2 * N - 2) / 2 + 1 = N by omega, ← virS_phi_eq_phiC k hk] at h
    exact h

/-- **L1, THE VIRIAL SHELL IDENTITY.** For `1 ≤ k ≤ N`,
`φ_k = Σ_{a ≤ b ≤ c, 0 ≤ S - a - b - c ≤ 5} ν_{abc} (-1)^r binom(5, r) e_k(a×b×c)`,
`S = ⌊N/2⌋ + 3`, `r = S - a - b - c`, in `ℚ[q]`. -/
theorem virS_shell (N k : ℕ) (hk : 1 ≤ k) (hkN : k ≤ N) :
    virS_Phi (X : ℚ[X]) N k = virS_phi k := by
  rw [virS_shell_phiC _ N k hk hkN, virS_phi_eq_phiC k hk]

/-- The box rows commute with the evaluation `q ↦ q₀` (`virS_F_map` with `aeval q₀`). -/
private theorem virS_aux_bulk_e_aeval {R : Type*} [CommRing R] [Algebra ℚ R] (q : R)
    (Λ : Finset Site) (k : ℕ) :
    Polynomial.aeval q (virS_e (p2J_lat 3) (X : ℚ[X]) Λ k) = virS_e (p2J_lat 3) q Λ k := by
  have h := virS_F_map (Polynomial.aeval q).toRingHom (virS_wt (p2J_lat 3) (X : ℚ[X]))
    (virS_wt_empty _ _) (virS_wt_single _ _) (fun _ ↦ 1) Λ
  have hw : (fun S ↦ (Polynomial.aeval q).toRingHom (virS_wt (p2J_lat 3) (X : ℚ[X]) S)) =
      virS_wt (p2J_lat 3) q := by
    funext S
    simp [virS_wt]
  have h1 : (fun _ : Site ↦ (Polynomial.aeval q).toRingHom (1 : ℚ[X])) = fun _ ↦ (1 : R) := by
    funext _
    simp
  rw [hw, h1] at h
  rw [virS_e, virS_e, virS_Fg, virS_Fg, ← h, PowerSeries.coeff_map]
  rfl

/-- L1 at any value of `q` in any `ℚ`-algebra (`virS_F_map` with `aeval q`). -/
theorem virS_shell_eval {R : Type*} [CommRing R] [Algebra ℚ R] (q : R) (N k : ℕ) (hk : 1 ≤ k)
    (hkN : k ≤ N) : virS_Phi q N k = Polynomial.aeval q (virS_phi k) := by
  rw [← virS_shell N k hk hkN, virS_Phi, virS_Phi, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_mul, map_intCast, virS_eBox, virS_eBox, virS_aux_bulk_e_aeval]

/-- `Q_Λ` commutes with a ring map of the coefficients (uniform profile). -/
private theorem virS_aux_bulk_Q_map {W : Type*} [DecidableEq W] {R R' : Type*} [CommRing R]
    [CommRing R'] (φ : R →+* R') (ω : Finset W → R) (ω' : Finset W → R')
    (hω : ∀ S, ω' S = φ (ω S)) (Λ : Finset W) (u : W → PowerSeries R) :
    PowerSeries.map φ (virS_Q ω Λ (virS_z (fun _ ↦ 1) u)) =
      virS_Q ω' Λ (virS_z (fun _ ↦ 1) fun i ↦ PowerSeries.map φ (u i)) := by
  simp [virS_Q, virS_z, map_sum, map_prod, hω]

/-- `R_i` commutes with a ring map of the coefficients (uniform profile). -/
private theorem virS_aux_bulk_Qd_map {W : Type*} [DecidableEq W] {R R' : Type*} [CommRing R]
    [CommRing R'] (φ : R →+* R') (ω : Finset W → R) (ω' : Finset W → R')
    (hω : ∀ S, ω' S = φ (ω S)) (Λ : Finset W) (u : W → PowerSeries R) (i : W) :
    PowerSeries.map φ (virS_Qd ω Λ (virS_z (fun _ ↦ 1) u) i) =
      virS_Qd ω' Λ (virS_z (fun _ ↦ 1) fun i ↦ PowerSeries.map φ (u i)) i := by
  simp [virS_Qd, virS_z, map_sum, map_prod, hω]

/-- `Q_Λ(ρ u)` has constant term `ω ∅`. -/
private theorem virS_aux_bulk_constantCoeff_Q {W : Type*} [DecidableEq W] {R : Type*}
    [CommRing R] (ω : Finset W → R) (Λ : Finset W) (u : W → PowerSeries R) :
    PowerSeries.constantCoeff (virS_Q ω Λ (virS_z (fun _ ↦ 1) u)) = ω ∅ := by
  simp only [virS_Q, map_sum, map_mul, map_prod]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S _ hS
    obtain ⟨j, hj⟩ := Finset.nonempty_of_ne_empty hS
    rw [Finset.prod_eq_zero hj (by simp [virS_z]), mul_zero]
  · simp

/-- **Integrality of the logarithm.** For `g ∈ ℤ[q]⟦ρ⟧` with `g(0) = 1`,
`n! [ρ^n] log g ∈ ℤ[q]` (from `quickLc_coeff_log_subst_map`). -/
private theorem virS_aux_bulk_log_int (g : PowerSeries ℤ[X])
    (hg : PowerSeries.constantCoeff g = 1) (n : ℕ) :
    (n.factorial : ℚ) • PowerSeries.coeff n (PowerSeries.logOf
      (PowerSeries.map (Polynomial.mapRingHom (Int.castRingHom ℚ)) g)) ∈
      (Polynomial.mapRingHom (Int.castRingHom ℚ)).range := by
  set ψ := Polynomial.mapRingHom (Int.castRingHom ℚ)
  have hg' : PowerSeries.constantCoeff (PowerSeries.map ψ g) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, hg, map_one]
  rcases n with _ | m
  · rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_logOf hg',
      smul_zero]
    exact zero_mem _
  · have hq : PowerSeries.constantCoeff (g - 1) = 0 := by rw [map_sub, hg, map_one, sub_self]
    have h := quickLc_coeff_log_subst_map ψ hq m
    rw [map_sub, map_one] at h
    rw [PowerSeries.logOf_eq]
    refine ⟨(m.factorial : ℤ[X]) * PowerSeries.coeff m (PowerSeries.derivative (R := ℤ[X])
      (g - 1) * PowerSeries.invOfUnit (1 + (g - 1)) 1), ?_⟩
    rw [map_mul, ← h, map_natCast, Nat.factorial_succ, Nat.cast_smul_eq_nsmul ℚ, nsmul_eq_mul]
    push_cast
    ring

/-- **L1.int, integrality (for the modular evaluation).** `k! e_k(Λ) ∈ ℤ[q]`, so the box rows
reduce modulo every prime `p > k` (the kernel works in `𝔽_p`, `p > 36`). -/
theorem virS_e_integral (Λ : Finset Site) (k : ℕ) :
    ∃ P : ℤ[X], (k.factorial : ℚ) • virS_e (p2J_lat 3) (X : ℚ[X]) Λ k =
      P.map (Int.castRingHom ℚ) := by
  set ψ := Polynomial.mapRingHom (Int.castRingHom ℚ) with hψ
  set ω' := virS_wt (p2J_lat 3) (X : ℤ[X])
  set ω := virS_wt (p2J_lat 3) (X : ℚ[X])
  have hω : ∀ S, ω S = ψ (ω' S) := fun S ↦ by simp [ω, ω', virS_wt, hψ]
  obtain ⟨u, ⟨hu0, hu1, hu⟩, -⟩ := virS_act_existsUnique ω' (virS_wt_empty _ _)
    (virS_wt_single _ _) (fun _ ↦ 1) Λ
  set u' : Site → PowerSeries ℚ[X] := fun i ↦ PowerSeries.map ψ (u i) with hu'
  have hact : virS_act ω (fun _ ↦ 1) Λ = u' := by
    refine virS_act_eq ω (virS_wt_empty _ _) (virS_wt_single _ _) _ Λ u' ⟨fun i ↦ ?_,
      fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [hu', ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, hu0, map_one]
    · simp only [hu']
      rw [hu1 i hi, map_one]
    · rw [hu', ← virS_aux_bulk_Q_map ψ ω' ω hω, ← virS_aux_bulk_Qd_map ψ ω' ω hω, ← map_mul,
        hu i hi]
  have hQ0 := virS_aux_bulk_constantCoeff_Q ω' Λ u
  rw [show ω' ∅ = 1 from virS_wt_empty _ _] at hQ0
  suffices h : (k.factorial : ℚ) • virS_e (p2J_lat 3) (X : ℚ[X]) Λ k ∈ ψ.range by
    obtain ⟨P, hP⟩ := h
    exact ⟨P, hP.symm⟩
  rw [virS_e, virS_Fg, virS_F, hact, virS_Fat, ← virS_aux_bulk_Q_map ψ ω' ω hω, map_sub,
    map_sum, smul_sub, Finset.smul_sum]
  refine sub_mem (sum_mem fun i _ ↦ ?_) (virS_aux_bulk_log_int _ hQ0 k)
  rcases k with _ | k
  · simp
  · rw [map_one, mul_one, PowerSeries.coeff_succ_X_mul, Nat.factorial_succ, Nat.cast_mul,
      mul_comm, ← smul_smul]
    obtain ⟨P, hP⟩ := virS_aux_bulk_log_int (u i) (hu0 i) k
    refine ⟨((k + 1 : ℕ) : ℤ[X]) * P, ?_⟩
    rw [map_mul, hP, map_natCast]
    simp only [hu', Nat.cast_smul_eq_nsmul, nsmul_eq_mul]
    ring

/-- The hand-off's inversion `H_m = (1/m) [ρ^{m-1}] exp(-m Σ_{k ≥ 2} k φ_k ρ^{k-1})`
(`ising34.common.lagrange_pressure`), for a sequence `φ` in a `ℚ`-algebra. -/
def virS_lag {R : Type*} [CommRing R] [Algebra ℚ R] (φ : ℕ → R) (m : ℕ) : R :=
  ((m : ℚ)⁻¹) • PowerSeries.coeff (m - 1) ((PowerSeries.exp R).subst
    (-(m : PowerSeries R) * PowerSeries.mk fun j ↦ if j = 0 then (0 : R) else
      ((j + 1 : ℕ) : R) * φ (j + 1)))

/-- `n + 1` is a unit in a `ℚ`-algebra. -/
private theorem virS_aux_bulk_isUnit_succ {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    IsUnit ((n : R) + 1) := by
  have h : ((n : R) + 1) = algebraMap ℚ R ((n : ℚ) + 1) := by simp
  rw [h]
  exact (IsUnit.mk0 _ (by positivity)).map _

/-- The derivative of an inverse: `ψ v = 1` gives `ψ' = -ψ² v'`. -/
private theorem virS_aux_bulk_deriv_inv {R : Type*} [CommRing R] {v ψ : PowerSeries R}
    (h : ψ * v = 1) :
    PowerSeries.derivative (R := R) ψ = -(ψ ^ 2 * PowerSeries.derivative (R := R) v) := by
  have h1 := congrArg (PowerSeries.derivative (R := R)) h
  rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
  linear_combination ψ * h1 - PowerSeries.derivative (R := R) ψ * h

/-- `[X^n] X f' = n [X^n] f`. -/
private theorem virS_aux_bulk_coeff_X_mul_deriv {R : Type*} [CommRing R] (f : PowerSeries R)
    (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative (R := R) f) =
      n * PowerSeries.coeff n f := by
  rcases n with _ | n
  · simp
  · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
    push_cast
    ring

/-- `[X^s] (ψ^s + X v' ψ^{s+1}) = δ_{s,0}` for `ψ v = 1`: the residue computation behind
Lagrange inversion. -/
private theorem virS_aux_bulk_coeff_core {R : Type*} [CommRing R] [Algebra ℚ R]
    {v ψ : PowerSeries R} (h : ψ * v = 1) (s : ℕ) :
    PowerSeries.coeff s (ψ ^ s + PowerSeries.X * PowerSeries.derivative (R := R) v *
      ψ ^ (s + 1)) = if s = 0 then 1 else 0 := by
  rcases s with _ | n
  · simp
  · rw [ite_eq_right (Nat.succ_ne_zero n), map_add, mul_assoc, PowerSeries.coeff_succ_X_mul]
    have hd : PowerSeries.derivative (R := R) (ψ ^ (n + 1)) =
        -((n : PowerSeries R) + 1) * (PowerSeries.derivative (R := R) v * ψ ^ (n + 2)) := by
      rw [Derivation.leibniz_pow, virS_aux_bulk_deriv_inv h]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring
    have h2 := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, ← map_natCast (PowerSeries.C (R := R)),
      ← map_one (PowerSeries.C (R := R)), ← map_add, ← map_neg, mul_comm (PowerSeries.C _),
      PowerSeries.coeff_mul_C] at h2
    refine (virS_aux_bulk_isUnit_succ (R := R) n).mul_left_cancel ?_
    linear_combination h2

/-- `[X^m] (X v)^k (X v)' ψ^{m+1} = δ_{k,m}` for `k ≤ m` and `ψ v = 1`. -/
private theorem virS_aux_bulk_coeff_pow_mul_deriv {R : Type*} [CommRing R] [Algebra ℚ R]
    {v ψ : PowerSeries R} (h : ψ * v = 1) {k m : ℕ} (hkm : k ≤ m) :
    PowerSeries.coeff m ((PowerSeries.X * v) ^ k *
      (PowerSeries.derivative (R := R) (PowerSeries.X * v) * ψ ^ (m + 1))) =
      if k = m then 1 else 0 := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkm
  have e : (PowerSeries.X * v) ^ k * (PowerSeries.derivative (R := R) (PowerSeries.X * v) *
      ψ ^ (k + s + 1)) = PowerSeries.X ^ k * (ψ ^ s + PowerSeries.X *
        PowerSeries.derivative (R := R) v * ψ ^ (s + 1)) := by
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul]
    have e2 : (PowerSeries.X * v) ^ k * (PowerSeries.X * PowerSeries.derivative (R := R) v +
        v * 1) * ψ ^ (k + s + 1) = PowerSeries.X ^ k * (ψ * v) ^ k *
          ((ψ * v) * ψ ^ s + PowerSeries.X * PowerSeries.derivative (R := R) v *
            ψ ^ (s + 1)) := by ring
    rw [← mul_assoc, e2, h]
    ring
  rw [e, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega), Nat.add_sub_cancel_left,
    virS_aux_bulk_coeff_core h s]
  simp

set_option linter.unusedVariables false in
/-- **L1.22a, Lagrange inversion.** If `ρ = Σ_m h_m (ρ v)^m` with `h_0 = 0`, `h_1 = 1`,
`v(0) = 1`, then `h_m = (1/m) [ρ^{m-1}] v^{-m}` for `m ≥ 1`. -/
theorem virS_lagrange_inversion {R : Type*} [CommRing R] [Algebra ℚ R] (h : ℕ → R)
    (h0 : h 0 = 0) (h1 : h 1 = 1) (v : PowerSeries R) (hv : PowerSeries.constantCoeff v = 1)
    (hrel : (PowerSeries.mk h).subst (PowerSeries.X * v) = PowerSeries.X) (m : ℕ)
    (hm : 1 ≤ m) :
    h m = ((m : ℚ)⁻¹) • PowerSeries.coeff (m - 1) (PowerSeries.invOfUnit v 1 ^ m) := by
  set ψ := PowerSeries.invOfUnit v 1
  have hψ : ψ * v = 1 := PowerSeries.invOfUnit_mul v 1 (by rw [hv, Units.val_one])
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hP : PowerSeries.constantCoeff (PowerSeries.X * v) = 0 := by simp
  have hL := virS_aux_bulk_coeff_subst_mul hP (PowerSeries.mk h)
    (PowerSeries.derivative (R := R) (PowerSeries.X * v) * ψ ^ (n + 1 + 1)) (n + 1)
  rw [hrel, Finset.sum_eq_single (n + 1)] at hL
  · rw [virS_aux_bulk_coeff_pow_mul_deriv hψ le_rfl, ite_eq_left rfl, mul_one,
      PowerSeries.coeff_mk, PowerSeries.coeff_succ_X_mul] at hL
    have e : PowerSeries.derivative (R := R) (PowerSeries.X * v) * ψ ^ (n + 1 + 1) =
        ψ ^ (n + 1) + PowerSeries.X * (PowerSeries.derivative (R := R) v * ψ ^ (n + 2)) := by
      rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul]
      linear_combination (ψ ^ (n + 1)) * hψ
    have hd : PowerSeries.X * PowerSeries.derivative (R := R) (ψ ^ (n + 1)) =
        -((n : PowerSeries R) + 1) *
          (PowerSeries.X * (PowerSeries.derivative (R := R) v * ψ ^ (n + 2))) := by
      rw [Derivation.leibniz_pow, virS_aux_bulk_deriv_inv hψ]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      push_cast
      ring
    have h3 := virS_aux_bulk_coeff_X_mul_deriv (ψ ^ (n + 1)) n
    rw [hd, ← map_natCast (PowerSeries.C (R := R)), ← map_one (PowerSeries.C (R := R)),
      ← map_add, ← map_neg, PowerSeries.coeff_C_mul] at h3
    rw [e, map_add] at hL
    have hm : ((n + 1 : ℕ) : R) * h (n + 1) = PowerSeries.coeff n (ψ ^ (n + 1)) := by
      rw [← hL]
      push_cast
      linear_combination -h3
    rw [Nat.add_sub_cancel, ← hm, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul,
      inv_mul_cancel₀ (by positivity), one_smul]
  · intro k hk hkm
    rw [virS_aux_bulk_coeff_pow_mul_deriv hψ (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)),
      ite_eq_right hkm, mul_zero]
  · intro hk
    exact absurd (Finset.self_mem_range_succ _) hk

/-- The logarithmic derivative: `(log f)' f = f'` for `f` with constant term one. -/
private theorem virS_aux_bulk_logOf_deriv {A : Type*} [CommRing A] [Algebra ℚ A]
    {f : PowerSeries A} (hf : PowerSeries.constantCoeff f = 1) :
    PowerSeries.derivative (R := A) (PowerSeries.logOf f) * f =
      PowerSeries.derivative (R := A) f := by
  have h0 : PowerSeries.constantCoeff (f - 1) = 0 := by rw [map_sub, hf, map_one, sub_self]
  have h := quickLc_derivative_log_subst_mul h0
  rwa [add_sub_cancel, map_sub, PowerSeries.derivative_one, sub_zero] at h

/-- `exp(-c log v) v^c = 1` for `v(0) = 1`. -/
private theorem virS_aux_bulk_exp_neg_log {A : Type*} [CommRing A] [Algebra ℚ A]
    {v : PowerSeries A} (hv : PowerSeries.constantCoeff v = 1) (c : ℕ) :
    (PowerSeries.exp A).subst (-(c : PowerSeries A) * PowerSeries.logOf v) * v ^ c = 1 := by
  have hud : HasUniqueDiv A := .of_module_rat A
  have e : -(c : PowerSeries A) * PowerSeries.logOf v = -(c • PowerSeries.logOf v) := by
    rw [nsmul_eq_mul]
    ring
  rw [e]
  set g := -(c • PowerSeries.logOf v) with hg
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [hg, map_neg, map_nsmul, PowerSeries.constantCoeff_logOf hv, smul_zero, neg_zero]
  have hs : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero' hg0
  have hu : IsUnit v := PowerSeries.isUnit_iff_constantCoeff.2 (by rw [hv]; exact isUnit_one)
  have hdl := virS_aux_bulk_logOf_deriv hv
  have hdE : PowerSeries.derivative (R := A) ((PowerSeries.exp A).subst g) =
      (PowerSeries.exp A).subst g * PowerSeries.derivative (R := A) g := by
    rw [PowerSeries.derivative_subst hs, PowerSeries.derivative_exp]
  have hpow : (c • v ^ (c - 1)) * v = c • v ^ c := by
    rcases c with _ | k
    · simp
    · rw [smul_mul_assoc, Nat.add_sub_cancel, ← pow_succ]
  refine PowerSeries.derivative.ext (hu.mul_left_injective ?_) ?_
  · simp only
    rw [Derivation.leibniz, Derivation.leibniz_pow, hdE, Derivation.map_one_eq_zero, zero_mul,
      hg, map_neg, map_nsmul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    linear_combination (PowerSeries.exp A).subst g * PowerSeries.derivative (R := A) v * hpow -
      (PowerSeries.exp A).subst g * v ^ c * (c • hdl)
  · have h0 : PowerSeries.constantCoeff ((PowerSeries.exp A).subst g) =
        PowerSeries.constantCoeff (PowerSeries.exp A) :=
      PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := A) hg0 _
    rw [map_mul, map_pow, hv, one_pow, mul_one, map_one, h0, PowerSeries.constantCoeff_exp]

/-- **L1.22, the hand-off's Lagrange step is exact in the bulk.**
`H_m = (1/m) [ρ^{m-1}] exp(-m Σ_{k ≥ 2} k φ_k ρ^{k-1})` for `m ≥ 1`. -/
theorem virS_lagrange (m : ℕ) (hm : 1 ≤ m) :
    (virS_Hq m).map (Int.castRingHom ℚ) = virS_lag virS_phi m := by
  obtain ⟨hv0, hrel⟩ : virS_IsBulkAct virS_bulkAct :=
    Classical.epsilon_spec virS_bulkAct_existsUnique.exists
  have hh := virS_lagrange_inversion
    (fun m ↦ if m = 0 then 0 else (virS_Hq m).map (Int.castRingHom ℚ)) (by simp)
    (by simp [virS_Hq_one]) virS_bulkAct hv0 hrel m hm
  simp only [ite_eq_right (show m ≠ 0 by omega)] at hh
  rw [hh, virS_lag]
  congr 2
  have hL : (PowerSeries.mk fun j ↦ if j = 0 then (0 : ℚ[X]) else
      ((j + 1 : ℕ) : ℚ[X]) * virS_phi (j + 1)) = PowerSeries.logOf virS_bulkAct := by
    refine PowerSeries.ext fun j ↦ ?_
    rw [PowerSeries.coeff_mk]
    rcases j with _ | j
    · rw [ite_eq_left rfl, PowerSeries.coeff_zero_eq_constantCoeff_apply,
        PowerSeries.constantCoeff_logOf hv0]
    · rw [ite_eq_right (Nat.succ_ne_zero j), virS_phi, ite_eq_right (by omega),
        ite_eq_right (by omega), Nat.add_sub_cancel, ← nsmul_eq_mul,
        ← Nat.cast_smul_eq_nsmul ℚ, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
  have hψ : PowerSeries.invOfUnit virS_bulkAct 1 * virS_bulkAct = 1 :=
    PowerSeries.invOfUnit_mul _ 1 (by rw [hv0, Units.val_one])
  have hE := virS_aux_bulk_exp_neg_log hv0 m
  rw [hL]
  calc PowerSeries.invOfUnit virS_bulkAct 1 ^ m
      = PowerSeries.invOfUnit virS_bulkAct 1 ^ m * ((PowerSeries.exp ℚ[X]).subst
          (-(m : PowerSeries ℚ[X]) * PowerSeries.logOf virS_bulkAct) * virS_bulkAct ^ m) := by
        rw [hE, mul_one]
    _ = (PowerSeries.exp ℚ[X]).subst (-(m : PowerSeries ℚ[X]) * PowerSeries.logOf virS_bulkAct) *
          (PowerSeries.invOfUnit virS_bulkAct 1 * virS_bulkAct) ^ m := by ring
    _ = _ := by rw [hψ, one_pow, mul_one]

/-- The hand-off's inversion at order `m` only reads `φ_2, …, φ_m`. -/
private theorem virS_aux_bulk_lag_congr {R : Type*} [CommRing R] [Algebra ℚ R] (φ φ' : ℕ → R)
    (m : ℕ) (hm : 1 ≤ m) (h : ∀ k, 2 ≤ k → k ≤ m → φ k = φ' k) :
    virS_lag φ m = virS_lag φ' m := by
  rw [virS_lag, virS_lag]
  congr 1
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  have hc : ∀ ψ : ℕ → R, PowerSeries.constantCoeff (-((n + 1 : ℕ) : PowerSeries R) *
      PowerSeries.mk fun j ↦ if j = 0 then (0 : R) else ((j + 1 : ℕ) : R) * ψ (j + 1)) = 0 := by
    intro ψ
    rw [map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply (φ := PowerSeries.mk _),
      PowerSeries.coeff_mk, ite_eq_left rfl, mul_zero]
  refine virS_aux_bulk_coeff_subst_congr _ (hc φ) (hc φ') n ?_
  rw [← mul_sub]
  refine dvd_mul_of_dvd_right (PowerSeries.X_pow_dvd_iff.2 fun j hj ↦ ?_) _
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
  split_ifs with h0
  · exact sub_self _
  · rw [h (j + 1) (by omega) (by omega), sub_self]

/-- **L1 END TO END (certifies `assemble.field_pressures` + `lagrange_pressure`).** For
`1 ≤ m ≤ N`, the Lagrange inversion of the shell sums `Φ_2^N, …, Φ_N^N` (entries above `N`
set to zero, as in the kernel's energy array) is `H_m(q) = -q^{3m} G_m(1/q)`. -/
theorem virS_shell_H (N m : ℕ) (hm : 1 ≤ m) (hmN : m ≤ N) :
    (virS_Hq m).map (Int.castRingHom ℚ) =
      virS_lag (fun k ↦ if k ≤ N then virS_Phi (X : ℚ[X]) N k else 0) m := by
  rw [virS_lagrange m hm]
  refine virS_aux_bulk_lag_congr _ _ m hm fun k hk2 hkm ↦ ?_
  rw [ite_eq_left (by omega), virS_shell N k (by omega) (by omega)]

end bulk

end

end Ising3D
