import Ising.PaperII.MagneticField.Matchings.NewtonCore

/-!
# Stage ExAL (2-adic correction): the corrected matching sum modulo `2^p`

The specialisation of `ExALNewtonCore` to the ring `R_p⟦v, q⟧ = MvPowerSeries (Fin 2)
(ZMod (2 ^ p))` and the Newton coefficients `α_j` of Lemma `field:newton`
(`cubic_ising_onsager.tex`, tex l.4033-4053; inventory J121).

* `exAL_alpha_zero`, `exAL_alpha_dvd`, `exAL_alpha_eq_zero`: `α_0 = 1`, `2^⌈j/2⌉ ∣ α_j`, and
  `α_j ≡ 0` modulo `2^p` for `⌈j/2⌉ ≥ p`;
* `exAL_nm_newton`: `d_k ∑_{j ≤ k} binom(k, j) α_j = 1` modulo `2^p` (the correction removes the
  multiplicity `d_k` exactly modulo `2^p`);
* `exAL_coef_eq_zero`, `exAL_coef_dvd`, `exAL_coef_empty`: the coefficient `α_{|U|} (-2)^{|D|}`
  of a correction is divisible by `2^{⌈|U|/2⌉ + |D|}`, vanishes if this weight is `≥ p`, and is
  `1` for the empty correction;
* `exAL_Ap_isUnit`, `exAL_Ap_mul_inv`, `exAL_Ap_inv_mul`: `Pf A_L` is a unit of `R_p⟦v, q⟧` and
  `A_L⁻¹` is a two-sided inverse; `exAL_Pp_isUnit`: `P_L` is a unit of `R_p⟦v, q⟧`;
* `exAL_nm_corrected`, `exAL_nm_sum_corr`: `P_L = Pf A_L · ∑_{U,D} α_{|U|} (-2)^{|D|}
  J_A(U ∪ E(D))` in `R_p⟦v, q⟧`, and the sum may be restricted to `⌈|U|/2⌉ + |D| ≤ p - 1`;
* `exAL_euler_PL_zero`, `exAL_euler_PL_one`: the Euler derivatives of `P_L`;
* `exAL_nm_numerator`: `𝒟 P_L = Pf A_L · ∑_{e₀} ∑_{U,D} α_{|U|} (-2)^{|D|}
  J_A({e₀} ∪ U ∪ E(D))`, the distinguished edge `e₀` running over the physical edges for
  `𝒟 = v ∂_v` and over the field edges for `𝒟 = q ∂_q`;
* `exAL_nm_card_req_le`: a correction requires at most `2 (⌈|U|/2⌉ + |D|)` edges.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The Newton coefficients modulo `2^p` -/

/-- `α_0 = f(0) = 1`. -/
theorem exAL_alpha_zero (p : ℕ) : exAL_alpha p 0 = 1 := by
  have hf0 : exAA_newtonF2 0 = 1 := by
    rw [exAA_newtonF2, exAA_dfact_zero, Nat.cast_one, Ring.inverse_one]
  unfold exAL_alpha exAA_newtonAlpha2
  rw [Function.iterate_zero, id_eq, hf0, map_one]

/-- `2^⌈j/2⌉ ∣ α_j` modulo `2^p` (Lemma `field:newton`). -/
theorem exAL_alpha_dvd (p j : ℕ) : (2 : ZMod (2 ^ p)) ^ ((j + 1) / 2) ∣ exAL_alpha p j := by
  obtain ⟨c, hc⟩ := exAA_newton_dvd j
  refine ⟨PadicInt.toZModPow p c, ?_⟩
  unfold exAL_alpha
  rw [hc, map_mul, map_pow, map_ofNat]

/-- `α_j ≡ 0` modulo `2^p` as soon as `⌈j/2⌉ ≥ p`, in particular for `j ≥ 2p - 1`: modulo `2^p`
only `j ≤ 2p - 2` are needed (Lemma `field:newton`). -/
theorem exAL_alpha_eq_zero {p j : ℕ} (h : p ≤ (j + 1) / 2) : exAL_alpha p j = 0 := by
  have h1 := exAA_newton_zmod_weight p j 0 (by omega)
  rwa [pow_zero, mul_one] at h1

/-- Newton's sum inverts the multiplicity modulo `2^p`: `d_k ∑_{j ≤ k} binom(k, j) α_j = 1` in
`ZMod (2 ^ p)`. -/
theorem exAL_nm_newton_zmod (p k : ℕ) :
    ((exAL_dfact k : ℕ) : ZMod (2 ^ p)) * exAL_newtonSum (exAL_alpha p) k = 1 := by
  have h := exAA_newton_zmod p k
  have e1 : exAL_newtonSum (exAL_alpha p) k =
      ∑ j ∈ range (max (k + 1) (2 * p - 1)), (k.choose j : ZMod (2 ^ p)) * exAL_alpha p j := by
    unfold exAL_newtonSum
    refine sum_subset (range_subset_range.mpr (le_max_left _ _)) fun j _ hj ↦ ?_
    rw [mem_range, not_lt] at hj
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  have e2 : ∑ j ∈ range (2 * p - 1), (k.choose j : ZMod (2 ^ p)) * exAL_alpha p j =
      ∑ j ∈ range (max (k + 1) (2 * p - 1)), (k.choose j : ZMod (2 ^ p)) * exAL_alpha p j := by
    refine sum_subset (range_subset_range.mpr (le_max_right _ _)) fun j _ hj ↦ ?_
    rw [mem_range, not_lt] at hj
    rw [exAL_alpha_eq_zero (by omega), mul_zero]
  rw [e1, ← e2]
  exact h

/-- Newton's sum inverts the multiplicity in `R_p⟦v, q⟧`:
`d_k ∑_{j ≤ k} binom(k, j) α_j = 1` (tex l.4053). -/
theorem exAL_nm_newton (p k : ℕ) :
    ((exAL_dfact k : ℕ) : MvPowerSeries (Fin 2) (ZMod (2 ^ p))) *
      exAL_newtonSum (fun j ↦ MvPowerSeries.C (exAL_alpha p j)) k = 1 := by
  have h := congrArg (MvPowerSeries.C (σ := Fin 2)) (exAL_nm_newton_zmod p k)
  rw [map_mul, map_natCast, map_one] at h
  rw [← h]
  congr 1
  unfold exAL_newtonSum
  rw [map_sum]
  exact sum_congr rfl fun j _ ↦ by rw [map_mul, map_natCast]

/-- `2^p = 0` in `R_p⟦v, q⟧`. -/
theorem exAL_two_pow_eq_zero (p : ℕ) : (2 : MvPowerSeries (Fin 2) (ZMod (2 ^ p))) ^ p = 0 := by
  have h := ZMod.natCast_self (2 ^ p)
  rw [Nat.cast_pow, Nat.cast_ofNat] at h
  have h2 := congrArg (MvPowerSeries.C (σ := Fin 2)) h
  rwa [map_pow, map_ofNat, map_zero] at h2

/-! ### The coefficients of the corrections -/

/-- **A nonzero contribution satisfies `⌈|U|/2⌉ + |D| ≤ p - 1`** (tex l.4053): the coefficient
`α_{|U|} (-2)^{|D|}` of a correction of weight `≥ p` vanishes in `R_p⟦v, q⟧`. -/
theorem exAL_coef_eq_zero {p L : ℕ} (x : exAL_Corr L) (h : p ≤ exAL_wt x) :
    exAL_coef p x = 0 := by
  unfold exAL_coef
  have h1 : ((-2 : MvPowerSeries (Fin 2) (ZMod (2 ^ p)))) ^ x.2.card =
      MvPowerSeries.C ((-2 : ZMod (2 ^ p)) ^ x.2.card) := by
    rw [map_pow, map_neg, map_ofNat]
  rw [h1, ← map_mul]
  unfold exAL_alpha
  rw [exAA_newton_zmod_weight p _ _ h, map_zero]

/-- The coefficient `α_{|U|} (-2)^{|D|}` of a correction is divisible by
`2^{⌈|U|/2⌉ + |D|}`. -/
theorem exAL_coef_dvd (p : ℕ) {L : ℕ} (x : exAL_Corr L) :
    (2 : MvPowerSeries (Fin 2) (ZMod (2 ^ p))) ^ exAL_wt x ∣ exAL_coef p x := by
  obtain ⟨c, hc⟩ := exAL_alpha_dvd p x.1.card
  refine ⟨MvPowerSeries.C c * (-1) ^ x.2.card, ?_⟩
  unfold exAL_coef exAL_wt
  rw [hc, map_mul, map_pow, map_ofNat, pow_add, neg_pow]
  ring

/-- The empty correction has coefficient `1`. -/
theorem exAL_coef_empty (p L : ℕ) : exAL_coef p ((∅, ∅) : exAL_Corr L) = 1 := by
  unfold exAL_coef
  simp only [card_empty, pow_zero, mul_one, exAL_alpha_zero, map_one]

/-- The weight of a correction vanishes exactly for the empty correction. -/
theorem exAL_wt_eq_zero_iff {L : ℕ} (x : exAL_Corr L) : exAL_wt x = 0 ↔ x = (∅, ∅) := by
  unfold exAL_wt
  constructor
  · intro h
    have h1 : x.1.card = 0 := by omega
    have h2 : x.2.card = 0 := by omega
    exact Prod.ext (card_eq_zero.mp h1) (card_eq_zero.mp h2)
  · rintro rfl
    simp

variable {L : ℕ} [NeZero L]

/-- **Number of required edges**: a correction `(U, D)` with `D` a set of sign marks requires
at most `2 (⌈|U|/2⌉ + |D|)` edges; in particular at most `2 (p - 1)` edges if its weight is
`≤ p - 1`. -/
theorem exAL_nm_card_req_le {x : exAL_Corr L} (hx : x ∈ exAL_corrAll L) :
    (exAL_req L x).card ≤ 2 * exAL_wt x := by
  have hD : x.2 ⊆ cubAJ_marks (exAL_edges L) (exAL_eps L) :=
    mem_powerset.mp (mem_product.mp hx).2
  have h1 := cubAJ_card_reqEdges_le hD
  have h2 : (exAL_req L x).card ≤ x.1.card + (cubAJ_reqEdges x.2).card := card_union_le _ _
  unfold exAL_wt
  omega

/-! ### Units of `R_p⟦v, q⟧` -/

/-- `Pf A_L` is a unit of `R_p⟦v, q⟧` (every `L ≥ 1`). -/
theorem exAL_Ap_isUnit (p L : ℕ) [NeZero L] : IsUnit (cubAI_Pf (exAL_Ap p L)) :=
  (exAL_AL_isUnit (ZMod (2 ^ p)) L).1

/-- `A_L A_L⁻¹ = 1` over `R_p⟦v, q⟧`. -/
theorem exAL_Ap_mul_inv (p L : ℕ) [NeZero L] : exAL_Ap p L * (exAL_Ap p L)⁻¹ = 1 :=
  (exAL_AL_isUnit (ZMod (2 ^ p)) L).2.2.1

/-- `A_L⁻¹ A_L = 1` over `R_p⟦v, q⟧`. -/
theorem exAL_Ap_inv_mul (p L : ℕ) [NeZero L] : (exAL_Ap p L)⁻¹ * exAL_Ap p L = 1 :=
  (exAL_AL_isUnit (ZMod (2 ^ p)) L).2.2.2

/-- `A_L` is skew-symmetric with zero diagonal over `R_p⟦v, q⟧`. -/
theorem exAL_Ap_isAlt (p L : ℕ) [NeZero L] : cubAI_IsAlt (exAL_Ap p L) :=
  exAL_AL_isAlt _ _ _

/-- The odd-vertex set of the empty set of torus edges is empty. -/
theorem exAL_odd_empty (L : ℕ) [NeZero L] : exAL_odd L ∅ = ∅ := by
  unfold exAL_odd
  simp

/-- Over a formal power series ring `R⟦v, q⟧` the torus polynomial `P_L(v, q)` has constant
term `1` (only the empty set of edges contributes). -/
theorem exAL_constantCoeff_PL (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    MvPowerSeries.constantCoeff (exAL_PL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
      (MvPowerSeries.X 1)) = 1 := by
  unfold exAL_PL
  rw [map_sum, sum_eq_single ∅]
  · rw [card_empty, exAL_odd_empty, card_empty, pow_zero, pow_zero, mul_one, map_one]
  · intro A _ hA
    rw [map_mul, map_pow, MvPowerSeries.constantCoeff_X,
      zero_pow (fun h ↦ hA (card_eq_zero.mp h)), zero_mul]
  · intro h
    exact absurd (empty_mem_powerset _) h

/-- Over a formal power series ring `R⟦v, q⟧` the torus polynomial `P_L(v, q)` is a unit. -/
theorem exAL_PL_isUnit (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    IsUnit (exAL_PL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1)) := by
  rw [MvPowerSeries.isUnit_iff_constantCoeff, exAL_constantCoeff_PL]
  exact isUnit_one

/-- `P_L` is a unit of `R_p⟦v, q⟧`. -/
theorem exAL_Pp_isUnit (p L : ℕ) [NeZero L] : IsUnit (exAL_Pp p L) := by
  rw [exAL_Pp_eq]
  exact exAL_PL_isUnit _ L

/-! ### The corrected matching sum modulo `2^p` -/

/-- The term of a correction without additional requirement. -/
theorem exAL_cterm_empty (p L : ℕ) [NeZero L] (x : exAL_Corr L) :
    exAL_cterm p L ∅ x = exAL_coef p x * exAL_J (exAL_Ap p L) (exAL_req L x) := by
  unfold exAL_cterm
  rw [empty_union]

/-- The term of a correction of weight `≥ p` vanishes in `R_p⟦v, q⟧`. -/
theorem exAL_cterm_eq_zero {p : ℕ} (F₀ : Finset (Sym2 (exAL_Vtx L))) (x : exAL_Corr L)
    (h : p ≤ exAL_wt x) : exAL_cterm p L F₀ x = 0 := by
  unfold exAL_cterm
  rw [exAL_coef_eq_zero x h, zero_mul]

/-- The term of the empty correction is `J_A(∅) = 1`. -/
theorem exAL_cterm_empty_empty (p L : ℕ) [NeZero L] :
    exAL_cterm p L ∅ ((∅, ∅) : exAL_Corr L) = 1 := by
  have h : exAL_req L ((∅, ∅) : exAL_Corr L) = ∅ := by
    unfold exAL_req cubAJ_reqEdges
    simp
  rw [exAL_cterm_empty, exAL_coef_empty, h, exAL_J_empty, mul_one]

/-- Modulo `2^p` the sum over all corrections is the sum over the corrections `(U, D)` with
`⌈|U|/2⌉ + |D| ≤ p - 1`. -/
theorem exAL_nm_sum_corr (p L : ℕ) [NeZero L] (F₀ : Finset (Sym2 (exAL_Vtx L))) :
    ∑ x ∈ exAL_corrAll L, exAL_cterm p L F₀ x = ∑ x ∈ exAL_corr p L, exAL_cterm p L F₀ x := by
  unfold exAL_corr
  refine (sum_filter_of_ne fun x _ hx ↦ ?_).symm
  by_contra h
  exact hx (exAL_cterm_eq_zero F₀ x (not_lt.mp h))

/-- **The Newton-corrected matching sum modulo `2^p`** (tex l.4053; `L ≥ 3`): in `R_p⟦v, q⟧`,
`P_L = Pf A_L · ∑_{U, D} α_{|U|} (-2)^{|D|} J_A(U ∪ E(D))`, the sum running over all sets `U`
of field edges and all sets `D` of sign marks. -/
theorem exAL_nm_corrected (hL : 3 ≤ L) (p : ℕ) :
    exAL_Pp p L = cubAI_Pf (exAL_Ap p L) * ∑ x ∈ exAL_corrAll L, exAL_cterm p L ∅ x := by
  have key := exAL_nc_corrected hL (MvPowerSeries (Fin 2) (ZMod (2 ^ p))) (MvPowerSeries.X 0)
    (MvPowerSeries.X 1) (fun j ↦ MvPowerSeries.C (exAL_alpha p j)) (exAL_nm_newton p)
    (exAL_AL_isUnit (ZMod (2 ^ p)) L).1
  rw [exAL_Pp_eq, key]
  refine congrArg _ (sum_congr rfl fun x _ ↦ ?_)
  rw [exAL_cterm_empty]
  rfl

/-! ### Euler derivatives of the torus polynomial -/

/-- The Euler derivative `x_i ∂_{x_i}` is additive on finite sums. -/
theorem exAL_euler_sum {R : Type*} [CommRing R] (i : Fin 2) {ι : Type*} (s : Finset ι)
    (f : ι → MvPowerSeries (Fin 2) R) :
    exAL_euler i (∑ j ∈ s, f j) = ∑ j ∈ s, exAL_euler i (f j) := by
  unfold exAL_euler
  rw [map_sum, mul_sum]

/-- `v ∂_v (v^a q^b) = a v^a q^b`. -/
theorem exAL_euler_monomial_zero {R : Type*} [CommRing R] (a b : ℕ) :
    exAL_euler 0 ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b) =
      (a : MvPowerSeries (Fin 2) R) * (MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b) := by
  unfold exAL_euler
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
    MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0)]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, mul_one, zero_add, smul_zero]
  rcases a with _ | a
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- `q ∂_q (v^a q^b) = b v^a q^b`. -/
theorem exAL_euler_monomial_one {R : Type*} [CommRing R] (a b : ℕ) :
    exAL_euler 1 ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) R) ^ a * MvPowerSeries.X 1 ^ b) =
      (b : MvPowerSeries (Fin 2) R) * (MvPowerSeries.X 0 ^ a * MvPowerSeries.X 1 ^ b) := by
  unfold exAL_euler
  rw [Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow,
    MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne (by decide : (0 : Fin 2) ≠ 1)]
  simp only [smul_eq_mul, nsmul_eq_mul, mul_zero, mul_one, add_zero, smul_zero]
  rcases b with _ | b
  · simp
  · rw [Nat.add_sub_cancel, pow_succ]
    ring

/-- `v ∂_v P_L = ∑_A |A| v^{|A|} q^{|∂A|/2}` over `R⟦v, q⟧`. -/
theorem exAL_euler_PL_zero (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    exAL_euler 0 (exAL_PL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
        (MvPowerSeries.X 1)) =
      ∑ A ∈ (infraEdges L).powerset, (A.card : MvPowerSeries (Fin 2) R) *
        (MvPowerSeries.X 0 ^ A.card * MvPowerSeries.X 1 ^ ((exAL_odd L A).card / 2)) := by
  unfold exAL_PL
  rw [exAL_euler_sum]
  exact sum_congr rfl fun A _ ↦ exAL_euler_monomial_zero _ _

/-- `q ∂_q P_L = ∑_A (|∂A|/2) v^{|A|} q^{|∂A|/2}` over `R⟦v, q⟧`. -/
theorem exAL_euler_PL_one (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    exAL_euler 1 (exAL_PL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
        (MvPowerSeries.X 1)) =
      ∑ A ∈ (infraEdges L).powerset,
        (((exAL_odd L A).card / 2 : ℕ) : MvPowerSeries (Fin 2) R) *
          (MvPowerSeries.X 0 ^ A.card * MvPowerSeries.X 1 ^ ((exAL_odd L A).card / 2)) := by
  unfold exAL_PL
  rw [exAL_euler_sum]
  exact sum_congr rfl fun A _ ↦ exAL_euler_monomial_one _ _

/-- The edges distinguished by `v ∂_v` are the physical edges. -/
theorem exAL_dslot_zero (L : ℕ) [NeZero L] : exAL_dslot L 0 = exAL_physSet L := by
  unfold exAL_dslot
  simp only [↓reduceIte]

/-- The edges distinguished by `q ∂_q` are the field edges. -/
theorem exAL_dslot_one (L : ℕ) [NeZero L] : exAL_dslot L 1 = exAL_fieldSet L := by
  unfold exAL_dslot
  simp only [Fin.isValue, one_ne_zero, ↓reduceIte]

/-- **The numerator with one distinguished edge** (tex l.4060; `L ≥ 3`): in `R_p⟦v, q⟧`, for
the Euler derivative `𝒟 = v ∂_v` (`i = 0`) or `𝒟 = q ∂_q` (`i = 1`),
`𝒟 P_L = Pf A_L · ∑_{e₀} ∑_{U, D} α_{|U|} (-2)^{|D|} J_A({e₀} ∪ U ∪ E(D))`: one distinguished
physical, resp. field, edge `e₀` is added to the requirements of the corrected matching sum. -/
theorem exAL_nm_numerator (hL : 3 ≤ L) (p : ℕ) (i : Fin 2) :
    exAL_euler i (exAL_Pp p L) = cubAI_Pf (exAL_Ap p L) *
      ∑ e₀ ∈ exAL_dslot L i, ∑ x ∈ exAL_corrAll L, exAL_cterm p L {e₀} x := by
  rw [exAL_Pp_eq]
  revert i
  rw [Fin.forall_fin_two]
  constructor
  · have key := exAL_nc_corrected_phys hL (MvPowerSeries (Fin 2) (ZMod (2 ^ p)))
      (MvPowerSeries.X 0) (MvPowerSeries.X 1) (fun j ↦ MvPowerSeries.C (exAL_alpha p j))
      (exAL_nm_newton p) (exAL_AL_isUnit (ZMod (2 ^ p)) L).1
    rw [exAL_euler_PL_zero, key, exAL_dslot_zero]
    rfl
  · have key := exAL_nc_corrected_field hL (MvPowerSeries (Fin 2) (ZMod (2 ^ p)))
      (MvPowerSeries.X 0) (MvPowerSeries.X 1) (fun j ↦ MvPowerSeries.C (exAL_alpha p j))
      (exAL_nm_newton p) (exAL_AL_isUnit (ZMod (2 ^ p)) L).1
    rw [exAL_euler_PL_one, key, exAL_dslot_one]
    rfl

/-! ### Unfolded sums, size bounds and change of the coefficient ring -/

/-- A sum over all corrections is a double sum over the sets `U` of field edges and the sets
`D` of sign marks. -/
theorem exAL_sum_corrAll {M : Type*} [AddCommMonoid M] (L : ℕ) [NeZero L]
    (f : exAL_Corr L → M) :
    ∑ x ∈ exAL_corrAll L, f x =
      ∑ U ∈ (exAL_fieldSet L).powerset, ∑ D ∈ (exAL_marks L).powerset, f (U, D) := by
  unfold exAL_corrAll
  rw [sum_product]

/-- A sum over the corrections of weight `< p` is a double sum over the sets `U` of field edges
and the sets `D` of sign marks with `⌈|U|/2⌉ + |D| < p`. -/
theorem exAL_sum_corr {M : Type*} [AddCommMonoid M] (p L : ℕ) [NeZero L]
    (f : exAL_Corr L → M) :
    ∑ x ∈ exAL_corr p L, f x =
      ∑ U ∈ (exAL_fieldSet L).powerset,
        ∑ D ∈ (exAL_marks L).powerset.filter (fun D ↦ (U.card + 1) / 2 + D.card < p),
          f (U, D) := by
  unfold exAL_corr
  rw [sum_filter, exAL_sum_corrAll]
  refine sum_congr rfl fun U _ ↦ ?_
  rw [sum_filter]
  rfl

/-- **Size bounds** (tex l.4041, l.4053): a correction `(U, D)` with
`⌈|U|/2⌉ + |D| ≤ p - 1` selects at most `2 (p - 1)` field edges and at most `p - 1` marks, and
requires at most `2 (p - 1)` edges; the Pfaffian of its term has order at most `4 (p - 1)`. -/
theorem exAL_nm_bounds {p : ℕ} {x : exAL_Corr L} (hx : x ∈ exAL_corr p L) :
    x.1.card ≤ 2 * (p - 1) ∧ x.2.card ≤ p - 1 ∧ (exAL_req L x).card ≤ 2 * (p - 1) ∧
      2 * (exAL_req L x).card ≤ 4 * (p - 1) := by
  unfold exAL_corr at hx
  obtain ⟨hx1, hx2⟩ := mem_filter.mp hx
  have h1 := exAL_nm_card_req_le hx1
  unfold exAL_wt at hx2 h1
  omega

/-- **The inverse of `A_L` commutes with changes of the coefficient ring**: for a ring
homomorphism `f : R → S`, the inverse of `A_L` over `S⟦v, q⟧` is the image of its inverse over
`R⟦v, q⟧`. With `R = ℤ`, `S = ZMod (2 ^ p)`: the entries of `A_L⁻¹` modulo `2^p` are the
reductions of the integral ones. -/
theorem exAL_AL_inv_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (L : ℕ)
    [NeZero L] :
    (exAL_AL (MvPowerSeries (Fin 2) S) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹ =
      ((exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))⁻¹).map
        (MvPowerSeries.map f) := by
  have hd : IsUnit (exAL_AL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
      (MvPowerSeries.X 1)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (exAL_AL_isUnit R L).2.1
  rw [← cubAI_inv_map_of_isUnit (MvPowerSeries.map f) _ hd, exAL_AL_map,
    MvPowerSeries.map_X, MvPowerSeries.map_X]

end Ising3D
