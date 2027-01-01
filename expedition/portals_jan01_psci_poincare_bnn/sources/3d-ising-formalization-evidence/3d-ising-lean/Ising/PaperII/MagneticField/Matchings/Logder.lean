import Ising.PaperII.MagneticField.Matchings.NewtonMod
import Ising.PaperII.Cubic.FiniteGraphs.Formal

/-!
# Stage ExAL (2-adic correction): the logarithmic derivative modulo `2^p`

The second half of the subsection "Finite-precision correction of the magnetic multiplicity" of
`cubic_ising_onsager.tex` (tex l.4055-4060, equation `field:logder-correction`; inventory J122).
All statements are in `R_p⟦v, q⟧ = MvPowerSeries (Fin 2) (ZMod (2 ^ p))`; `P_L = exAL_Pp p L`,
`A_L = exAL_Ap p L`, `𝓔_{p,L} = exAL_E p L = P_L / Pf A_L - 1`, and `𝒟 = exAL_euler i` is
`v ∂_v` (`i = 0`) or `q ∂_q` (`i = 1`).

* `exAL_ld_ratio`: `P_L / Pf A_L` is the corrected sum over the corrections of weight `< p`;
* `exAL_ld_E_eq`, `exAL_ld_E_two`, `exAL_ld_E_pow`: `𝓔_{p,L}` is the sum over the nonempty
  corrections, `𝓔_{p,L} ∈ 2 R_p⟦v, q⟧`, and `𝓔_{p,L}^p = 0`;
* `exAL_ld_inverse`, `exAL_ld_logder`: `1 / P_L = (1 / Pf A_L) ∑_{ℓ<p} (-𝓔_{p,L})^ℓ` and
  equation `field:logder-correction`;
* `exAL_ld_numerator`: `𝒟 P_L / Pf A_L` is the corrected sum with one distinguished edge;
* `exAL_ld_expand`, `exAL_ld_term_vanish`, `exAL_ld_truncate`: the expansion of the right-hand
  side into products of independent corrections, the vanishing of the terms of total weight
  `≥ p`, and the truncated expansion;
* `exAL_ld_slots`: a term of total weight `< p` has at most `2p - 1` required-edge slots,
  including the distinguished edge;
* `exAL_coeff_euler`: `[x^e] (x_i ∂_{x_i} f) = e_i [x^e] f`;
* `exAL_euler_map`, `exAL_logder_map`: the quotient `𝒟 P_L / P_L` commutes with changes of the
  coefficient ring;
* `exAL_logderZ L i`: the integral series `𝒟 P_L / P_L ∈ ℤ⟦v, q⟧`; `exAL_logderZ_mod`: its
  reduction modulo `2^p` is the series of equation `field:logder-correction`;
  `exAL_logderZ_log`: over `ℚ` it is the Euler derivative `𝒟 log P_L` of the formal logarithm
  (the series whose normalised coefficients define the arrays `h_{i,k}`, `a_{m,k}`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-- For `p = 0` the ring `R_p⟦v, q⟧` is the zero ring. -/
theorem exAL_ld_subsingleton_zero :
    Subsingleton (MvPowerSeries (Fin 2) (ZMod (2 ^ 0))) := by
  have h := exAL_two_pow_eq_zero 0
  rw [pow_zero] at h
  exact subsingleton_of_zero_eq_one h.symm

variable {L : ℕ} [NeZero L]

/-! ### The ratio `P_L / Pf A_L` and `𝓔_{p,L}` -/

/-- `P_L / Pf A_L = ∑_{(U,D), ⌈|U|/2⌉ + |D| < p} α_{|U|} (-2)^{|D|} J_A(U ∪ E(D))` in
`R_p⟦v, q⟧` (`L ≥ 3`). -/
theorem exAL_ld_ratio (hL : 3 ≤ L) (p : ℕ) :
    exAL_Pp p L * Ring.inverse (cubAI_Pf (exAL_Ap p L)) =
      ∑ x ∈ exAL_corr p L, exAL_cterm p L ∅ x := by
  rw [exAL_nm_corrected hL p, exAL_nm_sum_corr, mul_comm, ← mul_assoc,
    Ring.inverse_mul_cancel _ (exAL_Ap_isUnit p L), one_mul]

/-- The corrections of weight `< p` are the empty correction (if `p ≥ 1`) and the nonempty
corrections of weight `< p`. -/
theorem exAL_ld_mem_corrPos {p : ℕ} {x : exAL_Corr L} :
    x ∈ exAL_corrPos p L ↔ x ∈ exAL_corr p L ∧ x ≠ (∅, ∅) := by
  unfold exAL_corrPos exAL_corr
  rw [mem_filter, mem_filter, Ne, ← exAL_wt_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h3⟩, by omega⟩
  · rintro ⟨⟨h1, h3⟩, h2⟩
    exact ⟨h1, by omega, h3⟩

/-- **`𝓔_{p,L}` as a corrected sum** (tex l.4055; `L ≥ 3`): `𝓔_{p,L} = P_L / Pf A_L - 1` is the
sum of the terms of the corrections `(U, D) ≠ (∅, ∅)` with `⌈|U|/2⌉ + |D| ≤ p - 1`; the empty
correction contributes `1`. -/
theorem exAL_ld_E_eq (hL : 3 ≤ L) (p : ℕ) :
    exAL_E p L = ∑ x ∈ exAL_corrPos p L, exAL_cterm p L ∅ x := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have := exAL_ld_subsingleton_zero
    exact Subsingleton.elim _ _
  unfold exAL_E
  rw [exAL_ld_ratio hL p]
  have h0 : ((∅, ∅) : exAL_Corr L) ∈ exAL_corr p L := by
    unfold exAL_corr exAL_corrAll
    rw [mem_filter, mem_product, mem_powerset, mem_powerset]
    exact ⟨⟨empty_subset _, empty_subset _⟩, by
      rw [(exAL_wt_eq_zero_iff _).mpr rfl]
      exact hp⟩
  have h1 : exAL_corrPos p L = (exAL_corr p L).erase (∅, ∅) := by
    ext x
    rw [exAL_ld_mem_corrPos, mem_erase, and_comm]
  rw [h1, ← add_sum_erase _ _ h0, exAL_cterm_empty_empty, add_sub_cancel_left]

/-- Every term of a nonempty correction has an even coefficient (tex l.4055): the term of a
correction of weight `≥ 1` is divisible by `2`. -/
theorem exAL_ld_two_dvd_cterm (p : ℕ) (F₀ : Finset (Sym2 (exAL_Vtx L))) {x : exAL_Corr L}
    (hx : 1 ≤ exAL_wt x) :
    (2 : MvPowerSeries (Fin 2) (ZMod (2 ^ p))) ∣ exAL_cterm p L F₀ x := by
  unfold exAL_cterm
  exact Dvd.dvd.mul_right (dvd_trans (dvd_pow_self 2 (by omega)) (exAL_coef_dvd p x)) _

/-- **`𝓔_{p,L} ∈ 2 R_p⟦v, q⟧`** (tex l.4055; `L ≥ 3`). -/
theorem exAL_ld_E_two (hL : 3 ≤ L) (p : ℕ) :
    ∃ c : MvPowerSeries (Fin 2) (ZMod (2 ^ p)), exAL_E p L = 2 * c := by
  rw [exAL_ld_E_eq hL p]
  refine dvd_sum fun x hx ↦ exAL_ld_two_dvd_cterm p ∅ ?_
  unfold exAL_corrPos at hx
  exact (mem_filter.mp hx).2.1

/-- `𝓔_{p,L}^p = 0` in `R_p⟦v, q⟧` (`L ≥ 3`). -/
theorem exAL_ld_E_pow (hL : 3 ≤ L) (p : ℕ) : exAL_E p L ^ p = 0 := by
  obtain ⟨c, hc⟩ := exAL_ld_E_two hL p
  rw [hc, mul_pow, exAL_two_pow_eq_zero, zero_mul]

/-! ### Equation `field:logder-correction` -/

/-- `1 / P_L = (1 / Pf A_L) ∑_{ℓ=0}^{p-1} (-𝓔_{p,L})^ℓ` in `R_p⟦v, q⟧` (`L ≥ 3`). -/
theorem exAL_ld_inverse (hL : 3 ≤ L) (p : ℕ) :
    Ring.inverse (exAL_Pp p L) =
      Ring.inverse (cubAI_Pf (exAL_Ap p L)) * ∑ ℓ ∈ range p, (-exAL_E p L) ^ ℓ := by
  apply cubAJ_inverse_eq_of_mul_eq_one
  have h1 : exAL_Pp p L * Ring.inverse (cubAI_Pf (exAL_Ap p L)) = 1 + exAL_E p L := by
    unfold exAL_E
    ring
  have h2 := mul_neg_geom_sum (-exAL_E p L) p
  rw [sub_neg_eq_add, neg_pow, exAL_ld_E_pow hL p, mul_zero, sub_zero] at h2
  rw [← mul_assoc, h1, h2]

/-- **Equation `field:logder-correction`** (tex l.4056-4059; `L ≥ 3`): in `R_p⟦v, q⟧`, for
`𝒟 = v ∂_v` (`i = 0`) or `𝒟 = q ∂_q` (`i = 1`),
`𝒟 P_L / P_L = (𝒟 P_L / Pf A_L) ∑_{ℓ=0}^{p-1} (-𝓔_{p,L})^ℓ`. -/
theorem exAL_ld_logder (hL : 3 ≤ L) (p : ℕ) (i : Fin 2) :
    exAL_euler i (exAL_Pp p L) * Ring.inverse (exAL_Pp p L) =
      exAL_euler i (exAL_Pp p L) * Ring.inverse (cubAI_Pf (exAL_Ap p L)) *
        ∑ ℓ ∈ range p, (-exAL_E p L) ^ ℓ := by
  rw [exAL_ld_inverse hL p, mul_assoc]

/-- **The numerator** (tex l.4060; `L ≥ 3`): `𝒟 P_L / Pf A_L` is the signed, corrected matching
sum with one distinguished edge `e₀` (physical for `v ∂_v`, field for `q ∂_q`) added to the
requirements, over the corrections of weight `< p`. -/
theorem exAL_ld_numerator (hL : 3 ≤ L) (p : ℕ) (i : Fin 2) :
    exAL_euler i (exAL_Pp p L) * Ring.inverse (cubAI_Pf (exAL_Ap p L)) =
      ∑ e₀ ∈ exAL_dslot L i, ∑ x ∈ exAL_corr p L, exAL_cterm p L {e₀} x := by
  rw [exAL_nm_numerator hL p i, mul_comm, ← mul_assoc,
    Ring.inverse_mul_cancel _ (exAL_Ap_isUnit p L), one_mul]
  exact sum_congr rfl fun e₀ _ ↦ exAL_nm_sum_corr p L {e₀}

/-! ### Expansion into independent corrections -/

/-- **Expansion of equation `field:logder-correction`** (tex l.4060; `L ≥ 3`): the right-hand
side is the sum, over `ℓ < p`, a distinguished edge `e₀`, a correction `x₀` of weight `< p` and
nonempty corrections `xs 0, …, xs (ℓ-1)` of weight `< p`, of the products
`(-1)^ℓ (α (-2)^{·} J_A({e₀} ∪ U₀ ∪ E(D₀))) ∏_i (α (-2)^{·} J_A(U_i ∪ E(D_i)))`; the factors
have independent matching choices. -/
theorem exAL_ld_expand (hL : 3 ≤ L) (p : ℕ) (i : Fin 2) :
    exAL_euler i (exAL_Pp p L) * Ring.inverse (exAL_Pp p L) =
      ∑ ℓ ∈ range p, ∑ e₀ ∈ exAL_dslot L i, ∑ x₀ ∈ exAL_corr p L,
        ∑ xs ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ exAL_corrPos p L),
          exAL_logderTerm p L ℓ e₀ x₀ xs := by
  rw [exAL_ld_logder hL p i, exAL_ld_numerator hL p i, exAL_ld_E_eq hL p, mul_sum]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [neg_pow, sum_pow', sum_mul]
  refine sum_congr rfl fun e₀ _ ↦ ?_
  rw [sum_mul]
  refine sum_congr rfl fun x₀ _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun xs _ ↦ ?_
  unfold exAL_logderTerm
  ring

/-- **Vanishing of the terms of total weight `≥ p`** (tex l.4060, "summing valuations over its
factors"): a term whose corrections have total weight
`∑_i (⌈|U_i|/2⌉ + |D_i|) ≥ p` vanishes in `R_p⟦v, q⟧`. -/
theorem exAL_ld_term_vanish {p ℓ : ℕ} (e₀ : Sym2 (exAL_Vtx L)) (x₀ : exAL_Corr L)
    (xs : Fin ℓ → exAL_Corr L) (h : p ≤ exAL_wt x₀ + ∑ i, exAL_wt (xs i)) :
    exAL_logderTerm p L ℓ e₀ x₀ xs = 0 := by
  have h1 : (2 : MvPowerSeries (Fin 2) (ZMod (2 ^ p))) ^ exAL_wt x₀ ∣
      exAL_cterm p L {e₀} x₀ := Dvd.dvd.mul_right (exAL_coef_dvd p x₀) _
  have h2 : (2 : MvPowerSeries (Fin 2) (ZMod (2 ^ p))) ^ (∑ i, exAL_wt (xs i)) ∣
      ∏ i, exAL_cterm p L ∅ (xs i) := by
    rw [← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun i _ ↦ Dvd.dvd.mul_right (exAL_coef_dvd p (xs i)) _
  have h3 : (2 : MvPowerSeries (Fin 2) (ZMod (2 ^ p))) ^
      (exAL_wt x₀ + ∑ i, exAL_wt (xs i)) ∣ exAL_logderTerm p L ℓ e₀ x₀ xs := by
    unfold exAL_logderTerm
    rw [pow_add, mul_assoc]
    exact Dvd.dvd.mul_left (mul_dvd_mul h1 h2) _
  have h4 : (2 : MvPowerSeries (Fin 2) (ZMod (2 ^ p))) ^
      (exAL_wt x₀ + ∑ i, exAL_wt (xs i)) = 0 := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le h
    rw [he, pow_add, exAL_two_pow_eq_zero, zero_mul]
  rw [h4] at h3
  exact zero_dvd_iff.mp h3

/-- **Truncated expansion** (tex l.4060; `L ≥ 3`): in the expansion of equation
`field:logder-correction` only the terms of total weight `< p` remain. -/
theorem exAL_ld_truncate (hL : 3 ≤ L) (p : ℕ) (i : Fin 2) :
    exAL_euler i (exAL_Pp p L) * Ring.inverse (exAL_Pp p L) =
      ∑ ℓ ∈ range p, ∑ e₀ ∈ exAL_dslot L i, ∑ x₀ ∈ exAL_corr p L,
        ∑ xs ∈ (Fintype.piFinset (fun _ : Fin ℓ ↦ exAL_corrPos p L)).filter
            (fun xs ↦ exAL_wt x₀ + ∑ j, exAL_wt (xs j) < p),
          exAL_logderTerm p L ℓ e₀ x₀ xs := by
  rw [exAL_ld_expand hL p i]
  refine sum_congr rfl fun ℓ _ ↦ sum_congr rfl fun e₀ _ ↦ sum_congr rfl fun x₀ _ ↦ ?_
  refine (sum_filter_of_ne fun xs _ hxs ↦ ?_).symm
  by_contra h
  exact hxs (exAL_ld_term_vanish e₀ x₀ xs (not_lt.mp h))

/-- **At most `2p - 1` required-edge slots** (tex l.4060). For a term of total weight `< p`
(a distinguished edge `e₀`, a correction `x₀` and corrections `xs i` of the other factors), the
numbers of distinct required edges of the factors add up to at most `2p - 1`, including the
distinguished edge. -/
theorem exAL_ld_slots {p ℓ : ℕ} (e₀ : Sym2 (exAL_Vtx L)) {x₀ : exAL_Corr L}
    (hx₀ : x₀ ∈ exAL_corrAll L) {xs : Fin ℓ → exAL_Corr L} (hxs : ∀ j, xs j ∈ exAL_corrAll L)
    (h : exAL_wt x₀ + ∑ j, exAL_wt (xs j) < p) :
    ({e₀} ∪ exAL_req L x₀).card + ∑ j, (exAL_req L (xs j)).card ≤ 2 * p - 1 := by
  have h1 : ({e₀} ∪ exAL_req L x₀).card ≤ 1 + (exAL_req L x₀).card := by
    refine le_trans (card_union_le _ _) ?_
    rw [card_singleton]
  have h2 := exAL_nm_card_req_le hx₀
  have h3 : ∑ j, (exAL_req L (xs j)).card ≤ 2 * ∑ j, exAL_wt (xs j) := by
    rw [mul_sum]
    exact sum_le_sum fun j _ ↦ exAL_nm_card_req_le (hxs j)
  omega

/-! ### Coefficients and change of the coefficient ring -/

/-- The coefficients of an Euler derivative: `[x^e] (x_i ∂_{x_i} f) = e_i [x^e] f`; thus
`[v^m q^k] v ∂_v f = m [v^m q^k] f` and `[v^m q^k] q ∂_q f = k [v^m q^k] f`. -/
theorem exAL_coeff_euler {R : Type*} [CommRing R] (i : Fin 2) (f : MvPowerSeries (Fin 2) R)
    (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (exAL_euler i f) = (e i : R) * MvPowerSeries.coeff e f := by
  unfold exAL_euler
  rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
  split_ifs with h
  · have h1 : 1 ≤ e i := Finsupp.single_le_iff.mp h
    have h2 : (e - Finsupp.single i 1 : Fin 2 →₀ ℕ) i + 1 = e i := by
      rw [Finsupp.tsub_apply, Finsupp.single_eq_same]
      omega
    rw [one_mul, MvPowerSeries.coeff_pderiv, tsub_add_cancel_of_le h, mul_comm, ← h2]
    push_cast
    rfl
  · have h1 : e i = 0 := by
      by_contra h0
      exact h (Finsupp.single_le_iff.mpr (by omega))
    rw [h1, Nat.cast_zero, zero_mul]

/-- The Euler derivatives commute with the coefficient maps `R⟦v, q⟧ → S⟦v, q⟧`. -/
theorem exAL_euler_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (i : Fin 2)
    (g : MvPowerSeries (Fin 2) R) :
    exAL_euler i (MvPowerSeries.map f g) = MvPowerSeries.map f (exAL_euler i g) := by
  unfold exAL_euler
  rw [map_mul, MvPowerSeries.map_X]
  congr 1
  ext n
  simp only [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_map, map_mul, map_add,
    map_natCast, map_one]

/-- **The logarithmic derivative commutes with changes of the coefficient ring.** For a ring
homomorphism `f : R → S`, the coefficient map `R⟦v, q⟧ → S⟦v, q⟧` sends `𝒟 P_L / P_L` to
`𝒟 P_L / P_L`. With `R = ℤ` and `S = ZMod (2 ^ p)`: the series of equation
`field:logder-correction` is the reduction modulo `2^p` of the integral series
`𝒟 P_L / P_L ∈ ℤ⟦v, q⟧` (the Euler derivative of `log P_L`). -/
theorem exAL_logder_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (L : ℕ)
    [NeZero L] (i : Fin 2) :
    MvPowerSeries.map f
        (exAL_euler i (exAL_PL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
            (MvPowerSeries.X 1)) *
          Ring.inverse (exAL_PL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0)
            (MvPowerSeries.X 1))) =
      exAL_euler i (exAL_PL (MvPowerSeries (Fin 2) S) L (MvPowerSeries.X 0)
          (MvPowerSeries.X 1)) *
        Ring.inverse (exAL_PL (MvPowerSeries (Fin 2) S) L (MvPowerSeries.X 0)
          (MvPowerSeries.X 1)) := by
  rw [map_mul, cubAJ_map_inverse _ (exAL_PL_isUnit R L), ← exAL_euler_map, exAL_PL_map,
    MvPowerSeries.map_X, MvPowerSeries.map_X]

/-! ### The integral logarithmic derivative -/

/-- Over `R⟦v, q⟧` the torus polynomial `P_L`, read as a formal power series with coefficients
reduced to `R`, is `∑_A v^{|A|} q^{|∂A|/2}`. -/
theorem exAL_P_coe (R : Type*) [CommRing R] (L : ℕ) [NeZero L] :
    ((MvPolynomial.map (Int.castRingHom R) (exAL_P L) : MvPolynomial (Fin 2) R) :
        MvPowerSeries (Fin 2) R) =
      exAL_PL (MvPowerSeries (Fin 2) R) L (MvPowerSeries.X 0) (MvPowerSeries.X 1) := by
  have h := exAL_P_map ((MvPolynomial.coeToMvPowerSeries.ringHom).comp
    (MvPolynomial.map (Int.castRingHom R))) L
  simp only [RingHom.comp_apply, MvPolynomial.map_X] at h
  rw [← MvPolynomial.coe_X, ← MvPolynomial.coe_X]
  exact h

/-- The integral logarithmic derivative `𝒟 P_L / P_L ∈ ℤ⟦v, q⟧` of the torus polynomial, for the
Euler derivative `𝒟 = v ∂_v` (`i = 0`) or `𝒟 = q ∂_q` (`i = 1`); `P_L` has constant term `1`
and is a unit of `ℤ⟦v, q⟧`. -/
noncomputable def exAL_logderZ (L : ℕ) [NeZero L] (i : Fin 2) : MvPowerSeries (Fin 2) ℤ :=
  exAL_euler i (exAL_PL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1)) *
    Ring.inverse (exAL_PL (MvPowerSeries (Fin 2) ℤ) L (MvPowerSeries.X 0) (MvPowerSeries.X 1))

/-- **Reduction modulo `2^p`**: the left-hand side `𝒟 P_L / P_L` of equation
`field:logder-correction` in `R_p⟦v, q⟧` is the reduction modulo `2^p` of the integral series
`𝒟 P_L / P_L ∈ ℤ⟦v, q⟧`. -/
theorem exAL_logderZ_mod (p L : ℕ) [NeZero L] (i : Fin 2) :
    MvPowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) (exAL_logderZ L i) =
      exAL_euler i (exAL_Pp p L) * Ring.inverse (exAL_Pp p L) := by
  unfold exAL_logderZ
  rw [exAL_logder_map, exAL_Pp_eq]

/-- **The integral series is the Euler derivative of the logarithm**: over `ℚ`,
`𝒟 log P_L = 𝒟 P_L / P_L`, where `log P_L` is the formal logarithm
`(PowerSeries.log ℚ).subst (P_L - 1)` of the torus polynomial (the series whose normalised
coefficients converge to `Φ(v, q)`, equation `field:local-phi`). Hence every coefficient of
`𝒟 log P_L` is an integer, and its residue modulo `2^p` is the corresponding coefficient of
equation `field:logder-correction`. -/
theorem exAL_logderZ_log (L : ℕ) [NeZero L] (i : Fin 2) :
    exAL_euler i ((PowerSeries.log ℚ).subst
        (((MvPolynomial.map (Int.castRingHom ℚ) (exAL_P L) : MvPolynomial (Fin 2) ℚ) :
          MvPowerSeries (Fin 2) ℚ) - 1)) =
      MvPowerSeries.map (Int.castRingHom ℚ) (exAL_logderZ L i) := by
  have h0 := exAL_constantCoeff_PL ℚ L
  have hu : MvPowerSeries.constantCoeff (exAL_PL (MvPowerSeries (Fin 2) ℚ) L
      (MvPowerSeries.X 0) (MvPowerSeries.X 1)) = ((1 : ℚˣ) : ℚ) := by
    rw [h0, Units.val_one]
  have hinv : Ring.inverse (exAL_PL (MvPowerSeries (Fin 2) ℚ) L (MvPowerSeries.X 0)
      (MvPowerSeries.X 1)) = MvPowerSeries.invOfUnit (exAL_PL (MvPowerSeries (Fin 2) ℚ) L
        (MvPowerSeries.X 0) (MvPowerSeries.X 1)) 1 :=
    cubAJ_inverse_eq_of_mul_eq_one (MvPowerSeries.mul_invOfUnit _ 1 hu)
  unfold exAL_logderZ
  rw [exAL_logder_map, exAL_P_coe, hinv]
  unfold exAL_euler
  rw [cubAA_pderiv_log h0]
  ring

end Ising3D
