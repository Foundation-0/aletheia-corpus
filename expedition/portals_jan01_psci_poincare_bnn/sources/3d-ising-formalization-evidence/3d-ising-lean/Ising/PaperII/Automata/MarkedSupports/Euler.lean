import Ising.PaperII.Automata.MarkedSupports.Marked

/-!
# Stage AJ: logarithmic differentiation modulo `2^p` (Prop. `mod:prop-euler`, tex l.2176-2234)

Let `W` be a matrix over `ℤ⟦z⟧` with `Haf W(0) = Pf A(0) = 1`, `A = cubAI_signMat W ε`, and
`A = A₀ + z A₁` with integer matrices `A₀`, `A₁`; `G = A⁻¹`, `R_p = ℤ/2^p`,
`B_p = ∑_{D ⊆ 𝓜, 1 ≤ |D| < p} (-2)^{|D|} J_A(D)` (`cubAJ_B`).

* `cubAJ_logDeriv_Pf`: `z (Pf A)' / Pf A = -∑_{{u,v} ∈ 𝓔, u<v} z (A₁)_{uv} G_{uv}` (exactly);
* `cubAJ_logDeriv_mul`: `z H'/H = z P'/P + z R'/R` for units `H`, `P`, `R = H/P`;
* `cubAJ_ratio_mod`: `Haf W / Pf A ≡ 1 + B_p (mod 2^p)`; `cubAJ_B_two_mul`: `B_p ∈ 2 ℤ⟦z⟧`;
* `cubAJ_inverse_one_add`: `(1 + b)^{-1} = ∑_{ℓ<p} (-b)^ℓ` when `b^p = 0`;
* `cubAJ_euler_formula`: eq. `mod:eq-euler` in `R_p⟦z⟧`;
* `cubAJ_euler_expand`, `cubAJ_euler_term_vanish`, `cubAJ_euler_truncate`: after expanding the
  products of the right-hand side into ordered products of mark sets `D₀, D₁, …, D_ℓ`, every
  term of total marked cardinality `|D₀| + ⋯ + |D_ℓ| ≥ p` vanishes in `R_p⟦z⟧`.
-/

set_option autoImplicit false

open Finset

namespace Ising3D

variable {V : Type*} [Fintype V] [LinearOrder V]

/-! ### Generic facts on power series and inverses -/

/-- Uniqueness of inverses: `x z = 1` implies `Ring.inverse x = z`. -/
theorem cubAJ_inverse_eq_of_mul_eq_one {S : Type*} [CommRing S] {x z : S} (h : x * z = 1) :
    Ring.inverse x = z := by
  have hx : IsUnit x := IsUnit.of_mul_eq_one z h
  have := (Ring.inverse_mul_eq_iff_eq_mul x 1 z hx).mpr h.symm
  rwa [mul_one] at this

/-- Ring homomorphisms commute with `Ring.inverse` on units. -/
theorem cubAJ_map_inverse {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T) {x : S}
    (hx : IsUnit x) : f (Ring.inverse x) = Ring.inverse (f x) := by
  symm
  apply cubAJ_inverse_eq_of_mul_eq_one
  rw [← map_mul, Ring.mul_inverse_cancel x hx, map_one]

/-- Formal differentiation commutes with the coefficient maps `S⟦z⟧ → T⟦z⟧`. -/
theorem cubAJ_derivative_map {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (g : PowerSeries S) :
    PowerSeries.derivative (PowerSeries.map f g) =
      PowerSeries.map f (PowerSeries.derivative g) := by
  ext n
  simp only [PowerSeries.coeff_derivative, PowerSeries.coeff_map, map_mul, map_add, map_natCast,
    map_one]

/-- **Logarithmic derivative of a product** (proof of Prop. `mod:prop-euler`, l.2220-2221): for
units `H`, `P` of `S⟦z⟧` and `R = H / P`, `z H'/H = z P'/P + z R'/R`. -/
theorem cubAJ_logDeriv_mul {S : Type*} [CommRing S] {H P : PowerSeries S} (hH : IsUnit H)
    (hP : IsUnit P) :
    PowerSeries.X * PowerSeries.derivative H * Ring.inverse H =
      PowerSeries.X * PowerSeries.derivative P * Ring.inverse P +
        PowerSeries.X * PowerSeries.derivative (H * Ring.inverse P) *
          Ring.inverse (H * Ring.inverse P) := by
  set Q := Ring.inverse P
  set iH := Ring.inverse H
  have hPQ : P * Q = 1 := Ring.mul_inverse_cancel P hP
  have hHiH : H * iH = 1 := Ring.mul_inverse_cancel H hH
  have hiR : Ring.inverse (H * Q) = P * iH :=
    cubAJ_inverse_eq_of_mul_eq_one (by linear_combination iH * H * hPQ + hHiH)
  have hD : P * PowerSeries.derivative Q + Q * PowerSeries.derivative P = 0 := by
    have h := congrArg PowerSeries.derivative hPQ
    rw [Derivation.leibniz, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h
    exact h
  rw [hiR, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  linear_combination (-PowerSeries.X * H * iH) * hD +
    (-PowerSeries.X * PowerSeries.derivative H * iH) * hPQ +
    (PowerSeries.X * PowerSeries.derivative P * Q) * hHiH

/-- `(1 + b)^{-1} = ∑_{ℓ<p} (-b)^ℓ` when `b^p = 0`. -/
theorem cubAJ_inverse_one_add {S : Type*} [CommRing S] {b : S} {p : ℕ} (hb : b ^ p = 0) :
    Ring.inverse (1 + b) = ∑ ℓ ∈ range p, (-b) ^ ℓ := by
  apply cubAJ_inverse_eq_of_mul_eq_one
  have h := mul_neg_geom_sum (-b) p
  rw [sub_neg_eq_add, neg_pow, hb, mul_zero, sub_zero] at h
  exact h

/-- In `(ℤ/2^p)⟦z⟧`, `2^p = 0`. -/
theorem cubAJ_two_pow_eq_zero (p : ℕ) : (2 : PowerSeries (ZMod (2 ^ p))) ^ p = 0 := by
  have h : (2 : PowerSeries (ZMod (2 ^ p))) ^ p = (-1) ^ p * (-2) ^ p := by
    rw [← mul_pow]
    norm_num
  rw [h, cubAJ_neg_two_pow_eq_zero le_rfl, mul_zero]

/-- Over the zero ring `ℤ/2^0`, any two power series are equal. -/
theorem cubAJ_eq_of_p_zero (f g : PowerSeries (ZMod (2 ^ 0))) : f = g := by
  have h1 : (1 : ZMod (2 ^ 0)) = 0 := by
    rw [← Nat.cast_one, show (1 : ℕ) = 2 ^ 0 from rfl, ZMod.natCast_self]
  have h2 : (0 : PowerSeries (ZMod (2 ^ 0))) = 1 := by
    rw [← map_one PowerSeries.C, h1, map_zero]
  have := subsingleton_of_zero_eq_one h2
  exact Subsingleton.elim f g

/-! ### The Pfaffian term -/

/-- Sums over pairs `u < v` are sums over the non-diagonal unordered pairs `{u, v}`. -/
theorem cubAJ_sum_lt_eq_sum_sym2 {M : Type*} [AddCommMonoid M] (f : V → V → M) :
    ∑ u, ∑ v ∈ univ.filter (fun v ↦ u < v), f u v =
      ∑ e ∈ univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag), f e.inf e.sup := by
  rw [sum_sigma']
  refine sum_bij' (fun p _ ↦ s(p.1, p.2)) (fun e _ ↦ ⟨e.inf, e.sup⟩) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    simp only [mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff]
    exact ne_of_lt hp
  · intro e he
    simp only [mem_filter, mem_univ, true_and] at he
    simp only [mem_sigma, mem_univ, mem_filter, true_and]
    exact cubAI_inf_lt_sup he
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    simp only [Sym2.inf_mk, Sym2.sup_mk, min_eq_left hp.le, max_eq_right hp.le]
  · intro e _
    exact cubAI_mk_inf_sup e
  · intro p hp
    simp only [mem_sigma, mem_univ, mem_filter, true_and] at hp
    simp only [Sym2.inf_mk, Sym2.sup_mk, min_eq_left hp.le, max_eq_right hp.le]

omit [Fintype V] in
/-- If `A = A₀ + z A₁` is the signed matrix of `W`, then `(A₁)_{uv} = 0` whenever `u < v` and
`w_{uv} = 0`. -/
theorem cubAJ_A1_eq_zero (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ)
    (A₀ A₁ : Matrix V V ℤ)
    (hA : ∀ u v, cubAI_signMat W ε u v =
      PowerSeries.C (A₀ u v) + PowerSeries.X * PowerSeries.C (A₁ u v))
    {u v : V} (huv : u < v) (hW : W u v = 0) : A₁ u v = 0 := by
  have h := congrArg (PowerSeries.coeff 1) (hA u v)
  rw [cubAI_signMat_of_lt W ε huv, hW, mul_zero, map_zero, map_add, PowerSeries.coeff_C,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff,
    PowerSeries.constantCoeff_C] at h
  simpa using h.symm

/-- **Logarithmic derivative of the Pfaffian** (proof of Prop. `mod:prop-euler`, l.2203-2208):
if `A = A₀ + z A₁` is the signed matrix of `W` over `ℤ⟦z⟧` and `G = A⁻¹` is a left inverse,
`z (Pf A)' / Pf A = -∑_{{u,v} ∈ 𝓔, u<v} z (A₁)_{uv} G_{uv}` (no division by two). -/
theorem cubAJ_logDeriv_Pf (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ)
    (A₀ A₁ : Matrix V V ℤ)
    (hA : ∀ u v, cubAI_signMat W ε u v =
      PowerSeries.C (A₀ u v) + PowerSeries.X * PowerSeries.C (A₁ u v))
    (hP : IsUnit (cubAI_Pf (cubAI_signMat W ε))) :
    PowerSeries.X * PowerSeries.derivative (cubAI_Pf (cubAI_signMat W ε)) *
        Ring.inverse (cubAI_Pf (cubAI_signMat W ε)) =
      -∑ e ∈ cubAI_graph W, PowerSeries.X * PowerSeries.C (A₁ e.inf e.sup) *
        (cubAI_signMat W ε)⁻¹ e.inf e.sup := by
  set A := cubAI_signMat W ε
  have hdet : IsUnit A.det := by
    rw [cubAI_det_eq_Pf_sq A (cubAI_signMat_isAlt W ε)]
    exact hP.pow 2
  have hd := cubAI_derivative_Pf A A⁻¹ (cubAI_signMat_isAlt W ε) (Matrix.nonsing_inv_mul A hdet)
  have hderA : ∀ u v, PowerSeries.derivative (A u v) = PowerSeries.C (A₁ u v) := by
    intro u v
    rw [hA u v, map_add, PowerSeries.derivative_C, zero_add, Derivation.leibniz,
      PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_zero,
      zero_add, mul_one]
  simp only [hderA] at hd
  rw [hd, cubAJ_sum_lt_eq_sum_sym2 (fun u v ↦ PowerSeries.C (A₁ u v) * A⁻¹ u v)]
  have hsub : ∑ e ∈ univ.filter (fun e : Sym2 V ↦ ¬ e.IsDiag),
      PowerSeries.C (A₁ e.inf e.sup) * A⁻¹ e.inf e.sup =
      ∑ e ∈ cubAI_graph W, PowerSeries.C (A₁ e.inf e.sup) * A⁻¹ e.inf e.sup := by
    classical
    symm
    refine sum_subset (fun e he ↦ ?_) (fun e he hne ↦ ?_)
    · unfold cubAI_graph at he
      simp only [mem_filter, mem_univ, true_and] at he ⊢
      exact he.1
    · simp only [mem_filter, mem_univ, true_and] at he
      have hW : W e.inf e.sup = 0 := by
        by_contra h
        apply hne
        unfold cubAI_graph
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨he, h⟩
      rw [cubAJ_A1_eq_zero W ε A₀ A₁ hA (cubAI_inf_lt_sup he) hW, map_zero, zero_mul]
  rw [hsub]
  have hinv : cubAI_Pf A * Ring.inverse (cubAI_Pf A) = 1 := Ring.mul_inverse_cancel _ hP
  calc _ = -(PowerSeries.X * ∑ e ∈ cubAI_graph W,
          PowerSeries.C (A₁ e.inf e.sup) * A⁻¹ e.inf e.sup) *
            (cubAI_Pf A * Ring.inverse (cubAI_Pf A)) := by ring
    _ = _ := by
        rw [hinv, mul_one, mul_sum]
        congr 1
        exact sum_congr rfl fun e _ ↦ by ring

/-! ### The ratio `Haf W / Pf A` modulo `2^p` -/

/-- `B_p ∈ 2 ℤ⟦z⟧` (every term has `|D| ≥ 1`). -/
theorem cubAJ_B_two_mul {R : Type*} [CommRing R] (W : Matrix V V R) (ε : V → V → ℤˣ) (p : ℕ) :
    cubAJ_B W ε p = 2 * ∑ D ∈ (cubAJ_markSet W ε).powerset.filter
      (fun D ↦ 1 ≤ D.card ∧ D.card < p),
        -((-2) ^ (D.card - 1) * cubAJ_J (cubAI_signMat W ε) D) := by
  unfold cubAJ_B
  rw [mul_sum]
  refine sum_congr rfl fun D hD ↦ ?_
  have h1 : 1 ≤ D.card := (mem_filter.mp hD).2.1
  rw [← Nat.sub_add_cancel h1, pow_succ, Nat.add_sub_cancel]
  ring

/-- **`Haf W / Pf A ≡ 1 + B_p (mod 2^p)`** (proof of Prop. `mod:prop-euler`, l.2214-2215). -/
theorem cubAJ_ratio_mod (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ)
    (h0 : PowerSeries.constantCoeff (cubAI_Pf (cubAI_signMat W ε)) = 1) (p : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (cubAI_Haf W * Ring.inverse (cubAI_Pf (cubAI_signMat W ε))) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) (1 + cubAJ_B W ε p) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · exact cubAJ_eq_of_p_zero _ _
  rw [cubAJ_marked_identity_mod W ε h0 p]
  congr 1
  rw [← sum_filter_add_sum_filter_not _ (fun D : Finset (Finset (Sym2 V)) ↦ D.card = 0),
    filter_filter, filter_filter]
  have h1 : (cubAJ_markSet W ε).powerset.filter (fun D ↦ D.card < p ∧ D.card = 0) = {∅} := by
    ext D
    simp only [mem_filter, mem_powerset, mem_singleton, card_eq_zero]
    constructor
    · rintro ⟨-, -, rfl⟩
      rfl
    · rintro rfl
      exact ⟨empty_subset _, by simpa using hp, rfl⟩
  have h2 : (cubAJ_markSet W ε).powerset.filter (fun D ↦ D.card < p ∧ ¬ D.card = 0) =
      (cubAJ_markSet W ε).powerset.filter (fun D ↦ 1 ≤ D.card ∧ D.card < p) := by
    refine filter_congr fun D _ ↦ ?_
    omega
  rw [h1, h2, sum_singleton, card_empty, pow_zero, one_mul, cubAJ_J_empty]
  rfl

/-! ### Prop. `mod:prop-euler` -/

/-- **Prop. `mod:prop-euler`, eq. `mod:eq-euler`**: if `Haf W(0) = Pf A(0) = 1` and
`A = A₀ + z A₁`, then in `R_p⟦z⟧`
`z (Haf W)'/Haf W = -∑_{{u,v} ∈ 𝓔, u<v} z (A₁)_{uv} G_{uv} + (z B_p') ∑_{ℓ=0}^{p-1} (-B_p)^ℓ`.
Both sides are integral series, compared after reduction modulo `2^p`. -/
theorem cubAJ_euler_formula (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ)
    (A₀ A₁ : Matrix V V ℤ)
    (hA : ∀ u v, cubAI_signMat W ε u v =
      PowerSeries.C (A₀ u v) + PowerSeries.X * PowerSeries.C (A₁ u v))
    (hH : PowerSeries.constantCoeff (cubAI_Haf W) = 1)
    (h0 : PowerSeries.constantCoeff (cubAI_Pf (cubAI_signMat W ε)) = 1) (p : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (PowerSeries.X * PowerSeries.derivative (cubAI_Haf W) * Ring.inverse (cubAI_Haf W)) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (-(∑ e ∈ cubAI_graph W, PowerSeries.X * PowerSeries.C (A₁ e.inf e.sup) *
            (cubAI_signMat W ε)⁻¹ e.inf e.sup) +
          PowerSeries.X * PowerSeries.derivative (cubAJ_B W ε p) *
            ∑ ℓ ∈ range p, (-cubAJ_B W ε p) ^ ℓ) := by
  set φ := PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
  set P := cubAI_Pf (cubAI_signMat W ε)
  set H := cubAI_Haf W
  have hHu : IsUnit H := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hH]; exact isUnit_one)
  have hPu : IsUnit P := cubAJ_isUnit_Pf _ h0
  have hRu : IsUnit (H * Ring.inverse P) := hHu.mul (isUnit_ringInverse.mpr hPu)
  rw [cubAJ_logDeriv_mul hHu hPu, cubAJ_logDeriv_Pf W ε A₀ A₁ hA hPu, map_add, map_add]
  congr 1
  -- the ratio term
  have hR : φ (H * Ring.inverse P) = 1 + φ (cubAJ_B W ε p) := by
    rw [cubAJ_ratio_mod W ε h0 p, map_add, map_one]
  have hBp : (φ (cubAJ_B W ε p)) ^ p = 0 := by
    rw [cubAJ_B_two_mul, map_mul, mul_pow, map_ofNat, cubAJ_two_pow_eq_zero, zero_mul]
  have hL : φ (PowerSeries.X * PowerSeries.derivative (H * Ring.inverse P) *
      Ring.inverse (H * Ring.inverse P)) =
      PowerSeries.X * PowerSeries.derivative (φ (cubAJ_B W ε p)) *
        ∑ ℓ ∈ range p, (-φ (cubAJ_B W ε p)) ^ ℓ := by
    rw [map_mul φ, map_mul φ, PowerSeries.map_X, ← cubAJ_derivative_map,
      cubAJ_map_inverse φ hRu, hR, map_add PowerSeries.derivative,
      Derivation.map_one_eq_zero, zero_add, cubAJ_inverse_one_add hBp]
  have hRt : φ (PowerSeries.X * PowerSeries.derivative (cubAJ_B W ε p) *
      ∑ ℓ ∈ range p, (-cubAJ_B W ε p) ^ ℓ) =
      PowerSeries.X * PowerSeries.derivative (φ (cubAJ_B W ε p)) *
        ∑ ℓ ∈ range p, (-φ (cubAJ_B W ε p)) ^ ℓ := by
    rw [map_mul φ, map_mul φ, PowerSeries.map_X, ← cubAJ_derivative_map, map_sum φ]
    simp only [map_pow, map_neg]
    rfl
  rw [hL, hRt]

/-- One term of the expanded right-hand side of eq. `mod:eq-euler`: for `ℓ ≥ 0` and mark sets
`D₀, D₁, …, D_ℓ` (`Ds i = D_{i+1}`), the term
`(-1)^ℓ (-2)^{|D₀| + ⋯ + |D_ℓ|} z J_A(D₀)' ∏_{i ≥ 1} J_A(D_i)` of `(z B_p') (-B_p)^ℓ`. -/
noncomputable def cubAJ_eulerTerm (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ) (ℓ : ℕ)
    (D₀ : Finset (Finset (Sym2 V))) (Ds : Fin ℓ → Finset (Finset (Sym2 V))) :
    PowerSeries ℤ :=
  (-1) ^ ℓ * (-2) ^ (D₀.card + ∑ i, (Ds i).card) *
    (PowerSeries.X * PowerSeries.derivative (cubAJ_J (cubAI_signMat W ε) D₀)) *
      ∏ i, cubAJ_J (cubAI_signMat W ε) (Ds i)

/-- The derivative of `(-2)^n f` is `(-2)^n f'`. -/
theorem cubAJ_derivative_neg_two_pow_mul (n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.derivative ((-2) ^ n * f) = (-2) ^ n * PowerSeries.derivative f := by
  have h : ((-2 : PowerSeries ℤ)) ^ n = algebraMap ℤ (PowerSeries ℤ) ((-2) ^ n) := by
    simp
  rw [Derivation.leibniz, h, Derivation.map_algebraMap, smul_zero, add_zero, smul_eq_mul]

/-- **Expansion of the right-hand side of eq. `mod:eq-euler`** into ordered products of mark
sets: `(z B_p') ∑_{ℓ<p} (-B_p)^ℓ = ∑_{ℓ<p} ∑_{D₀} ∑_{D₁, …, D_ℓ} (-1)^ℓ (-2)^{∑ |D_i|}
z J_A(D₀)' ∏_{i≥1} J_A(D_i)`, every `D_i` ranging over the mark sets with `1 ≤ |D_i| < p`. -/
theorem cubAJ_euler_expand (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ) (p : ℕ) :
    PowerSeries.X * PowerSeries.derivative (cubAJ_B W ε p) *
        ∑ ℓ ∈ range p, (-cubAJ_B W ε p) ^ ℓ =
      ∑ ℓ ∈ range p, ∑ D₀ ∈ (cubAJ_markSet W ε).powerset.filter
          (fun D ↦ 1 ≤ D.card ∧ D.card < p),
        ∑ Ds ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ (cubAJ_markSet W ε).powerset.filter
          (fun D ↦ 1 ≤ D.card ∧ D.card < p)), cubAJ_eulerTerm W ε ℓ D₀ Ds := by
  set S := (cubAJ_markSet W ε).powerset.filter (fun D ↦ 1 ≤ D.card ∧ D.card < p)
  set J := cubAJ_J (cubAI_signMat W ε)
  have hB : cubAJ_B W ε p = ∑ D ∈ S, (-2) ^ D.card * J D := rfl
  have hdB : PowerSeries.X * PowerSeries.derivative (cubAJ_B W ε p) =
      ∑ D₀ ∈ S, (-2) ^ D₀.card * (PowerSeries.X * PowerSeries.derivative (J D₀)) := by
    rw [hB, map_sum, mul_sum]
    refine sum_congr rfl fun D _ ↦ ?_
    rw [cubAJ_derivative_neg_two_pow_mul]
    ring
  have hpow : ∀ ℓ : ℕ, (-cubAJ_B W ε p) ^ ℓ = (-1) ^ ℓ *
      ∑ Ds ∈ Fintype.piFinset (fun _ : Fin ℓ ↦ S),
        (-2) ^ (∑ i, (Ds i).card) * ∏ i, J (Ds i) := by
    intro ℓ
    rw [neg_pow, hB, sum_pow']
    congr 1
    refine sum_congr rfl fun Ds _ ↦ ?_
    rw [prod_mul_distrib, prod_pow_eq_pow_sum]
  rw [mul_sum]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [hdB, hpow, sum_mul]
  refine sum_congr rfl fun D₀ _ ↦ ?_
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun Ds _ ↦ ?_
  unfold cubAJ_eulerTerm
  rw [pow_add]
  ring

/-- **Vanishing of the terms of total marked cardinality `≥ p`** (Prop. `mod:prop-euler`, last
assertion): such a term reduces to `0` in `R_p⟦z⟧`. -/
theorem cubAJ_euler_term_vanish (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ) {p ℓ : ℕ}
    (D₀ : Finset (Finset (Sym2 V))) (Ds : Fin ℓ → Finset (Finset (Sym2 V)))
    (h : p ≤ D₀.card + ∑ i, (Ds i).card) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) (cubAJ_eulerTerm W ε ℓ D₀ Ds) = 0 := by
  unfold cubAJ_eulerTerm
  rw [show ∀ a b c d : PowerSeries ℤ, a * b * c * d = b * (a * c * d) from
    fun a b c d ↦ by ring]
  exact cubAJ_map_neg_two_pow_mul h _

/-- **Truncated expansion**: in `R_p⟦z⟧`, `(z B_p') ∑_{ℓ<p} (-B_p)^ℓ` is the sum of the terms of
the expansion with total marked cardinality `|D₀| + ⋯ + |D_ℓ| < p`. -/
theorem cubAJ_euler_truncate (W : Matrix V V (PowerSeries ℤ)) (ε : V → V → ℤˣ) (p : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (PowerSeries.X * PowerSeries.derivative (cubAJ_B W ε p) *
          ∑ ℓ ∈ range p, (-cubAJ_B W ε p) ^ ℓ) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (∑ ℓ ∈ range p, ∑ D₀ ∈ (cubAJ_markSet W ε).powerset.filter
            (fun D ↦ 1 ≤ D.card ∧ D.card < p),
          ∑ Ds ∈ (Fintype.piFinset (fun _ : Fin ℓ ↦ (cubAJ_markSet W ε).powerset.filter
            (fun D ↦ 1 ≤ D.card ∧ D.card < p))).filter
              (fun Ds ↦ D₀.card + ∑ i, (Ds i).card < p),
            cubAJ_eulerTerm W ε ℓ D₀ Ds) := by
  rw [cubAJ_euler_expand, map_sum, map_sum]
  refine sum_congr rfl fun ℓ _ ↦ ?_
  rw [map_sum, map_sum]
  refine sum_congr rfl fun D₀ _ ↦ ?_
  rw [← sum_filter_add_sum_filter_not _ (fun Ds : Fin ℓ → Finset (Finset (Sym2 V)) ↦
    D₀.card + ∑ i, (Ds i).card < p), map_add, map_sum
    (PowerSeries.map _) _ ((Fintype.piFinset _).filter fun Ds ↦ ¬ _ < p),
    sum_eq_zero fun Ds hDs ↦ cubAJ_euler_term_vanish W ε D₀ Ds
      (not_lt.mp (mem_filter.mp hDs).2), add_zero]

end Ising3D
