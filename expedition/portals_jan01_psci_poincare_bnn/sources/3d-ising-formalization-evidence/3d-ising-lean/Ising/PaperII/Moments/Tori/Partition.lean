import Ising.PaperII.Moments.Tori.Definitions
import Ising.Shared.Lattice.Graphs.FiniteGraphIdentities
import Ising.Shared.Pressure.Anisotropic.Graph
import Ising.Shared.Pressure.ZeroField.Definitions

/-!
# Stage ExAH: the torus partition function in a field and the Lee–Yang property of `Q_L^mag`

Statements of tex 527-533 of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`:

* (ons:field-partition) the number of disagreeing bonds of a configuration with minus set `S` is
  `6|S| - 2e(S)` (`exAH_cut_card`), and `Z_{T_L}(K, h) = e^{(3K + h) N_L} Q_L^mag(y, t)` with
  `y = e^{-4K}`, `t = e^{-2h}` (`exAH_field_partition`);
* `Q_L^mag` is monic and reciprocal in `t`, with constant term one (`exAH_Q_monic`,
  `exAH_Q_reflect`, `exAH_Q_coeff_zero`);
* for `K ≥ 0` (that is `0 < y ≤ 1`) its zeros lie on the unit circle (`exAH_zeros_norm`): the
  Yang–Lee circle theorem, here from the library's Asano-contraction proof for set polynomials
  with cut weights (`anisoBS_setPoly_aeval_ne_zero`);
* bridges to the library objects for `L ≥ 3`: `exAH_QR_eq_graphPoly`, `exAH_Z_eq_quickSb`,
  `exAH_Z_zero_field`.
-/

open Polynomial
open scoped PowerSeries

set_option autoImplicit false

namespace Ising3D

noncomputable section

/-- A set `S` of torus sites spans at most `3|S|` bonds. -/
theorem exAH_torusBonds_card_le (L : ℕ) (S : Finset (InfraSite L)) :
    (exAH_torusBonds L S).card ≤ 3 * S.card := by
  rw [exAH_torusBonds]
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The torus `T_L` has `N_L = L³` sites. -/
theorem exAH_pt_card_site (L : ℕ) [NeZero L] : Fintype.card (InfraSite L) = L ^ 3 := by
  simp [ZMod.card]

/-- The bonds inside `S` are the pairs `(x, i)` with both `x` and `x + e_i` in `S`. -/
theorem exAH_pt_torusBonds_eq (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    exAH_torusBonds L S = (Finset.univ : Finset (InfraSite L × Fin 3)).filter
      fun b ↦ b.1 ∈ S ∧ b.1 + infraUnit L b.2 ∈ S := by
  ext b
  simp [exAH_torusBonds]

/-- The pairs `(x, i)` with `x ∈ S` number `3|S|`. -/
theorem exAH_pt_card_fst (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    ((Finset.univ : Finset (InfraSite L × Fin 3)).filter fun b ↦ b.1 ∈ S).card =
      3 * S.card := by
  have h : ((Finset.univ : Finset (InfraSite L × Fin 3)).filter fun b ↦ b.1 ∈ S) =
      S ×ˢ Finset.univ := by
    ext b
    simp
  rw [h, Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- The pairs `(x, i)` with `x + e_i ∈ S` number `3|S|`: for fixed `i` the translation
`x ↦ x + e_i` is a bijection of the torus. -/
theorem exAH_pt_card_snd (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
      fun b ↦ b.1 + infraUnit L b.2 ∈ S).card = 3 * S.card := by
  rw [← exAH_pt_card_fst L S]
  refine Finset.card_bij (fun b _ ↦ (b.1 + infraUnit L b.2, b.2)) (fun b hb ↦ ?_)
    (fun a _ b _ h ↦ ?_) fun b hb ↦ ?_
  · simpa using hb
  · have h2 : a.2 = b.2 := (Prod.ext_iff.1 h).2
    have h1 : a.1 + infraUnit L a.2 = b.1 + infraUnit L b.2 := (Prod.ext_iff.1 h).1
    rw [h2] at h1
    exact Prod.ext (add_right_cancel h1) h2
  · refine ⟨(b.1 - infraUnit L b.2, b.2), ?_, ?_⟩
    · simpa using hb
    · simp

/-- **(ons:field-partition), first claim.** On the torus the number of disagreeing bonds of the
configuration with minus set `S` is `6|S| - 2e(S)`: the bonds `(x, i)` with exactly one end in
`S`, together with twice the bonds inside `S`, number `6|S|`. -/
theorem exAH_cut_card (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
        fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card +
      2 * (exAH_torusBonds L S).card = 6 * S.card := by
  have h : 6 * S.card =
      ((Finset.univ : Finset (InfraSite L × Fin 3)).filter fun b ↦ b.1 ∈ S).card +
      ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
        fun b ↦ b.1 + infraUnit L b.2 ∈ S).card := by
    rw [exAH_pt_card_fst, exAH_pt_card_snd]
    ring
  rw [h, exAH_pt_torusBonds_eq]
  simp only [Finset.card_filter]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h1 : b.1 ∈ S <;> by_cases h2 : b.1 + infraUnit L b.2 ∈ S <;> simp [h1, h2]

/-- The real polynomial `Q_L^mag(e^{-4K}, t)` is the generating polynomial of the set weight
`W(S) = y^{3|S| - e(S)}`, `y = e^{-4K}`, on the subsets of the torus. -/
theorem exAH_pt_QR_eq_setPoly (L : ℕ) [NeZero L] (K : ℝ) :
    exAH_QR L K = anisoBS_setPoly (Finset.univ : Finset (InfraSite L))
      fun S ↦ exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) := by
  rw [exAH_QR, exAH_Q, anisoBS_setPoly, Finset.powerset_univ, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.map_monomial, coe_eval₂RingHom, eval₂_X_pow]

/-- The sum of `σ_x σ_{x + e_i}` over the `3 L³` bonds of the torus is `3 L³ - 4 (3|S| - e(S))`
for the configuration with minus set `S`. -/
theorem exAH_pt_sum_pair (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    ∑ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) =
      3 * (L : ℝ) ^ 3 - 4 * ((3 * S.card - (exAH_torusBonds L S).card : ℕ) : ℝ) := by
  have hcut : ((((Finset.univ : Finset (InfraSite L × Fin 3)).filter
      fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card : ℕ) : ℝ) +
      2 * ((exAH_torusBonds L S).card : ℝ) = 6 * (S.card : ℝ) := by
    exact_mod_cast exAH_cut_card L S
  have h1 : ∀ b : InfraSite L × Fin 3, spin S b.1 * spin S (b.1 + infraUnit L b.2) =
      1 - 2 * (if ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S) then (1 : ℝ) else 0) := by
    intro b
    by_cases h1 : b.1 ∈ S <;> by_cases h2 : b.1 + infraUnit L b.2 ∈ S <;>
      simp [spin, h1, h2] <;> norm_num
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, exAH_pt_card_site, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_sub (exAH_torusBonds_card_le L S)]
  push_cast
  linarith

/-- The sum of the spins of the configuration with minus set `S` is `L³ - 2|S|`. -/
theorem exAH_pt_sum_site (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    ∑ x : InfraSite L, spin S x = (L : ℝ) ^ 3 - 2 * (S.card : ℝ) := by
  have h1 : ∀ x : InfraSite L, spin S x = 1 - 2 * (if x ∈ S then (1 : ℝ) else 0) := by
    intro x
    by_cases h1 : x ∈ S <;> simp only [spin, h1, ↓reduceIte] <;> norm_num
  simp only [h1]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, exAH_pt_card_site, Finset.filter_mem_eq_inter, Finset.univ_inter,
    nsmul_eq_mul]
  push_cast
  ring

/-- **(ons:field-partition).** `Z_{T_L}(K, h) = e^{(3K + h) N_L} Q_L^mag(y, t)` with
`y = e^{-4K}`, `t = e^{-2h}`, `N_L = L³`, for all real `K`, `h` and every `L ≥ 1`. -/
theorem exAH_field_partition (L : ℕ) [NeZero L] (K h : ℝ) :
    exAH_Z L K h =
      Real.exp ((3 * K + h) * (L : ℝ) ^ 3) * (exAH_QR L K).eval (Real.exp (-2 * h)) := by
  rw [exAH_pt_QR_eq_setPoly, anisoBS_setPoly, Finset.powerset_univ, Polynomial.eval_finsetSum,
    Finset.mul_sum, exAH_Z]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.eval_monomial, exAH_pt_sum_pair, exAH_pt_sum_site, exAE_y,
    ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- The constant term of `Q_L^mag` in `t` is one. -/
theorem exAH_Q_coeff_zero (L : ℕ) [NeZero L] : (exAH_Q L).coeff 0 = 1 := by
  rw [exAH_Q, Polynomial.finsetSum_coeff, Finset.sum_eq_single ∅]
  · simp [exAH_torusBonds]
  · intro S _ hS
    refine Polynomial.coeff_monomial_of_ne _ fun h ↦ hS ?_
    exact Finset.card_eq_zero.mp h.symm
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- The coefficient of `t^{N_L}` of `Q_L^mag` is one: only `S = T_L` contributes, and all the
`3 N_L` bonds lie inside `T_L`. -/
theorem exAH_pt_Q_coeff_top (L : ℕ) [NeZero L] : (exAH_Q L).coeff (L ^ 3) = 1 := by
  have hT : exAH_torusBonds L (Finset.univ : Finset (InfraSite L)) = Finset.univ := by
    simp [exAH_torusBonds]
  rw [exAH_Q, Polynomial.finsetSum_coeff, Finset.sum_eq_single Finset.univ]
  · rw [hT, Finset.card_univ, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      exAH_pt_card_site, Polynomial.coeff_monomial_apply]
    simp [mul_comm]
  · intro S _ hS
    refine Polynomial.coeff_monomial_of_ne _ fun h ↦ hS ?_
    exact Finset.eq_univ_of_card S (by rw [exAH_pt_card_site, h])
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `Q_L^mag` has degree `N_L = L³` in `t`. -/
theorem exAH_Q_natDegree (L : ℕ) [NeZero L] : (exAH_Q L).natDegree = L ^ 3 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [exAH_Q]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun S _ ↦ ?_
    refine (Polynomial.natDegree_monomial_le _).trans ?_
    rw [← exAH_pt_card_site L]
    exact Finset.card_le_univ S
  · rw [exAH_pt_Q_coeff_top]
    exact one_ne_zero

/-- `Q_L^mag` is monic in `t` (all spins down: `3 N_L - e(T_L) = 0`). -/
theorem exAH_Q_monic (L : ℕ) [NeZero L] : (exAH_Q L).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, exAH_Q_natDegree, exAH_pt_Q_coeff_top]

/-- Spin reversal keeps the exponent of `y`: `3|Sᶜ| - e(Sᶜ) = 3|S| - e(S)` on the torus, because
`S` and its complement have the same disagreeing bonds. -/
theorem exAH_pt_exponent_compl (L : ℕ) [NeZero L] (S : Finset (InfraSite L)) :
    3 * (Finset.univ \ S).card - (exAH_torusBonds L (Finset.univ \ S)).card =
      3 * S.card - (exAH_torusBonds L S).card := by
  have h1 := exAH_cut_card L S
  have h2 := exAH_cut_card L (Finset.univ \ S)
  have h3 : ((Finset.univ : Finset (InfraSite L × Fin 3)).filter fun b ↦
      ¬(b.1 ∈ Finset.univ \ S ↔ b.1 + infraUnit L b.2 ∈ Finset.univ \ S)) =
      (Finset.univ : Finset (InfraSite L × Fin 3)).filter fun b ↦
        ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S) := by
    refine Finset.filter_congr fun b _ ↦ ?_
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  rw [h3] at h2
  have h4 := exAH_torusBonds_card_le L S
  have h5 := exAH_torusBonds_card_le L (Finset.univ \ S)
  have h6 : (Finset.univ \ S).card = Fintype.card (InfraSite L) - S.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ]
  have h7 := Finset.card_le_univ S
  omega

/-- `Q_L^mag` is reciprocal in `t` (spin reversal `S ↦ T_L \ S`): the coefficients of `t^k` and
of `t^{N_L - k}` agree. -/
theorem exAH_Q_reflect (L : ℕ) [NeZero L] : (exAH_Q L).reflect (L ^ 3) = exAH_Q L := by
  ext1
  ext1 k
  rw [Polynomial.coeff_reflect]
  rcases le_or_gt k (L ^ 3) with hk | hk
  · rw [Polynomial.revAt_le hk, exAH_Q, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
    refine Finset.sum_nbij' (fun S ↦ Finset.univ \ S) (fun S ↦ Finset.univ \ S)
      (fun S _ ↦ Finset.mem_univ _) (fun S _ ↦ Finset.mem_univ _) (fun S _ ↦ ?_) (fun S _ ↦ ?_)
      (fun S _ ↦ ?_)
    · exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
    · exact Finset.sdiff_sdiff_eq_self (Finset.subset_univ S)
    · have hc := Finset.card_le_univ S
      rw [exAH_pt_card_site] at hc
      rw [Polynomial.coeff_monomial_apply, Polynomial.coeff_monomial_apply,
        exAH_pt_exponent_compl, Finset.card_sdiff_of_subset (Finset.subset_univ S),
        Finset.card_univ, exAH_pt_card_site]
      split_ifs with h1 h2 h2
      · rfl
      · omega
      · omega
      · rfl
  · rw [Polynomial.revAt_eq_self_of_lt hk]

/-- The real polynomial `Q_L^mag(e^{-4K}, t)` is monic of degree `L³`. -/
theorem exAH_QR_monic (L : ℕ) [NeZero L] (K : ℝ) : (exAH_QR L K).Monic := by
  exact (exAH_Q_monic L).map _

/-- The real polynomial `Q_L^mag(e^{-4K}, t)` has degree `L³`. -/
theorem exAH_QR_natDegree (L : ℕ) [NeZero L] (K : ℝ) : (exAH_QR L K).natDegree = L ^ 3 := by
  rw [exAH_QR, (exAH_Q_monic L).natDegree_map, exAH_Q_natDegree]

/-- The weight `y^{3|S| - e(S)}`, `y = e^{-4K}`, is the product of the edge weight `e^{-2K}` over
the `6|S| - 2e(S)` disagreeing bonds of the configuration with minus set `S`. -/
theorem exAH_pt_weight_eq_prod (L : ℕ) [NeZero L] (K : ℝ) (S : Finset (InfraSite L)) :
    exAE_y K ^ (3 * S.card - (exAH_torusBonds L S).card) =
      ∏ _b ∈ (Finset.univ : Finset (InfraSite L × Fin 3)).filter
        (fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)), Real.exp (-2 * K) := by
  have h1 := exAH_cut_card L S
  have h2 := exAH_torusBonds_card_le L S
  have h3 : ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
      fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card =
      2 * (3 * S.card - (exAH_torusBonds L S).card) := by
    omega
  have hy : exAE_y K = Real.exp (-2 * K) ^ 2 := by
    rw [exAE_y, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [Finset.prod_const, h3, pow_mul, hy]

/-- For `K ≥ 0` the real polynomial `Q_L^mag(e^{-4K}, t)` is a Lee–Yang polynomial of size
`L³` in the sense of the library: constant term one, nonnegative coefficients, reciprocal, no
zero in the open unit disc. -/
theorem exAH_QR_isLeeYangPoly (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    anisoBS_IsLeeYangPoly (exAH_QR L K) (L ^ 3) := by
  rw [exAH_pt_QR_eq_setPoly, ← exAH_pt_card_site L, ← Finset.card_univ]
  refine anisoBS_setPoly_isLeeYangPoly _ _ ?_ (fun S _ ↦ pow_nonneg (Real.exp_pos _).le _)
    (fun S _ ↦ ?_) fun z hz ↦ ?_
  · simp [exAH_torusBonds]
  · rw [exAH_pt_exponent_compl]
  · refine anisoBS_setPoly_aeval_ne_zero Finset.univ
      (Finset.univ : Finset (InfraSite L × Fin 3)) (fun b ↦ b.1)
      (fun b ↦ b.1 + infraUnit L b.2) (fun _ ↦ Real.exp (-2 * K))
      (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun _ _ ↦ ?_) _
      (fun S _ ↦ exAH_pt_weight_eq_prod L K S) z hz
    rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
    linarith

/-- `Q_L^mag(e^{-4K}, ·)` has `N_L = L³` complex zeros, counted with multiplicity. -/
theorem exAH_zeros_card (L : ℕ) [NeZero L] (K : ℝ) :
    Multiset.card (exAH_zeros L K) = L ^ 3 := by
  rw [exAH_zeros, Polynomial.aroots_def, IsAlgClosed.card_roots_eq_natDegree,
    (exAH_QR_monic L K).natDegree_map, exAH_QR_natDegree]

/-- The zeros of `Π_i (1 - c_i X)` over `ℂ`, all `c_i ≠ 0`, are the inverses `c_i⁻¹`. -/
theorem exAH_pt_roots_prod {n : ℕ} (c : Fin n → ℂ) (hc : ∀ i, c i ≠ 0) :
    (∏ i, (1 - C (c i) * X : ℂ[X])).roots =
      (Finset.univ : Finset (Fin n)).val.map fun i ↦ (c i)⁻¹ := by
  have hfac : ∀ i, (1 - C (c i) * X : ℂ[X]) = C (-c i) * (X - C (c i)⁻¹) := by
    intro i
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ (hc i)]
    simp only [map_neg, map_one]
    ring
  have hne : ∏ i, (1 - C (c i) * X : ℂ[X]) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
    rw [hfac i]
    exact mul_ne_zero (C_ne_zero.2 (neg_ne_zero.2 (hc i))) (X_sub_C_ne_zero _)
  rw [roots_prod _ _ hne]
  have hr : ∀ i, (1 - C (c i) * X : ℂ[X]).roots = {(c i)⁻¹} := by
    intro i
    rw [hfac i, roots_C_mul _ (neg_ne_zero.2 (hc i)), roots_X_sub_C]
  simp only [hr]
  exact Multiset.bind_singleton _ _

/-- A complex number of modulus one is not zero. -/
theorem exAH_pt_ne_zero_of_norm {z : ℂ} (hz : ‖z‖ = 1) : z ≠ 0 := by
  rintro rfl
  rw [norm_zero] at hz
  exact zero_ne_one hz

/-- For `K ≥ 0`, `Q_L^mag(e^{-4K}, t) = Π_{i < N_L} (1 - c_i t)` over `ℂ` with all `c_i` on the
unit circle, and the zeros are the inverses `c_i⁻¹` (the statement `exAH_QR_exists_roots`,
placed before its consequences). -/
theorem exAH_pt_exists_roots (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    ∃ c : Fin (L ^ 3) → ℂ, (∀ i, ‖c i‖ = 1) ∧
      (exAH_QR L K).map (algebraMap ℝ ℂ) = ∏ i, (1 - C (c i) * X) ∧
      exAH_zeros L K = (Finset.univ : Finset (Fin (L ^ 3))).val.map fun i ↦ (c i)⁻¹ := by
  obtain ⟨c, hc, hfac⟩ := anisoBS_poly_exists_roots (exAH_QR_isLeeYangPoly L K hK)
  refine ⟨c, hc, hfac, ?_⟩
  rw [exAH_zeros, Polynomial.aroots_def, hfac]
  exact exAH_pt_roots_prod c fun i ↦ exAH_pt_ne_zero_of_norm (hc i)

/-- **Yang–Lee circle theorem on the torus.** For `K ≥ 0` (that is `0 < y ≤ 1`) the zeros of
`Q_L^mag(e^{-4K}, ·)` lie on the unit circle. -/
theorem exAH_zeros_norm (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    ∀ z ∈ exAH_zeros L K, ‖z‖ = 1 := by
  obtain ⟨c, hc, -, hz⟩ := exAH_pt_exists_roots L K hK
  intro z hzmem
  rw [hz] at hzmem
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hzmem
  rw [norm_inv, hc i, inv_one]

/-- For `K ≥ 0`, `Q_L^mag(e^{-4K}, t) = Π_{i < N_L} (1 - c_i t)` over `ℂ` with all `c_i` on the
unit circle, and the zeros are the inverses `c_i⁻¹`. -/
theorem exAH_QR_exists_roots (L : ℕ) [NeZero L] (K : ℝ) (hK : 0 ≤ K) :
    ∃ c : Fin (L ^ 3) → ℂ, (∀ i, ‖c i‖ = 1) ∧
      (exAH_QR L K).map (algebraMap ℝ ℂ) = ∏ i, (1 - C (c i) * X) ∧
      exAH_zeros L K = (Finset.univ : Finset (Fin (L ^ 3))).val.map fun i ↦ (c i)⁻¹ := by
  exact exAH_pt_exists_roots L K hK

open Classical in
/-- For `L ≥ 3` the edges of the torus graph cut by `S` are as many as the pairs `(x, i)` with
exactly one of `x`, `x + e_i` in `S`. -/
theorem exAH_pt_card_cut_edges (L : ℕ) [NeZero L] (hL : 3 ≤ L) (S : Finset (InfraSite L)) :
    ((infraEdges L).filter (anisoBS_isCut S)).card =
      ((Finset.univ : Finset (InfraSite L × Fin 3)).filter
        fun b ↦ ¬(b.1 ∈ S ↔ b.1 + infraUnit L b.2 ∈ S)).card := by
  rw [infraEdges, Finset.filter_image,
    Finset.card_image_of_injective _ (infra_bond_injective L hL)]
  congr 1
  exact Finset.filter_congr fun b _ ↦ anisoBS_isCut_mk S _ _

/-- **Bridge.** For `L ≥ 3`, `Q_L^mag(e^{-4K}, t)` is the lattice-gas (cut) polynomial of the
library for the torus graph with coupling `K` on every edge. -/
theorem exAH_QR_eq_graphPoly (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K : ℝ) :
    exAH_QR L K = anisoBS_graphPoly (infraEdges L) (fun _ ↦ K) := by
  rw [anisoBS_graphPoly_eq_setPoly, exAH_pt_QR_eq_setPoly]
  congr 1
  funext S
  rw [exAH_pt_weight_eq_prod, Finset.prod_const, Finset.sum_const, nsmul_eq_mul,
    exAH_pt_card_cut_edges L hL, ← Real.exp_natCast_mul]
  congr 1
  ring

/-- **Bridge.** For `L ≥ 3` the torus partition function in a field is the partition function
`quickSb_Z` of the library for the torus graph with coupling `K` on every edge and field `h` on
every site. -/
theorem exAH_Z_eq_quickSb (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K h : ℝ) :
    exAH_Z L K h = quickSb_Z (Finset.univ : Finset (InfraSite L)) (infraEdges L) id
      (fun _ ↦ K) (fun _ ↦ h) := by
  rw [exAH_Z_eq_edges L hL, quickSb_Z]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Finset.mul_sum]
  rfl

/-- **Bridge.** For `L ≥ 3` and zero field the torus partition function is the zero-field torus
partition function of the library. -/
theorem exAH_Z_zero_field (L : ℕ) [NeZero L] (hL : 3 ≤ L) (K : ℝ) :
    exAH_Z L K 0 = zeroField_torusZ L K := by
  rw [exAH_Z_eq_edges L hL, zeroField_torusZ]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [zero_mul, add_zero]

end

end Ising3D
