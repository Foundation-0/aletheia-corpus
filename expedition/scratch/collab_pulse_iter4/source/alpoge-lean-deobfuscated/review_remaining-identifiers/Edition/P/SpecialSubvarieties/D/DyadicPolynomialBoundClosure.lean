/- Reading edition
Proves that rational polynomials with bounded integer numerators scaled by powers of two
are closed under monotonicity, sums, products, derivatives, renaming and derivations, and
bounds their values under absolute values.
-/

import P.SpecialSubvarieties.T.TangentSpaceHeightStatements
import P.Siegel.C.ComplexPolynomialCoefficientEstimates
set_option autoImplicit false
noncomputable section
namespace ZilberPink3.H
open Siegel2 MixedShimura2.Special2.ResidueBox MvPolynomial
open GrowthBounds (ScaleAtLeast65536 slotDegree)
namespace BoundedDyadicPoly
variable {σ κ : Type} {a b : ℕ} {f f' : MvPolynomial σ ℚ}
theorem mk' {P : MvPolynomial σ ℤ} {D c : ℕ} {B : ℝ} (e : map (Int.castRingHom ℚ) P = 2 ^ a * f) (h : FrobeniusProjectiveFiltration.HasPermutationExpansion P D B)
    (hD : D ≤ a + c) (hB : 2 ^ c * B ≤ 4 ^ (a + c)) : BoundedDyadicPoly (a + c) f :=
  ⟨2 ^ c * P, by rw [map_mul, map_pow, map_ofNat, e]; ring, fun t ρ h1 h2 => by
    rw [map_mul, map_pow, map_ofNat, norm_mul, norm_pow, Complex.norm_ofNat]
    refine (mul_le_mul_of_nonneg_left (h t ρ h1 h2) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul hB (pow_le_pow_right₀ h1 hD) (by positivity) (by positivity)⟩
theorem mono (h : BoundedDyadicPoly a f) (l : a ≤ b) : BoundedDyadicPoly b f := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le l
  obtain ⟨P, e, h⟩ := h
  exact mk' e h l (by rw [pow_add, mul_comm]; gcongr; norm_num)
theorem mul (h : BoundedDyadicPoly a f) (h' : BoundedDyadicPoly b f') : BoundedDyadicPoly (a + b) (f * f') := by
  obtain ⟨P, e, h⟩ := h
  obtain ⟨P', e', h'⟩ := h'
  refine ⟨P * P', by rw [map_mul, e, e']; ring, fun t ρ h1 h2 => ?_⟩
  rw [map_mul, norm_mul]
  exact (mul_le_mul (h t ρ h1 h2) (h' t ρ h1 h2) (norm_nonneg _) (by positivity)).trans_eq (by ring)
theorem add (h : BoundedDyadicPoly a f) (h' : BoundedDyadicPoly a f') : BoundedDyadicPoly (a + 1) (f + f') := by
  obtain ⟨P, e, h⟩ := h
  obtain ⟨P', e', h'⟩ := h'
  refine mk' (P := P + P') (B := 2 * 4 ^ a) (by rw [map_add, e, e', mul_add]) (fun t ρ h1 h2 => ?_) (Nat.le_succ a)
    (le_of_eq (by ring))
  rw [map_add]
  exact (norm_add_le_of_le (h t ρ h1 h2) (h' t ρ h1 h2)).trans_eq (by ring)
theorem neg2 (h : BoundedDyadicPoly a f) : BoundedDyadicPoly a (-f) :=
  let ⟨P, e, h⟩ := h
  ⟨-P, by rw [map_neg, e, mul_neg], fun t ρ h1 h2 => by rw [map_neg, norm_neg]; exact h t ρ h1 h2⟩
theorem sub2 (h : BoundedDyadicPoly a f) (h' : BoundedDyadicPoly a f') : BoundedDyadicPoly (a + 1) (f - f') := sub_eq_add_neg f f' ▸ h.add h'.neg2
theorem of_dist_le2 {P : MvPolynomial σ ℤ} (h : FrobeniusProjectiveFiltration.HasPermutationExpansion P a (2 ^ a)) : BoundedDyadicPoly a (map (Int.castRingHom ℚ) P) := by
  simpa using mk' (a := 0) (c := a) (f := map (Int.castRingHom ℚ) P) (by simp) h (by simp)
    (le_of_eq (by rw [← mul_pow]; norm_num))
theorem coord3 (i : σ) : BoundedDyadicPoly 1 (X i : MvPolynomial σ ℚ) := by
  simpa using of_dist_le2 (a := 1) (P := X i) fun t ρ h1 h2 => by
    rw [aeval_X]; linarith [h2 i]
theorem int {n : ℤ} (h : n.natAbs ≤ a) : BoundedDyadicPoly a (n : MvPolynomial σ ℚ) := by
  simpa using of_dist_le2 (σ := σ) (a := a) (P := n) fun t ρ h1 _ => by
    rw [map_intCast, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    exact le_trans (by exact_mod_cast h.trans Nat.lt_two_pow_self.le) (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1))
theorem topPath : BoundedDyadicPoly a (0 : MvPolynomial σ ℚ) := by simpa using int (σ := σ) (n := 0) (Nat.zero_le a)
theorem cellsFromWires (n : ℕ) : BoundedDyadicPoly n (C (2 ^ n)⁻¹ : MvPolynomial σ ℚ) := ⟨1, by
    rw [map_one, ← map_ofNat C 2, ← map_pow, ← map_mul, mul_inv_cancel₀ (by positivity), map_one], fun t ρ h1 _ => by
    rw [map_one, norm_one]
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_pow₀ h1)⟩
theorem one2 : BoundedDyadicPoly 0 (1 : MvPolynomial σ ℚ) := by simpa using cellsFromWires (σ := σ) 0
theorem posDef_succ_smul_sub_of_form_le (h : BoundedDyadicPoly a f) (i : σ) : BoundedDyadicPoly (2 * a) (pderiv i f) := by
  obtain ⟨P, e, h⟩ := h
  rw [two_mul]
  refine mk' (P := pderiv i P) ?_ ((FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.hStep16 σ P a _ i).1 h) (Nat.le_add_right a a) (le_of_eq (by
    rw [← mul_assoc, ← mul_pow, pow_add]; norm_num))
  rw [← pderiv_map, e, ← map_ofNat C 2, ← map_pow, pderiv_C_mul]
theorem rename3 {τ : Type} (h : BoundedDyadicPoly a f) (e : σ → τ) : BoundedDyadicPoly a (rename e f) :=
  let ⟨P, x, h⟩ := h
  ⟨rename e P, by rw [map_rename, x, map_mul, map_pow, map_ofNat], fun t ρ h1 h2 => by
    rw [aeval_rename]; exact h _ ρ h1 fun _ => h2 _⟩
theorem sum2 {t : Finset κ} {F : κ → MvPolynomial σ ℚ} (h : ∀ i ∈ t, BoundedDyadicPoly a (F i)) : BoundedDyadicPoly (a + t.card) (∑ i ∈ t, F i) := by
  induction t using Finset.cons_induction with
  | empty => exact topPath
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact ((h i (Finset.mem_cons_self ..)).mono le_self_add).add (ih fun j x => h j (Finset.mem_cons_of_mem x))
theorem abelianProd {t : Finset κ} {F : κ → MvPolynomial σ ℚ} (h : ∀ i ∈ t, BoundedDyadicPoly a (F i)) : BoundedDyadicPoly (a * t.card) (∏ i ∈ t, F i) := by
  induction t using Finset.cons_induction with
  | empty => exact one2
  | cons i s _ ih =>
    rw [Finset.prod_cons, Finset.card_cons, mul_add_one, add_comm]
    exact (h i (Finset.mem_cons_self ..)).mul (ih fun j x => h j (Finset.mem_cons_of_mem x))
theorem pow (h : BoundedDyadicPoly a f) (n : ℕ) : BoundedDyadicPoly (a * n) (f ^ n) := by
  simpa using abelianProd (t := Finset.range n) fun _ _ => h
theorem shiftDerivation [Fintype σ] {D : σ → MvPolynomial σ ℚ} (h : BoundedDyadicPoly a f) (hD : ∀ j, BoundedDyadicPoly b (D j)) :
    BoundedDyadicPoly (2 * a + b + Fintype.card σ) (mkDerivation ℚ D f) := by
  classical
  have : ∀ f : MvPolynomial σ ℚ, mkDerivation ℚ D f = ∑ j, pderiv j f * D j := fun f => by
    induction f using MvPolynomial.induction_on with
    | C a => simp
    | add p q x y => simp only [map_add, x, y, add_mul, Finset.sum_add_distrib]
    | mul_X p j x =>
      simp [x, mkDerivation_X, pderiv_X, Pi.single_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
  exact this f ▸ sum2 fun j _ => (h.posDef_succ_smul_sub_of_form_le j).mul (hD j)
end BoundedDyadicPoly

theorem dyadicPolyClosure_proof : DyadicPolyClosure := fun _ _ _ _ _ => ⟨BoundedDyadicPoly.mono, BoundedDyadicPoly.mul, fun h h' => ⟨h.add h', h.sub2 h'⟩, fun i => ⟨BoundedDyadicPoly.coord3 i, fun h => h.posDef_succ_smul_sub_of_form_le i⟩,
  fun _ => BoundedDyadicPoly.int, by simpa using BoundedDyadicPoly.cellsFromWires 1, fun _ e h => h.rename3 e, fun _ _ _ h => ⟨BoundedDyadicPoly.sum2 h, BoundedDyadicPoly.abelianProd h⟩, fun _ => BoundedDyadicPoly.of_dist_le2⟩

theorem aeval_le_pow_bound : DyadicPolyValueBound := by
  classical
  rintro σ k _ _ _ v E N x f hN hc ⟨P, e, h⟩ u h2 hx
  obtain ⟨d, c⟩ := FrobeniusProjectiveFiltration.PolynomialCoefficientEstimates.weight_polynomial_matrix_bound σ P N _ h
  have hENonneg : 0 ≤ E := zero_le_one.trans u.1
  have dg : ∀ μ ∈ P.support, ∑ i, μ i ≤ N := fun μ m => (Finsupp.degree_eq_sum μ).symm.trans_le ((le_totalDegree m).trans d)
  have cs : P.support.card ≤ (N + 1) ^ N := by
    refine (Finset.card_le_card_of_injOn (t := Fintype.piFinset fun _ : σ => Finset.range (N + 1)) (fun μ : σ →₀ ℕ => (μ : σ → ℕ))
      (fun μ m => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans (dg μ m)))))
      DFunLike.coe_injective.injOn).trans ?_
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_range]
    exact Nat.pow_le_pow_right (Nat.succ_pos N) hc
  have hVBound : ∀ n : ℤ, v n ≤ E ^ n.natAbs := fun n => by
    have := u.sum2 (Finset.range n.natAbs) (fun _ => 1) zero_le_one fun _ _ => v.map_one.le
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n <;> simpa using this
  have e' : aeval x f = 2⁻¹ ^ N * aeval x P := by
    rw [← aeval_map_algebraMap ℚ x P, show algebraMap ℤ ℚ = Int.castRingHom ℚ from rfl, e, map_mul, map_pow, map_ofNat,
      ← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  have b : v (aeval x P) ≤ E ^ P.support.card * (E ^ 4 ^ N * E ^ N) := by
    rw [aeval_def, eval₂_eq']
    refine u.sum2 _ _ (by positivity) fun μ m => ?_
    rw [map_mul, map_prod]
    refine mul_le_mul ((hVBound _).trans (pow_le_pow_right₀ u.1 ?_)) ((Finset.prod_le_prod₀ (fun _ _ => v.nonneg _)
      fun i _ => (map_pow v _ _).trans_le (pow_le_pow_left₀ (v.nonneg _) (hx i) _)).trans ?_)
      (Finset.prod_nonneg fun _ _ => v.nonneg _) (by positivity)
    · have := c μ
      rw [← Int.cast_abs, ← Int.natCast_natAbs] at this
      exact_mod_cast this
    · rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ u.1 (dg μ m)
  rw [e', map_mul, map_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (v.nonneg _) h2 N) b (v.nonneg _) (by positivity)).trans ?_
  rw [← pow_add, ← pow_add, ← pow_add]
  refine pow_le_pow_right₀ u.1 (le_trans ?_ ((Nat.mul_le_mul_right _ (le_trans (by norm_num : 4 ≤ 65536) (hN.slotDegree 2))).trans
    (GrowthBounds.square_le_bound (hN.slotDegree 2))))
  have a1 : (N + 1) ^ N ≤ slotDegree 2 N := (Nat.pow_le_pow_left Nat.lt_two_pow_self N).trans
    ((pow_mul 2 N N).symm.trans_le (Nat.pow_le_pow_right two_pos (GrowthBounds.square_le_bound hN)))
  have a2 : 4 ^ N ≤ (N + 1) ^ N := Nat.pow_le_pow_left (le_trans (by norm_num) (hN.trans (Nat.le_succ N))) N
  have a3 := GrowthBounds.exponent_le_slotDegree 2 N
  omega
end ZilberPink3.H
