/- Reading edition
Combines maximal determinant coordinates, prime support products and local logarithmic
estimates to obtain distinct equally colored rational vectors with controlled pairings.
-/

import P.Vojta.R.RationalMinorBoundsAndColoredPairs

section

noncomputable section
namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
namespace ColoredPairFromLocalMinorBounds
open _root_.NumberField Matrix Function

theorem placeValue_some_eq_padicNorm (q : Nat.Primes) (x : ℚ) : RationalHeights.ratPlaceAbs (some q) x =
    ((padicNorm (q : ℕ) x : ℚ) : ℝ) := rfl

theorem placeValue_mul (hRationalPlaces : RationalHeights.RationalPlaces.rationalPlacesFacts) (w : Option Nat.Primes) (x y : ℚ) :
    RationalHeights.ratPlaceAbs w (x * y) = RationalHeights.ratPlaceAbs w x * RationalHeights.ratPlaceAbs w y := by
  rw [← hRationalPlaces.1, ← hRationalPlaces.1, ← hRationalPlaces.1, map_mul]

theorem placeValue_pos (hRationalPlaces : RationalHeights.RationalPlaces.rationalPlacesFacts) (w :
    Option Nat.Primes) {x : ℚ} (hx : x ≠
    0) :
    0 < RationalHeights.ratPlaceAbs w x := by
  rw [← hRationalPlaces.1]
  exact AbsoluteValue.pos _ hx

theorem finite_support_log_placeValue (hRationalPlaces : RationalHeights.RationalPlaces.rationalPlacesFacts) {x : ℚ} (hx : x ≠ 0) :
    (support fun q : Nat.Primes => Real.log (RationalHeights.ratPlaceAbs (some q) x)).Finite :=
  (hRationalPlaces.2.2 x hx).1.preimage (Option.some_injective _).injOn

theorem finite_support_log_selected_values (hRationalPlaces : RationalHeights.RationalPlaces.rationalPlacesFacts)
    {B : Type} [Finite B] (h : B
    → ℚ)
    (J : Nat.Primes → B) : (support fun q : Nat.Primes => Real.log
        (RationalHeights.ratPlaceAbs (some q) (h (J q)))).Finite := by
  have hβ : ∀ β : B, (support
      fun q : Nat.Primes => Real.log (RationalHeights.ratPlaceAbs (some q) (h β))).Finite := by
    intro β
    by_cases h0 : h β = 0
    · convert Set.finite_empty
      ext q
      simp [h0, placeValue_some_eq_padicNorm]
    · exact finite_support_log_placeValue hRationalPlaces h0
  refine (Set.finite_iUnion hβ).subset fun q hq => Set.mem_iUnion.2 ⟨J q, hq⟩

theorem finsum_log_padic_eq_neg_log_abs (hRationalPlaces : RationalHeights.RationalPlaces.rationalPlacesFacts) {x : ℚ} (hx : x ≠ 0) :
    ∑ᶠ q : Nat.Primes, Real.log (RationalHeights.ratPlaceAbs (some q) x) = -Real.log |(x : ℝ)| := by
  have h := (hRationalPlaces.2.2 x hx).2.1
  rw [finsum_option (f :=
      fun w => Real.log (RationalHeights.ratPlaceAbs w x)) (finite_support_log_placeValue hRationalPlaces hx)] at h
  have h0 : RationalHeights.ratPlaceAbs none x = |(x : ℝ)| := rfl
  rw [h0] at h
  linarith

open Classical in
def penalizedPrimeLog {B τ : Type} (j : B → ℚ) (u : B → τ → ℚ) (J : Nat.Primes → B) (q : Nat.Primes) : ℝ :=
  Real.log (RationalHeights.ratPlaceAbs (some q) (j (J q))) - if ∃ k, RationalHeights.ratPlaceAbs (some q) (u (J q) k)
      ≠ 1 then Real.log
      (q : ℕ) else 0

theorem rat_height_eq_log_add_finsum_primes {B τ : Type} (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = RationalHeights.ratPlaceAbs (some (e w)) x)
    (j : B → ℚ) (u : B → τ → ℚ) (I : B) (J : Nat.Primes → B) :
    ArithmeticCore.V.localHeightSum j u (fun _ => I) (fun w => J (e w)) = Real.log |(j I : ℝ)| + ∑ᶠ q,
        penalizedPrimeLog j u J q := by
  classical
  unfold ArithmeticCore.V.localHeightSum penalizedPrimeLog
  congr 1
  · simp [Rat.infinitePlace_apply]
  · rw [← finsum_comp_equiv e]
    refine finsum_congr fun w => ?_
    simp only [(he w).1, (he w).2]

open Classical in
def nonunitPrimesOutside (M : ℕ) (x : ℚ) : Finset ℕ :=
  (Finset.range (x.num.natAbs * x.den + 1)).filter fun q => q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1

def primeSupportProduct (M : ℕ) (x : ℚ) : ℕ := ∏ q ∈ nonunitPrimesOutside M x, q

theorem primeSupport_mem_properties {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ nonunitPrimesOutside M x) :
    q.Prime ∧ ¬ q ∣ M ∧ padicNorm q x ≠ 1 := (Finset.mem_filter.1 h).2

theorem mem_nonunit_primes_outside {M : ℕ} {x : ℚ} (hx : x ≠ 0) {q : ℕ} (hq : q.Prime) (hM : ¬ q ∣ M)
    (hn : padicNorm q x ≠ 1) : q ∈ nonunitPrimesOutside M x := by
  have := Fact.mk hq
  refine Finset.mem_filter.2 ⟨Finset.mem_range.2
      (Nat.lt_succ_of_le (Nat.le_of_dvd ?_ ?_)), hq, hM, hn⟩
  · exact Nat.mul_pos (Int.natAbs_pos.2 (Rat.num_ne_zero.2 hx)) x.den_pos
  · by_contra hd
    apply hn
    rw [hq.dvd_mul, not_or] at hd
    have h1 : padicNorm q (x.num : ℚ) = 1 :=
        (padicNorm.int_eq_one_iff _).2 (fun h => hd.1 (Int.natCast_dvd.1 h))
    have h2 : padicNorm q (x.den : ℚ) = 1 := (padicNorm.nat_eq_one_iff _).2 hd.2
    rw [← Rat.num_div_den x, padicNorm.div, h1, h2, div_one]

theorem primeSupportProduct_pos (M : ℕ) (x : ℚ) : 0 < primeSupportProduct M x :=
  Finset.prod_pos fun _ hq => (primeSupport_mem_properties hq).1.pos

theorem mem_primeSupport_of_dvd_product {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (h : q ∣ primeSupportProduct M x) :
    q ∈ nonunitPrimesOutside M x := by
  obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h
  rwa [(Nat.prime_dvd_prime_iff_eq hq (primeSupport_mem_properties hp).1).1 hqp]

theorem padicNorm_primeSupportProduct {M : ℕ} {x : ℚ} {q : ℕ} (h : q ∈ nonunitPrimesOutside M x) :
    padicNorm q (primeSupportProduct M x : ℚ) = (q : ℚ)⁻¹ := by
  have hq := (primeSupport_mem_properties h).1
  have := Fact.mk hq
  have hnd : ¬ q ∣ ∏ p ∈ (nonunitPrimesOutside M x).erase q, p := by
    intro hd
    obtain ⟨p, hp, hqp⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 hd
    exact Finset.ne_of_mem_erase hp ((Nat.prime_dvd_prime_iff_eq hq
      (primeSupport_mem_properties (Finset.mem_of_mem_erase hp)).1).1 hqp).symm
  rw [primeSupportProduct, ← Finset.mul_prod_erase _ _ h, Nat.cast_mul, padicNorm.mul,
      padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff _).2 hnd, mul_one]

theorem padicNorm_div_primeSupportProduct_le {M : ℕ} {x : ℚ} {q : ℕ} (hq : q.Prime) (t : ℤ) :
    padicNorm q ((t : ℚ) / primeSupportProduct M x) ≤ if q ∣ M ∨ padicNorm q x = 1 then 1
        else (q : ℚ) := by
  have := Fact.mk hq
  have ht : padicNorm q (t : ℚ) ≤ 1 := padicNorm.of_int t
  rw [padicNorm.div]
  by_cases hS : q ∈ nonunitPrimesOutside M x
  · have h := primeSupport_mem_properties hS
    rw [padicNorm_primeSupportProduct hS, if_neg (by tauto), div_inv_eq_mul]
    calc padicNorm q (t : ℚ) * q ≤ 1 * q := by gcongr
      _ = q := one_mul _
  · have hnd : ¬ q ∣ primeSupportProduct M x := fun h => hS (mem_primeSupport_of_dvd_product hq h)
    rw [(padicNorm.nat_eq_one_iff _).2 hnd, div_one]
    split_ifs
    · exact ht
    · exact ht.trans (by exact_mod_cast hq.one_lt.le)

theorem padicNorm_le_inv_of_dvd {q P : ℕ} (hq : q.Prime) (h : q ∣ P) : padicNorm q (P : ℚ) ≤
    (q : ℚ)⁻¹ := by
  have := Fact.mk hq
  have := (padicNorm.dvd_iff_norm_le (p := q) (n := 1) (z := (P : ℤ))).1
      (by simpa using Int.natCast_dvd_natCast.2 h)
  simpa using this

theorem exists_orthogonal_of_minors_zero {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (h : ∀ I, selectedColumnDet μ I = 0) :
    ∃ v₀ : Fin s → ℚ, v₀ ≠ 0 ∧ ∀ φ, v₀ ⬝ᵥ μ φ = 0 := by
  classical
  have hSpan : Submodule.span ℚ (Set.range μ) ≠ ⊤ := by
    intro htop
    obtain ⟨t, htSubset, htSpan, hli⟩ := exists_linearIndependent ℚ (Set.range μ)
    let b : Module.Basis t ℚ (Fin s → ℚ) :=
        Module.Basis.mk hli (by rw [Subtype.range_coe, htSpan, htop])
    let e : Fin s ≃ t := (Pi.basisFun ℚ (Fin s)).indexEquiv b
    have hmem : ∀ k, ∃ φ, μ φ = ((e k : t) : Fin s → ℚ) := fun k => htSubset (e k).2
    choose I hI using hmem
    have hColIndependent : LinearIndependent ℚ (Matrix.of fun a k => μ (I k) a).col := by
      have heq : (Matrix.of fun a k => μ (I k) a).col = fun k => ((e k : t) : Fin s → ℚ) := by
        ext k a
        simp [Matrix.col, hI]
      rw [heq]
      exact hli.comp e e.injective
    have hd := (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.linearIndependent_cols_iff_isUnit.1 hColIndependent)
    exact hd.ne_zero (h I)
  obtain ⟨g, hg0, hg⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hSpan)
  have key : ∀ x, (fun a => g fun j => if a = j then 1 else 0) ⬝ᵥ x = g x := by
    intro x
    rw [LinearMap.pi_apply_eq_sum_univ g x]
    simp [dotProduct, mul_comm]
  refine ⟨fun a => g fun j => if a = j then 1 else 0, fun h0 => hg0
      (LinearMap.ext fun x => ?_), fun φ => ?_⟩
  · rw [← key x, h0, zero_dotProduct, LinearMap.zero_apply]
  · rw [key]
    exact LinearMap.mem_ker.1 (hg (Submodule.subset_span ⟨φ, rfl⟩))


theorem colored_pair_of_minors_zero {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (μ : Φ → Fin s → ℚ) (M ρ C : ℕ)
    (classifyCoords : (Fin s → ℚ) → Fin C) (h : ∀ I, selectedColumnDet μ I = 0) :
    ∃ v v', v ≠ v' ∧ classifyCoords v = classifyCoords v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧
      PadicPairingBound M f μ (v - v') := by
  obtain ⟨v₀, hv₀, hNorm2⟩ := exists_orthogonal_of_minors_zero μ h
  obtain ⟨t, t', htNe, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun t : Fin (C + 1) => classifyCoords (((t : ℕ) : ℚ) • v₀)) (by simp)
  refine ⟨((t : ℕ) : ℚ) • v₀, ((t' : ℕ) : ℚ) • v₀, fun heq => htNe (Fin.ext ?_), hcol, fun φ => ?_,
    fun φ q _ => ?_⟩
  · exact_mod_cast smul_left_injective ℚ hv₀ heq
  · simp only [smul_dotProduct, hNorm2, smul_zero, abs_zero, and_self]
    positivity
  · simp only [sub_dotProduct, smul_dotProduct, hNorm2, smul_zero, sub_self, padicNorm.zero]
    split_ifs <;> positivity


def selectedColumnMatrix {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : Matrix (Fin s) (Fin s) ℚ :=
  Matrix.of fun a k => μ (I k) a

theorem det_selectedColumnMatrix {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) :
    (selectedColumnMatrix μ I).det = selectedColumnDet μ I := rfl

theorem maximal_minor_coordinate_le_one {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ} (hm : selectedColumnDet μ I₀ ≠ 0)
    (hmax : ∀ I, |selectedColumnDet μ I| ≤ |selectedColumnDet μ I₀|) (φ : Φ) (k : Fin s) :
    |((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ φ) k| ≤ 1 := by
  have hc : (selectedColumnMatrix μ I₀).updateCol k (μ φ) = selectedColumnMatrix μ (Function.update I₀ k φ) := by
    ext a k'
    by_cases hk : k' = k
    · subst hk
      simp [selectedColumnMatrix]
    · simp [selectedColumnMatrix, Matrix.updateCol_ne hk, Function.update_of_ne hk]
  have h1 : ((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ φ) k = selectedColumnDet μ (Function.update I₀ k φ) / selectedColumnDet μ I₀ := by
    rw [Matrix.inv_def, Matrix.smul_mulVec, ← Matrix.cramer_eq_adjugate_mulVec,
        Pi.smul_apply, smul_eq_mul,
      Matrix.cramer_apply, hc, Ring.inverse_eq_inv, det_selectedColumnMatrix, det_selectedColumnMatrix,
          div_eq_inv_mul]
  rw [h1, abs_div]
  exact (div_le_one (abs_pos.2 hm)).2 (hmax _)

theorem inv_mulVec_selected_column {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) {I₀ : Fin s → Φ}
    (hm : selectedColumnDet μ I₀ ≠ 0) (k : Fin s) :
    (selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ (I₀ k) = Pi.single k 1 := by
  have h1 : μ (I₀ k) = selectedColumnMatrix μ I₀ *ᵥ Pi.single k 1 := by
    rw [Matrix.mulVec_single_one]
    ext a
    simp [selectedColumnMatrix, Matrix.col]
  rw [h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul (selectedColumnMatrix μ I₀)
    (by rw [det_selectedColumnMatrix]; exact isUnit_iff_ne_zero.2 hm), Matrix.one_mulVec]

theorem det_scaled_inverse_coordinates {s : ℕ} {Φ : Type} (μ : Φ → Fin s → ℚ) (I₀ : Fin s → Φ) (r : Φ → ℚ)
    (J : Fin s → Φ) :
    selectedColumnDet (fun φ a => r φ * ((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ φ) a) J =
      (∏ k, r (J k)) * ((selectedColumnDet μ I₀)⁻¹ * selectedColumnDet μ J) := by
  have hIndexJ : (Matrix.of fun a k => ((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ (J k)) a) =
      (selectedColumnMatrix μ I₀)⁻¹ * selectedColumnMatrix μ J := by
    ext a k
    simp [selectedColumnMatrix, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  have h1 := Matrix.det_mul_row (fun k => r (J k))
      (Matrix.of fun a k => ((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ (J k)) a)
  simp only [Matrix.of_apply] at h1
  rw [selectedColumnDet, h1, hIndexJ, Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, det_selectedColumnMatrix,
    det_selectedColumnMatrix]


theorem log_scaled_minor_le_penalized (hRationalPlaces : RationalHeights.RationalPlaces.rationalPlacesFacts)
    {s : ℕ} {Φ : Type} (f : Φ → ℚ)
    (hf : ∀ φ, f φ ≠ 0)
    (μ ν : Φ → Fin s → ℚ) {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (I₀ : Fin s → Φ) (hm : selectedColumnDet μ I₀ ≠ 0)
    (hν : ∀ J, selectedColumnDet ν J = (∏ k, ((primeSupportProduct M (f (J k)) : ℚ) / D)) *
        ((selectedColumnDet μ I₀)⁻¹ * selectedColumnDet μ J))
    (J : Nat.Primes → Fin s → Φ) (hIndexJ : ∀ q, selectedColumnDet ν (J q) ≠ 0) (hMuAux5 : ∀ q, selectedColumnDet μ (J q) ≠ 0)
        (q : Nat.Primes) :
    Real.log (RationalHeights.ratPlaceAbs (some q) (selectedColumnDet ν (J q))) ≤
      penalizedPrimeLog (selectedColumnDet μ) (fun I k => f (I k)) J q + -Real.log
          (RationalHeights.ratPlaceAbs (some q) ((M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀)) := by
  have hq : (q : ℕ).Prime := q.2
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hProductNeZero3 : (M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hMProdPos : 0 < M * ∏ k, primeSupportProduct M (f (J q k)) :=
    Nat.mul_pos hM (Finset.prod_pos fun k _ => primeSupportProduct_pos _ _)
  have hP0 : ((M * ∏ k, primeSupportProduct M (f (J q k)) : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hMProdPos.ne'
  have hScaledMinorEq : selectedColumnDet ν (J q) * ((M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀) =
      ((M * ∏ k, primeSupportProduct M (f (J q k)) : ℕ) : ℚ) * selectedColumnDet μ (J q) := by
    rw [hν, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    field_simp
  have habs := congrArg (RationalHeights.ratPlaceAbs (some q)) hScaledMinorEq
  rw [placeValue_mul hRationalPlaces (some q) (selectedColumnDet ν (J q)),
      placeValue_mul hRationalPlaces (some q) _ (selectedColumnDet μ (J q))] at habs
  have ha := placeValue_pos hRationalPlaces (some q) (hIndexJ q)
  have hx := placeValue_pos hRationalPlaces (some q) hProductNeZero3
  have hb := placeValue_pos hRationalPlaces (some q) (hMuAux5 q)
  have hp := placeValue_pos hRationalPlaces (some q) hP0
  have hLogEq := congrArg Real.log habs
  rw [Real.log_mul ha.ne' hx.ne', Real.log_mul hp.ne' hb.ne'] at hLogEq
  have hLogFactor : Real.log (RationalHeights.ratPlaceAbs (some q) ((M * ∏ k, primeSupportProduct M (f (J q k)) : ℕ) :
      ℚ)) +
      Real.log (RationalHeights.ratPlaceAbs (some q) (selectedColumnDet μ (J q))) ≤ penalizedPrimeLog (selectedColumnDet μ)
          (fun I k => f (I k)) J q := by
    unfold penalizedPrimeLog
    split_ifs with hk
    · obtain ⟨k, hk⟩ := hk
      beta_reduce at hk
      have hdvd : (q : ℕ) ∣ M * ∏ k, primeSupportProduct M (f (J q k)) := by
        by_cases hqDvdM : (q : ℕ) ∣ M
        · exact hqDvdM.mul_right _
        · have hmem : (q : ℕ) ∈ nonunitPrimesOutside M (f (J q k)) :=
            mem_nonunit_primes_outside (hf _) hq hqDvdM (fun h1 => hk (by rw [placeValue_some_eq_padicNorm, h1, Rat.cast_one]))
          have h1 : (q : ℕ) ∣ primeSupportProduct M (f (J q k)) :=
              Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
          exact Dvd.dvd.mul_left
              (h1.trans (Finset.dvd_prod_of_mem (fun k => primeSupportProduct M (f (J q k)))
            (Finset.mem_univ k))) _
      have h2 := padicNorm_le_inv_of_dvd hq hdvd
      have h3 : Real.log (RationalHeights.ratPlaceAbs (some q) ((M * ∏ k, primeSupportProduct M (f (J q k)) : ℕ) :
          ℚ)) ≤
          -Real.log (q : ℕ) := by
        rw [← Real.log_inv]
        refine Real.log_le_log hp ?_
        rw [placeValue_some_eq_padicNorm]
        have h4 := (Rat.cast_le (K := ℝ)).2 h2
        rwa [Rat.cast_inv, Rat.cast_natCast] at h4
      linarith
    · have h3 : Real.log (RationalHeights.ratPlaceAbs (some q)
        ((M * ∏ k, primeSupportProduct M (f (J q k)) : ℕ) : ℚ)) ≤ 0 := by
        refine Real.log_nonpos hp.le ?_
        rw [placeValue_some_eq_padicNorm]
        have := Fact.mk hq
        exact ((Rat.cast_le (K := ℝ)).2 (padicNorm.of_nat _)).trans_eq Rat.cast_one
      linarith
  linarith


theorem finsum_log_scaled_minor_le (hRationalPlaces : RationalHeights.RationalPlaces.rationalPlacesFacts)
    (e : FinitePlace ℚ ≃ Nat.Primes)
    (he : ∀ w : FinitePlace ℚ, Ideal.absNorm w.maximalIdeal.asIdeal = (e w : ℕ) ∧ ∀ x : ℚ,
        w x = RationalHeights.ratPlaceAbs (some (e w)) x)
    {s : ℕ} {Φ : Type} [Fintype Φ] (f : Φ → ℚ) (hf : ∀ φ, f φ ≠ 0) (μ ν : Φ → Fin s → ℚ)
        {M D : ℕ} (hM : 0 < M)
    (hD : 0 < D) (I₀ : Fin s → Φ) (hm : selectedColumnDet μ I₀ ≠ 0)
    (hν : ∀ J, selectedColumnDet ν J = (∏ k, ((primeSupportProduct M (f (J k)) : ℚ) / D)) *
        ((selectedColumnDet μ I₀)⁻¹ * selectedColumnDet μ J))
    {V : ℝ} (hV : PlacewiseDeterminantBound f μ V) (J : Nat.Primes → Fin s → Φ) (hIndexJ : ∀ q, selectedColumnDet ν (J q) ≠ 0) :
    ∑ᶠ q, Real.log (RationalHeights.ratPlaceAbs (some q) (selectedColumnDet ν (J q))) ≤ V + Real.log M + Real.log ((D :
        ℝ) ^ s) := by
  have hMuAux5 : ∀ q, selectedColumnDet μ (J q) ≠ 0 := fun q h0 => hIndexJ q (by rw [hν, h0, mul_zero, mul_zero])
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hProductNeZero3 : (M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by exact_mod_cast hM.ne') (pow_ne_zero _ hD0)) hm
  have hframe := (rat_height_eq_log_add_finsum_primes e he (selectedColumnDet μ) (fun I k => f (I k)) I₀ J).symm.trans_le
    (hV _ _ (fun _ => hm) fun w => hMuAux5 (e w))
  have hMinorSupportFinite : (support fun q => penalizedPrimeLog (selectedColumnDet μ) (fun I k => f (I k)) J q).Finite := by
    have hind : ∀ k : Fin s, (support fun q : Nat.Primes =>
        Real.log (RationalHeights.ratPlaceAbs (some q) ((fun β : Fin s → Φ => f (β k)) (J q)))).Finite :=
      fun k => finite_support_log_selected_values hRationalPlaces (fun β => f (β k)) J
    refine ((finite_support_log_selected_values hRationalPlaces (selectedColumnDet μ) J).union (Set.finite_iUnion hind)).subset ?_
    intro q hq
    rw [mem_support] at hq
    by_contra hno
    simp only [Set.mem_union, Set.mem_iUnion, mem_support, not_or, not_exists, not_not] at hno
    have hk : ¬ ∃ k, RationalHeights.ratPlaceAbs (some q) (f (J q k)) ≠ 1 := by
      push_neg
      exact fun k => Real.eq_one_of_pos_of_log_eq_zero (placeValue_pos hRationalPlaces _ (hf _)) (hno.2 k)
    exact hq (by simp only [penalizedPrimeLog, if_neg hk, hno.1, sub_zero])
  have hLogSupportFinite : (support fun q : Nat.Primes => -Real.log
      (RationalHeights.ratPlaceAbs (some q) ((M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀))).Finite :=
    (finite_support_log_placeValue hRationalPlaces hProductNeZero3).subset fun q hq => by simpa [mem_support] using hq
  have hLogAbsEq : Real.log |(((M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀ : ℚ) : ℝ)| =
      Real.log M + Real.log ((D : ℝ) ^ s) + Real.log |(selectedColumnDet μ I₀ : ℝ)| := by
    have hM' : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    have hD' : (D : ℝ) ^ s ≠ 0 := pow_ne_zero _ (by exact_mod_cast hD.ne')
    have h1 : |(((M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀ : ℚ) : ℝ)| = (M : ℝ) *
        (D : ℝ) ^ s * |(selectedColumnDet μ I₀ : ℝ)| := by
      push_cast
      rw [abs_mul, abs_mul, abs_pow, Nat.abs_cast, Nat.abs_cast]
    rw [h1, Real.log_mul (mul_ne_zero hM' hD') (abs_ne_zero.2 (Rat.cast_ne_zero.2 hm)),
        Real.log_mul hM' hD']
  calc ∑ᶠ q, Real.log (RationalHeights.ratPlaceAbs (some q) (selectedColumnDet ν (J q)))
      ≤ ∑ᶠ q, (penalizedPrimeLog (selectedColumnDet μ) (fun I k => f (I k)) J q +
          -Real.log (RationalHeights.ratPlaceAbs (some q) ((M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀))) := by
        refine finsum_le_finsum ?_ ?_ fun q => log_scaled_minor_le_penalized hRationalPlaces f hf μ ν hM
            hD I₀ hm hν J hIndexJ hMuAux5 q
        · exact finite_support_log_selected_values hRationalPlaces (selectedColumnDet ν) J
        · exact (hMinorSupportFinite.union hLogSupportFinite).subset (support_add _ _)
    _ = ∑ᶠ q, penalizedPrimeLog (selectedColumnDet μ) (fun I k => f (I k)) J q +
          ∑ᶠ q, -Real.log (RationalHeights.ratPlaceAbs (some q) ((M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀)) := by
        apply finsum_add_distrib
        · exact hMinorSupportFinite
        · exact hLogSupportFinite
    _ = ∑ᶠ q, penalizedPrimeLog (selectedColumnDet μ) (fun I k => f (I k)) J q +
          Real.log |(((M : ℚ) * (D : ℚ) ^ s * selectedColumnDet μ I₀ : ℚ) : ℝ)| := by
        rw [finsum_neg_distrib, finsum_log_padic_eq_neg_log_abs hRationalPlaces hProductNeZero3, neg_neg]
    _ ≤ V + Real.log M + Real.log ((D : ℝ) ^ s) := by
        rw [hLogAbsEq]
        linarith

end ArithBounds.CountingFieldsBounds2.ColoredPairFromLocalMinorBounds

namespace ArithBounds.CountingFieldsBounds2
open ArithmeticCore ArithmeticCore.V ArithmeticCore.V.ArithmeticRigidity
open Matrix ColoredPairFromLocalMinorBounds

theorem colored_pair_of_local_minor_bound : ColoredPairFromLocalMinorBounds := by
  classical
  intro hFinitePlaceEquiv hRationalPlaces dual s Φ _ f μ V M ρ C classifyCoords hf hM hV hC
  by_cases hAllMinorsZero : ∀ I, selectedColumnDet μ I = 0
  · exact colored_pair_of_minors_zero f μ M ρ C classifyCoords hAllMinorsZero
  push_neg at hAllMinorsZero
  obtain ⟨I₁, hI₁⟩ := hAllMinorsZero
  have : Nonempty (Fin s → Φ) := ⟨I₁⟩
  obtain ⟨I₀, hI₀⟩ := Finite.exists_max fun I : Fin s → Φ => |selectedColumnDet μ I|
  have hm : selectedColumnDet μ I₀ ≠ 0 := fun h0 =>
    hI₁ (abs_eq_zero.1 (le_antisymm (by simpa [h0] using hI₀ I₁) (abs_nonneg _)))
  obtain ⟨e, he⟩ := hFinitePlaceEquiv
  set D : ℕ := ∏ φ, primeSupportProduct M (f φ) with hD
  have hDPos : 0 < D := Finset.prod_pos fun φ _ => primeSupportProduct_pos _ _
  have hD0 : (D : ℚ) ≠ 0 := by exact_mod_cast hDPos.ne'
  set ν : Φ → Fin s → ℚ := fun φ a => (primeSupportProduct M (f φ) : ℚ) / D *
      ((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ φ) a with hν
  have hMinorScale : ∀ J, selectedColumnDet ν J = (∏ k, ((primeSupportProduct M (f (J k)) : ℚ) / D)) *
      ((selectedColumnDet μ I₀)⁻¹ * selectedColumnDet μ J) :=
    fun J => det_scaled_inverse_coordinates μ I₀ (fun φ => (primeSupportProduct M (f φ) : ℚ) / D) J
  have hSpan : ∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν) := by
    intro a
    have hc0 : (primeSupportProduct M (f (I₀ a)) : ℚ) ≠ 0 :=
        by exact_mod_cast (primeSupportProduct_pos _ _).ne'
    have hdvd : primeSupportProduct M (f (I₀ a)) ∣ D :=
      Finset.dvd_prod_of_mem (fun φ => primeSupportProduct M (f φ)) (Finset.mem_univ _)
    have h1 : (Pi.single a 1 : Fin s → ℚ) =
        ((D / primeSupportProduct M (f (I₀ a)) : ℕ) : ℤ) • ν (I₀ a) := by
      ext b
      simp only [hν, inv_mulVec_selected_column μ hm, Pi.smul_apply, zsmul_eq_mul, Int.cast_natCast,
          Nat.cast_div hdvd hc0]
      rw [← mul_assoc, div_mul_div_comm, mul_comm (D : ℚ) _, div_self
          (mul_ne_zero hc0 hD0), one_mul]
    rw [h1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨I₀ a, rfl⟩)
  obtain ⟨C', cl, hC', hClassBound⟩ := dual s Φ ν (V + Real.log M + Real.log ((D : ℝ) ^ s)) hSpan
    fun J hIndexJ => finsum_log_scaled_minor_le hRationalPlaces e he f hf μ ν hM hDPos I₀ hm hMinorScale hV J hIndexJ
  obtain ⟨w, hw⟩ : ∃ w : (Fin s → Fin (ρ * D)) → Fin s → ℚ, ∀ y k, w y k = ((y k : ℕ) : ℚ) / D :=
    ⟨_, fun _ _ => rfl⟩
  have hDotMulAssoc : ∀ y φ, (w y ᵥ* (selectedColumnMatrix μ I₀)⁻¹) ⬝ᵥ μ φ = w y ⬝ᵥ ((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ φ) :=
    fun y φ => (Matrix.dotProduct_mulVec _ _ _).symm
  have hcard : Fintype.card (Fin C' × Fin C) < Fintype.card (Fin s → Fin (ρ * D)) := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun]
    have hMr : (0 : ℝ) < M := by exact_mod_cast hM
    have hDPowPos : (0 : ℝ) < (D : ℝ) ^ s := pow_pos (by exact_mod_cast hDPos) s
    have hE : Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) = M * Real.exp V *
        (D : ℝ) ^ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hMr, Real.exp_log hDPowPos]
      ring
    have h1 : (C' : ℝ) * C < ((ρ * D : ℕ) : ℝ) ^ s :=
      calc (C' : ℝ) * C ≤ Real.exp (V + Real.log M + Real.log ((D : ℝ) ^ s)) * C := by gcongr
        _ = (C * M * Real.exp V) * (D : ℝ) ^ s := by rw [hE]; ring
        _ < (ρ : ℝ) ^ s * (D : ℝ) ^ s := mul_lt_mul_of_pos_right hC hDPowPos
        _ = ((ρ * D : ℕ) : ℝ) ^ s := by push_cast; ring
    exact_mod_cast h1
  obtain ⟨y, y', hyNe, hF⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun y => (cl fun a => ((y a : ℕ) : ℤ), classifyCoords (w y ᵥ* (selectedColumnMatrix μ I₀)⁻¹))) hcard
  have hClassEq : cl (fun a => ((y a : ℕ) : ℤ)) = cl fun a => ((y' a : ℕ) : ℤ) := congrArg Prod.fst hF
  have hColorEq : classifyCoords (w y ᵥ* (selectedColumnMatrix μ I₀)⁻¹) = classifyCoords (w y' ᵥ* (selectedColumnMatrix μ I₀)⁻¹) :=
    congrArg Prod.snd hF
  have hDotBasis : ∀ y k, (w y ᵥ* (selectedColumnMatrix μ I₀)⁻¹) ⬝ᵥ μ (I₀ k) = w y k := by
    intro y k
    rw [hDotMulAssoc, inv_mulVec_selected_column μ hm, dotProduct_single, mul_one]
  have hAbsDotLe : ∀ y φ, |(w y ᵥ* (selectedColumnMatrix μ I₀)⁻¹) ⬝ᵥ μ φ| ≤ s * ρ := by
    intro y φ
    rw [hDotMulAssoc, dotProduct]
    calc |∑ k, w y k * ((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ∑ k, |w y k *
          ((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ φ) k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin s, (ρ : ℚ) := Finset.sum_le_sum fun k _ => by
          rw [abs_mul]
          have h1 : |w y k| ≤ ρ := by
            rw [hw, abs_of_nonneg (by positivity), div_le_iff₀ (by exact_mod_cast hDPos)]
            exact_mod_cast (y k).isLt.le
          calc |w y k| * |((selectedColumnMatrix μ I₀)⁻¹ *ᵥ μ φ) k| ≤ ρ * 1 :=
                mul_le_mul h1 (maximal_minor_coordinate_le_one μ hm hI₀ φ k) (abs_nonneg _) (by positivity)
            _ = ρ := mul_one _
      _ = s * ρ := by simp
  refine ⟨w y ᵥ* (selectedColumnMatrix μ I₀)⁻¹, w y' ᵥ* (selectedColumnMatrix μ I₀)⁻¹,
    fun heq => hyNe (funext fun k => Fin.ext ?_), hColorEq, fun φ => ⟨hAbsDotLe y φ, hAbsDotLe y' φ⟩,
        fun φ q hq => ?_⟩
  · have h1 := congrArg (· ⬝ᵥ μ (I₀ k)) heq
    simp only [hDotBasis, hw] at h1
    exact_mod_cast (div_left_inj' hD0).1 h1
  · obtain ⟨t, ht⟩ := hClassBound _ _ hClassEq φ
    have hc0 : (primeSupportProduct M (f φ) : ℚ) ≠ 0 := by exact_mod_cast (primeSupportProduct_pos _ _).ne'
    have heq : (w y ᵥ* (selectedColumnMatrix μ I₀)⁻¹ - w y' ᵥ* (selectedColumnMatrix μ I₀)⁻¹) ⬝ᵥ μ φ =
        (t : ℚ) / primeSupportProduct M (f φ) := by
      rw [eq_div_iff hc0, sub_dotProduct, hDotMulAssoc, hDotMulAssoc, ← ht]
      simp only [dotProduct, hν, hw]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [heq, Nat.cast_ite, Nat.cast_one]
    exact padicNorm_div_primeSupportProduct_le hq t

end ArithBounds.CountingFieldsBounds2
