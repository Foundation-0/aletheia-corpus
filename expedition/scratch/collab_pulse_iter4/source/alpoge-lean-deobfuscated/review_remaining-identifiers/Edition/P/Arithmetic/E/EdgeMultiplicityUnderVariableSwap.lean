/- Reading edition
Uses iterated Euler derivatives and vanishing moments to prove that swapping variables
preserves edge root multiplicity at the corresponding transformed positive root.
-/

module
public import P.Arithmetic.P.PolynomialValueSetsOnIntegerLattice

@[expose] public section

noncomputable section
namespace ArithmeticCore.Deduction2.BinaryValues2
open MvPolynomial
open scoped Polynomial

namespace SwapEdgeMultiplicity

def xMulDerivative (p : ℝ[X]) : ℝ[X] := Polynomial.X * Polynomial.derivative p

theorem iterate_euler_sum_monomials {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → ℝ) (j : ℕ) :
    xMulDerivative^[j] (∑ i ∈ s, Polynomial.monomial (e i) (c i)) =
      ∑ i ∈ s, Polynomial.monomial (e i) ((e i : ℝ) ^ j * c i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [xMulDerivative, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.derivative_monomial]
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · simp [h]
    · rw [Polynomial.X_mul_monomial, Nat.sub_add_cancel h]
      congr 1
      ring

theorem le_multiplicity_iff_euler_vanish {p : ℝ[X]} (hp : p ≠ 0) {a : ℝ} (ha : a ≠ 0) (k : ℕ) :
    k ≤ p.rootMultiplicity a ↔ ∀ j < k, (xMulDerivative^[j] p).eval a = 0 := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    by_cases hr : p.IsRoot a
    · have hd : Polynomial.derivative p ≠ 0 := by
        intro h0
        have hc := Polynomial.eq_C_of_natDegree_eq_zero
          (Polynomial.derivative_eq_zero.1 h0)
        apply hp
        rw [hc] at hr ⊢
        simpa using hr
      have hX : xMulDerivative p ≠ 0 := mul_ne_zero Polynomial.X_ne_zero hd
      have hm : (xMulDerivative p).rootMultiplicity a = p.rootMultiplicity a - 1 := by
        rw [xMulDerivative, Polynomial.rootMultiplicity_mul hX,
          Polynomial.derivative_rootMultiplicity_of_root hr,
          Polynomial.rootMultiplicity_eq_zero (by simpa using ha), zero_add]
      have hpos : 0 < p.rootMultiplicity a := (Polynomial.rootMultiplicity_pos hp).2 hr
      constructor
      · intro h j hj
        rcases j with _ | j
        · simpa using hr
        · rw [Function.iterate_succ_apply]
          exact (ih hX).1 (by omega) j (by omega)
      · intro h
        have := (ih hX).2 fun j hj => by
          simpa [Function.iterate_succ_apply] using h (j + 1) (by omega)
        omega
    · rw [Polynomial.rootMultiplicity_eq_zero hr]
      constructor
      · intro h
        omega
      · intro h
        exact absurd (by simpa using h 0 (by omega)) hr

def VanishingMoments {ι : Type*} (s : Finset ι) (c e x : ι → ℝ) (k : ℕ) : Prop :=
  ∀ j < k, ∑ i ∈ s, c i * e i ^ j * x i = 0

theorem vanishing_moments_iff_polynomial {ι : Type*} {s : Finset ι} {c e x : ι → ℝ} {k : ℕ} :
    VanishingMoments s c e x k ↔
      ∀ P : ℝ[X], P.natDegree < k → ∑ i ∈ s, c i * P.eval (e i) * x i = 0 := by
  constructor
  · intro h P hP
    simp_rw [Polynomial.eval_eq_sum_range, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun n hn => ?_
    have hn' := h n (by rw [Finset.mem_range] at hn; omega)
    calc ∑ i ∈ s, c i * (P.coeff n * e i ^ n) * x i
        = P.coeff n * ∑ i ∈ s, c i * e i ^ n * x i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [hn', mul_zero]
  · intro h j hj
    simpa using h (Polynomial.X ^ j) (by simpa using hj)

theorem vanishing_moments_affine {ι : Type*} {s : Finset ι} {c e x : ι → ℝ} {k : ℕ}
    (h : VanishingMoments s c e x k) (α β : ℝ) : VanishingMoments s c (fun i => α * e i + β) x k := by
  rw [vanishing_moments_iff_polynomial] at h ⊢
  intro P hP
  have hq : (P.comp (Polynomial.C α * Polynomial.X + Polynomial.C β)).natDegree ≤ P.natDegree := by
    calc _ ≤ P.natDegree * (Polynomial.C α * Polynomial.X + Polynomial.C β).natDegree :=
          Polynomial.natDegree_comp_le
      _ ≤ P.natDegree * 1 := Nat.mul_le_mul_left _ Polynomial.natDegree_linear_le
      _ = P.natDegree := mul_one _
  simpa using h _ (lt_of_le_of_lt hq hP)

theorem vanishing_moments_congr {ι : Type*} {s : Finset ι} {c e e' x x' : ι → ℝ} {k : ℕ}
    (he : ∀ i ∈ s, e i = e' i) (hx : ∀ i ∈ s, x i = x' i) :
    VanishingMoments s c e x k ↔ VanishingMoments s c e' x' k := by
  unfold VanishingMoments
  have key : ∀ j, ∑ i ∈ s, c i * e i ^ j * x i = ∑ i ∈ s, c i * e' i ^ j * x' i := fun j =>
    Finset.sum_congr rfl fun i hi => by rw [he i hi, hx i hi]
  simp_rw [key]

theorem vanishing_moments_scale_iff {ι : Type*} {s : Finset ι} {c e x : ι → ℝ} {k : ℕ} {K : ℝ}
    (hK : K ≠ 0) : VanishingMoments s c e (fun i => K * x i) k ↔ VanishingMoments s c e x k := by
  unfold VanishingMoments
  have key : ∀ j, ∑ i ∈ s, c i * e i ^ j * (K * x i) = K * ∑ i ∈ s, c i * e i ^ j * x i :=
    fun j => by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
  simp_rw [key, mul_eq_zero, hK, false_or]

theorem multiplicity_iff_vanishing_moments {ι : Type*} (s : Finset ι) (e : ι → ℕ) (c : ι → ℝ) {a : ℝ}
    (ha : a ≠ 0) (h0 : ∑ i ∈ s, Polynomial.monomial (e i) (c i) ≠ 0) (k : ℕ) :
    k ≤ (∑ i ∈ s, Polynomial.monomial (e i) (c i)).rootMultiplicity a ↔
      VanishingMoments s c (fun i => (e i : ℝ)) (fun i => a ^ e i) k := by
  rw [le_multiplicity_iff_euler_vanish h0 ha, VanishingMoments]
  refine forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [iterate_euler_sum_monomials, Polynomial.eval_finsetSum]
  refine Eq.congr_left (Finset.sum_congr rfl fun i _ => ?_)
  rw [Polynomial.eval_monomial]
  ring

theorem sum_monomials_ne_zero_of_inj_on {ι : Type*} {s : Finset ι} (e : ι → ℕ) (c : ι → ℝ)
    (he : Set.InjOn e s) {i₀ : ι} (hi₀ : i₀ ∈ s) (hc : c i₀ ≠ 0) :
    ∑ i ∈ s, Polynomial.monomial (e i) (c i) ≠ 0 := by
  intro h
  apply hc
  have hcoeff := congrArg (fun p : ℝ[X] => p.coeff (e i₀)) h
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Polynomial.coeff_zero] at hcoeff
  rw [Finset.sum_eq_single i₀ (fun b hb hb₀ => by
      have hImagesNe : e b ≠ e i₀ := fun h' => hb₀ (he hb hi₀ h')
      simp [hImagesNe]) (fun h' => absurd hi₀ h')] at hcoeff
  simpa using hcoeff

theorem map_rat_sum_monomials {ι : Type*} (s : Finset ι) (e : ι → ℕ) (g : ι → ℚ) :
    (∑ i ∈ s, Polynomial.monomial (e i) (g i)).map (algebraMap ℚ ℝ) =
      ∑ i ∈ s, Polynomial.monomial (e i) ((g i : ℝ)) := by
  simp [Polynomial.map_sum]

theorem swap_exponent_zero (m : Fin 2 →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 0 = m 1 := by
  simp

theorem swap_exponent_one (m : Fin 2 →₀ ℕ) :
    Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m 1 = m 0 := by
  simp

theorem weight_swap_reciprocal {lam : ℚ} (hLamNe4 : lam ≠ 0) (m : Fin 2 →₀ ℕ) :
    wt (1 / lam) (Finsupp.mapDomain (Equiv.swap (0 : Fin 2) 1) m) = wt lam m / lam := by
  simp only [wt, swap_exponent_zero, swap_exponent_one]
  field_simp
  ring

theorem eq_of_weight_eq_and_coord_eq {lam : ℚ} (hLamNe4 : lam ≠ 0) {m m' : Fin 2 →₀ ℕ} (h : wt lam m = wt lam m')
    (hCoordEq36 : m 0 = m' 0 ∨ m 1 = m' 1) : m = m' := by
  simp only [wt] at h
  have key : m 0 = m' 0 ∧ m 1 = m' 1 := by
    rcases hCoordEq36 with h0 | h1
    · refine ⟨h0, ?_⟩
      rw [h0] at h
      exact_mod_cast add_left_cancel h
    · refine ⟨?_, h1⟩
      rw [h1] at h
      exact_mod_cast mul_right_cancel₀ hLamNe4 (add_right_cancel h)
  ext i
  fin_cases i
  · exact key.1
  · exact key.2

theorem top_weight_swap {f : BinaryPolynomial2} {lam μ : ℚ} (h : IsMaxWeight f lam μ) (hLamPos : 0 < lam) :
    IsMaxWeight (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) := by
  obtain ⟨hle, m, hm, hWitnessSpec⟩ := h
  rw [IsMaxWeight, support_rename_of_injective (Equiv.injective _)]
  refine ⟨fun m' hm' => ?_, Finsupp.mapDomain (Equiv.swap 0 1) m, Finset.mem_image_of_mem _ hm,
    by rw [weight_swap_reciprocal hLamPos.ne', hWitnessSpec]⟩
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hm'
  rw [weight_swap_reciprocal hLamPos.ne']
  exact div_le_div_of_nonneg_right (hle m hm) hLamPos.le

theorem edge_swap_eq_sum (f : BinaryPolynomial2) {lam : ℚ} (hLamNe4 : lam ≠ 0) (μ : ℚ) :
    edgePolynomial (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam) =
      ∑ m ∈ f.support.filter (fun m => wt lam m = μ), Polynomial.monomial (m 1) (f.coeff m) := by
  unfold edgePolynomial
  rw [support_rename_of_injective (Equiv.injective _), Finset.filter_image,
    Finset.sum_image fun m _ m' _ h => Finsupp.mapDomain_injective (Equiv.injective _) h]
  refine Finset.sum_congr (Finset.filter_congr fun m _ => ?_) fun m _ => ?_
  · rw [weight_swap_reciprocal hLamNe4, div_left_inj' hLamNe4]
  · rw [coeff_rename_mapDomain _ (Equiv.injective _), swap_exponent_zero]

end SwapEdgeMultiplicity

open SwapEdgeMultiplicity in
theorem swap_preserves_edge_multiplicity : SwapPreservesSlice := by
  intro f lam μ a htop hLamNe4 ha
  have hLamNeZero : lam ≠ 0 := hLamNe4.ne'
  refine ⟨top_weight_swap htop hLamNe4, ?_⟩
  set S := f.support.filter (fun m => wt lam m = μ)
  have hF : (edgePolynomial f lam μ).map (algebraMap ℚ ℝ) =
      ∑ m ∈ S, Polynomial.monomial (m 0) ((f.coeff m : ℝ)) := map_rat_sum_monomials _ _ _
  have hG : (edgePolynomial (rename (Equiv.swap 0 1) f) (1 / lam) (μ / lam)).map (algebraMap ℚ ℝ) =
      ∑ m ∈ S, Polynomial.monomial (m 1) ((f.coeff m : ℝ)) := by
    rw [edge_swap_eq_sum f hLamNeZero]
    exact map_rat_sum_monomials _ _ _
  have hw : ∀ m ∈ S, (m 1 : ℝ) = μ - m 0 * lam := by
    intro m hm
    have h1 : ((wt lam m : ℚ) : ℝ) = (μ : ℝ) := by rw [(Finset.mem_filter.1 hm).2]
    simp only [wt, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast] at h1
    linarith
  obtain ⟨m₀, hm₀, hMZeroTop⟩ := htop.2
  have hMZeroMemS : m₀ ∈ S := Finset.mem_filter.2 ⟨hm₀, hMZeroTop⟩
  have hc₀ : (f.coeff m₀ : ℝ) ≠ 0 := by exact_mod_cast (MvPolynomial.mem_support_iff.1 hm₀)
  have hinj : ∀ i : Fin 2, (i = 0 ∨ i = 1) → Set.InjOn (fun m : Fin 2 →₀ ℕ => m i) S := by
    intro i hi m hm m' hm' hmm
    refine eq_of_weight_eq_and_coord_eq hLamNeZero
      (((Finset.mem_filter.1 hm).2).trans ((Finset.mem_filter.1 hm').2).symm) ?_
    rcases hi with rfl | rfl
    · exact Or.inl hmm
    · exact Or.inr hmm
  have hF0 := sum_monomials_ne_zero_of_inj_on (fun m : Fin 2 →₀ ℕ => m 0) (fun m => (f.coeff m : ℝ))
    (hinj 0 (Or.inl rfl)) hMZeroMemS hc₀
  have hSecondExponentSum := sum_monomials_ne_zero_of_inj_on (fun m : Fin 2 →₀ ℕ => m 1) (fun m => (f.coeff m : ℝ))
    (hinj 1 (Or.inr rfl)) hMZeroMemS hc₀
  have hb : 0 < a ^ (-(1 / lam : ℝ)) := Real.rpow_pos_of_pos ha _
  have hFirstMultiplicityIff : ∀ k, k ≤ (∑ m ∈ S, Polynomial.monomial (m 0) ((f.coeff m : ℝ))).rootMultiplicity a ↔
      VanishingMoments S (fun m => (f.coeff m : ℝ)) (fun m => (m 0 : ℝ)) (fun m => a ^ m 0) k :=
    multiplicity_iff_vanishing_moments S (fun m => m 0) _ ha.ne' hF0
  have hSecondMultiplicityIff : ∀ k, k ≤ (∑ m ∈ S, Polynomial.monomial (m 1) ((f.coeff m : ℝ))).rootMultiplicity
      (a ^ (-(1 / lam : ℝ))) ↔ VanishingMoments S (fun m => (f.coeff m : ℝ)) (fun m => (m 1 : ℝ))
        (fun m => (a ^ (-(1 / lam : ℝ))) ^ m 1) k :=
    multiplicity_iff_vanishing_moments S (fun m => m 1) _ hb.ne' hSecondExponentSum
  have hx : ∀ m ∈ S, (a ^ (-(1 / lam : ℝ))) ^ m 1 = a ^ (-((μ : ℝ) / lam)) * a ^ m 0 := by
    intro m hm
    rw [← Real.rpow_mul_natCast ha.le, ← Real.rpow_natCast a (m 0), ← Real.rpow_add ha, hw m hm]
    congr 1
    field_simp
    ring
  have he : ∀ m ∈ S, (m 1 : ℝ) = -(lam : ℝ) * m 0 + μ := fun m hm => by rw [hw m hm]; ring
  have hK : a ^ (-((μ : ℝ) / lam)) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have key : ∀ k, k ≤ (∑ m ∈ S, Polynomial.monomial (m 1) ((f.coeff m : ℝ))).rootMultiplicity
      (a ^ (-(1 / lam : ℝ))) ↔
      k ≤ (∑ m ∈ S, Polynomial.monomial (m 0) ((f.coeff m : ℝ))).rootMultiplicity a := by
    intro k
    rw [hSecondMultiplicityIff, hFirstMultiplicityIff, vanishing_moments_congr he hx, vanishing_moments_scale_iff hK]
    constructor
    · intro h
      refine (vanishing_moments_congr (fun m _ => ?_) (fun _ _ => rfl)).1
        (vanishing_moments_affine h (-1 / (lam : ℝ)) ((μ : ℝ) / lam))
      field_simp
      ring
    · intro h
      exact vanishing_moments_affine h _ _
  unfold edgeRootMultiplicity
  rw [hF, hG]
  exact le_antisymm ((key _).1 le_rfl) ((key _).2 le_rfl)

end ArithmeticCore.Deduction2.BinaryValues2
