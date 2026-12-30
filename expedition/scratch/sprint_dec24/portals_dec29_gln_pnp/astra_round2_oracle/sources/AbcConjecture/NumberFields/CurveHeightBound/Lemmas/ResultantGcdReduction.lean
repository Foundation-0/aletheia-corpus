import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.BinaryForms
import AbcConjecture.NumberFields.CurveHeightBound.Lemmas.ResultantHomogeneous
import AbcConjecture.NumberFields.UniformInequality.RelationBounds

noncomputable section
namespace AbcNumberFields.D
open NumberField Polynomial AbcFoundations
open AbcFoundations.JetTheory (Kb)

section Derivative
variable {R : Type} [CommRing R]

def dvR (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) : (MvPolynomial (Fin 2) R)[X] :=
  ∑ j ∈ G.support, monomial j (MvPolynomial.pderiv i (G.coeff j))

def partialDerivativeCombination (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) :
    (MvPolynomial (Fin 2) R)[X] :=
  C (MvPolynomial.C α) * dvR 0 G + C (MvPolynomial.C β) * dvR 1 G + C lam * derivative G

theorem partialDerivativeCombination_eq_derivCombination {K : Type} [Field K] (G : (BinaryFormRing K)[X]) (α β : K) (lam : BinaryFormRing K) : partialDerivativeCombination G α β lam = fD G α β lam :=
  rfl

theorem coeff_coeffwisePderiv_ring (i : Fin 2) (G : (MvPolynomial (Fin 2) R)[X]) (j : ℕ) :
    (dvR i G).coeff j = MvPolynomial.pderiv i (G.coeff j) := by
  rw [dvR, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, map_zero]

theorem coeff_partialDerivativeCombination (G : (MvPolynomial (Fin 2) R)[X]) (α β : R) (lam : MvPolynomial (Fin 2) R) (j : ℕ) :
    (partialDerivativeCombination G α β lam).coeff j = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff j) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff j) + lam * (G.coeff (j + 1) * ((j : MvPolynomial (Fin 2) R) + 1)) := by
  simp only [partialDerivativeCombination, Polynomial.coeff_add, Polynomial.coeff_C_mul, coeff_coeffwisePderiv_ring, Polynomial.coeff_derivative]

theorem partialDerivativeCombination_map {S : Type} [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) (α β : R)
    (lam : MvPolynomial (Fin 2) R) :
    (partialDerivativeCombination G α β lam).map (MvPolynomial.map f) =
      partialDerivativeCombination (G.map (MvPolynomial.map f)) (f α) (f β) (MvPolynomial.map f lam) := by
  ext1 j
  simp only [Polynomial.coeff_map, coeff_partialDerivativeCombination, map_add, map_mul, MvPolynomial.map_C, MvPolynomial.pderiv_map,
    map_natCast, map_one]

private theorem isHomogeneous_coeff_derivative {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsMonicWeightedForm a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [Polynomial.coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc]
    have := (hG.hom (i + 1) hi).mul (MvPolynomial.isHomogeneous_C (Fin 2) ((i : R) + 1))
    rw [add_zero, show N - (i + 1) = N - 1 - i by omega, Nat.mul_sub] at this
    exact this
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

private theorem coeff_derivative_eq_zero {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsMonicWeightedForm a N G) {i : ℕ}
    (hi : N ≤ i) : (derivative G).coeff i = 0 := by
  rw [Polynomial.coeff_derivative, Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem coeff_partialDerivativeCombination_eq_zero {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsMonicWeightedForm a N G) {α β : R}
    {lam : MvPolynomial (Fin 2) R} {i : ℕ} (hi : N ≤ i) : (partialDerivativeCombination G α β lam).coeff i = 0 := by
  have hc0 : G.coeff (i + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)
  have hp : ∀ k : Fin 2, MvPolynomial.pderiv k (G.coeff i) = 0 := by
    intro k
    rcases eq_or_lt_of_le hi with h | h
    · rw [← h, ← hG.deg, hG.monic.coeff_natDegree]
      exact Derivation.map_one_eq_zero _
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h), map_zero]
  rw [coeff_partialDerivativeCombination, hp 0, hp 1, hc0]
  simp

private theorem isHomogeneous_of_eq {φ : MvPolynomial (Fin 2) R} {m n : ℕ} (h : φ.IsHomogeneous m) (e : m = n) :
    φ.IsHomogeneous n :=
  e ▸ h

theorem isHomogeneous_coeff_partialDerivativeCombination {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]} (hG : IsMonicWeightedForm a N G) (ha : 1 ≤ a)
    {lam : MvPolynomial (Fin 2) R} (hlam : lam.IsHomogeneous (a - 1)) (α β : R) (i : ℕ) :
    ((partialDerivativeCombination G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  rw [coeff_partialDerivativeCombination]
  by_cases hi : i < N
  · obtain ⟨q, rfl⟩ : ∃ q, N = i + 1 + q := ⟨N - i - 1, by omega⟩
    have e1 : a * (i + 1 + q - i) = a * i + a + a * q - a * i := by
      rw [show i + 1 + q - i = q + 1 by omega]
      ring_nf
      omega
    have e2 : a * (i + 1 + q) = a * i + a + a * q := by ring
    have e3 : a * (i + 1 + q - (i + 1)) = a * q := by rw [show i + 1 + q - (i + 1) = q by omega]
    have hGi := hG.hom i (by omega)
    have hG1 := hG.hom (i + 1) (by omega)
    rw [e3] at hG1
    rw [e1] at hGi
    have hc : ((i : MvPolynomial (Fin 2) R) + 1) = MvPolynomial.C ((i : R) + 1) := by simp
    rw [hc, e2]
    generalize a * i = x at *
    generalize a * q = y at *
    have t1 := isHomogeneous_of_eq ((MvPolynomial.isHomogeneous_C _ α).mul (hGi.pderiv (i := 0)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t2 := isHomogeneous_of_eq ((MvPolynomial.isHomogeneous_C _ β).mul (hGi.pderiv (i := 1)))
      (show 0 + (x + a + y - x - 1) = x + a + y - 1 - x by omega)
    have t3 := isHomogeneous_of_eq (hlam.mul (hG1.mul (MvPolynomial.isHomogeneous_C _ ((i : R) + 1))))
      (show a - 1 + (y + 0) = x + a + y - 1 - x by omega)
    exact (t1.add t2).add t3
  · rw [← coeff_partialDerivativeCombination, coeff_partialDerivativeCombination_eq_zero hG (not_lt.1 hi)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem ringForm_of_form {K : Type} [Field K] {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) : IsMonicWeightedForm a N G :=
  ⟨hG.monic, hG.deg, hG.hom⟩

theorem res_derivative_isHomogeneous {K : Type} [Field K] {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) :
    (res G (derivative G)).IsHomogeneous (N * (a * (N - 1))) :=
  res_isHomogeneous hG (isHomogeneous_coeff_derivative (ringForm_of_form hG))
    (fun i hi => coeff_derivative_eq_zero (ringForm_of_form hG) (by have := Nat.lt_of_mul_lt_mul_left hi; omega))

theorem resultant_derivCombination_isHomogeneous {K : Type} [Field K] {a N : ℕ} {G : (BinaryFormRing K)[X]} (hG : Form a N G) (ha : 1 ≤ a)
    {lam : BinaryFormRing K} (hlam : lam.IsHomogeneous (a - 1)) (α β : K) :
    (res G (fD G α β lam)).IsHomogeneous (N * (a * N - 1)) := by
  rw [← partialDerivativeCombination_eq_derivCombination]
  refine res_isHomogeneous hG (isHomogeneous_coeff_partialDerivativeCombination (ringForm_of_form hG) ha hlam α β) (fun i hi => ?_)
  refine coeff_partialDerivativeCombination_eq_zero (ringForm_of_form hG) ?_
  by_contra h
  have h1 := Nat.mul_le_mul_left a (show i + 1 ≤ N by omega)
  rw [Nat.mul_add, mul_one] at h1
  generalize a * i = x at *
  generalize a * N = y at *
  omega

end Derivative

section Sizes
variable {F : Type} [Field F] [NumberField F]

private theorem house_zero' : house (0 : F) = 0 := by simp [house]

private theorem house_sum_le {ι : Type} (s : Finset ι) (f : ι → F) : house (∑ i ∈ s, f i) ≤ ∑ i ∈ s, house (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [house_zero']
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj]
    exact (house_add_le _ _).trans (add_le_add_right ih _)

private theorem house_natCast_le (n : ℕ) : house (n : F) ≤ n := by
  refine (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg n)).2 fun φ => ?_
  have : (canonicalEmbedding F (n : F)) φ = (n : ℂ) := by simp
  rw [this, Complex.norm_natCast]

private theorem house_le_exp {x : F} {b : ℝ} (h : Real.log (max 1 (house x)) ≤ b) : house x ≤ Real.exp b := by
  calc house x ≤ max 1 (house x) := le_max_right _ _
    _ = Real.exp (Real.log (max 1 (house x))) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp b := Real.exp_le_exp.2 h

theorem logHouse_mul_le (x y : F) :
    Real.log (max 1 (house (x * y))) ≤ Real.log (max 1 (house x)) + Real.log (max 1 (house y)) := by
  rw [← Real.log_mul (by positivity) (by positivity)]
  refine Real.log_le_log (by positivity) (max_le ?_ ?_)
  · exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) (le_max_left _ _)
  · exact (house_mul_le x y).trans (mul_le_mul (le_max_right _ _) (le_max_right _ _) (house_nonneg _) (by positivity))

theorem logHouse_sum_le {ι : Type} (s : Finset ι) (f : ι → F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house (f i))) ≤ b) :
    Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ b + s.card := by
  have h1 : house (∑ i ∈ s, f i) ≤ s.card * Real.exp b := by
    refine (house_sum_le s f).trans ?_
    calc ∑ i ∈ s, house (f i) ≤ ∑ _i ∈ s, Real.exp b := Finset.sum_le_sum fun i hi => house_le_exp (h i hi)
      _ = s.card * Real.exp b := by rw [Finset.sum_const, nsmul_eq_mul]
  have h2 : max 1 (house (∑ i ∈ s, f i)) ≤ (s.card + 1) * Real.exp b := by
    have := Real.one_le_exp hb
    refine max_le ?_ ?_ <;> nlinarith [Real.exp_pos b]
  calc Real.log (max 1 (house (∑ i ∈ s, f i))) ≤ Real.log ((s.card + 1) * Real.exp b) :=
        Real.log_le_log (by positivity) h2
    _ = Real.log (s.card + 1) + b := by rw [Real.log_mul (by positivity) (Real.exp_pos b).ne', Real.log_exp]
    _ ≤ b + s.card := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < s.card + 1 by positivity)
        linarith

theorem logHouse_add_le {x y : F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house x)) ≤ b)
    (hy : Real.log (max 1 (house y)) ≤ b) : Real.log (max 1 (house (x + y))) ≤ b + 2 := by
  have := logHouse_sum_le (Finset.univ : Finset (Fin 2)) ![x, y] hb (fun i _ => by fin_cases i <;> simpa)
  simpa [Fin.sum_univ_two] using this

theorem logHouse_natCast_le (n : ℕ) : Real.log (max 1 (house (n : F))) ≤ n := by
  have h := house_natCast_le (F := F) n
  calc Real.log (max 1 (house (n : F))) ≤ Real.log (max 1 (n : ℝ)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le_max le_rfl h)
    _ ≤ max 1 (n : ℝ) - 1 := Real.log_le_sub_one_of_pos (lt_of_lt_of_le one_pos (le_max_left _ _))
    _ ≤ n := by rcases le_total (1 : ℝ) n with h' | h' <;> simp [h']

private theorem card_support_le {R : Type} [CommRing R] {P : MvPolynomial (Fin 2) R} {n : ℕ} (hP : P.IsHomogeneous n) :
    P.support.card ≤ n + 1 := by
  have hsub : P.support ⊆ (Finset.range (n + 1)).image (fun j => Finsupp.single 0 (n - j) + Finsupp.single 1 j) := by
    intro m hm
    have h := add_eq_of_mem_support hP hm
    rw [Finset.mem_image]
    refine ⟨m 1, Finset.mem_range.2 (by omega), ?_⟩
    ext i
    fin_cases i <;> simp <;> omega
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

theorem add_le_of_mem_support {R : Type} [CommRing R] {a N : ℕ} {G : (MvPolynomial (Fin 2) R)[X]}
    (hG : IsMonicWeightedForm a N G) (i : ℕ) {m : Fin 2 →₀ ℕ} (hm : m ∈ (G.coeff i).support) : m 0 + m 1 ≤ a * N := by
  by_cases hi : i ≤ N
  · rw [add_eq_of_mem_support (hG.hom i hi) hm]
    exact Nat.mul_le_mul_left a (Nat.sub_le N i)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hm
    simp at hm

theorem logHouse_coeff_derivative_le {a N : ℕ} {Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsMonicWeightedForm a N Gi) {Λ : ℝ}
    (hΛ : 0 ≤ Λ) (hcG : ∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ)
    (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((derivative Gi).coeff i).coeff m : 𝓞 F) : F))) ≤ Λ + N := by
  have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
  rw [Polynomial.coeff_derivative, hc, mul_comm, MvPolynomial.coeff_C_mul]
  by_cases hi : i + 1 ≤ N
  · have h1 := logHouse_mul_le ((i : F) + 1) (((Gi.coeff (i + 1)).coeff m : 𝓞 F) : F)
    have h3 : Real.log (max 1 (house ((i : F) + 1))) ≤ N := by
      have := logHouse_natCast_le (F := F) (i + 1)
      push_cast at this
      exact this.trans (by exact_mod_cast hi)
    push_cast
    linarith [hcG (i + 1) m]
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
    have h0 : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [house_zero']
    simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
    rw [h0]
    positivity

theorem logHouse_coe_zero : Real.log (max 1 (house ((0 : 𝓞 F) : F))) = 0 := by simp [house_zero']

theorem logHouse_coe_mul_le (x y : 𝓞 F) : Real.log (max 1 (house ((x * y : 𝓞 F) : F))) ≤
    Real.log (max 1 (house ((x : 𝓞 F) : F))) + Real.log (max 1 (house ((y : 𝓞 F) : F))) := by
  have h : ((x * y : 𝓞 F) : F) = (x : F) * (y : F) := map_mul (algebraMap (𝓞 F) F) x y
  rw [h]
  exact logHouse_mul_le _ _

theorem logHouse_coe_add_le {x y : 𝓞 F} {b : ℝ} (hb : 0 ≤ b) (hx : Real.log (max 1 (house ((x : 𝓞 F) : F))) ≤ b)
    (hy : Real.log (max 1 (house ((y : 𝓞 F) : F))) ≤ b) : Real.log (max 1 (house ((x + y : 𝓞 F) : F))) ≤ b + 2 := by
  have h : ((x + y : 𝓞 F) : F) = (x : F) + (y : F) := map_add (algebraMap (𝓞 F) F) x y
  rw [h]
  exact logHouse_add_le hb hx hy

theorem logHouse_coe_sum_le {ι : Type} (s : Finset ι) (f : ι → 𝓞 F) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ i ∈ s, Real.log (max 1 (house ((f i : 𝓞 F) : F))) ≤ b) :
    Real.log (max 1 (house ((∑ i ∈ s, f i : 𝓞 F) : F))) ≤ b + s.card := by
  have h' : ((∑ i ∈ s, f i : 𝓞 F) : F) = ∑ i ∈ s, ((f i : 𝓞 F) : F) := map_sum (algebraMap (𝓞 F) F) f s
  rw [h']
  exact logHouse_sum_le s _ hb h

theorem logHouse_coe_natCast_add_one_le (n : ℕ) : Real.log (max 1 (house (((n : 𝓞 F) + 1 : 𝓞 F) : F))) ≤ n + 1 := by
  have h : (((n : 𝓞 F) + 1 : 𝓞 F) : F) = ((n + 1 : ℕ) : F) := by
    rw [← Nat.cast_succ]
    exact map_natCast (algebraMap (𝓞 F) F) (n + 1)
  rw [h]
  exact_mod_cast logHouse_natCast_le (F := F) (n + 1)

theorem logHouse_coeff_partialDerivativeCombination_le {a N : ℕ} {Gi : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : IsMonicWeightedForm a N Gi) (ha : 1 ≤ a)
    {α β : 𝓞 F} {lam : MvPolynomial (Fin 2) (𝓞 F)} (hlam : lam.IsHomogeneous (a - 1)) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hcG : ∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ Λ)
    (hα : Real.log (max 1 (house ((α : 𝓞 F) : F))) ≤ Λ) (hβ : Real.log (max 1 (house ((β : 𝓞 F) : F))) ≤ Λ)
    (hl : ∀ m, Real.log (max 1 (house ((lam.coeff m : 𝓞 F) : F))) ≤ Λ) (i : ℕ) (m : Fin 2 →₀ ℕ) :
    Real.log (max 1 (house ((((partialDerivativeCombination Gi α β lam).coeff i).coeff m : 𝓞 F) : F))) ≤
      2 * Λ + (a * N + N + a + 4 : ℕ) := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have ha' : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  set b : ℝ := 2 * Λ + ((a : ℝ) * N + N + a) with hb
  have hb0 : 0 ≤ b := by positivity
  have haN : 0 ≤ (a : ℝ) * N := by positivity
  have hT : ∀ (k : Fin 2) (γ : 𝓞 F), Real.log (max 1 (house ((γ : 𝓞 F) : F))) ≤ Λ →
      Real.log (max 1 (house (((MvPolynomial.C γ * MvPolynomial.pderiv k (Gi.coeff i)).coeff m : 𝓞 F) : F))) ≤ b := by
    intro k γ hγ
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]
    by_cases hc : (Gi.coeff i).coeff (m + Finsupp.single k 1) = 0
    · rw [hc, zero_mul, mul_zero, logHouse_coe_zero]
      exact hb0
    · have hmem : m + Finsupp.single k 1 ∈ (Gi.coeff i).support := MvPolynomial.mem_support_iff.2 hc
      have hdeg := add_le_of_mem_support hG i hmem
      have hmk : m k + 1 ≤ a * N := by
        fin_cases k <;> simp at hdeg ⊢ <;> omega
      have h1 := logHouse_coe_mul_le γ ((Gi.coeff i).coeff (m + Finsupp.single k 1) * ((m k : 𝓞 F) + 1))
      have h2 := logHouse_coe_mul_le ((Gi.coeff i).coeff (m + Finsupp.single k 1)) ((m k : 𝓞 F) + 1)
      have h3 := logHouse_coe_natCast_add_one_le (F := F) (m k)
      have h4 : ((m k : ℕ) : ℝ) + 1 ≤ (a : ℝ) * N := by exact_mod_cast hmk
      linarith [hcG i (m + Finsupp.single k 1)]
  have hL : Real.log (max 1 (house (((lam * (Gi.coeff (i + 1) * ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1))).coeff m :
      𝓞 F) : F))) ≤ b + 2 := by
    have hc : ((i : MvPolynomial (Fin 2) (𝓞 F)) + 1) = MvPolynomial.C ((i : 𝓞 F) + 1) := by simp
    rw [hc]
    conv_lhs => rw [← MvPolynomial.support_sum_monomial_coeff lam, Finset.sum_mul, MvPolynomial.coeff_sum]
    have hcard : (lam.support.card : ℝ) ≤ a := by
      have := card_support_le hlam
      exact_mod_cast (show lam.support.card ≤ a by omega)
    have hs := logHouse_coe_sum_le lam.support
      (fun v => (MvPolynomial.monomial v (lam.coeff v) * (Gi.coeff (i + 1) * MvPolynomial.C ((i : 𝓞 F) + 1))).coeff m)
      (b := 2 * Λ + N) (by positivity) (fun v _ => ?_)
    · linarith
    rw [MvPolynomial.coeff_monomial_mul']
    split_ifs with hv
    · rw [mul_comm (Gi.coeff (i + 1)), MvPolynomial.coeff_C_mul]
      by_cases hi : i + 1 ≤ N
      · have h1 := logHouse_coe_mul_le (lam.coeff v) (((i : 𝓞 F) + 1) * (Gi.coeff (i + 1)).coeff (m - v))
        have h2 := logHouse_coe_mul_le ((i : 𝓞 F) + 1) ((Gi.coeff (i + 1)).coeff (m - v))
        have h3 := logHouse_coe_natCast_add_one_le (F := F) i
        have h4 : (i : ℝ) + 1 ≤ N := by exact_mod_cast hi
        linarith [hl v, hcG (i + 1) (m - v)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]
        simp only [MvPolynomial.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
        rw [logHouse_coe_zero]
        positivity
    · rw [logHouse_coe_zero]
      positivity
  rw [coeff_partialDerivativeCombination, MvPolynomial.coeff_add, MvPolynomial.coeff_add]
  have h12 := logHouse_coe_add_le hb0 (hT 0 α hα) (hT 1 β hβ)
  have h123 := logHouse_coe_add_le (by positivity) h12 hL
  have hcast : ((a * N + N + a + 4 : ℕ) : ℝ) = (a : ℝ) * N + N + a + 4 := by push_cast; ring
  rw [hcast]
  linarith

end Sizes

section Main

private theorem isHomogeneous_of_map_injective {R S : Type} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : Function.Injective f) {φ : MvPolynomial (Fin 2) R} {n : ℕ} (h : (MvPolynomial.map f φ).IsHomogeneous n) :
    φ.IsHomogeneous n := fun d hd => h (by rwa [MvPolynomial.coeff_map, ne_eq, map_eq_zero_iff f hf])

private theorem reduceAt_eq_map {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (σ : 𝓞 F →+* WittVector p (Kb p)) (G : (MvPolynomial (Fin 2) (𝓞 F))[X]) :
    reduceAt σ G = G.map (MvPolynomial.map (wittReduction.comp σ)) := by
  rw [reduceAt, Polynomial.map_map]
  congr 1
  ext <;> simp

def sylvesterSize (a N : ℕ) : ℕ := N * (a * N - 1) + N * (a * (N - 1))

def gcdConst (cr : ℕ → ℕ → ℕ → ℕ) (a N d : ℕ) : ℕ :=
  d * (2 * sylvesterSize a N + 2) * (cr a N d * (a * N + N + a + 6) + 2 * sylvesterSize a N + 3)

theorem gcdReduction_of {cr : ℕ → ℕ → ℕ → ℕ} (hrk : RankReduction) (hmap : ResMap) (hsz : ResSz cr) :
    GcdReduction (gcdConst cr) := by
  intro a N d F _ _ hd Gi α₁ β₁ lam₁ Λ hΛ hFR hDat h01 hcG hcα hcβ hcl
  classical
  have hιinj : Function.Injective (algebraMap (𝓞 F) F) := IsFractionRing.injective (𝓞 F) F
  obtain ⟨e, he⟩ : ∃ e, N * (a * N - 1) = e := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D, N * (a * (N - 1)) = D := ⟨_, rfl⟩
  have hS : sylvesterSize a N = e + D := by rw [sylvesterSize, he, hD]
  have hΔmap : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultantOverRing Gi (derivative Gi)) =
      res (Gi.map (MvPolynomial.map f)) (derivative (Gi.map (MvPolynomial.map f))) := by
    intro K _ f
    rw [hmap (𝓞 F) K f Gi (derivative Gi) hFR.monic, Polynomial.derivative_map]
    rfl
  have hΦmap : ∀ (K : Type) [Field K] (f : 𝓞 F →+* K), MvPolynomial.map f (resultantOverRing Gi (partialDerivativeCombination Gi α₁ β₁ lam₁)) =
      res (Gi.map (MvPolynomial.map f)) (fD (Gi.map (MvPolynomial.map f)) (f α₁) (f β₁) (MvPolynomial.map f lam₁)) := by
    intro K _ f
    rw [hmap (𝓞 F) K f Gi _ hFR.monic, partialDerivativeCombination_map]
    rfl
  have hΔF := hΔmap F (algebraMap (𝓞 F) F)
  have hΦF := hΦmap F (algebraMap (𝓞 F) F)
  have hΔFh := res_derivative_isHomogeneous hDat.form
  have hΦFh := resultant_derivCombination_isHomogeneous hDat.form hDat.a1 hDat.dataLamIsHomogeneous (α₁ : F) (β₁ : F)
  rw [hD] at hΔFh
  rw [he] at hΦFh
  have hΔih : (resultantOverRing Gi (derivative Gi)).IsHomogeneous D := isHomogeneous_of_map_injective hιinj (by rw [hΔF]; exact hΔFh)
  have hΦih : (resultantOverRing Gi (partialDerivativeCombination Gi α₁ β₁ lam₁)).IsHomogeneous e :=
    isHomogeneous_of_map_injective hιinj (by rw [hΦF]; exact hΦFh)
  have hlamh : lam₁.IsHomogeneous (a - 1) := isHomogeneous_of_map_injective hιinj hDat.dataLamIsHomogeneous
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hB0 : (0 : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hBN : (N : ℝ) ≤ ((a * N + N + a + 4 : ℕ) : ℝ) := by exact_mod_cast (show N ≤ a * N + N + a + 4 by omega)
  set L : ℝ := 2 * Λ + ((a * N + N + a + 4 : ℕ) : ℝ) with hL
  have hL0 : 0 ≤ L := by positivity
  have hcGL : ∀ i m, Real.log (max 1 (house (((Gi.coeff i).coeff m : 𝓞 F) : F))) ≤ L := fun i m => by
    have := hcG i m
    linarith
  have hsΔ := hsz a N d F hd Gi (derivative Gi) L hL0 hFR
    ((Polynomial.natDegree_derivative_le Gi).trans (by rw [hFR.deg]; omega))
    (fun i => (isHomogeneous_coeff_derivative hFR i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le N 1))))
    hcGL (fun i m => by have := logHouse_coeff_derivative_le hFR hΛ hcG i m; linarith)
  have hsΦ := hsz a N d F hd Gi (partialDerivativeCombination Gi α₁ β₁ lam₁) L hL0 hFR
    (Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun i hi => coeff_partialDerivativeCombination_eq_zero hFR hi.le)
    (fun i => (isHomogeneous_coeff_partialDerivativeCombination hFR hDat.a1 hlamh α₁ β₁ i).totalDegree_le.trans
      ((Nat.sub_le _ _).trans (Nat.sub_le _ _)))
    hcGL (fun i m => by have := logHouse_coeff_partialDerivativeCombination_le hFR hDat.a1 hlamh hΛ hcG hcα hcβ hcl i m; linarith)
  set l : ℝ := (cr a N d : ℝ) * (1 + L) with hl
  have hl0 : 0 ≤ l := by positivity
  have hentry : ∀ P : MvPolynomial (Fin 2) (𝓞 F), ∀ n, P.IsHomogeneous n →
      (∀ m, Real.log (max 1 (house ((P.coeff m : 𝓞 F) : F))) ≤ l) →
      ∀ k, Real.log (max 1 (house (((dehomogenize P).coeff k : 𝓞 F) : F))) ≤ l := by
    intro P n hP hb k
    obtain ⟨m, hm⟩ := exists_coeff_dehomogenize hP k
    rw [hm]
    exact hb m
  set A := sylvesterMatrix e D (dehomogenize (resultantOverRing Gi (derivative Gi))) (dehomogenize (resultantOverRing Gi (partialDerivativeCombination Gi α₁ β₁ lam₁)))
    with hA
  have hAb : ∀ i j, Real.log (max 1 (house ((A i j : 𝓞 F) : F))) ≤ l := by
    intro i j
    induction j using Fin.addCases with
    | left j =>
      simp only [hA, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_left]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hΔih hsΔ _
      · rw [logHouse_coe_zero]
        exact hl0
    | right j =>
      simp only [hA, sylvesterMatrix, Matrix.of_apply, sylvesterColumn, Fin.addCases_right]
      rw [Polynomial.coeff_X_pow_mul']
      split_ifs
      · exact hentry _ _ hΦih hsΦ _
      · rw [logHouse_coe_zero]
        exact hl0
  obtain ⟨E₁, hE₁, hlE₁, hE₁K⟩ := hrk d F hd (e + D) (e + D) A l hl0 hAb
  set A₀ : Matrix (Fin 1) (Fin 1) (𝓞 F) := Matrix.of fun _ _ => (dehomogenize (resultantOverRing Gi (derivative Gi))).coeff D
    with hA₀
  obtain ⟨E₂, hE₂, hlE₂, hE₂K⟩ := hrk d F hd 1 1 A₀ l hl0 (fun _ _ => hentry _ _ hΔih hsΔ D)
  refine ⟨E₁ * E₂, mul_ne_zero hE₁ hE₂, ?_, ?_⟩
  ·
    have hw : (1 : ℝ) ≤ 1 + Λ := by linarith
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have hM0 : (0 : ℝ) ≤ ((e + D : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcr0 : (0 : ℝ) ≤ (cr a N d : ℝ) := Nat.cast_nonneg _
    set C : ℝ := (cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) with hC
    have hC0 : 0 ≤ C := by positivity
    have hlC : l ≤ C * (1 + Λ) := by
      have h1 : (1 : ℝ) + L ≤ (((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ) := by
        rw [hL]
        nlinarith
      calc l = (cr a N d : ℝ) * (1 + L) := rfl
        _ ≤ (cr a N d : ℝ) * ((((a * N + N + a + 4 : ℕ) : ℝ) + 2) * (1 + Λ)) :=
          mul_le_mul_of_nonneg_left h1 hcr0
        _ = C * (1 + Λ) := by rw [hC]; ring
    have hlog1 : Real.log (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ) + 1 by positivity)
      nlinarith
    have hlog2 : Real.log (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1) ≤ (2 * ((e + D : ℕ) : ℝ) + 3) * (1 + Λ) := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ) + 1 by positivity)
      push_cast at this ⊢
      nlinarith
    have h1 : lp E₁ ≤ (d : ℝ) * (((e + D : ℕ) : ℝ) + ((e + D : ℕ) : ℝ)) *
        ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hlE₁.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have h2 : lp E₂ ≤ (d : ℝ) * (((1 : ℕ) : ℝ) + ((1 : ℕ) : ℝ)) * ((C + (2 * ((e + D : ℕ) : ℝ) + 3)) * (1 + Λ)) :=
      hlE₂.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
    have hG : ((gcdConst cr a N d : ℕ) : ℝ) = (d : ℝ) * (2 * ((e + D : ℕ) : ℝ) + 2) *
        ((cr a N d : ℝ) * (((a * N + N + a + 4 : ℕ) : ℝ) + 2) + 2 * ((e + D : ℕ) : ℝ) + 3) := by
      simp only [gcdConst, hS]
      push_cast
      ring
    calc lp (E₁ * E₂) ≤ lp E₁ + lp E₂ := UniformInequality.lp_mul_le _ _
      _ ≤ _ := add_le_add h1 h2
      _ = ((gcdConst cr a N d : ℕ) : ℝ) * (1 + Λ) := by
        rw [hG, hC]
        push_cast
        ring
  ·
    intro p _ σ hpE _ h hh1 hh2
    set φp : 𝓞 F →+* Kb p := wittReduction.comp σ with hφp
    have hE1p : ((E₁ : ℤ) : Kb p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (Kb p) p] at h0
      exact hpE (dvd_mul_of_dvd_left h0 _)
    have hE2p : ((E₂ : ℤ) : Kb p) ≠ 0 := by
      intro h0
      rw [CharP.intCast_eq_zero_iff (Kb p) p] at h0
      exact hpE (dvd_mul_of_dvd_right h0 _)
    have hred := reduceAt_eq_map σ Gi
    have hΔp : MvPolynomial.map φp (resultantOverRing Gi (derivative Gi)) =
        res (reduceAt σ Gi) (derivative (reduceAt σ Gi)) := by
      rw [hred]
      exact hΔmap (Kb p) φp
    have hΦp : MvPolynomial.map φp (resultantOverRing Gi (partialDerivativeCombination Gi α₁ β₁ lam₁)) = res (reduceAt σ Gi)
        (fD (reduceAt σ Gi) (wittReduction (σ α₁)) (wittReduction (σ β₁)) (lam₁.map (wittReduction.comp σ))) := by
      rw [hred]
      exact hΦmap (Kb p) φp
    rw [← hΔp] at hh1
    rw [← hΦp] at hh2
    have hΔph := hΔih.map φp
    have hΦph := hΦih.map φp
    have hentryF : algebraMap (𝓞 F) F ((dehomogenize (resultantOverRing Gi (derivative Gi))).coeff D) ≠ 0 := by
      rw [← Polynomial.coeff_map, map_dehomogenize, hΔF, ← eval_zero_one_eq_coeff hΔFh]
      exact h01
    have h01p : MvPolynomial.eval ![0, 1] (MvPolynomial.map φp (resultantOverRing Gi (derivative Gi))) ≠ 0 := by
      rw [eval_zero_one_eq_coeff hΔph, ← map_dehomogenize, Polynomial.coeff_map]
      intro h0
      have hr := hE₂K (Kb p) φp hE2p
      have hz : A₀.map φp = 0 := by
        ext i j
        simp [hA₀, h0]
      rw [hz, Matrix.rank_zero] at hr
      have hunit : IsUnit (A₀.map (algebraMap (𝓞 F) F)) := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
        exact isUnit_iff_ne_zero.2 (by simpa [hA₀] using hentryF)
      rw [Matrix.rank_of_isUnit _ hunit] at hr
      simp at hr
    have hk1 := totalDegree_le_natDegree_of_dvd hΔph h01p hh1
    have hδp0 : dehomogenize (MvPolynomial.map φp (resultantOverRing Gi (derivative Gi))) ≠ 0 := by
      intro h0
      apply h01p
      rw [eval_zero_one_eq_coeff hΔph, h0, Polynomial.coeff_zero]
    have hD1 := natDegree_add_rank_le (e := e) ((natDegree_dehomogenize_le _).trans hΔph.totalDegree_le) hδp0
      ((natDegree_dehomogenize_le _).trans hΦph.totalDegree_le) (map_dvd dehomogenize hh1) (map_dvd dehomogenize hh2)
    have hAp : A.map φp = sylvesterMatrix e D (dehomogenize (MvPolynomial.map φp (resultantOverRing Gi (derivative Gi))))
        (dehomogenize (MvPolynomial.map φp (resultantOverRing Gi (partialDerivativeCombination Gi α₁ β₁ lam₁)))) := by
      rw [hA, sylvesterMatrix_map, map_dehomogenize, map_dehomogenize]
    have hAF : A.map (algebraMap (𝓞 F) F) = sylvesterMatrix e D
        (dehomogenize (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))))
        (dehomogenize (res (toFieldPoly Gi) (fD (toFieldPoly Gi) (α₁ : F) (β₁ : F) (lam₁.map (algebraMap (𝓞 F) F))))) := by
      rw [hA, sylvesterMatrix_map, map_dehomogenize, map_dehomogenize, hΔF, hΦF]
    have hcF : (dehomogenize (res (toFieldPoly Gi) (derivative (toFieldPoly Gi)))).coeff D ≠ 0 := by
      rw [← eval_zero_one_eq_coeff hΔFh]
      exact h01
    have hδF : (dehomogenize (res (toFieldPoly Gi) (derivative (toFieldPoly Gi)))).natDegree = D :=
      Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ((natDegree_dehomogenize_le _).trans hΔFh.totalDegree_le) hcF
    have hδF0 : dehomogenize (res (toFieldPoly Gi) (derivative (toFieldPoly Gi))) ≠ 0 := by
      intro h0
      rw [h0, Polynomial.coeff_zero] at hcF
      exact hcF rfl
    have hD2 := le_natDegree_gcd_add_rank (e := e) hδF hδF0 ((natDegree_dehomogenize_le _).trans hΦFh.totalDegree_le)
    have hC := natDegree_gcd_lt hΔFh hΦFh hDat.R hδF0
    have hrank := hE₁K (Kb p) φp hE1p
    rw [hAp, hAF] at hrank
    omega

end Main

end AbcNumberFields.D
