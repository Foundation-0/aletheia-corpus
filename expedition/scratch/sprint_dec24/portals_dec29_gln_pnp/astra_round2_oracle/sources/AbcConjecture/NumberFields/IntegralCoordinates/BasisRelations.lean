module
public import AbcConjecture.NumberFields.IntegralCoordinates.Statements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields
namespace ExistsBasisRelationsAux
open AbcFoundations MvPolynomial NumberField

section House
variable {F : Type} [Field F] [NumberField F]

theorem hmul (x y : F) : house (x * y) ≤ house x * house y := by
  unfold house
  rw [map_mul]
  exact norm_mul_le _ _

theorem hnonneg (x : F) : 0 ≤ house x := by
  unfold house
  exact norm_nonneg _

theorem hsum {α : Type} (s : Finset α) (f : α → F) : house (∑ a ∈ s, f a) ≤ ∑ a ∈ s, house (f a) := by
  unfold house
  rw [map_sum]
  exact norm_sum_le _ _

theorem hint (n : ℤ) : house ((n : F)) ≤ |(n : ℝ)| := by
  unfold house
  rw [map_intCast]
  refine (pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 (fun i => ?_)
  simp

theorem hzero : house (0 : F) = 0 := by
  unfold house
  simp

theorem hone : house (1 : F) ≤ 1 := by
  have := hint (F := F) 1
  simpa using this

theorem hpow (x : F) (e : ℕ) : house (x ^ e) ≤ house x ^ e := by
  induction e with
  | zero => simpa using hone
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (hmul _ _).trans (mul_le_mul_of_nonneg_right ih (hnonneg _))

end House

section Poly
variable {F : Type} [Field F] [NumberField F]

theorem coe_eq (x : 𝓞 F) : (x : F) = algebraMap (𝓞 F) F x := rfl

def towerForm (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)

def towerWeight (ι : Type) (d : ℕ) : ι × Fin d → (ι →₀ ℕ) := fun q => Finsupp.single q.1 1

theorem towerForm_isWeightedHomogeneous (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) :
    IsWeightedHomogeneous (towerWeight ι d) (towerForm θ d l) (Finsupp.single l 1) := by
  unfold towerForm
  apply IsWeightedHomogeneous.sum
  intro a _
  have := (isWeightedHomogeneous_C (towerWeight ι d) (θ ^ (a : ℕ))).mul (isWeightedHomogeneous_X (𝓞 F) (towerWeight ι d) (l, a))
  simpa [towerWeight] using this

theorem isHomogeneous_towerForm (θ : 𝓞 F) (d : ℕ) {ι : Type} (l : ι) : IsHomogeneous (towerForm θ d l) 1 := by
  unfold towerForm
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_C_mul_X _ _

theorem coeff_mul_towerForm (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (H M : ℝ)
    (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (hP : ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H) (l : ι) (n : ι × Fin d →₀ ℕ) :
    house (((P * towerForm θ d l).coeff n : 𝓞 F) : F) ≤ ((d : ℝ) * M ^ d) * H := by
  classical
  have hH : 0 ≤ H := (hnonneg _).trans (hP 0)
  have key : ∀ a : Fin d, house ((((P * (C (θ ^ (a : ℕ)) * X (l, a))).coeff n : 𝓞 F) : F)) ≤ M ^ d * H := by
    intro a
    rw [show P * (C (θ ^ (a : ℕ)) * X (l, a)) = C (θ ^ (a : ℕ)) * (P * X (l, a)) by ring, coeff_C_mul, coeff_mul_X']
    split_ifs with h
    · rw [coe_eq, map_mul, map_pow, ← coe_eq, ← coe_eq]
      refine (hmul _ _).trans (mul_le_mul ?_ (hP _) (hnonneg _) (by positivity))
      refine (hpow _ _).trans ((pow_le_pow_left₀ (hnonneg _) hM _).trans ?_)
      exact pow_le_pow_right₀ hM1 (le_of_lt a.isLt)
    · rw [mul_zero, coe_eq, map_zero, hzero]
      positivity
  unfold towerForm
  rw [Finset.mul_sum, coeff_sum, coe_eq, map_sum]
  refine (hsum _ _).trans ?_
  refine (Finset.sum_le_sum (fun a _ => key a)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring_nf
  exact le_refl _

end Poly

section Mono
variable {F : Type} [Field F] [NumberField F]

def monomialImage (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => towerForm θ d l) (monomial m 1)

theorem monomialImage_zero (θ : 𝓞 F) (d : ℕ) {ι : Type} : monomialImage θ d (0 : ι →₀ ℕ) = 1 := by
  unfold monomialImage
  rw [aeval_monomial, Finsupp.prod_zero_index, map_one, one_mul]

theorem monomialImage_single_add (θ : 𝓞 F) (d : ℕ) {ι : Type} (a : ι) (b : ℕ) (f : ι →₀ ℕ) :
    monomialImage θ d (Finsupp.single a b + f) = towerForm θ d a ^ b * monomialImage θ d f := by
  unfold monomialImage
  rw [aeval_monomial, aeval_monomial, map_one, one_mul, one_mul,
    Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  congr 1
  exact Finsupp.prod_single_index (pow_zero _)

def Good (θ : 𝓞 F) (d : ℕ) {ι : Type} (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) : Prop :=
  IsWeightedHomogeneous (towerWeight ι d) P v ∧ IsHomogeneous P e ∧ ∀ n, house ((P.coeff n : 𝓞 F) : F) ≤ H

theorem good_pow (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M)
    (P : MvPolynomial (ι × Fin d) (𝓞 F)) (v : ι →₀ ℕ) (e : ℕ) (H : ℝ) (hP : Good θ d P v e H) (a : ι) (b : ℕ) :
    Good θ d (towerForm θ d a ^ b * P) (b • Finsupp.single a 1 + v) (b + e) (((d : ℝ) * M ^ d) ^ b * H) := by
  induction b with
  | zero => simpa using hP
  | succ b ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    have e1 : towerForm θ d a ^ (b + 1) * P = (towerForm θ d a ^ b * P) * towerForm θ d a := by ring
    rw [e1]
    refine ⟨?_, ?_, ?_⟩
    · have := h1.mul (towerForm_isWeightedHomogeneous θ d a)
      convert this using 1
      rw [succ_nsmul]
      abel
    · have := h2.mul (isHomogeneous_towerForm θ d a)
      convert this using 1
      omega
    · intro n
      have := coeff_mul_towerForm θ d _ _ M hM hM1 h3 a n
      refine this.trans (le_of_eq ?_)
      ring

theorem good_monomialImage (θ : 𝓞 F) (d : ℕ) {ι : Type} (M : ℝ) (hM : house (θ : F) ≤ M) (hM1 : 1 ≤ M) (m : ι →₀ ℕ) :
    Good θ d (monomialImage θ d m) m (m.sum fun _ t => t) (((d : ℝ) * M ^ d) ^ (m.sum fun _ t => t)) := by
  classical
  induction m using Finsupp.induction with
  | zero =>
    rw [monomialImage_zero]
    refine ⟨isWeightedHomogeneous_one (𝓞 F) _, ?_, ?_⟩
    · simpa using (isHomogeneous_one (σ := ι × Fin d) (R := 𝓞 F))
    · intro n
      rw [coeff_one]
      split_ifs
      · simpa using hone
      · rw [coe_eq, map_zero, hzero]
        simp
  | single_add a b f ha hb ih =>
    rw [monomialImage_single_add]
    have := good_pow θ d M hM hM1 _ _ _ _ ih a b
    have es : (Finsupp.single a b + f).sum (fun _ t => t) = b + f.sum (fun _ t => t) := by
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    rw [es]
    refine ⟨?_, this.2.1, ?_⟩
    · convert this.1 using 1
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · intro n
      refine (this.2.2 n).trans (le_of_eq ?_)
      ring

end Mono

section Main
variable {F : Type} [Field F] [NumberField F]

def homogImage (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) : MvPolynomial (ι × Fin d) (𝓞 F) :=
  aeval (fun l : ι => towerForm θ d l) (homog (Δ : 𝓞 F) k P)

theorem homog_succ {ι : Type} (Δ : 𝓞 F) (k : ℕ) (P : MvPolynomial ι (𝓞 F)) (hP : P.totalDegree ≤ k) :
    homog Δ (k + 1) P = C Δ * homog Δ k P := by
  unfold homog
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  rw [C_mul_monomial]
  congr 1
  have h := (le_totalDegree hm).trans hP
  rw [show k + 1 - m.sum (fun _ t => t) = (k - m.sum (fun _ t => t)) + 1 by omega, pow_succ]
  ring

theorem monomialImage_isWeightedHomogeneous (θ : 𝓞 F) (d : ℕ) {ι : Type} (m : ι →₀ ℕ) : IsWeightedHomogeneous (towerWeight ι d) (monomialImage θ d m) m :=
  (good_monomialImage θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _) m).1

theorem coeff_TT (θ : 𝓞 F) (d : ℕ) (Δ : ℤ) (k : ℕ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (n : ι × Fin d →₀ ℕ) :
    (homogImage θ d Δ k P).coeff n = P.coeff (Finsupp.weight (towerWeight ι d) n) * (Δ : 𝓞 F) ^ (k - (Finsupp.weight (towerWeight ι d) n).sum fun _ t => t) *
      (monomialImage θ d (Finsupp.weight (towerWeight ι d) n)).coeff n := by
  classical
  have hterm : ∀ (m : ι →₀ ℕ) (c : 𝓞 F), aeval (fun l : ι => towerForm θ d l) (monomial m c) = C c * monomialImage θ d m := by
    intro m c
    unfold monomialImage
    rw [aeval_monomial, aeval_monomial, map_one, one_mul, algebraMap_eq]
  unfold homogImage homog
  rw [map_sum, coeff_sum]
  simp_rw [hterm, coeff_C_mul]
  have hz : ∀ m : ι →₀ ℕ, m ≠ Finsupp.weight (towerWeight ι d) n → (monomialImage θ d m).coeff n = 0 := by
    intro m hne
    by_contra hc
    exact hne (monomialImage_isWeightedHomogeneous θ d m hc).symm
  by_cases h0 : Finsupp.weight (towerWeight ι d) n ∈ P.support
  · rw [Finset.sum_eq_single (Finsupp.weight (towerWeight ι d) n)]
    · intro m _ hne
      rw [hz m hne, mul_zero]
    · intro h
      exact absurd h0 h
  · rw [Finset.sum_eq_zero]
    · rw [mem_support_iff, not_not] at h0
      rw [h0, zero_mul, zero_mul]
    · intro m hm
      have hne : m ≠ Finsupp.weight (towerWeight ι d) n := by
        rintro rfl
        exact h0 hm
      rw [hz m hne, mul_zero]

theorem coeff_R {d : ℕ} {σ : Type} (T : MvPolynomial σ (𝓞 F)) (co : 𝓞 F →+ (Fin d → ℤ)) (b : Fin d) (n : σ →₀ ℕ) :
    (∑ n' ∈ T.support, monomial n' (co (T.coeff n') b)).coeff n = co (T.coeff n) b := by
  classical
  rw [coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [mem_support_iff, not_not] at h
    rw [h, map_zero, Pi.zero_apply]

theorem nat_bound (d k : ℕ) : k * cTh d + k * d + k * d * cTh d + cTh d ≤ cRel d k := by
  have hk : k ≤ (k + 2) ^ 2 := by nlinarith
  have hk1 : 1 ≤ (k + 2) ^ 2 := by nlinarith
  have hd3 : (d + 1) ^ 3 ≤ (d + 2) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 3).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hd1 : d ≤ (d + 2) ^ 5 := by
    calc d ≤ d + 2 := by omega
      _ = (d + 2) ^ 1 := (pow_one _).symm
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hd4 : d * (d + 1) ^ 3 ≤ (d + 2) ^ 5 := by
    calc d * (d + 1) ^ 3 ≤ (d + 2) * (d + 2) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
      _ = (d + 2) ^ 4 := by ring
      _ ≤ (d + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have A1 : k * cTh d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold cTh
    rw [show k * (16 * (d + 1) ^ 3) = 16 * (k * (d + 1) ^ 3) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hd3)
  have A2 : k * d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) :=
    (Nat.mul_le_mul hk hd1).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have A3 : k * d * cTh d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold cTh
    rw [show k * d * (16 * (d + 1) ^ 3) = 16 * (k * (d * (d + 1) ^ 3)) by ring]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hk hd4)
  have A4 : cTh d ≤ 16 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold cTh
    exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.mul_le_mul hk1 hd3))
  have E : cRel d k = 128 * ((k + 2) ^ 2 * (d + 2) ^ 5) := by
    unfold cRel
    ring
  rw [E]
  generalize (k + 2) ^ 2 * (d + 2) ^ 5 = P at A1 A2 A3 A4
  omega

end Main

section Final
variable {F : Type} [Field F] [NumberField F]

theorem logHouse_coeff_subst_le (d : ℕ) (k : ℕ) (θ : 𝓞 F) (Δ : ℤ) {ι : Type} (P : MvPolynomial ι (𝓞 F)) (B : ℝ) (hB0 : 0 ≤ B)
    (hdeg : P.totalDegree ≤ k) (hB : ∀ a, Real.log (max 1 (house ((P.coeff a : 𝓞 F) : F))) ≤ B)
    (n : ι × Fin d →₀ ℕ) :
    Real.log (max 1 (house (((homogImage θ d Δ k P).coeff n : 𝓞 F) : F))) ≤
      B + (k : ℝ) * lp Δ + (k : ℝ) * (d + d * Real.log (max 1 (house (θ : F)))) := by
  set M := max 1 (house (θ : F)) with hMdef
  have hM1 : 1 ≤ M := le_max_left _ _
  have hM : house (θ : F) ≤ M := le_max_right _ _
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hlp : 0 ≤ lp Δ := Real.log_nonneg (le_max_left _ _)
  by_cases hz : (homogImage θ d Δ k P).coeff n = 0
  · rw [hz, coe_eq, map_zero, hzero, max_eq_left zero_le_one, Real.log_one]
    have : 0 ≤ (k : ℝ) * lp Δ := mul_nonneg (Nat.cast_nonneg _) hlp
    have : 0 ≤ (k : ℝ) * (d + d * Real.log M) :=
      mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hlogM))
    linarith
  set m := Finsupp.weight (towerWeight ι d) n with hm
  have hc := coeff_TT θ d Δ k P n
  rw [← hm] at hc
  rw [hc] at hz ⊢
  have hρ : P.coeff m ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hz)
  have hmk : (m.sum fun _ t => t) ≤ k := (le_totalDegree (mem_support_iff.2 hρ)).trans hdeg
  set A := max 1 (house ((P.coeff m : 𝓞 F) : F)) with hA
  set D := max 1 |(Δ : ℝ)| with hD
  set E := ((d : ℝ) + 1) * M ^ d with hE
  have hA1 : 1 ≤ A := le_max_left _ _
  have hD1 : 1 ≤ D := le_max_left _ _
  have hE1 : 1 ≤ E := by
    have : 1 ≤ M ^ d := one_le_pow₀ hM1
    have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [(Nat.cast_nonneg d : (0 : ℝ) ≤ d)]
    nlinarith
  have h1 : house ((P.coeff m : 𝓞 F) : F) ≤ A := le_max_right _ _
  have h2 : house (((Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) : 𝓞 F) : F) ≤ D ^ k := by
    rw [coe_eq, map_pow, map_intCast]
    refine (hpow _ _).trans ((pow_le_pow_left₀ (hnonneg _) ((hint Δ).trans (le_max_right (1 : ℝ) _)) _).trans ?_)
    exact pow_le_pow_right₀ hD1 (Nat.sub_le _ _)
  have h3 : house (((monomialImage θ d m).coeff n : 𝓞 F) : F) ≤ E ^ k := by
    refine ((good_monomialImage θ d M hM hM1 m).2.2 n).trans ?_
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans (pow_le_pow_right₀ hE1 hmk)
    have : (0 : ℝ) ≤ M ^ d := by positivity
    rw [hE]
    nlinarith
  have hprod : house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (monomialImage θ d m).coeff n : 𝓞 F)) : F) ≤
      A * D ^ k * E ^ k := by
    rw [coe_eq, map_mul, map_mul, ← coe_eq, ← coe_eq, ← coe_eq]
    refine (hmul _ _).trans ?_
    refine mul_le_mul ?_ h3 (hnonneg _) (by positivity)
    refine (hmul _ _).trans ?_
    exact mul_le_mul h1 h2 (hnonneg _) (by positivity)
  have hlog : Real.log (max 1 (house (((P.coeff m * (Δ : 𝓞 F) ^ (k - m.sum fun _ t => t) * (monomialImage θ d m).coeff n : 𝓞 F)) : F))) ≤
      Real.log A + k * Real.log D + k * Real.log E := by
    have hpos : 0 < A * D ^ k * E ^ k := by positivity
    refine (Real.log_le_log (by positivity) (max_le (by nlinarith [one_le_pow₀ (n := k) hD1, one_le_pow₀ (n := k) hE1, mul_le_mul hA1 (one_le_pow₀ (n := k) hD1) zero_le_one (by linarith)]) hprod)).trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
  have hlA : Real.log A ≤ B := hB m
  have hlE : Real.log E ≤ d + d * Real.log M := by
    rw [hE, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 1 by positivity)
    linarith
  have hlD : Real.log D = lp Δ := rfl
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have := mul_le_mul_of_nonneg_left hlE hk0
  rw [hlD] at hlog
  linarith

end Final

theorem main : ExistsBasisRelations := by
  intro F _ _ d k θ f Δ co hT ι κ ρ B hdeg hB
  classical
  let T : κ → MvPolynomial (ι × Fin d) (𝓞 F) := fun i => homogImage θ d Δ k (ρ i)
  refine ⟨fun q => ∑ n ∈ (T q.1).support, monomial n (co ((T q.1).coeff n) q.2), ?_, ?_, ?_⟩
  · intro q
    unfold totalDegree
    apply Finset.sup_le
    intro n hn
    rw [mem_support_iff, coeff_R] at hn
    have hTn : (T q.1).coeff n ≠ 0 := fun h => hn (by rw [h, map_zero, Pi.zero_apply])
    have hc := coeff_TT θ d Δ k (ρ q.1) n
    change (homogImage θ d Δ k (ρ q.1)).coeff n ≠ 0 at hTn
    rw [hc] at hTn
    have hρ := left_ne_zero_of_mul (left_ne_zero_of_mul hTn)
    have hS := right_ne_zero_of_mul hTn
    have hh := (good_monomialImage θ d (max 1 (house (θ : F))) (le_max_right _ _) (le_max_left _ _)
      (Finsupp.weight (towerWeight ι d) n)).2.1 hS
    have e1 : (n.sum fun _ e => e) = Finsupp.weight 1 n := by
      simp [Finsupp.weight_apply]
    rw [e1, hh]
    exact (le_totalDegree (mem_support_iff.2 hρ)).trans (hdeg q.1)
  · intro q n
    rw [coeff_R]
    refine (hT.logSizeCoordinateLe _ _).trans ?_
    have hB0 : 0 ≤ B := (Real.log_nonneg (le_max_left _ _)).trans (hB q.1 0)
    have h := logHouse_coeff_subst_le d k θ Δ (ρ q.1) B hB0 (hdeg q.1) (hB q.1) n
    have hX := one_le_discrSize F
    have hc0 : (0 : ℝ) ≤ cTh d := Nat.cast_nonneg _
    have hΔ := hT.lpΔ
    have hθ := hT.hθ
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg _
    have hN : ((k * cTh d + k * d + k * d * cTh d + cTh d : ℕ) : ℝ) ≤ (cRel d k : ℝ) := by
      exact_mod_cast nat_bound d k
    push_cast at hN
    have i1 : (k : ℝ) * lp Δ ≤ k * (cTh d * discrSize F) := mul_le_mul_of_nonneg_left hΔ hk0
    have i2 : (k : ℝ) * (d * Real.log (max 1 (house (θ : F)))) ≤ k * (d * (cTh d * discrSize F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ hd0) hk0
    have i3 : (k : ℝ) * d ≤ k * d * discrSize F := by nlinarith [mul_nonneg hk0 hd0]
    have i4 := mul_le_mul_of_nonneg_right hN (show (0 : ℝ) ≤ discrSize F by linarith)
    change Real.log (max 1 (house (((homogImage θ d Δ k (ρ q.1)).coeff n : 𝓞 F) : F))) + cTh d * discrSize F ≤ B + cRel d k * discrSize F
    nlinarith
  · intro i
    rw [homog_succ _ _ _ (hdeg i), map_mul, aeval_C, algebraMap_eq]
    change _ = C (Δ : 𝓞 F) * homogImage θ d Δ k (ρ i)
    refine MvPolynomial.ext _ _ (fun n => ?_)
    rw [coeff_C_mul, hT.coord, coeff_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    show (C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F))
      (∑ n' ∈ (homogImage θ d Δ k (ρ i)).support, monomial n' (co ((homogImage θ d Δ k (ρ i)).coeff n') b))).coeff n = _
    rw [coeff_C_mul, coeff_map, coeff_R, eq_intCast, zsmul_eq_mul]
    ring

end ExistsBasisRelationsAux

theorem exists_basis_relations : ExistsBasisRelations := ExistsBasisRelationsAux.main

end AbcNumberFields
