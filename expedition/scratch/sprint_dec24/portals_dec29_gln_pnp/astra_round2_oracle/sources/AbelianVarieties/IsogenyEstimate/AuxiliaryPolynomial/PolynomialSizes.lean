import Mathlib
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.Statements
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.PolynomialNorms
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.IteratedDerivationBound
import AbelianVarieties.IsogenyEstimate.AuxiliaryPolynomial.Statements

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.X.IntegralOfPrimeValuations

open MvPolynomial IsogenyEstimate.G IsogenyEstimate.E

theorem nm_add (f g : IntPolynomialTenVariables) : mvNorm (f + g) ≤ mvNorm f + mvNorm g ∧
    (f + g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := normTotalDegreeSumLe_holds (Fin 10) Bool Finset.univ (fun b => if b then f else g)
  simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false] at h
  refine ⟨h.1, h.2.trans ?_⟩
  apply Finset.sup_le
  intro b _
  cases b <;> simp

theorem nm_neg (f : IntPolynomialTenVariables) : mvNorm (-f) = mvNorm f := by
  unfold mvNorm
  rw [support_neg]
  apply Finset.sum_congr rfl
  intro m _
  rw [coeff_neg, Int.natAbs_neg]

theorem mvNorm_totalDegree_sub_le (f g : IntPolynomialTenVariables) : mvNorm (f - g) ≤ mvNorm f + mvNorm g ∧
    (f - g).totalDegree ≤ max f.totalDegree g.totalDegree := by
  have h := nm_add f (-g)
  rw [← sub_eq_add_neg, nm_neg, totalDegree_neg] at h
  exact h

theorem mvNorm_totalDegree_pow_le (f : IntPolynomialTenVariables) (n : ℕ) : mvNorm (f ^ n) ≤ mvNorm f ^ n ∧
    (f ^ n).totalDegree ≤ n * f.totalDegree := by
  induction n with
  | zero =>
    refine ⟨?_, by simp⟩
    rw [pow_zero, pow_zero]
    unfold mvNorm
    rw [show (1 : IntPolynomialTenVariables) = C 1 from rfl, support_C]
    simp
  | succ n ih =>
    have h := normTotalDegreeMulLe_holds (Fin 10) (f ^ n) f
    rw [pow_succ]
    refine ⟨h.1.trans (by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih.1), h.2.trans ?_⟩
    have := ih.2; rw [Nat.succ_mul]; omega

theorem mvNorm_C_le_natAbs (a : ℤ) : mvNorm (C a : IntPolynomialTenVariables) ≤ a.natAbs := by
  classical
  unfold mvNorm
  by_cases ha : a = 0
  · subst ha; simp
  · rw [support_C, if_neg ha, Finset.sum_singleton, coeff_C, if_pos rfl]

theorem mvNorm_X_le_one (i : Fin 10) : mvNorm (X i : IntPolynomialTenVariables) ≤ 1 := by
  classical
  unfold mvNorm
  rw [support_X, Finset.sum_singleton, coeff_X]
  simp

theorem mvNorm_and_totalDegree_C_mul_le (a : ℤ) (f : IntPolynomialTenVariables) : mvNorm (C a * f) ≤ a.natAbs * mvNorm f ∧
    (C a * f).totalDegree ≤ f.totalDegree := by
  have h := normTotalDegreeMulLe_holds (Fin 10) (C a) f
  refine ⟨h.1.trans (Nat.mul_le_mul_right _ (mvNorm_C_le_natAbs a)), h.2.trans (by rw [totalDegree_C, zero_add])⟩

theorem mvNorm_totalDegree_tPoly_le : mvNorm tPoly ≤ 2 ∧ tPoly.totalDegree ≤ 1 := by
  unfold tPoly
  have h := mvNorm_totalDegree_sub_le (qVar 0) (yVar 0)
  have h1 := mvNorm_X_le_one (Fin.natAdd 5 (0 : Fin 5))
  have h2 := mvNorm_X_le_one (Fin.castAdd 5 (0 : Fin 5))
  refine ⟨h.1.trans ?_, h.2.trans ?_⟩
  · simp only [qVar, yVar] at *; omega
  · simp [qVar, yVar, totalDegree_X]

theorem mvNorm_totalDegree_bind_yVar_le (g : Y) : mvNorm (bind₁ yVar g) ≤ mvNorm g ∧
    (bind₁ yVar g).totalDegree ≤ g.totalDegree := by
  have h := G4subst_holds (Fin 5) (Fin 10) g yVar
  refine ⟨?_, h.2 (fun i => by simp [yVar, totalDegree_X])⟩
  have := h.1 1 le_rfl (fun i => mvNorm_X_le_one _)
  simpa using this

theorem mvNorm_totalDegree_sum_le {ι : Type} (s : Finset ι) (f : ι → IntPolynomialTenVariables) (B D : ℕ)
    (hB : ∀ i ∈ s, mvNorm (f i) ≤ B) (hD : ∀ i ∈ s, (f i).totalDegree ≤ D) :
    mvNorm (∑ i ∈ s, f i) ≤ s.card * B ∧ (∑ i ∈ s, f i).totalDegree ≤ D := by
  have h := normTotalDegreeSumLe_holds (Fin 10) ι s f
  refine ⟨h.1.trans ?_, h.2.trans (Finset.sup_le hD)⟩
  calc ∑ i ∈ s, mvNorm (f i) ≤ ∑ _i ∈ s, B := Finset.sum_le_sum hB
    _ = s.card * B := by rw [Finset.sum_const, smul_eq_mul]

def PerTermBound (μ : ℕ) : ℕ := μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ

theorem mvNorm_totalDegree_gPoly_le (μ : ℕ) (i : Fin 5) : mvNorm (gPoly μ i) ≤ (μ + 2) * PerTermBound μ ∧
    (gPoly μ i).totalDegree ≤ 3 * μ + 1 := by
  have hfac : μ.factorial ≤ μ ^ μ := Nat.factorial_le_pow μ
  have hterm : ∀ j ∈ Finset.range (μ + 1),
      mvNorm (((μ.factorial / j.factorial : ℕ) : IntPolynomialTenVariables) * bind₁ yVar ((D ℤ)^[j] (X i)) *
        (qVar 0 - yVar 0) ^ j) ≤ PerTermBound μ ∧
      (((μ.factorial / j.factorial : ℕ) : IntPolynomialTenVariables) * bind₁ yVar ((D ℤ)^[j] (X i)) *
        (qVar 0 - yVar 0) ^ j).totalDegree ≤ 3 * μ + 1 := by
    intro j hj
    have hjμ : j ≤ μ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hD := iterated_derivation_degree_norm_bound j i
    have hY := mvNorm_totalDegree_bind_yVar_le ((D ℤ)^[j] (X i))
    have ht := mvNorm_totalDegree_pow_le (qVar 0 - yVar 0) j
    have ht0 := mvNorm_totalDegree_tPoly_le
    simp only [tPoly] at ht0
    have hC := mvNorm_and_totalDegree_C_mul_le ((μ.factorial / j.factorial : ℕ) : ℤ) (bind₁ yVar ((D ℤ)^[j] (X i)))
    have hm := normTotalDegreeMulLe_holds (Fin 10) (C (((μ.factorial / j.factorial : ℕ) : ℤ)) *
      bind₁ yVar ((D ℤ)^[j] (X i))) ((qVar 0 - yVar 0) ^ j)
    have e : ((μ.factorial / j.factorial : ℕ) : IntPolynomialTenVariables) = C (((μ.factorial / j.factorial : ℕ) : ℤ)) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    constructor
    · refine hm.1.trans ?_
      unfold PerTermBound
      have h1 : mvNorm (C (((μ.factorial / j.factorial : ℕ) : ℤ)) * bind₁ yVar ((D ℤ)^[j] (X i)))
          ≤ μ ^ μ * (100 * (μ + 1)) ^ μ := by
        refine hC.1.trans ?_
        rw [Int.natAbs_natCast]
        refine Nat.mul_le_mul ((Nat.div_le_self _ _).trans hfac) (hY.1.trans (hD.2.trans ?_))
        calc (100 * (j + 1)) ^ j ≤ (100 * (μ + 1)) ^ j :=
              Nat.pow_le_pow_left (by omega) j
          _ ≤ (100 * (μ + 1)) ^ μ := Nat.pow_le_pow_right (by omega) hjμ
      have h2 : mvNorm ((qVar 0 - yVar 0) ^ j) ≤ 2 ^ μ :=
        ht.1.trans ((Nat.pow_le_pow_left ht0.1 j).trans (Nat.pow_le_pow_right (by omega) hjμ))
      exact Nat.mul_le_mul h1 h2
    · refine hm.2.trans ?_
      have := hC.2.trans (hY.2.trans hD.1)
      have := ht.2
      have : j * (qVar 0 - yVar 0).totalDegree ≤ j := by
        have := ht0.2; nlinarith
      omega
  have hs := mvNorm_totalDegree_sum_le (Finset.range (μ + 1)) _ (PerTermBound μ) (3 * μ + 1) (fun j hj => (hterm j hj).1)
    (fun j hj => (hterm j hj).2)
  have hq : mvNorm ((μ.factorial : IntPolynomialTenVariables) * qVar i) ≤ μ ^ μ ∧
      ((μ.factorial : IntPolynomialTenVariables) * qVar i).totalDegree ≤ 1 := by
    have e : (μ.factorial : IntPolynomialTenVariables) = C ((μ.factorial : ℕ) : ℤ) :=
      (map_natCast (C (σ := Fin 10) (R := ℤ)) _).symm
    rw [e]
    have h := mvNorm_and_totalDegree_C_mul_le ((μ.factorial : ℕ) : ℤ) (qVar i)
    refine ⟨h.1.trans ?_, h.2.trans (by simp [qVar, totalDegree_X])⟩
    rw [Int.natAbs_natCast]
    have := mvNorm_X_le_one (Fin.natAdd 5 i)
    calc μ.factorial * mvNorm (qVar i) ≤ μ.factorial * 1 := Nat.mul_le_mul_left _ this
      _ ≤ μ ^ μ := by rw [mul_one]; exact hfac
  have hsub := mvNorm_totalDegree_sub_le ((μ.factorial : IntPolynomialTenVariables) * qVar i) (∑ j ∈ Finset.range (μ + 1),
    ((μ.factorial / j.factorial : ℕ) : IntPolynomialTenVariables) * bind₁ yVar ((D ℤ)^[j] (X i)) *
      (qVar 0 - yVar 0) ^ j)
  unfold gPoly
  refine ⟨hsub.1.trans ?_, hsub.2.trans (max_le (by omega) hs.2)⟩
  rw [Finset.card_range] at hs
  have hT : μ ^ μ ≤ PerTermBound μ := by
    unfold PerTermBound
    calc μ ^ μ = μ ^ μ * 1 * 1 := by ring
      _ ≤ μ ^ μ * (100 * (μ + 1)) ^ μ * 2 ^ μ := by
        apply Nat.mul_le_mul (Nat.mul_le_mul le_rfl (Nat.one_le_pow _ _ (by omega)))
          (Nat.one_le_two_pow)
  nlinarith [hq.1, hs.1]


theorem mvNorm_totalDegree_vPoly_le (μ c : ℕ) : mvNorm (vPoly μ c) ≤ μ ^ μ * 2 ^ (μ + 1) + 3 * ((c + 1) ^ 3 * ((μ + 2) * PerTermBound μ)) ∧
    (vPoly μ c).totalDegree ≤ 3 * μ + 1 := by
  have ht := mvNorm_totalDegree_pow_le tPoly (μ + 1)
  have ht0 := mvNorm_totalDegree_tPoly_le
  have h1 := mvNorm_and_totalDegree_C_mul_le (μ.factorial : ℤ) (tPoly ^ (μ + 1))
  have hfirst : mvNorm (C (μ.factorial : ℤ) * tPoly ^ (μ + 1)) ≤ μ ^ μ * 2 ^ (μ + 1) ∧
      (C (μ.factorial : ℤ) * tPoly ^ (μ + 1)).totalDegree ≤ 3 * μ + 1 := by
    refine ⟨h1.1.trans ?_, h1.2.trans (ht.2.trans ?_)⟩
    · rw [Int.natAbs_natCast]
      exact Nat.mul_le_mul (Nat.factorial_le_pow μ) (ht.1.trans (Nat.pow_le_pow_left ht0.1 _))
    · have := ht0.2; nlinarith
  have hs := mvNorm_totalDegree_sum_le (Finset.univ : Finset (Fin 3))
    (fun i => C ((c : ℤ) ^ (i.val + 1)) * gPoly μ (IsogenyEstimate.M.indexPQR i))
    ((c + 1) ^ 3 * ((μ + 2) * PerTermBound μ)) (3 * μ + 1) (fun i _ => by
      have h := mvNorm_and_totalDegree_C_mul_le ((c : ℤ) ^ (i.val + 1)) (gPoly μ (IsogenyEstimate.M.indexPQR i))
      have hg := mvNorm_totalDegree_gPoly_le μ (IsogenyEstimate.M.indexPQR i)
      refine h.1.trans (Nat.mul_le_mul ?_ hg.1)
      rw [Int.natAbs_pow, Int.natAbs_natCast]
      calc c ^ (i.val + 1) ≤ (c + 1) ^ (i.val + 1) := Nat.pow_le_pow_left (by omega) _
        _ ≤ (c + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega))
    (fun i _ => (mvNorm_and_totalDegree_C_mul_le _ _).2.trans (mvNorm_totalDegree_gPoly_le μ _).2)
  rw [Finset.card_univ, Fintype.card_fin] at hs
  have h := nm_add (C (μ.factorial : ℤ) * tPoly ^ (μ + 1))
    (∑ i : Fin 3, C ((c : ℤ) ^ (i.val + 1)) * gPoly μ (IsogenyEstimate.M.indexPQR i))
  unfold vPoly
  exact ⟨h.1.trans (Nat.add_le_add hfirst.1 hs.1), h.2.trans (max_le hfirst.2 hs.2)⟩

theorem mul_le_two_pow_add {x y a b : ℕ} (hx : x ≤ 2 ^ a) (hy : y ≤ 2 ^ b) : x * y ≤ 2 ^ (a + b) := by
  rw [pow_add]; exact Nat.mul_le_mul hx hy

theorem pow_le_two_pow_mul₂ {x a : ℕ} (hx : x ≤ 2 ^ a) (k : ℕ) : x ^ k ≤ 2 ^ (a * k) := by
  rw [pow_mul]; exact Nat.pow_le_pow_left hx k

theorem p2mono {x a b : ℕ} (hx : x ≤ 2 ^ a) (hab : a ≤ b) : x ≤ 2 ^ b :=
  hx.trans (Nat.pow_le_pow_right (by norm_num) hab)

theorem num_v (d c : ℕ) (hd : 1024 ≤ d) (hc : c ≤ 3 * d ^ 24) :
    (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) + 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * PerTermBound (d ^ 28))) ≤
      2 ^ (d ^ 30) := by
  have hd2 : d ≤ 2 ^ d := (Nat.lt_two_pow_self).le
  have e29 : d * d ^ 28 = d ^ 29 := by ring
  have hsqLePow29 : d ^ 2 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hdd : 1024 * d ≤ d ^ 2 := by nlinarith
  have h28 : d ^ 28 ≤ d ^ 29 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hμ : d ^ 28 ≤ 2 ^ (d * 28) := pow_le_two_pow_mul₂ hd2 28
  have hμμ : (d ^ 28) ^ (d ^ 28) ≤ 2 ^ (28 * d ^ 29) := by
    have := pow_le_two_pow_mul₂ hμ (d ^ 28)
    refine this.trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← e29]; ring
  have h100 : 100 * (d ^ 28 + 1) ≤ 2 ^ (d * 29) := by
    have h1 : 100 * (d ^ 28 + 1) ≤ 2 ^ 8 * 2 ^ (d * 28) := by
      have : 1 ≤ d ^ 28 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    refine h1.trans ?_
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h100p : (100 * (d ^ 28 + 1)) ^ (d ^ 28) ≤ 2 ^ (29 * d ^ 29) := by
    refine (pow_le_two_pow_mul₂ h100 _).trans (Nat.pow_le_pow_right (by norm_num) (le_of_eq ?_))
    rw [← e29]; ring
  have h2μ : 2 ^ (d ^ 28) ≤ 2 ^ (d ^ 29) := Nat.pow_le_pow_right (by norm_num) h28
  have hTg : PerTermBound (d ^ 28) ≤ 2 ^ (58 * d ^ 29) := by
    unfold PerTermBound
    refine (mul_le_two_pow_add (mul_le_two_pow_add hμμ h100p) h2μ).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hμ2 : d ^ 28 + 2 ≤ 2 ^ (d ^ 29) := by
    have h1 : d ^ 28 + 2 ≤ 2 ^ (d * 28) * 2 := by
      have : 2 ≤ 2 ^ (d * 28) :=
        (show 2 = 2 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    refine h1.trans ?_
    rw [← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have hc1 : (c + 1) ^ 3 ≤ 2 ^ (d ^ 29) := by
    have h1 : c + 1 ≤ 2 ^ (d * 24 + 2) := by
      have h24 : d ^ 24 ≤ 2 ^ (d * 24) := pow_le_two_pow_mul₂ hd2 24
      have : 1 ≤ 2 ^ (d * 24) := Nat.one_le_two_pow
      calc c + 1 ≤ 2 ^ (d * 24) * 4 := by omega
        _ = 2 ^ (d * 24 + 2) := by rw [pow_add]; norm_num
    refine (pow_le_two_pow_mul₂ h1 3).trans (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have h3 : (3 : ℕ) ≤ 2 ^ (d ^ 29) := p2mono (a := 2) (by norm_num) (by nlinarith)
  have hsecond : 3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * PerTermBound (d ^ 28))) ≤ 2 ^ (61 * d ^ 29) := by
    refine (mul_le_two_pow_add h3 (mul_le_two_pow_add hc1 (mul_le_two_pow_add hμ2 hTg))).trans
      (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hfirst : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) ≤ 2 ^ (61 * d ^ 29) := by
    refine (mul_le_two_pow_add hμμ (le_refl (2 ^ (d ^ 28 + 1)))).trans
      (Nat.pow_le_pow_right (by norm_num) (by nlinarith))
  have hsum : (d ^ 28) ^ (d ^ 28) * 2 ^ (d ^ 28 + 1) +
      3 * ((c + 1) ^ 3 * ((d ^ 28 + 2) * PerTermBound (d ^ 28))) ≤ 2 ^ (61 * d ^ 29 + 1) :=
    calc _ ≤ 2 ^ (61 * d ^ 29) + 2 ^ (61 * d ^ 29) := Nat.add_le_add hfirst hsecond
      _ = 2 ^ (61 * d ^ 29 + 1) := by rw [pow_succ]; ring
  refine hsum.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have e30 : d ^ 30 = d * d ^ 29 := by ring
  have : 1 ≤ d ^ 29 := Nat.one_le_pow _ _ (by omega)
  rw [e30]; nlinarith

theorem size_bind_tPoly_pow_vPoly_le (δ c : ℕ) (hδ : 1024 ≤ δ) (hc : c ≤ 3 * δ ^ 24) (lam : Fin 10 → IntPolynomialTenVariables)
    (hl : ∀ i, (lam i).totalDegree ≤ 1 ∧ mvNorm (lam i) ≤ 2 ^ (δ ^ 2)) :
    (bind₁ lam (tPoly ^ muE δ)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      mvNorm (bind₁ lam (tPoly ^ muE δ)) ≤ 2 ^ (δ ^ 31) ∧
      (bind₁ lam (vPoly (muE δ) c)).totalDegree ≤ 3 * δ ^ 28 + 1 ∧
      mvNorm (bind₁ lam (vPoly (muE δ) c)) ≤ 2 ^ (δ ^ 31) := by
  have hM : 1 ≤ 2 ^ (δ ^ 2) := Nat.one_le_two_pow
  have hst := G4subst_holds (Fin 10) (Fin 10) (tPoly ^ muE δ) lam
  have hsv := G4subst_holds (Fin 10) (Fin 10) (vPoly (muE δ) c) lam
  have ht := mvNorm_totalDegree_pow_le tPoly (muE δ)
  have ht0 := mvNorm_totalDegree_tPoly_le
  have hv := mvNorm_totalDegree_vPoly_le (muE δ) c
  have hvn := num_v δ c hδ hc
  unfold muE at *
  have htdeg : (tPoly ^ δ ^ 28).totalDegree ≤ δ ^ 28 := by
    have := ht0.2; nlinarith [ht.2]
  have hdeg1 : ∀ i, (lam i).totalDegree ≤ 1 := fun i => (hl i).1
  have h28 : δ ^ 28 ≤ 3 * δ ^ 28 + 1 := by omega
  have e31 : δ ^ 31 = δ * δ ^ 30 := by ring
  have e30 : δ ^ 30 = δ ^ 2 * δ ^ 28 := by ring
  have h30 : 1 ≤ δ ^ 28 := Nat.one_le_pow _ _ (by omega)
  refine ⟨(hst.2 hdeg1).trans (htdeg.trans h28), ?_, (hsv.2 hdeg1).trans hv.2, ?_⟩
  · refine (hst.1 _ hM (fun i => (hl i).2)).trans ?_
    have h1 : mvNorm (tPoly ^ δ ^ 28) ≤ 2 ^ (δ ^ 28) :=
      ht.1.trans (Nat.pow_le_pow_left ht0.1 _)
    have h2 : (2 ^ (δ ^ 2)) ^ (tPoly ^ δ ^ 28).totalDegree ≤ 2 ^ (δ ^ 2 * δ ^ 28) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ htdeg)
    refine (mul_le_two_pow_add h1 h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [← e30, e31]
    have h1' : δ ^ 28 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2' : 2 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    omega
  · refine (hsv.1 _ hM (fun i => (hl i).2)).trans ?_
    have h2 : (2 ^ (δ ^ 2)) ^ (vPoly (δ ^ 28) c).totalDegree ≤ 2 ^ (δ ^ 2 * (3 * δ ^ 28 + 1)) := by
      rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ hv.2)
    refine (mul_le_two_pow_add (hv.1.trans hvn) h2).trans (Nat.pow_le_pow_right (by norm_num) ?_)
    have : δ ^ 2 ≤ δ ^ 30 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3' : δ ^ 2 * (3 * δ ^ 28 + 1) = 3 * δ ^ 30 + δ ^ 2 := by rw [e30]; ring
    have h2' : 5 * δ ^ 30 ≤ δ * δ ^ 30 := Nat.mul_le_mul_right _ (by omega)
    rw [e31, h3']; omega

end IsogenyEstimate.X.IntegralOfPrimeValuations
