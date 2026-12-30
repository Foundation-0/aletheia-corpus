import Mathlib
import AbelianVarieties.IsogenyEstimate.Multiplicity.GenericPointStatements
import AbelianVarieties.IsogenyEstimate.Multiplicity.MatrixSeries
import AbelianVarieties.IsogenyEstimate.GeneralLemmas.IteratedDerivationBound
import AbelianVarieties.IsogenyEstimate.Elimination.DescendingInduction
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace IsogenyEstimate.M

namespace DeterminantDegreeBound

open MvPolynomial IsogenyEstimate IsogenyEstimate.E

section Deg

variable {σ τ R : Type*} [CommRing R]

theorem deg_map_le {S : Type*} [CommRing S] (f : R →+* S) (p : MvPolynomial σ R) :
    (map f p).totalDegree ≤ p.totalDegree := by
  classical
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f p)

theorem deg_bind_le (g : σ → MvPolynomial τ R) (hg : ∀ i, (g i).totalDegree ≤ 1)
    (p : MvPolynomial σ R) : (bind₁ g p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [bind₁_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  refine le_trans (Finset.sum_le_sum fun i _ => (totalDegree_pow (g i) (s i)).trans
    (Nat.mul_le_mul_left _ (hg i))) ?_
  simp only [mul_one]
  exact le_totalDegree hs

theorem totalDegree_add_le_max_of_le {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a + b).totalDegree ≤ max p q :=
  (totalDegree_add a b).trans (max_le_max ha hb)

theorem totalDegree_sub_le_max_of_le {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a - b).totalDegree ≤ max p q :=
  (totalDegree_sub a b).trans (max_le_max ha hb)

theorem totalDegree_mul_le_add_of_le {a b : MvPolynomial σ R} {p q : ℕ} (ha : a.totalDegree ≤ p) (hb : b.totalDegree ≤ q) :
    (a * b).totalDegree ≤ p + q :=
  (totalDegree_mul a b).trans (Nat.add_le_add ha hb)

theorem totalDegree_neg_le_of_le {a : MvPolynomial σ R} {p : ℕ} (ha : a.totalDegree ≤ p) : (-a).totalDegree ≤ p := by
  rw [totalDegree_neg]; exact ha

theorem dpow {a : MvPolynomial σ R} {p : ℕ} (n : ℕ) (ha : a.totalDegree ≤ p) :
    (a ^ n).totalDegree ≤ n * p :=
  (totalDegree_pow a n).trans (Nat.mul_le_mul_left n ha)

theorem dX (i : σ) : (X i : MvPolynomial σ R).totalDegree ≤ 1 := by
  classical
  refine (totalDegree_monomial_le _ _).trans ?_
  simp

theorem totalDegree_ofNat_le_zero (n : ℕ) [n.AtLeastTwo] : (OfNat.ofNat n : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [← map_ofNat C n, totalDegree_C]

theorem done' : (1 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_one]

theorem totalDegree_zero_le_zero : (0 : MvPolynomial σ R).totalDegree ≤ 0 := by
  rw [totalDegree_zero]

end Deg

theorem deg_e (i : Fin 5) : (e ℤ (X i)).totalDegree ≤ 2 := by
  rw [MatrixSeries.e_X']
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact totalDegree_zero_le_zero.trans (by norm_num)
  · exact totalDegree_zero_le_zero.trans (by norm_num)
  · exact (totalDegree_sub_le_max_of_le (dpow 2 (dX _)) (dX _)).trans (by norm_num)
  · exact (totalDegree_mul_le_add_of_le (totalDegree_ofNat_le_zero _) (totalDegree_sub_le_max_of_le (totalDegree_mul_le_add_of_le (dX _) (dX _)) (dX _))).trans (by norm_num)
  · exact (totalDegree_mul_le_add_of_le (totalDegree_ofNat_le_zero _) (totalDegree_sub_le_max_of_le (totalDegree_mul_le_add_of_le (dX _) (dX _)) (dpow 2 (dX _)))).trans (by norm_num)

theorem deg_h (i : Fin 5) : (h ℤ (X i)).totalDegree ≤ 2 := by
  rw [MatrixSeries.h_X']
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact totalDegree_zero_le_zero.trans (by norm_num)
  · exact totalDegree_zero_le_zero.trans (by norm_num)
  · exact (totalDegree_mul_le_add_of_le (totalDegree_ofNat_le_zero _) (dX _)).trans (by norm_num)
  · exact (totalDegree_mul_le_add_of_le (totalDegree_ofNat_le_zero _) (dX _)).trans (by norm_num)
  · exact (totalDegree_mul_le_add_of_le (totalDegree_ofNat_le_zero _) (dX _)).trans (by norm_num)

theorem totalDegree_auxPolynomial_X_le_two (i : Fin 5) : (ff ℤ (X i)).totalDegree ≤ 2 := by
  rw [MatrixSeries.ff_X_eq_vec]
  fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Matrix.cons_val,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact totalDegree_zero_le_zero.trans (by norm_num)
  · exact totalDegree_zero_le_zero.trans (by norm_num)
  · exact done'.trans (by norm_num)
  · exact totalDegree_zero_le_zero.trans (by norm_num)
  · exact totalDegree_zero_le_zero.trans (by norm_num)

theorem deg_vectorFieldMatrix (m i : Fin 3) : (VectorFieldMatrix ℤ m i).totalDegree ≤ 2 := by
  simp only [VectorFieldMatrix, Matrix.of_apply]
  fin_cases m
  · exact deg_e _
  · exact deg_h _
  · exact totalDegree_auxPolynomial_X_le_two _

theorem deg_adj3 {σ R : Type*} [CommRing R] (M : Matrix (Fin 3) (Fin 3) (MvPolynomial σ R)) (c : ℕ)
    (h : ∀ i j, (M i j).totalDegree ≤ c) (m i : Fin 3) : (M.adjugate m i).totalDegree ≤ c + c := by
  rw [Matrix.adjugate_fin_three]
  fin_cases m <;> fin_cases i <;> simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one,
    Matrix.of_apply, Matrix.cons_val, Matrix.cons_val_zero, Matrix.cons_val_one]
  · exact (totalDegree_sub_le_max_of_le (totalDegree_mul_le_add_of_le (h _ _) (h _ _)) (totalDegree_mul_le_add_of_le (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegree_add_le_max_of_le (totalDegree_neg_le_of_le (totalDegree_mul_le_add_of_le (h _ _) (h _ _))) (totalDegree_mul_le_add_of_le (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegree_sub_le_max_of_le (totalDegree_mul_le_add_of_le (h _ _) (h _ _)) (totalDegree_mul_le_add_of_le (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegree_add_le_max_of_le (totalDegree_neg_le_of_le (totalDegree_mul_le_add_of_le (h _ _) (h _ _))) (totalDegree_mul_le_add_of_le (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegree_sub_le_max_of_le (totalDegree_mul_le_add_of_le (h _ _) (h _ _)) (totalDegree_mul_le_add_of_le (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegree_add_le_max_of_le (totalDegree_neg_le_of_le (totalDegree_mul_le_add_of_le (h _ _) (h _ _))) (totalDegree_mul_le_add_of_le (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegree_sub_le_max_of_le (totalDegree_mul_le_add_of_le (h _ _) (h _ _)) (totalDegree_mul_le_add_of_le (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegree_add_le_max_of_le (totalDegree_neg_le_of_le (totalDegree_mul_le_add_of_le (h _ _) (h _ _))) (totalDegree_mul_le_add_of_le (h _ _) (h _ _))).trans (max_self _).le
  · exact (totalDegree_sub_le_max_of_le (totalDegree_mul_le_add_of_le (h _ _) (h _ _)) (totalDegree_mul_le_add_of_le (h _ _) (h _ _))).trans (max_self _).le

theorem deg_adj (m i : Fin 3) : ((VectorFieldMatrix ℤ).adjugate m i).totalDegree ≤ 4 :=
  deg_adj3 (VectorFieldMatrix ℤ) 2 deg_vectorFieldMatrix m i

theorem totalDegree_derivation_X_le_three (i : Fin 5) : (D ℤ (X i : FiveVariablePolynomialRing ℤ)).totalDegree ≤ 3 :=
  (IsogenyEstimate.G.IteratedDerivationBound.totalDegree_derivation_le_add_two (X i)).trans (by have := dX (R := ℤ) i; omega)

theorem deg_D2 : (D2 ℤ).totalDegree ≤ 3 :=
  (totalDegree_sub_le_max_of_le (dpow 3 (dX (R := ℤ) (3 : Fin 5))) (dpow 2 (dX (R := ℤ) (4 : Fin 5)))).trans (by norm_num)

theorem chain {Kf : Type*} [Field Kf] [CharZero Kf] (d : Derivation ℚ Kf Kf) {n : ℕ}
    (η : Fin n → Kf) (P : MvPolynomial (Fin n) ℤ) :
    d (aeval η P) = ∑ j, aeval η (pderiv j P) * d (η j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_intCast]
  | add p q hp hq => simp [hp, hq, Finset.sum_add_distrib, add_mul]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, hp, pderiv_X, map_add,
      add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp [Pi.single_apply, mul_comm, mul_left_comm]

end DeterminantDegreeBound

end IsogenyEstimate.M

namespace IsogenyEstimate.M

namespace DeterminantDegreeBound

open MvPolynomial IsogenyEstimate IsogenyEstimate.E

theorem isDerivationDefectVector_iff {K : Type*} [Field K] [CharZero K] (d : Derivation ℚ K K) (y : Fin 5 → K) (n : Fin 3 → K) :
    IsDerivationDefectVector d y n ↔ Matrix.vecMul n ((VectorFieldMatrix ℤ).map (aeval y)) =
      fun i => d (y (indexPQR i)) - d (y 0) * aeval y (D ℤ (X (indexPQR i))) := by
  simp only [IsDerivationDefectVector, funext_iff, Matrix.vecMul, dotProduct, Matrix.map_apply, VectorFieldMatrix, Matrix.of_apply]
  constructor
  · intro h i
    rw [h i]
    ring
  · intro h i
    linear_combination -(h i)

theorem det_map (K : Type*) [Field K] (y : Fin 5 → K) :
    ((VectorFieldMatrix ℤ).map (aeval y)).det = 24 * aeval y (D2 ℤ) := by
  have h := RingHom.map_det (aeval y).toRingHom (VectorFieldMatrix ℤ)
  rw [M1d_holds ℤ] at h
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_ofNat] at h
  rw [h]
  rfl

end DeterminantDegreeBound

open MvPolynomial IsogenyEstimate IsogenyEstimate.E

theorem derivationCoordExistsUnique_holds : DerivationCoordExistsUnique := by
  intro K _ _ d y hy
  classical
  set A := (VectorFieldMatrix ℤ).map (aeval y) with hA
  have hdet : IsUnit A.det := by
    rw [hA, DeterminantDegreeBound.det_map]
    exact (mul_ne_zero (by norm_num) hy).isUnit
  set r : Fin 3 → K := fun i => d (y (indexPQR i)) - d (y 0) * aeval y (D ℤ (X (indexPQR i))) with hr
  refine ⟨Matrix.vecMul r A⁻¹, ?_, ?_⟩
  · show IsDerivationDefectVector d y (Matrix.vecMul r A⁻¹)
    rw [DeterminantDegreeBound.isDerivationDefectVector_iff, ← hA, ← hr, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hdet,
      Matrix.vecMul_one]
  · intro n hn
    change IsDerivationDefectVector d y n at hn
    rw [DeterminantDegreeBound.isDerivationDefectVector_iff, ← hA, ← hr] at hn
    rw [← hn, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]

namespace DeterminantDegreeBound

theorem core {Kf : Type*} [Field Kf] [CharZero Kf] (d : Derivation ℚ Kf Kf) (η : Fin 10 → Kf)
    (Δ : Kf) (hΔ : Δ ≠ 0) (G : Fin 10 → MvPolynomial (Fin 10) ℚ) (c : ℕ)
    (hG : ∀ j, (G j).totalDegree ≤ c) (hdG : ∀ j, Δ * d (η j) = aeval η (G j))
    (L : Fin 5 → MvPolynomial (Fin 10) ℤ) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (hD2 : aeval (fun i => aeval η (L i)) (D2 ℤ) ≠ 0) (n : Fin 3 → Kf)
    (hn : IsDerivationDefectVector d (fun i => aeval η (L i)) n) (k : Fin 3) :
    ∃ N : MvPolynomial (Fin 10) ℚ, N.totalDegree ≤ c + 8 ∧
      n k = aeval η N / (Δ * aeval (fun i => aeval η (L i)) (D2 ℤ)) := by
  classical
  set y : Fin 5 → Kf := fun i => aeval η (L i) with hy
  let HP : MvPolynomial (Fin 10) ℤ → MvPolynomial (Fin 10) ℚ :=
    fun P => ∑ j, map (algebraMap ℤ ℚ) (pderiv j P) * G j
  have hHP : ∀ P, aeval η (HP P) = Δ * d (aeval η P) := by
    intro P
    simp only [HP, map_sum, map_mul, aeval_map_algebraMap, chain, Finset.mul_sum, ← hdG]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have dHP : ∀ P, (HP P).totalDegree ≤ P.totalDegree + c := by
    intro P
    refine totalDegree_finsetSum_le fun j _ => (totalDegree_mul_le_add_of_le ((deg_map_le _ _).trans ?_) (hG j))
    exact (IsogenyEstimate.E.GenericState.totalDegree_pderiv_le j P).trans (Nat.sub_le _ _)
  have hev : ∀ Q : FiveVariablePolynomialRing ℤ, aeval y Q = aeval η (map (algebraMap ℤ ℚ) (bind₁ L Q)) := by
    intro Q
    rw [aeval_map_algebraMap, aeval_bind₁]
  set A := (VectorFieldMatrix ℤ).map (aeval y) with hA
  have hvec := (isDerivationDefectVector_iff d y n).1 hn
  rw [← hA] at hvec
  have key : Matrix.vecMul (Matrix.vecMul n A) A.adjugate = A.det • n := by
    rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one]
  rw [hvec, hA, det_map] at key
  have hadj : ((VectorFieldMatrix ℤ).map (aeval y)).adjugate = (VectorFieldMatrix ℤ).adjugate.map (aeval y) := by
    have := RingHom.map_adjugate (aeval y).toRingHom (VectorFieldMatrix ℤ)
    exact this.symm
  rw [hadj] at key
  have hk := congrFun key k
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul] at hk
  refine ⟨C (1 / 24 : ℚ) * ∑ i : Fin 3, (HP (L (indexPQR i)) - HP (L 0) *
      map (algebraMap ℤ ℚ) (bind₁ L (D ℤ (X (indexPQR i))))) * map (algebraMap ℤ ℚ) (bind₁ L ((VectorFieldMatrix ℤ).adjugate i k)), ?_, ?_⟩
  · refine (totalDegree_mul_le_add_of_le (totalDegree_C _).le (?_ : _ ≤ c + 8)).trans (by omega)
    refine totalDegree_finsetSum_le fun i _ => ?_
    refine (totalDegree_mul_le_add_of_le (totalDegree_sub_le_max_of_le (dHP _) (totalDegree_mul_le_add_of_le (dHP _) ((deg_map_le _ _).trans
      ((deg_bind_le L hL _).trans (totalDegree_derivation_X_le_three _))))) ((deg_map_le _ _).trans
      ((deg_bind_le L hL _).trans (deg_adj _ _)))).trans ?_
    have h1 := hL (indexPQR i)
    have h0 := hL 0
    omega
  · rw [eq_div_iff (mul_ne_zero hΔ hD2)]
    simp only [map_mul, map_sum, map_sub, aeval_C, hHP, ← hev]
    have hsum : ∑ x : Fin 3, (Δ * d (aeval η (L (indexPQR x))) - Δ * d (aeval η (L 0)) *
        aeval y (D ℤ (X (indexPQR x)))) * aeval y ((VectorFieldMatrix ℤ).adjugate x k) =
        Δ * (24 * aeval y (D2 ℤ) * n k) := by
      rw [← hk, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hsum]
    simp only [map_div₀, map_one, map_ofNat]
    field_simp

end DeterminantDegreeBound

theorem derivationCoordMemFrac_of_E6b (h6 : IsogenyEstimate.E.E6b) : DerivationCoordMemFrac := by
  intro F _ _ x z δ ξ lam mu m Kf _ _ η d i hδ hS hG hu hi hD
  have hTri := hS.2.2.2.1
  have hLP := hS.2.1
  have hu' := hu
  simp only [uu] at hu'
  have hq := right_ne_zero_of_mul hu'
  have hy := right_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hΔ := left_ne_zero_of_mul (left_ne_zero_of_mul hu')
  have hE := h6 F Kf z δ ξ m η d i (by omega) hTri hG hΔ hi hD
  choose G hGd hGe using hE
  have hdD2 : ∀ L : Fin 5 → MvPolynomial (Fin 10) ℤ, (∀ i, (L i).totalDegree ≤ 1) →
      (map (algebraMap ℤ ℚ) (bind₁ L (D2 ℤ))).totalDegree ≤ 3 := fun L hL =>
    (DeterminantDegreeBound.deg_map_le _ _).trans ((DeterminantDegreeBound.deg_bind_le L hL _).trans DeterminantDegreeBound.deg_D2)
  have hLy : ∀ i : Fin 5, (lam (Fin.castAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  have hLq : ∀ i : Fin 5, (lam (Fin.natAdd 5 i)).totalDegree ≤ 1 :=
    fun i => ((hLP.1 _).1).totalDegree_le
  refine ⟨fun n hn k => ?_, fun n hn k => ?_⟩
  · obtain ⟨N, hN, hNk⟩ := DeterminantDegreeBound.core d η _ hΔ G (10 * δ) hGd hGe _ hLy hy n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.natAdd 5 i)) (D2 ℤ)), ?_, ?_⟩
    · exact (DeterminantDegreeBound.totalDegree_mul_le_add_of_le hN (hdD2 _ hLq)).trans (by omega)
    · have e1 : yAt lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : genericQ lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [hNk, pow_one, uu, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp
  · obtain ⟨N, hN, hNk⟩ := DeterminantDegreeBound.core d η _ hΔ G (10 * δ) hGd hGe _ hLq hq n hn k
    refine ⟨N * map (algebraMap ℤ ℚ) (bind₁ (fun i => lam (Fin.castAdd 5 i)) (D2 ℤ)), ?_, ?_⟩
    · exact (DeterminantDegreeBound.totalDegree_mul_le_add_of_le hN (hdD2 _ hLy)).trans (by omega)
    · have e1 : yAt lam η = fun i => aeval η (lam (Fin.castAdd 5 i)) := rfl
      have e2 : genericQ lam η = fun i => aeval η (lam (Fin.natAdd 5 i)) := rfl
      rw [hNk, pow_one, uu, map_mul, aeval_map_algebraMap, aeval_bind₁]
      rw [e1] at hy
      rw [e2] at hq
      rw [e1, e2]
      field_simp

end IsogenyEstimate.M
