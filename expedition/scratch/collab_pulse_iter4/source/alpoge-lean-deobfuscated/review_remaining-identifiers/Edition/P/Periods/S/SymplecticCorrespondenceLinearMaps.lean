/- Reading edition
Builds real linear maps from integer period correspondences, shows they preserve lattices
and period vectors, scale the symplectic pairing by k², and deduces proportional theta
expansions.
-/

import P.Periods.I.IsogenyCorrespondenceStatements
import P.Periods.T.ThetaQuarticRootOfUnityRelations

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix

variable {g h k M : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {W : Matrix (Fin h) (Fin h) ℂ}

noncomputable def symplecticMatrixMap (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ) : V (Fin g) →ₗ[ℝ] V (Fin h) :=
  (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).toLinearMap ∘ₗ (Φ.map ((↑) : ℤ → ℝ)).mulVecLin ∘ₗ
    (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm.toLinearMap

variable (Φ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ)

theorem sumElim_symplecticMatrixMap (a : V (Fin g)) :
    Sum.elim (symplecticMatrixMap Φ a).1 (symplecticMatrixMap Φ a).2 = Φ.map ((↑) : ℤ → ℝ) *ᵥ Sum.elim a.1 a.2 := by
  ext (i | i) <;> rfl

theorem exists_realPeriodMap_lattice (l : (Fin g → ℤ) × (Fin g → ℤ)) : ∃ l', symplecticMatrixMap Φ (localShiftPoint l) = localShiftPoint l' := by
  refine ⟨(fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inl i), fun i => (Φ *ᵥ Sum.elim l.1 l.2) (.inr i)), ?_⟩
  ext i
  · exact (congrFun (sumElim_symplecticMatrixMap Φ _) (.inl i)).trans (by simp [localShiftPoint, mulVec, dotProduct])
  · exact (congrFun (sumElim_symplecticMatrixMap Φ _) (.inr i)).trans (by simp [localShiftPoint, mulVec, dotProduct])

theorem periodVector_realPeriodMap {A : Matrix (Fin h) (Fin g) ℂ} (e : A * periodMatrix Ω = periodMatrix W * Φ.map ((↑) : ℤ → ℂ))
    (a : V (Fin g)) : remaining_condition W (symplecticMatrixMap Φ a) = A *ᵥ remaining_condition Ω a := by
  have p {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) (a : V (Fin n)) :
      remaining_condition X a = periodMatrix X *ᵥ hcLe2 (Sum.elim a.1 a.2) := by
    rw [fromCols_mulVec, one_mulVec]
    rfl
  rw [p, p, mulVec_mulVec, e, sumElim_symplecticMatrixMap, ← mulVec_mulVec]
  congr 1
  ext i
  simp [hcLe2, mulVec, dotProduct, -Fintype.sum_sum_type]

theorem sym_eq_neg_dotProduct_J2 (a b : V (Fin g)) :
    sym a b = -(Sum.elim a.1 a.2 ⬝ᵥ (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) *ᵥ Sum.elim b.1 b.2) := by
  have : (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ := by
    ext (i | i) (j | j) <;> simp [J, one_apply]
  rw [this, J, fromBlocks_mulVec]
  simp [sym, neg_mulVec, sub_eq_neg_add]

theorem sum_sym_realPeriodMap {r : ℕ} {Φ : Fin r → Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) ℤ}
    (e : ∑ i, (Φ i)ᵀ * J (Fin h) ℤ * Φ i = k ^ 2 • J (Fin g) ℤ) (a b : V (Fin g)) :
    ∑ i, sym (symplecticMatrixMap (Φ i) a) (symplecticMatrixMap (Φ i) b) = k ^ 2 * sym a b := by
  have m {α β γ : Type} [Fintype β] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
      (X * Y).map ((↑) : ℤ → ℝ) = X.map ((↑) : ℤ → ℝ) * Y.map ((↑) : ℤ → ℝ) :=
    Matrix.map_mul (f := Int.castRingHom ℝ)
  have e' := congrArg (Int.castRingHom ℝ).mapMatrix e
  rw [map_sum, map_nsmul] at e'
  replace e' : ∑ i, ((Φ i)ᵀ * J (Fin h) ℤ * Φ i).map ((↑) : ℤ → ℝ) = k ^ 2 • (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) := e'
  rw [sym_eq_neg_dotProduct_J2, mul_neg, ← Nat.cast_pow, ← nsmul_eq_mul, ← dotProduct_smul, ← smul_mulVec, ← e', sum_mulVec,
    dotProduct_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sym_eq_neg_dotProduct_J2, sumElim_symplecticMatrixMap, sumElim_symplecticMatrixMap, m, m, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ ((Φ i)ᵀ.map _),
    transpose_map, vecMul_transpose]

theorem HasPolarizedPeriodMaps.exists_proportional_theta_vectors (s : HasPolarizedPeriodMaps Ω W k) (k₀ : k ≠ 0) (M₀ : M ≠ 0) (hPos22 : CellAssignment Ω) (hW : CellAssignment W) :
    ∃ r ≤ k, ∃ c : ℂ, c ≠ 0 ∧ ∀ b, ∃ (u : LayeredIndex (Fin g) (2 * k) → ℂ) (s : _ → Fin r → LayeredIndex (Fin h) (2 * M * k * k)),
      (∀ d, IsOfFinOrder (u d)) ∧ c * thetaNullValue M Ω b = ∑ d, u d * ∏ i, thetaNullValue (2 * M * k * k) W (s d i) := by
  obtain ⟨r, hr, A, Φ, hA, hΦ⟩ := s
  have k₁ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
  have M₁ : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 M₀
  have := NeZero.mk (mul_ne_zero two_ne_zero k₀)
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero hW even_two two_ne_zero 0)
  rw [theta_const_eq_translate hW] at hβ
  let T (i) := (k : ℝ)⁻¹ • symplecticMatrixMap (Φ i)
  have form (a b) : ∑ i, 1 * sym (T i a) (T i b) = 1 * sym a b := by
    simp only [T, LinearMap.smul_apply, sym_smul_left, sym_smul_right, ← Finset.mul_sum, sum_sym_realPeriodMap hΦ]
    field_simp
  have holomorphic := IsHolomorphicAtIdentity.abelianProd hPos22 (fun _ => hW) (fun _ => hW.holomorphic.translateWitt hW (point2 β)) T (fun i => ((k : ℝ)⁻¹ : ℝ) • A i)
    (fun i a => by rw [LinearMap.smul_apply, periodMap_smul, periodVector_realPeriodMap _ (hA i), smul_mulVec]; rfl) form
  choose c hc using projection_eq_smul_translate_theta (m := 2 * k) hPos22 (even_two_mul k) holomorphic fun l => funext fun x => by
    obtain ⟨w, hw⟩ := equivariant β
    have shift (i) : translateWitt 1 (point2 β) (thetaChar W) (T i (x + ((2 * k : ℕ) : ℝ) • localShiftPoint l)) =
        ex (-(1 * sym (T i (((2 * k : ℕ) : ℝ) • localShiftPoint l)) (T i x) : ℝ)) * translateWitt 1 (point2 β) (thetaChar W) (T i x) := by
      obtain ⟨l', e⟩ := exists_realPeriodMap_lattice (Φ i) l
      have : T i (((2 * k : ℕ) : ℝ) • localShiftPoint l) = localShiftPoint ((2 : ℤ) • l') := by
        rw [map_smul, LinearMap.smul_apply, e, smul_smul, latticePoint_zsmul]
        congr 1
        push_cast
        field_simp
      rw [map_add, this, translateTheta_add_lattice hW, ← ex_intCast, ← ex_add, ← ex_add, ← sym_smul_left,
        show (2 : ℝ) • point2 β = localShiftPoint w from hw, sym_latticePoint, one_mul]
      congr 1
      refine ex_eq_of_sub_even (2 * (l'.1 ⬝ᵥ l'.2) + (w.1 ⬝ᵥ l'.2 - w.2 ⬝ᵥ l'.1)) ?_
      simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring
    rw [translateWitt, Finset.prod_congr rfl fun i _ => shift i, Finset.prod_mul_distrib, ← ex_sum, ← mul_assoc, ← ex_add,
      Finset.sum_neg_distrib, ← Complex.ofReal_sum, form, Complex.ofReal_mul, add_neg_cancel, ex_zero, one_mul]
  obtain ⟨e, he⟩ : ∃ e, c e ≠ 0 := by
    by_contra! z
    have := congrFun (sum_projections_eq_card_smul (m := 2 * k) (F := fun a => ∏ i, translateWitt 1 (point2 β) (thetaChar W) (T i a))) 0
    simp only [hc, z, zero_smul, Finset.sum_const_zero, Pi.zero_apply, Pi.smul_apply, map_zero, smul_eq_mul] at this
    exact mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero) (Finset.prod_ne_zero_iff.2 fun _ _ => hβ) this.symm
  refine ⟨r, hr, c e, he, fun b => ?_⟩
  have value (d : LayeredIndex (Fin g) (2 * k)) (i) : ∃ (u : ℂ) (s : LayeredIndex (Fin h) (2 * M * k * k)), IsOfFinOrder u ∧
      translateWitt 1 (point2 β) (thetaChar W) (T i (point2 b - point2 e + localShiftPoint (up d))) = u * thetaNullValue (2 * M * k * k) W s := by
    obtain ⟨l, q⟩ := exists_realPeriodMap_lattice (Φ i) ((2 * k : ℤ) • up b + (-M : ℤ) • up e + (2 * M * k : ℤ) • up d)
    convert exists_theta_translate_coefficients hW (M := 2 * M * k * k) (by positivity) ⟨M * k * k, by ring⟩ l β
    rw [scaledShiftPoint, ← q, LinearMap.smul_apply, ← map_smul, ← map_smul, latticePoint_add, latticePoint_add, latticePoint_zsmul, latticePoint_zsmul, latticePoint_zsmul,
      torsionPoint_eq_inv_smul, torsionPoint_eq_inv_smul]
    congr 1
    push_cast
    match_scalars <;> field_simp
  choose u s hu value using value
  have rat : IsRat (point2 b - point2 e) := by simpa [sub_eq_add_neg] using isRat_add (isRat_torsionPoint b) (isRat_zsmul (isRat_torsionPoint e) (-1))
  refine ⟨_, s, fun d => (isOfFinOrder_exp_int_sym_rat (isRat_torsionPoint e) rat (-1)).mul
    ((isOfFinOrder_exp_int_sym_rat (isRat_torsionPoint e) (isRat_latticePoint (up d)) (-2)).mul ((isOfFinOrder_ex_rat ((up d).1 ⬝ᵥ (up d).2 : ℤ)).mul
      ((isOfFinOrder_exp_int_sym_rat (isRat_latticePoint (up d)) rat 1).mul
        (Finset.prod_induction (s := Finset.univ) (u d) _ (fun _ _ => .mul) .one fun i _ => hu d i)))), ?_⟩
  have q := congrFun (hc e) (point2 b - point2 e)
  simp only [P, S, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, translateWitt.eq_1 1 (localShiftPoint _), translateWitt.eq_1 1 (point2 e), value,
    sub_add_cancel, Finset.prod_mul_distrib] at q
  simp only [mul_assoc, ← Finset.mul_sum]
  push_cast at q ⊢
  rw [q, mul_left_comm, ← mul_assoc (ex _), ← ex_add, neg_mul, neg_add_cancel, ex_zero, one_mul, thetaNullValue]

end PeriodLatticeRealization
