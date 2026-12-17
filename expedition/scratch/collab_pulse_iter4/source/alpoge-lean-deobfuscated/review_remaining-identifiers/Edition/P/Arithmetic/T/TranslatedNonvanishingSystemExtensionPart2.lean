/- Reading edition
Translates coordinates by integer shifts and appends a unit coordinate, transporting
relations, points and tangent vectors so all coordinates are nonzero while preserving
degrees, sizes and total height.
-/

import P.Arithmetic.P.PointBoundStageStatementsPart2
import P.Vojta.I.IntegerPolynomialBoundProperties

noncomputable section
namespace ArithmeticCore.PointBounds2
open ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses ArithmeticCore.NumberFields ArithmeticCore.NumberFields.Constants2
open MvPolynomial Height ArithmeticCore.V.Vojta ArithmeticCore.V.Vojta.PolynomialBoundProperties
open Fintype (card)
open ArithmeticCore.UniformExplicitBoundsForm (IsTangentFrameAt IsTangentVectorAt height2)
variable {F : Type} [Field F]

private theorem pderiv_aeval_chain_rule4 {σ ι R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (φ : σ → MvPolynomial ι R) (p : MvPolynomial σ ℤ) (j : ι) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval φ), ite_mul]

private theorem aeval_aeval7 {σ ι : Type} (φ : σ → MvPolynomial ι ℤ) (y : ι → F) (p : MvPolynomial σ ℤ) :
    aeval y (aeval φ p) = aeval (fun l => aeval y (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

variable {σ ν : Type} {n : ℕ} (e : ν ≃ Fin n)

private def extendedIndexEmbed : σ ⊕ ν → σ ⊕ Fin (n + 1) := Sum.map id fun j => (e j).castSucc

private theorem extendedIndexEmbed_injective : Function.Injective (extendedIndexEmbed (σ := σ) e) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective _ |>.comp e.injective⟩

private theorem extendedIndexEmbed_ne_last (l : σ ⊕ ν) : extendedIndexEmbed e l ≠ .inr (Fin.last n) := by
  rcases l with s | j
  · simp [extendedIndexEmbed]
  · simp [extendedIndexEmbed, Fin.castSucc_ne_last]

private theorem sum_extended_index_split [Fintype σ] [Fintype ν] {M : Type} [AddCommMonoid M] (F : σ ⊕ Fin (n + 1) → M) :
    ∑ l, F l = ∑ l, F (extendedIndexEmbed e l) + F (.inr (Fin.last n)) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, extendedIndexEmbed, Sum.map_inl, Sum.map_inr, id]
  rw [← e.sum_comp (fun k => F (.inr k.castSucc)), add_assoc]

private def shiftedVariable (c : ν → ℤ) (l : σ ⊕ ν) : MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  X (extendedIndexEmbed e l) - C (Sum.elim (fun _ => 0) c l)

private def extendedRelations2 (c : ν → ℤ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Fin (n + 1) → MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  Fin.lastCases (motive := fun _ => MvPolynomial (σ ⊕ Fin (n + 1)) ℤ) (X (.inr (Fin.last n)) - 1)
    fun k => aeval (shiftedVariable e c) (ρ (e.symm k))

private def extendedPoint2 (c : ν → ℤ) (x : σ ⊕ ν → F) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun s => x (.inl s)) (Fin.lastCases (motive := fun _ => F) 1 fun k => x (.inr (e.symm k)) + c (e.symm k))

private def extendedTangentVector (v : σ → σ ⊕ ν → F) (s : σ) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun t => v s (.inl t)) (Fin.lastCases (motive := fun _ => F) 0 fun k => v s (.inr (e.symm k)))

private theorem extendedPoint_embed (c : ν → ℤ) (x : σ ⊕ ν → F) (l : σ ⊕ ν) :
    extendedPoint2 e c x (extendedIndexEmbed e l) = x l + (Sum.elim (fun _ => 0) c l : ℤ) := by
  rcases l with s | j <;> simp [extendedPoint2, extendedIndexEmbed]

private theorem extendedTangentVector_embed (v : σ → σ ⊕ ν → F) (s : σ) (l : σ ⊕ ν) :
    extendedTangentVector e v s (extendedIndexEmbed e l) = v s l := by
  rcases l with t | j <;> simp [extendedTangentVector, extendedIndexEmbed]

private theorem aeval_extendedPoint_shifted (c : ν → ℤ) (x : σ ⊕ ν → F) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (extendedPoint2 e c x) (aeval (shiftedVariable e c) p) = aeval x p := by
  have h : (fun l => aeval (extendedPoint2 e c x) (shiftedVariable e c l)) = x :=
    funext fun l => by simp [shiftedVariable, extendedPoint_embed]
  rw [aeval_aeval7, h]

private theorem pderiv_embed_aeval_shifted [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) (l : σ ⊕ ν) :
    pderiv (extendedIndexEmbed e l) (aeval (shiftedVariable e c) p) = aeval (shiftedVariable e c) (pderiv l p) := by
  rw [pderiv_aeval_chain_rule4]
  simp [shiftedVariable, pderiv_X, Pi.single_apply, (extendedIndexEmbed_injective e).eq_iff]

private theorem pderiv_last_aeval_shifted [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (Fin.last n)) (aeval (shiftedVariable (σ := σ) e c) p) = 0 := by
  rw [pderiv_aeval_chain_rule4]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [shiftedVariable, pderiv_X, (extendedIndexEmbed_ne_last e l).symm]

private theorem bounded_one_X_sub_C {τ : Type} (i : τ) {m : ℤ} (hm : m.natAbs ≤ 1) :
    Bounded2 1 (X i - C m : MvPolynomial τ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X i).le ((totalDegree_C m).le.trans zero_le_one)), ?_⟩
  have h := coeff_norm_add_le10 (X i : MvPolynomial τ ℤ) (-C m)
  rw [coeff_norm_neg8, ← sub_eq_add_neg] at h
  have hX : coeffNatAbsSum5 (X i : MvPolynomial τ ℤ) = 1 := (coeff_norm_monomial7 (Finsupp.single i 1) 1).trans Int.natAbs_one
  have hC : coeffNatAbsSum5 (C m : MvPolynomial τ ℤ) = m.natAbs := by rw [C_apply, coeff_norm_monomial7]
  change coeffNatAbsSum5 _ ≤ 2 ^ 1
  omega

private theorem totalDegree_aeval_le_of_linear2 {τ κ : Type} {g : ℕ} {p : MvPolynomial τ ℤ} (hp : p.totalDegree ≤ g)
    (Q : τ → MvPolynomial κ ℤ) (hQ : ∀ i, Bounded2 1 (Q i)) : (aeval Q p).totalDegree ≤ g := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  simpa using (total_degree_and_coeff_norm_aeval_term_le p hp Q hQ hd).1

theorem nonvanishing_extension_holds : NonzeroTangentExtension := by
  classical
  intro F _ _ g σ ν _ _ _ _ ρ x v hg hρ hT hx
  obtain ⟨hHouseZero, hDetAux, hv, hKer⟩ := hT
  set e := Fintype.equivFin ν
  set c : ν → ℤ := fun j => if x (.inr j) = 0 then 1 else 0 with hc
  have hshift : ∀ l, Bounded2 1 (shiftedVariable (σ := σ) e c l) := by
    intro l
    refine bounded_one_X_sub_C _ ?_
    rcases l with s | j
    · simp
    · simp only [Sum.elim_inr, hc]
      split_ifs <;> simp
  refine ⟨extendedRelations2 e c ρ, extendedPoint2 e c x, extendedTangentVector e v, extendedIndexEmbed e, fun i => ?_,
    ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩, fun l => ?_, rfl, ?_, fun l hl => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      have h := bounded_one_X_sub_C (τ := σ ⊕ Fin (card ν + 1)) (.inr (Fin.last _)) (m := 1) (by simp)
      rw [C_1] at h
      simp only [extendedRelations2, Fin.lastCases_last]
      exact ⟨h.1.trans hg, polynomial_bound_mono (by omega) h⟩
    | cast k =>
      simp only [extendedRelations2, Fin.lastCases_castSucc]
      exact ⟨totalDegree_aeval_le_of_linear2 (hρ _).1 _ hshift, polynomial_bound_mono (by omega) (bounded_aeval (hρ _) _ hshift)⟩
  · cases i using Fin.lastCases with
    | last => simp [extendedRelations2, extendedPoint2]
    | cast k =>
      simp only [extendedRelations2, Fin.lastCases_castSucc, aeval_extendedPoint_shifted]
      exact hHouseZero _
  · rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
    have hPderivLast : ∀ j, aeval (extendedPoint2 e c x) (pderiv (.inr j) (extendedRelations2 e c ρ (Fin.last _))) =
        if j = Fin.last _ then 1 else 0 := by
      intro j
      simp [extendedRelations2, pderiv_X, Pi.single_apply, eq_comm]
    have hSubmatrix : (Matrix.of fun i j => aeval (extendedPoint2 e c x) (pderiv (.inr j) (extendedRelations2 e c ρ i))).submatrix
        (Fin.last _).succAbove (Fin.last _).succAbove =
        (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).submatrix e.symm e.symm := by
      ext i j
      have hj : (Sum.inr j.castSucc : σ ⊕ Fin (card ν + 1)) = extendedIndexEmbed e (.inr (e.symm j)) := by simp [extendedIndexEmbed]
      simp only [Fin.succAbove_last, Matrix.submatrix_apply, Matrix.of_apply, extendedRelations2, Fin.lastCases_castSucc]
      rw [hj, pderiv_embed_aeval_shifted, aeval_extendedPoint_shifted]
    simp only [Matrix.of_apply] at hSubmatrix ⊢
    simp only [hPderivLast, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      mul_one, hSubmatrix, Matrix.det_submatrix_equiv_self, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact hDetAux
  · simp [extendedTangentVector, hv]
  · cases i using Fin.lastCases with
    | last =>
      rw [sum_extended_index_split e]
      simp [extendedRelations2, extendedTangentVector, pderiv_X, fun l => (extendedIndexEmbed_ne_last e l).symm]
    | cast k =>
      rw [sum_extended_index_split e]
      simp only [extendedRelations2, Fin.lastCases_castSucc, pderiv_embed_aeval_shifted, aeval_extendedPoint_shifted, extendedTangentVector_embed,
        pderiv_last_aeval_shifted, map_zero, mul_zero, add_zero]
      exact hKer s _
  · rcases l with s | k
    · simpa [extendedPoint2] using hx s
    · cases k using Fin.lastCases with
      | last => simp [extendedPoint2]
      | cast k => by_cases h : x (.inr (e.symm k)) = 0 <;> simp [extendedPoint2, hc, h]
  · rw [sum_extended_index_split e]
    have hlast : extendedPoint2 e c x (.inr (Fin.last _)) = 1 := by simp [extendedPoint2]
    rw [hlast, logHeight₁_one, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [extendedPoint_embed]
    rcases l with s | j
    · simp
    · by_cases h : x (.inr j) = 0 <;> simp [hc, h]
  · refine ⟨?_, fun s => extendedTangentVector_embed e v s l⟩
    rw [extendedPoint_embed]
    rcases l with s | j
    · simp
    · simp [hc, hl]

end ArithmeticCore.PointBounds2
