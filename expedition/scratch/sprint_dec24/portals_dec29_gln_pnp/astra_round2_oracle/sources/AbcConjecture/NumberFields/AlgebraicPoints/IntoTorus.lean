import AbcConjecture.NumberFields.AlgebraicPoints.FrameStatements
import AbcConjecture.NumberFields.HeightInequalities.Effective.PolynomialBounds.PolynomialSizes

noncomputable section
namespace AbcNumberFields.Points
open AbcNumberFields.V AbcNumberFields.V.Four AbcNumberFields.DegreeFree AbcNumberFields.DegreeFree.Vojta
open MvPolynomial Height AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.EffectiveHeightInequalities.BoundedLaws
open Fintype (card)
open AbcNumberFields.Relative (At TangentTo height)
variable {F : Type} [Field F]

private theorem pderiv_aeval_chain {σ ι R : Type} [CommRing R] [Fintype σ] [DecidableEq σ] [DecidableEq ι]
    (φ : σ → MvPolynomial ι R) (p : MvPolynomial σ ℤ) (j : ι) :
    pderiv j (aeval φ p) = ∑ l, aeval φ (pderiv l p) * pderiv j (φ l) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p m h =>
    simp only [map_mul, aeval_X, Derivation.leibniz, h, smul_eq_mul, pderiv_X, Pi.single_apply]
    simp [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, apply_ite (aeval φ), ite_mul]

private theorem aeval_aeval_subst {σ ι : Type} (φ : σ → MvPolynomial ι ℤ) (y : ι → F) (p : MvPolynomial σ ℤ) :
    aeval y (aeval φ p) = aeval (fun l => aeval y (φ l)) p := by
  induction p using MvPolynomial.induction_on with
  | C b => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m h => simp only [map_mul, aeval_X, h]

variable {σ ν : Type} {n : ℕ} (e : ν ≃ Fin n)

private def liftIndex : σ ⊕ ν → σ ⊕ Fin (n + 1) := Sum.map id fun j => (e j).castSucc

private theorem liftIndex_injective : Function.Injective (liftIndex (σ := σ) e) :=
  Sum.map_injective.2 ⟨Function.injective_id, Fin.castSucc_injective _ |>.comp e.injective⟩

private theorem liftIndex_ne_last (l : σ ⊕ ν) : liftIndex e l ≠ .inr (Fin.last n) := by
  rcases l with s | j
  · simp [liftIndex]
  · simp [liftIndex, Fin.castSucc_ne_last]

private theorem sum_liftIndex [Fintype σ] [Fintype ν] {M : Type} [AddCommMonoid M] (F : σ ⊕ Fin (n + 1) → M) :
    ∑ l, F l = ∑ l, F (liftIndex e l) + F (.inr (Fin.last n)) := by
  simp only [Fintype.sum_sum_type, Fin.sum_univ_castSucc, liftIndex, Sum.map_inl, Sum.map_inr, id]
  rw [← e.sum_comp (fun k => F (.inr k.castSucc)), add_assoc]

private def shiftSubst (c : ν → ℤ) (l : σ ⊕ ν) : MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  X (liftIndex e l) - C (Sum.elim (fun _ => 0) c l)

private def shiftedTorusEquations (c : ν → ℤ) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : Fin (n + 1) → MvPolynomial (σ ⊕ Fin (n + 1)) ℤ :=
  Fin.lastCases (motive := fun _ => MvPolynomial (σ ⊕ Fin (n + 1)) ℤ) (X (.inr (Fin.last n)) - 1)
    fun k => aeval (shiftSubst e c) (ρ (e.symm k))

private def torusPoint (c : ν → ℤ) (x : σ ⊕ ν → F) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun s => x (.inl s)) (Fin.lastCases (motive := fun _ => F) 1 fun k => x (.inr (e.symm k)) + c (e.symm k))

private def torusVec (v : σ → σ ⊕ ν → F) (s : σ) : σ ⊕ Fin (n + 1) → F :=
  Sum.elim (fun t => v s (.inl t)) (Fin.lastCases (motive := fun _ => F) 0 fun k => v s (.inr (e.symm k)))

private theorem torusPoint_liftIndex (c : ν → ℤ) (x : σ ⊕ ν → F) (l : σ ⊕ ν) :
    torusPoint e c x (liftIndex e l) = x l + (Sum.elim (fun _ => 0) c l : ℤ) := by
  rcases l with s | j <;> simp [torusPoint, liftIndex]

private theorem torusVec_liftIndex (v : σ → σ ⊕ ν → F) (s : σ) (l : σ ⊕ ν) :
    torusVec e v s (liftIndex e l) = v s l := by
  rcases l with t | j <;> simp [torusVec, liftIndex]

private theorem aeval_torusPoint (c : ν → ℤ) (x : σ ⊕ ν → F) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    aeval (torusPoint e c x) (aeval (shiftSubst e c) p) = aeval x p := by
  have h : (fun l => aeval (torusPoint e c x) (shiftSubst e c l)) = x :=
    funext fun l => by simp [shiftSubst, torusPoint_liftIndex]
  rw [aeval_aeval_subst, h]

private theorem pderiv_liftIndex [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) (l : σ ⊕ ν) :
    pderiv (liftIndex e l) (aeval (shiftSubst e c) p) = aeval (shiftSubst e c) (pderiv l p) := by
  rw [pderiv_aeval_chain]
  simp [shiftSubst, pderiv_X, Pi.single_apply, (liftIndex_injective e).eq_iff]

private theorem pderiv_last [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] (c : ν → ℤ) (p : MvPolynomial (σ ⊕ ν) ℤ) :
    pderiv (.inr (Fin.last n)) (aeval (shiftSubst (σ := σ) e c) p) = 0 := by
  rw [pderiv_aeval_chain]
  refine Finset.sum_eq_zero fun l _ => ?_
  simp [shiftSubst, pderiv_X, (liftIndex_ne_last e l).symm]

private theorem bounded_X_sub_C {τ : Type} (i : τ) {m : ℤ} (hm : m.natAbs ≤ 1) :
    Bounded 1 (X i - C m : MvPolynomial τ ℤ) := by
  refine ⟨(totalDegree_sub _ _).trans (max_le (totalDegree_X i).le ((totalDegree_C m).le.trans zero_le_one)), ?_⟩
  have h := l1Norm_add_le (X i : MvPolynomial τ ℤ) (-C m)
  rw [l1Norm_neg, ← sub_eq_add_neg] at h
  have hX : l1Norm (X i : MvPolynomial τ ℤ) = 1 := (l1Norm_monomial (Finsupp.single i 1) 1).trans Int.natAbs_one
  have hC : l1Norm (C m : MvPolynomial τ ℤ) = m.natAbs := by rw [C_apply, l1Norm_monomial]
  change l1Norm _ ≤ 2 ^ 1
  omega

private theorem totalDegree_aeval_le {τ κ : Type} {g : ℕ} {p : MvPolynomial τ ℤ} (hp : p.totalDegree ≤ g)
    (Q : τ → MvPolynomial κ ℤ) (hQ : ∀ i, Bounded 1 (Q i)) : (aeval Q p).totalDegree ≤ g := by
  rw [aeval_def, eval₂_eq, algebraMap_eq]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd => ?_)
  simpa using (term_bound p hp Q hQ hd).1

theorem intoTorus : IntoTorus := by
  classical
  intro F _ _ g σ ν _ _ _ _ ρ x v hg hρ hT hx
  obtain ⟨hzero, hdet, hv, hker⟩ := hT
  set e := Fintype.equivFin ν
  set c : ν → ℤ := fun j => if x (.inr j) = 0 then 1 else 0 with hc
  have hshift : ∀ l, Bounded 1 (shiftSubst (σ := σ) e c l) := by
    intro l
    refine bounded_X_sub_C _ ?_
    rcases l with s | j
    · simp
    · simp only [Sum.elim_inr, hc]
      split_ifs <;> simp
  refine ⟨shiftedTorusEquations e c ρ, torusPoint e c x, torusVec e v, liftIndex e, fun i => ?_,
    ⟨fun i => ?_, ?_, fun s t => ?_, fun s i => ?_⟩, fun l => ?_, rfl, ?_, fun l hl => ?_⟩
  · cases i using Fin.lastCases with
    | last =>
      have h := bounded_X_sub_C (τ := σ ⊕ Fin (card ν + 1)) (.inr (Fin.last _)) (m := 1) (by simp)
      rw [C_1] at h
      simp only [shiftedTorusEquations, Fin.lastCases_last]
      exact ⟨h.1.trans hg, bounded_mono (by omega) h⟩
    | cast k =>
      simp only [shiftedTorusEquations, Fin.lastCases_castSucc]
      exact ⟨totalDegree_aeval_le (hρ _).1 _ hshift, bounded_mono (by omega) (bounded_aeval (hρ _) _ hshift)⟩
  · cases i using Fin.lastCases with
    | last => simp [shiftedTorusEquations, torusPoint]
    | cast k =>
      simp only [shiftedTorusEquations, Fin.lastCases_castSucc, aeval_torusPoint]
      exact hzero _
  · rw [Matrix.det_succ_row _ (Fin.last _), Fin.sum_univ_castSucc]
    have hrow : ∀ j, aeval (torusPoint e c x) (pderiv (.inr j) (shiftedTorusEquations e c ρ (Fin.last _))) =
        if j = Fin.last _ then 1 else 0 := by
      intro j
      simp [shiftedTorusEquations, pderiv_X, Pi.single_apply, eq_comm]
    have hblock : (Matrix.of fun i j => aeval (torusPoint e c x) (pderiv (.inr j) (shiftedTorusEquations e c ρ i))).submatrix
        (Fin.last _).succAbove (Fin.last _).succAbove =
        (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).submatrix e.symm e.symm := by
      ext i j
      have hj : (Sum.inr j.castSucc : σ ⊕ Fin (card ν + 1)) = liftIndex e (.inr (e.symm j)) := by simp [liftIndex]
      simp only [Fin.succAbove_last, Matrix.submatrix_apply, Matrix.of_apply, shiftedTorusEquations, Fin.lastCases_castSucc]
      rw [hj, pderiv_liftIndex, aeval_torusPoint]
    simp only [Matrix.of_apply] at hblock ⊢
    simp only [hrow, Fin.castSucc_ne_last, ↓reduceIte, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
      mul_one, hblock, Matrix.det_submatrix_equiv_self, Fin.val_last, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    exact hdet
  · simp [torusVec, hv]
  · cases i using Fin.lastCases with
    | last =>
      rw [sum_liftIndex e]
      simp [shiftedTorusEquations, torusVec, pderiv_X, fun l => (liftIndex_ne_last e l).symm]
    | cast k =>
      rw [sum_liftIndex e]
      simp only [shiftedTorusEquations, Fin.lastCases_castSucc, pderiv_liftIndex, aeval_torusPoint, torusVec_liftIndex,
        pderiv_last, map_zero, mul_zero, add_zero]
      exact hker s _
  · rcases l with s | k
    · simpa [torusPoint] using hx s
    · cases k using Fin.lastCases with
      | last => simp [torusPoint]
      | cast k => by_cases h : x (.inr (e.symm k)) = 0 <;> simp [torusPoint, hc, h]
  · rw [sum_liftIndex e]
    have hlast : torusPoint e c x (.inr (Fin.last _)) = 1 := by simp [torusPoint]
    rw [hlast, logHeight₁_one, add_zero]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [torusPoint_liftIndex]
    rcases l with s | j
    · simp
    · by_cases h : x (.inr j) = 0 <;> simp [hc, h]
  · refine ⟨?_, fun s => torusVec_liftIndex e v s l⟩
    rw [torusPoint_liftIndex]
    rcases l with s | j
    · simp
    · simp [hc, hl]

end AbcNumberFields.Points
