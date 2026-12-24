/- Reading edition
Builds the mixed-radix join of residues modulo q1 and m, its coordinatewise equivalences
and matrix bijections, and lifts nondegenerate families to modulus q1m with a small
failure probability.
-/

module

public import P.Zeta.S.ShiftedProfileWeights
public import P.Zeta.C.CarryVectorsForModularMatrices
public import P.Zeta.B.BinomialBlockMultiplicationMatrices

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ZetaTheory.GridApproximation.DigitLifting

open ZeroEstimates ZeroEstimates.Field ZeroEstimates.Field.Quantitative2 AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace JoinDecomposition

open ZetaTheory.GridApproximation.DigitLifting.BinomialBlockMatrices

def join2 (q₁ m : ℕ) (a : ZMod q₁) (t : ZMod m) : ZMod (q₁ * m) := ((a.val + q₁ * t.val : ℕ) : ZMod (q₁ * m))

theorem val_join (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : ZMod q₁) (t : ZMod m) :
    (join2 q₁ m a t).val = a.val + q₁ * t.val := by
  unfold join2
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have ha := ZMod.val_lt a
  have ht := ZMod.val_lt t
  calc a.val + q₁ * t.val < q₁ + q₁ * t.val := by omega
    _ = q₁ * (t.val + 1) := by ring
    _ ≤ q₁ * m := Nat.mul_le_mul_left _ ht

def joinEquiv (q₁ m : ℕ) [NeZero q₁] [NeZero m] : ZMod q₁ × ZMod m ≃ ZMod (q₁ * m) where
  toFun p := join2 q₁ m p.1 p.2
  invFun z := ((z.val : ZMod q₁), ((z.val / q₁ : ℕ) : ZMod m))
  left_inv p := by
    obtain ⟨a, t⟩ := p
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [val_join]
    refine Prod.ext ?_ ?_
    · simp
    · simp only
      rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt a), zero_add, ZMod.natCast_zmod_val]
  right_inv z := by
    apply ZMod.val_injective
    have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
    simp only [val_join, ZMod.val_natCast]
    have hz := ZMod.val_lt z
    have hd : z.val / q₁ < m := (Nat.div_lt_iff_lt_mul hq).2 (lt_of_lt_of_eq hz (Nat.mul_comm q₁ m))
    rw [Nat.mod_eq_of_lt hd, Nat.mod_add_div]

def piJoinEquiv (J : Type) (q₁ m : ℕ) [NeZero q₁] [NeZero m] :
    (J → ZMod q₁) × (J → ZMod m) ≃ (J → ZMod (q₁ * m)) where
  toFun p := fun j => join2 q₁ m (p.1 j) (p.2 j)
  invFun z := (fun j => ((joinEquiv q₁ m).symm (z j)).1, fun j => ((joinEquiv q₁ m).symm (z j)).2)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
    · exact congrArg Prod.fst ((joinEquiv q₁ m).symm_apply_apply (p.1 j, p.2 j))
    · exact congrArg Prod.snd ((joinEquiv q₁ m).symm_apply_apply (p.1 j, p.2 j))
  right_inv z := funext fun j => (joinEquiv q₁ m).apply_symm_apply (z j)

theorem highDigits_join {J : Type} (q₁ m : ℕ) [NeZero q₁] [NeZero m] (a : J → ZMod q₁) (t : J → ZMod m) :
    ZetaTheory.GridApproximation.highDigits q₁ m (fun j => join2 q₁ m (a j) (t j)) = t := by
  funext j
  have hq : 0 < q₁ := Nat.pos_of_ne_zero (NeZero.ne q₁)
  simp only [ZetaTheory.GridApproximation.highDigits, val_join]
  rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt (ZMod.val_lt (a j)), zero_add, ZMod.natCast_zmod_val]

def matrixMulVecEquiv {J : Type} [Fintype J] [DecidableEq J] (q : ℕ) (g g' : Matrix J J ℤ) (h : g * g' = 1)
    (h' : g' * g = 1) : (J → ZMod q) ≃ (J → ZMod q) where
  toFun v := (g'.map (Int.cast : ℤ → ZMod q)).mulVec v
  invFun v := (g.map (Int.cast : ℤ → ZMod q)).mulVec v
  left_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h
    rw [map_mul, map_one] at e
    change (g.map (Int.cast : ℤ → ZMod q) * g'.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]
  right_inv v := by
    have e := congrArg (Int.castRingHom (ZMod q)).mapMatrix h'
    rw [map_mul, map_one] at e
    change (g'.map (Int.cast : ℤ → ZMod q) * g.map (Int.cast : ℤ → ZMod q)) = 1 at e
    dsimp only
    rw [Matrix.mulVec_mulVec, e, Matrix.one_mulVec]

theorem integer_lift_carry_error_le {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L)
    {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
    (X : Fin (r + 1) × ν → SampleDomain → ResidueVector D q₁) (T : SampleDomain → Fin (r + 1) × ν → ResidueVector D m)
    (hU : Uniform2 (pair2 (fun o x => X x o) T)) :
    ∃ (Z : ν × Fin (r + 1) → SampleDomain → ResidueVector D (q₁ * m))
      (c : (Fin (r + 1) × ν → ResidueVector D m) → Fin (r + 1) × ν → 𝓞 L),
      Uniform2 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
      prob (fun o => ∃ x : Fin (r + 1) × ν,
        ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * lift2 b (Z (x.2, l) o) ≠
          lift2 b (X x o) + (q₁ : 𝓞 L) * lift2 b (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
        ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D) * basisMulNorm b ϖ ^ r / m := by
  classical
  let g := binomialBlockMatrix b ϖ r ν
  let g' := binomialBlockMatrix b (-ϖ) r ν
  have hgg : g * g' = 1 := binomialBlock_mul_neg b ϖ r ν
  have hgg' : g' * g = 1 := by
    have := binomialBlock_mul_neg b (-ϖ) r ν
    rwa [neg_neg] at this
  let Y : SampleDomain → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o j => join2 q₁ m (X j.1 o j.2) (T o j.1 j.2)
  have hY : Uniform2 Y := by
    have := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hU
      ((Equiv.prodCongr (Equiv.curry _ _ _).symm (Equiv.curry _ _ _).symm).trans (piJoinEquiv _ q₁ m))
    exact this
  let mappedY : SampleDomain → (Fin (r + 1) × ν) × D → ZMod (q₁ * m) := fun o => (g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o)
  have hMappedYNondegenerate : Uniform2 mappedY := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hY (matrixMulVecEquiv (q₁ * m) g g' hgg hgg')
  let Z : ν × Fin (r + 1) → SampleDomain → ResidueVector D (q₁ * m) := fun y o e => mappedY o ((y.2, y.1), e)
  have hZNondegenerate : Uniform2 (fun o (y : ν × Fin (r + 1)) => Z y o) := by
    have := AuxiliaryTheory.PrimeCoordinates.Locality.nondegenerate_comp_equiv hMappedYNondegenerate
      ((Equiv.arrowCongr (Equiv.prodCongr (Equiv.prodComm _ _) (Equiv.refl D)) (Equiv.refl _)).trans
        (Equiv.curry _ _ _))
    exact this
  have hunit : IsUnit (g'.map (Int.cast : ℤ → ZMod (q₁ * m))) := by
    have e := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg
    have e' := congrArg (Int.castRingHom (ZMod (q₁ * m))).mapMatrix hgg'
    rw [map_mul, map_one] at e e'
    exact ⟨⟨_, _, e', e⟩, rfl⟩
  have hH : ∀ j, ∑ k, ((|g' j k| : ℤ) : ℝ) ≤ basisMulNorm b ϖ ^ r := fun j => by
    have := binomialBlock_row_abs_le b (-ϖ) r ν j
    rwa [basisMulNorm_neg] at this
  obtain ⟨gridWitness, hct⟩ := ZetaTheory.GridApproximation.exists_carry_predictor q₁ m g' hunit (basisMulNorm b ϖ ^ r) hH hY
  let c : (Fin (r + 1) × ν → ResidueVector D m) → Fin (r + 1) × ν → 𝓞 L := fun t x =>
    ∑ d, (g.mulVec (gridWitness fun j => t j.1 j.2)) (x, d) • b d
  refine ⟨Z, c, hZNondegenerate, ?_⟩
  have hcard : (Fintype.card ((Fin (r + 1) × ν) × D) : ℝ) =
      (Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card D := by
    rw [Fintype.card_prod (Fin (r + 1) × ν) D]
    push_cast
    ring
  refine le_trans (measureReal_mono ?_) (hcard ▸ hct)
  intro o ho
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro ho2
  obtain ⟨x, hx⟩ := ho
  apply hx
  have hGridYEqT : ZetaTheory.GridApproximation.highDigits q₁ m (Y o) = fun j => T o j.1 j.2 := highDigits_join q₁ m _ _
  rw [hGridYEqT] at ho2
  have hlift := ZetaTheory.GridApproximation.lift_mulVec_eq_sub_carry (q₁ * m) g' (Y o)
  have hMulVecMappedY : g.mulVec (ZetaTheory.GridApproximation.integerRepresentatives2 (mappedY o)) =
      ZetaTheory.GridApproximation.integerRepresentatives2 (Y o) - ((q₁ * m : ℕ) : ℤ) • g.mulVec (gridWitness fun j => T o j.1 j.2) := by
    change g.mulVec (ZetaTheory.GridApproximation.integerRepresentatives2 ((g'.map (Int.cast : ℤ → ZMod (q₁ * m))).mulVec (Y o))) = _
    rw [hlift, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hgg, Matrix.one_mulVec, ho2]
  have hsum := binomialBlock_mulVec_basis b ϖ r ν (ZetaTheory.GridApproximation.integerRepresentatives2 (mappedY o)) x
  have hL : ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) *
      lift2 b (Z (x.2, l) o) = ∑ d, (g.mulVec (ZetaTheory.GridApproximation.integerRepresentatives2 (mappedY o))) (x, d) • b d := hsum.symm
  rw [hL, hMulVecMappedY]
  simp only [Pi.sub_apply, Pi.smul_apply, sub_smul, Finset.sum_sub_distrib, ZetaTheory.GridApproximation.integerRepresentatives2, Y, val_join]
  congr 1
  · simp only [ZeroEstimates.Field.lift2, Nat.cast_add, Nat.cast_mul, add_smul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [mul_smul, zsmul_eq_mul, Int.cast_natCast]
  · simp only [c, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [smul_eq_mul, mul_smul, zsmul_eq_mul, Int.cast_natCast]

theorem one_le_basisMulNorm {D : Type} [Fintype D] [DecidableEq D] (b : Module.Basis D ℤ (𝓞 L)) (ϖ : 𝓞 L) :
    1 ≤ basisMulNorm b ϖ := by
  unfold basisMulNorm
  have : (0 : ℝ) ≤ ∑ d, ∑ e, ((|mulMatrix b ϖ d e| : ℤ) : ℝ) :=
    Finset.sum_nonneg fun d _ => Finset.sum_nonneg fun e _ => by exact_mod_cast abs_nonneg _
  linarith

end JoinDecomposition

theorem exists_uniform_realization (w₀ : Setup2 L) (ϖ : 𝓞 L) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ w : Setup2 L, w.toLocalExpansionData = w₀.toLocalExpansionData →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] {r q₁ m : ℕ} [NeZero q₁] [NeZero m]
      (X : Fin (r + 1) × ν → SampleDomain → ResidueVector w.D q₁) (T : SampleDomain → Fin (r + 1) × ν → ResidueVector w.D m),
      Uniform2 (pair2 (fun o x => X x o) T) →
      ∃ (Z : ν × Fin (r + 1) → SampleDomain → ResidueVector w.D (q₁ * m))
        (c : (Fin (r + 1) × ν → ResidueVector w.D m) → Fin (r + 1) × ν → 𝓞 L),
        Uniform2 (fun o (y : ν × Fin (r + 1)) => Z y o) ∧
        prob (fun o => ∃ x : Fin (r + 1) × ν,
          ∑ l : Fin (r + 1), (((l : ℕ).choose (x.1 : ℕ) : ℕ) : 𝓞 L) * ϖ ^ ((l : ℕ) - (x.1 : ℕ)) * w.galoisIntegerLift 1 (Z (x.2, l)) o ≠
            w.galoisIntegerLift 1 (X x) o + (q₁ : 𝓞 L) * lift2 (w.galoisConjugateBasis 1) (T o x) - ((q₁ * m : ℕ) : 𝓞 L) * c (T o) x)
          ≤ 4 * ((Fintype.card (Fin (r + 1) × ν) : ℝ) * Fintype.card w.D) * C ^ r / m := by
  refine ⟨BinomialBlockMatrices.basisMulNorm (w₀.galoisConjugateBasis 1) ϖ, JoinDecomposition.one_le_basisMulNorm _ _, ?_⟩
  intro w hw ν _ _ r q₁ m _ _ X T hU
  have hC : BinomialBlockMatrices.basisMulNorm (w.galoisConjugateBasis 1) ϖ = BinomialBlockMatrices.basisMulNorm (w₀.galoisConjugateBasis 1) ϖ :=
    congrArg (fun h : ZeroEstimates.Field.LocalExpansionData L => BinomialBlockMatrices.basisMulNorm (h.galoisConjugateBasis 1) ϖ) hw
  rw [← hC]
  exact JoinDecomposition.integer_lift_carry_error_le (w.galoisConjugateBasis 1) ϖ X T hU

end ZetaTheory.GridApproximation.DigitLifting
