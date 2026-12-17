/- Reading edition
Derives a trace matrix identity from a split adjoint intertwiner and establishes
proportionality of the pulled back Killing form under the stated hypotheses.
-/

import P.PureShimura.K.KernelProjectionAndRowVanishing
import P.PureShimura.R.RationalStructureOfDomainProjection
import P.SpecialPoints.E.EffectiveChartAndFrameStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.C.KillingFormPullback
open Matrix Finset PureShimura2 PureShimura2.L PureShimura2.matrixSubring2 PureShimura2.matrixSubring2.P
open normProduct (ratMatrixToComplex)

theorem blockMinGram {F : Type} [Field F] {n N : ℕ} {L : LieLattice2 n} (u : IsUnit (killingMatrix2 L F).det) {s : Fin N → SquareMatrix N F}
    {E : Matrix (Fin N) (Fin n) F} {Y : Matrix (Fin n) (Fin N) F} (e : E * Y = 1) (h : ∀ x, E * ad L F x = continuous_ad s (E *ᵥ x) * E) :
    E * (killingMatrix2 L F)⁻¹ * Eᵀ * (of fun i j => (s i * s j).trace) = 1 := by
  have hDotMulVecEq : ∀ v w, w ⬝ᵥ killingMatrix2 L F *ᵥ ((killingMatrix2 L F)⁻¹ * Eᵀ) *ᵥ v = (E *ᵥ w) ⬝ᵥ v := fun v w => by
    rw [mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ u, dotProduct_mulVec, vecMul_transpose]
  have az : ∀ v, ad L F (((killingMatrix2 L F)⁻¹ * Eᵀ) *ᵥ v) * (Y * E) = ad L F (((killingMatrix2 L F)⁻¹ * Eᵀ) *ᵥ v) := fun v => by
    have k : ∀ x, E *ᵥ x = 0 → ad L F (((killingMatrix2 L F)⁻¹ * Eᵀ) *ᵥ v) *ᵥ x = 0 := fun x hx =>
      eq_zero_of_mulVec_eq_zero u.ne_zero (funext fun i => by
        have := killing_ad_mulVec_left (L := L) x (Pi.single i 1) (((killingMatrix2 L F)⁻¹ * Eᵀ) *ᵥ v)
        rw [hDotMulVecEq, mulVec_mulVec, h, hx, structureCombination_apply, map_zero, Matrix.zero_mul, zero_mulVec, zero_dotProduct, ad_mul_vec_antisymm, mulVec_neg,
          dotProduct_neg, neg_neg, single_one_dotProduct] at this
        exact this.symm)
    refine ext_iff_mulVec.2 fun x => ?_
    have := k (x - (Y * E) *ᵥ x) (by rw [mulVec_sub, mulVec_mulVec, ← Matrix.mul_assoc, e, Matrix.one_mul, sub_self])
    rw [mulVec_sub, sub_eq_zero, mulVec_mulVec] at this
    exact this.symm
  have tr : ∀ a b, a ⬝ᵥ (of fun i j => (s i * s j).trace) *ᵥ b = (continuous_ad s a * continuous_ad s b).trace := fun a b => by
    simp only [continuous_ad, Matrix.sum_mul, Matrix.mul_sum, trace_sum, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul,
      dotProduct, mulVec, of_apply, mul_sum]
    exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  refine mul_eq_one_comm.1 (matrix_ext_of_dot_mul_vec fun a v => ?_)
  have hMulVecEqSelf : E *ᵥ Y *ᵥ a = a := by rw [mulVec_mulVec, e, one_mulVec]
  have m : ∀ x z, continuous_ad s (E *ᵥ x) * continuous_ad s (E *ᵥ z) = E * (ad L F x * ad L F z * Y) := fun x z => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc _ E, h, Matrix.mul_assoc, Matrix.mul_assoc, e, mul_one]
  rw [← mulVec_mulVec, Matrix.mul_assoc, ← mulVec_mulVec v E, tr, one_mulVec, ← hMulVecEqSelf, m, trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, az, ← killing_eq_trace_ad_mul, hDotMulVecEq]

theorem killing_form_pullback_proportional : realizedFrameIdentities := fun D K μ n c N A _ P φ 𝓔 re => by
  have : CharZero μ.M := charZero_of_injective_algebraMap (algebraMap ℂ μ.M).injective
  obtain ⟨Y, e⟩ := exists_right_inverse_of_full_rank re.lie.1
  refine ⟨?_, fun b j k => ?_⟩
  · rw [show (of fun i j => φ (P.c i * P.c j).trace) = of fun i j => ((P.c i).map φ * (P.c j).map φ).trace from
      Matrix.ext fun i j => by simp [Matrix.trace, mul_apply]]
    exact blockMinGram (killing_det_ne_zero D.mem).isUnit e re.lie.2
  have a1 : (of fun i => P.jets [i] b).map φ * 𝓔 = of fun i => c.row [i] b := Matrix.ext fun i => congrFun (realized_jet_row_eq re [i] b)
  have a0 : P.l.map φ * 𝓔 = of (c.row []) := Matrix.ext fun i => congrFun (realized_jet_row_eq re [] i)
  have h1 : 𝓔ᵀ * ((of fun j => P.l b ᵥ* P.c j).map φ * 𝓔) =
      of fun p q => c.row [] b ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1)) := Matrix.ext fun p q => by
    have := congrFun (congrArg ((φ ∘ P.l b) ᵥ* ·) (re.lie.2 (Pi.single p 1))) q
    simp only [← vecMul_vecMul, (re.co b).2.2.1] at this
    refine Eq.trans ?_ (this.symm.trans ?_)
    · rw [← Matrix.mul_assoc]
      refine congrArg (fun r => (r ᵥ* 𝓔) q) (funext fun k => ?_)
      simp only [mul_apply, isChartPlace.ad, continuous_ad, vecMul, dotProduct, Matrix.sum_apply, mul_sum, mulVec_single_one, map_sum, map_mul,
        map_apply, of_apply, transpose_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply, col_apply]
      exact sum_comm.trans (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
    · change ∑ k, c.row [] b k * _ = ∑ k, c.row [] b k * _
      simp [ad, Pi.single_apply]
  have h2 : (of fun p q => c.row [] b ⬝ᵥ (algebraMap ℂ μ.M ∘ (ad D.L ℂ (Pi.single p 1) *ᵥ Pi.single q 1))) =
      𝓔ᵀ * (((of fun i => P.jets [i] b)ᵀ * P.l - P.lᵀ * of fun i => P.jets [i] b).map φ * 𝓔) := by
    simp only [Matrix.map_sub _ (map_sub φ), Matrix.map_mul, transpose_map, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc,
      a0, a1, ← Matrix.mul_assoc 𝓔ᵀ, ← transpose_mul]
    ext p q
    have := μ.monoElt (Pi.single p 1) (Pi.single q 1) (c.t b)
    rw [c.ch, c.ch (Pi.single q 1) (μ.ξ _ _)] at this
    simp only [of_apply, row_dotProduct, Matrix.sub_apply, mul_apply, transpose_apply, FiniteCoords.row, List.foldr, mul_comm (c.δ _ _)]
    linear_combination this
  have can : ∀ t : SquareMatrix N μ.M, Yᵀ * (𝓔ᵀ * (t * 𝓔)) * Y = t := fun t => by
    rw [← Matrix.mul_assoc, ← transpose_mul, e, transpose_one, Matrix.one_mul, Matrix.mul_assoc, e, mul_one]
  refine (congrFun (congrFun ((can _).symm.trans ((congrArg (Yᵀ * · * Y) (h1.trans h2)).trans (can _))) j) k).trans (congrArg φ ?_)
  simp only [Matrix.sub_apply, mul_apply, transpose_apply, of_apply, sum_sub_distrib, mul_comm (P.jets _ b j)]

theorem assemble_killing_form_consequences (rowSchedule : scaleFactor5.RationalProjection2.spanCondition) (sp : LinearGroup.BoundedSymplecticDiagonalization) (minLie : F.MinimalLieDomainProperties) : adjointStabilityOfLevelThree := fun D W hk hγ z x hx => by
  obtain ⟨U, u, s, hs⟩ := rowSchedule D 3 three_pos dvd_rfl
  obtain ⟨⟨U', hUSpec, hc, ht⟩, -⟩ := sp D
  have le := ((minLie D U' _).2 (ht _ u.1.1).1).2.2 U _ u.1 fun y hy => s.ge hy.1
  obtain ⟨e, he⟩ := exists_kernel_projection_commuting D
  have q : ∀ a : Vec2 D.n ℚ, ad D.L ℂ (Rat.castHom ℂ ∘ a) *ᵥ x ∈ W := fun a => by
    obtain ⟨a, ha, k, hk', rfl⟩ := Submodule.mem_sup.1 (hUSpec.sup_eq_top.ge (Submodule.mem_top (x := a)))
    rw [show Rat.castHom ℂ ∘ (a + k) = Rat.castHom ℂ ∘ a + permutationTags (countable_algebraicClosure_rat k) from funext fun i => by simp [permutationTags, countable_algebraicClosure_rat], ad_add, add_mulVec]
    refine W.add_mem ?_ (hk _ ((he _).1.2 ?_))
    · rw [← ad_map_ringHom]
      refine Submodule.span_induction (p := fun A _ => A.map (Rat.castHom ℂ) *ᵥ x ∈ W) ?_ (by simp) (fun A B _ _ h1 h2 => ?_)
        (fun r A _ h => ?_) (hs a (le ha))
      · rintro _ ⟨γ, g, rfl⟩
        rw [← RingHom.mapMatrix_apply, map_sub, map_one, sub_mulVec, one_mulVec]
        exact W.sub_mem (hγ γ g x hx) hx
      · rw [Matrix.map_add _ (map_add _), add_mulVec]; exact W.add_mem h1 h2
      · rw [show (r • A).map (Rat.castHom ℂ) = (r : ℂ) • A.map (Rat.castHom ℂ) from Matrix.ext fun _ _ => by simp, smul_mulVec]
        exact W.smul_mem _ h
    · have : stripRegion D (permutationTags (countable_algebraicClosure_rat k)) := fun y hy => by
        rw [Datum2.complexAdjoint, ad_complexify, ← complexify_mulVec2, show ad D.L ℝ y *ᵥ countable_algebraicClosure_rat k = 0 from (hc k).1 hk' y hy]
        exact funext fun _ => Complex.ofReal_zero
      rw [mulVec_mulVec, (he _).2.1, (he _).1.1 this, ad_zero, zero_mulVec]
  rw [pi_eq_sum_univ' z, ad_sum, Matrix.sum_mulVec]
  refine W.sum_mem fun i _ => ?_
  rw [ad_smul, smul_mulVec, show (Pi.single i 1 : Vec2 D.n ℂ) = Rat.castHom ℂ ∘ (Pi.single i 1 : Vec2 D.n ℚ) from
    funext fun j => by simp [Pi.single_apply, apply_ite (Rat.cast : ℚ → ℂ)]]
  exact W.smul_mem _ (q _)

end PureShimuraBounds2.C.KillingFormPullback
