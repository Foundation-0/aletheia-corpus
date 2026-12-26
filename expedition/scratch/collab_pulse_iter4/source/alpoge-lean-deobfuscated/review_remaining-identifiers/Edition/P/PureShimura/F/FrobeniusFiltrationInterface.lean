/- Reading edition
States that bounded symplectic diagonalization, a product-formula bound, bounded
representation data and root-structure properties together imply the Frobenius projective
filtration statement.
-/

import P.PureShimura.K.KillingResidueQuadraticForm
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.ShiftedBaseIndex
open Matrix NumberField Instances3
open L (harm twistMatrix ad_mul_vec_antisymm ad_smul ad_sub ad_add ad_sum ad_zero killing_symm ad_transpose_killing)
open E (ComplexSubfield)
open SubdataAndModularForms (hMem8 hPolar)
open W (reindexRat)
section
variable {n m : ℕ} {L : LieLattice2 n} {L₁ : LieLattice2 m} {T : Submodule ℂ (Vec2 n ℂ)} (R : RootDecomposition L T) {e ε π : SquareMatrix n ℂ}
  {J : Matrix (Fin m) (Fin n) ℂ} {J' : Matrix (Fin n) (Fin m) ℂ} (p : IsLieEmbedding L L₁ J J' ε) {Y : Vec2 m ℂ} {u : Vec2 n ℂ}
include p
end
variable {D D' : Datum2} {i : Support2 D D'} {c q c₁ C C' q₁ : ℕ} {s : BoundedReductionData i c q} {τ : SeparationBoundData s} (κ : LiftedCellData τ c₁ C C' q₁)
theorem frobeniusProjectiveFiltration_of_core [PureShimuraBounds2.T.Sc] (exists_iterated_contraction : PureShimura2.PadicLevelBounds.T.BoundedSymplecticDiagonalization) (rational_norm_bound_holds : productFormulaBound) (main_statement_of_inputs4 : BoundedSplitPrimeForPairs) (structProps : structureProperties) : PureShimura2.PadicLevelBounds.T.FrobeniusProjectiveFiltration := by
  intro c c₁
  refine (exists_iterated_contraction c₁).imp_of_const fun C₀ h C C' hC => (h C hC).elim fun E sp => ⟨2 * E + 3 + 2, ?_⟩
  intro D D' i q s τ q₁ κ q₂ a y y' tr e hAdNilpotent pa hScaleChain
  replace sp := fun l m k h => (sp _ _ _ _ _ _ _ _ _ (κ.d l m) k h).2
  clear h
  have := finiteDimensional_sup_sup s
  have : NumberField ↥(s.L ⊔ s.L' ⊔ i.F) := {}
  have p := embeddingPair_of_reduction κ.b s.proj2.1.fa.2.2.1
  have q0 := κ.b.quarterMin.2.1
  have hMapAd : hMem8 (ad κ.D₁.L ℚ y') = ad κ.D₁.L ℂ (permutationTags (countable_algebraicClosure_rat y')) := ad_map_eq_ad_comp (Rat.castHom ℂ) y'
  have hComplexAdNilpotent : IsNilpotent (ad κ.D₁.L ℂ (permutationTags (countable_algebraicClosure_rat y'))) := hMapAd ▸ hAdNilpotent.map (Rat.castHom ℂ).mapMatrix
  have ce := ad_mul_eq_zero_of_nilpotent s.R' p (preservesToralSplit_of_structure s structProps) hComplexAdNilpotent (hMapAd ▸ pa)
  have sY : ∀ σ : ℂ ≃+* ℂ, σ ∘ (κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y')) = κ.b.J'.map σ *ᵥ permutationTags (countable_algebraicClosure_rat y') := fun σ =>
    (comp_mulVec_eq_map_mulVec σ _ (permutationTags (countable_algebraicClosure_rat y'))).trans (congrArg _ (funext fun k => map_ratCast σ (y' k)))
  have ar := fun (σ : ℂ ≃+* ℂ) k => norm_residue_le_quadratic s.R' (p.map σ) (r := countable_algebraicClosure_rat y') (x := κ.x')
    (connectedComponentIn_subset _ _ (κ.b.quarterMin.2.2.1.2.2.2.1 _ s.mem_roots_map_of_eval_eq_zero.2.1.pt.1.1)) (by
      rw [LiftedCellData.x', reindexRat, L.complexify_mulVec2, show Matrix.map _ Complex.ofReal = (height_mul2 ℂ κ.b.ι).map σ from Matrix.ext fun x y => by simp [height_mul2],
        mulVec_mulVec, ← map_mul8, mul_eq_idempotent p κ.b.conj_mul_eq2.2.2.2.1]
      exact mulVec_mem_toral_of_mem_center s.R' (p.map σ).e (L.mem_rationalSpan_iff_forall_functional.2 fun φ =>
        L.mem_real_span_iff_rho_add_central.1 s.mem_roots_map_of_eval_eq_zero.2.1.pt.1.2.2 (φ ∘ₗ Complex.ofRealAm.toLinearMap.restrictScalars ℚ)))
    (withTensor s κ.b.rat.1 σ) (withTensor s κ.b.rat.2.1 σ) k (s.mem_roots_map_of_eval_eq_zero.2.1.pr k).2.2.2.2.1
  have hValuationBound : ∀ (l : pairConsistencyIndicator) (σ : ℂ ≃+* ℂ) j, (τ.v l).ν (residue_partition_sum_mem D.L (s.R'.π j) (κ.b.J'.map σ *ᵥ permutationTags (countable_algebraicClosure_rat y'))) ≤
      ((τ.v l).ν q₁)⁻¹ ^ 3 * (((τ.v l).ν q₁)⁻¹ ^ E * ((τ.v l).ν q₂)⁻¹) ^ 2 := fun l σ j => by
    have o : ∀ N : ℕ, 0 < N → 1 ≤ ((τ.v l).ν N)⁻¹ := fun N h => by rw [CellAssignment.inv_nu_eq_pow _ h]; exact one_le_pow₀ (one_le_prime l)
    have hPadicNormLeOne : logT (padicVal l) 1 (Rat.castHom ℚ_[l] ∘ matrixCentralizer y) := fun k => (congrArg norm (Rat.cast_intCast _)).trans_le (Padic.norm_int_le_one _)
    have hCastYEq : Rat.castHom ℚ_[l] ∘ y' = (shiftedCoordEval l a).1 *ᵥ (Rat.castHom ℚ_[l] ∘ matrixCentralizer y) := e ▸ comp_mulVec_eq_map_mulVec _ _ _
    rw [show permutationTags (countable_algebraicClosure_rat y') = (τ.v l).κ ∘ Rat.castHom ℚ_[l] ∘ y' from funext fun k => (map_ratCast (τ.v l).κ (y' k)).symm] at ce ⊢
    by_cases m : l ∈ τ.𝓛
    · obtain ⟨k, hKCondition, kK⟩ := (tr.2.2 l).2 m
      rw [(κ.on l m).2.1] at kK
      refine residue_padic_val_bound κ main_statement_of_inputs4 m (by positivity) ce (fun z => mono45 (sp l m k ((κ.on l m).2.2.1 ▸ hKCondition) _ z ?_) ?_) σ j
      · rw [hCastYEq, mulVec_mulVec]; exact one_mul (1 : ℝ) ▸ RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion kK.1.2.1.1 hPadicNormLeOne one_pos.le one_pos.le
      · rw [pow_mul', ← CellAssignment.inv_nu_eq_pow (τ.v l) q0]; exact le_mul_of_one_le_right (by positivity) (o _ tr.2.1)
    · refine rowSchedule κ main_statement_of_inputs4 _ (by positivity) (fun k => ((τ.v l).nm _).trans_le ?_) σ j
      rw [hCastYEq]
      refine (RationalPeriodMap.mul_vec_eq_of_cm_fixed_torsion ((tr.2.2 l).1 m).1 hPadicNormLeOne (by positivity) one_pos.le k).trans ?_
      rw [mul_one, ← valuation_natCast_eq_padicNorm (τ.v l)]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (o _ q0))
  have z : ∀ j, s.R'.π j *ᵥ κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y') = 0 := fun j => (ar (.refl ℂ) j).2 (by_contra fun o => by
    have hMulVecMemSup : ∀ k, (κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y')) k ∈ s.L ⊔ s.L' ⊔ i.F :=
      inv2 (fun a b => le_sup_right (a := s.L ⊔ s.L') (κ.b.rat.2.1 a b)) fun k => SubfieldClass.ratCast_mem _ (y' k)
    let η : ↥(s.L ⊔ s.L' ⊔ i.F) := ⟨q₁ ^ (2 * E + 3) * q₂ ^ 2 * residue_partition_sum_mem D.L (s.R'.π j) (κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y')),
      mul_mem (mul_mem (pow_mem (natCast_mem _ _) _) (pow_mem (natCast_mem _ _) _)) (sum_mem (t := Finset.univ) fun k _ => mul_mem (hMulVecMemSup k)
        (inv2 (A := killingMatrix2 D.L ℂ) (fun _ _ => intCast_mem _ _) (inv2 (fun a b => (le_sup_right.trans le_sup_left : s.L' ≤ s.L ⊔ s.L' ⊔ i.F)
          ((s.mem_roots_map_of_eval_eq_zero.2.1.pr j).2.2.1 a b)) hMulVecMemSup) k))⟩
    have f : ∀ φ : ↥(s.L ⊔ s.L' ⊔ i.F) →+* ℂ, ∃ (σ : ℂ ≃+* ℂ) (k : _),
        φ η = q₁ ^ (2 * E + 3) * q₂ ^ 2 * residue_partition_sum_mem D.L (s.R'.π k) (κ.b.J'.map σ *ᵥ permutationTags (countable_algebraicClosure_rat y')) := fun φ => by
      obtain ⟨σ, h⟩ := GeometricPointStabilizers.HasBoundedProjectiveCoords.exists_complex_auto_extending (algebraMap _ ℂ) φ
      obtain ⟨k, hk⟩ := (s.mem_roots_map_of_eval_eq_zero.2.1.pr j).2.2.2.2.2 σ
      exact ⟨σ, k, (h η).symm.trans ((map_mul σ _ _).trans (by
        rw [residue_aut_apply, hk, sY, map_mul, map_pow, map_pow, map_natCast, map_natCast]))⟩
    have n0 : 0 ≤ hPolar κ.D₁ κ.x' (countable_algebraicClosure_rat y') := (norm_nonneg _).trans (ar (.refl ℂ) j).1
    have n1 : ∀ N : ℕ, 0 < N → (N : ℂ) ≠ 0 := fun N h => Nat.cast_ne_zero.2 h.ne'
    have := rational_norm_bound_holds _ η 1 _ (fun h => mul_ne_zero (mul_ne_zero (pow_ne_zero _ (n1 _ q0)) (pow_ne_zero _ (n1 _ tr.2.1))) o
      (congrArg Subtype.val h)) one_ne_zero (fun φ => show _ ≤ ((q₁ : ℝ) + q₂) ^ (2 * E + 3 + 2) * hPolar κ.D₁ κ.x' (countable_algebraicClosure_rat y') by
        obtain ⟨σ, k, h⟩ := f φ
        rw [h, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast, pow_add _ (2 * E + 3)]
        exact mul_le_mul (by gcongr <;> simp) (ar σ k).1 (norm_nonneg _) (by positivity)) fun l _ => ⟨τ.v ⟨l, Fact.out⟩, by
        rw [Rat.cast_one, norm_one]
        refine Finset.prod_le_one₀ (fun φ _ => AbsoluteValue.nonneg _ _) fun φ _ => ?_
        obtain ⟨σ, k, h⟩ := f φ
        have a1 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ q0)
        have a2 := (τ.v ⟨l, Fact.out⟩).ν.pos (n1 _ tr.2.1)
        rw [h, map_mul, map_mul, map_pow, map_pow]
        exact (mul_le_mul_of_nonneg_left (hValuationBound ⟨l, Fact.out⟩ σ k) (by positivity)).trans_eq (by simp only [inv_pow]; field_simp; ring)⟩
    rw [Rat.cast_one, abs_one] at this
    exact (pow_lt_one₀ (by positivity) hScaleChain Module.finrank_pos.ne').not_ge this)
  have t := mem_hom_iff_intertwines s.R' _ (s.R'.dec _).1 fun k h => (h (z k)).elim
  have u : κ.b.J' *ᵥ permutationTags (countable_algebraicClosure_rat y') = 0 := L.eq_zero_of_ad_eq_zero D.mem (ext_of_toral_and_roots s.R' (fun b w => by rw [zero_mulVec, (s.R'.norm_charpoly_root_le _ t).1 b w]) fun k => by
    rw [zero_mulVec, ((s.R'.norm_charpoly_root_le _ t).2 k).1, nil' p hComplexAdNilpotent (s.R'.consequence_of_common_and_shared k).1 ((s.R'.norm_charpoly_root_le _ t).2 k).1, zero_smul])
  have : y' = 0 := funext fun k => Rat.cast_eq_zero.1 (Complex.ofReal_eq_zero.1
    (congrFun (eq_zero_of_conj_vanish κ.b fun σ => by rw [← sY, u, CellAssignment.valuation_pointX_nonneg_of_torsion]) k))
  have : matrixCentralizer y = 0 := by rw [← one_mulVec (matrixCentralizer y), ← a.inv_mul, ← mulVec_mulVec, ← e, this, mulVec_zero]
  exact funext fun k => Int.cast_eq_zero.1 (congrFun this k)
end PureShimura2.PadicLevelBounds.ShiftedBaseIndex
