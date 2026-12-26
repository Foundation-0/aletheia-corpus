/- Reading edition
Bounds splitting field degrees, shows i is integral and (3+4i)/5 is not torsion, controls
valuations of divisor levels, and combines inputs to prove the bounded abelian frame lift.
-/

import P.PureShimura.T.TorusScalingAndHeightAssembly
import P.PureShimura.P.PadicCongruenceNeighborhoods
import P.PureShimura.R.RingHomMapsOfWeightSpaces

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.AbelianFrameLift
open Matrix Finset NumberField IntermediateField Polynomial LevelBoundAlgebraic LiftedCellExistence HeightsFromUniform CayleyChart
open Module (finrank)
open E (ComplexSubfield)
open GeometricPointStabilizers (AllIntegral)
open SubdataAndModularForms (hMem8)

def withTensor : ComplexSubfield := (RingHom.eqLocusField (starRingEnd ℂ) (RingHom.id ℂ)).toIntermediateField fun x => map_ratCast (starRingEnd ℂ) x
theorem finrank_adjoin_le_pow_card4 (d : ℕ) (S : Finset ℂ) (h : ∀ a ∈ S, IsIntegral ℚ a ∧ (minpoly ℚ a).natDegree ≤ d) :
    finrank ℚ (adjoin ℚ (S : Set ℂ)) ≤ d ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [coe_empty, adjoin_empty, IntermediateField.finrank_bot]; exact le_rfl
  | insert a S m k =>
    rw [coe_insert, Set.insert_eq, adjoin_union, card_insert_of_notMem m, pow_succ']
    exact (finrank_sup_le _ _).trans (Nat.mul_le_mul ((adjoin.finrank (h a (mem_insert_self _ _)).1).trans_le (h a (mem_insert_self _ _)).2)
      (k fun b o => h b (mem_insert_of_mem o)))
theorem rkRoot {P : ℚ[X]} {d : ℕ} (h : P.natDegree ≤ d) : FiniteDimensional ℚ (adjoin ℚ (P.rootSet ℂ)) ∧
    finrank ℚ (adjoin ℚ (P.rootSet ℂ)) ≤ (d + 1) ^ d := by
  have k : ∀ a ∈ P.rootSet ℂ, IsIntegral ℚ a := fun a m => (isAlgebraic_of_mem_rootSet m).isIntegral
  refine ⟨finiteDimensional_adjoin k, ?_⟩
  rw [← Set.coe_toFinset (P.rootSet ℂ)]
  refine (finrank_adjoin_le_pow_card4 (d + 1) _ fun a m => ⟨k a (Set.mem_toFinset.1 m), (natDegree_le_of_dvd (minpoly.dvd _ _ (mem_rootSet.1
    (Set.mem_toFinset.1 m)).2) (mem_rootSet.1 (Set.mem_toFinset.1 m)).1).trans (by omega)⟩).trans (Nat.pow_le_pow_right d.succ_pos ?_)
  rw [← Set.ncard_eq_toFinset_card']
  exact (ncard_rootSet_le P ℂ).trans h
theorem exists_small_set_of_agreeing_auts (F : ComplexSubfield) [FiniteDimensional ℚ F] : ∃ s : Finset (ℂ ≃+* ℂ), s.card ≤ finrank ℚ F ∧ ∀ σ, ∃ τ ∈ s, IsRelated2 F σ τ := by
  have : NumberField F := ⟨⟩
  choose f hf using GeometricPointStabilizers.HasBoundedProjectiveCoords.exists_complex_auto_extending F.val.toRingHom
  classical
  exact ⟨univ.image f, card_image_le.trans_eq (Embeddings.card F ℂ), fun σ => ⟨_, mem_image_of_mem _
    (mem_univ (σ.toRingHom.comp F.val.toRingHom)), fun z m => (hf (σ.toRingHom.comp F.val.toRingHom) ⟨z, m⟩).symm⟩⟩
theorem gen (F : ComplexSubfield) [FiniteDimensional ℚ F] : ∃ H : ℕ, F ≤ adjoin ℚ {z ∈ F | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ H} := by
  have : NumberField F := ⟨⟩
  obtain ⟨H, hH⟩ := exists_nat_ge (∑ i, house (integralBasis F i))
  refine ⟨H, fun z m => ?_⟩
  have := congrArg F.val ((integralBasis F).sum_repr ⟨z, m⟩)
  rw [map_sum] at this
  refine (show _ = z from this) ▸ sum_mem fun i _ => ?_
  rw [Rat.smul_def, map_mul, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem _ _) (subset_adjoin _ _
    ⟨Subtype.property _, map_isIntegral_int F.val (integralBasis_apply F i ▸ RingOfIntegers.isIntegral_coe _), fun σ =>
      (norm_embedding_le_house _ (σ.toRingHom.comp F.val.toRingHom)).trans ((single_le_sum (f := fun i => house (integralBasis F i))
        (fun _ _ => house_nonneg _) (mem_univ i)).trans hH)⟩)
theorem cellsFromWires {r : ℚ} (h : IsIntegral ℤ (r : ℂ)) : ∃ y : ℤ, (y : ℚ) = r :=
  IsIntegrallyClosed.isIntegral_iff.1 ((isIntegral_algebraMap_iff (A := ℚ) (B := ℂ)).1 h)
theorem isIntegral_I : IsIntegral ℤ Complex.I := ⟨X ^ 2 + C 1, monic_X_pow_add_C 1 two_ne_zero, by simp⟩
theorem pythagorean_root_not_torsion {k : ℕ} (hk : 0 < k) : ((3 + 4 * Complex.I) / 5) ^ k ≠ 1 := fun e => by
  have := IsIntegral.of_pow (R := ℤ) hk (e ▸ isIntegral_one)
  obtain ⟨y, hy⟩ := cellsFromWires (r := 6 / 5) (by
    convert this.add (map_isIntegral_int (starRingEnd ℂ) this) using 1
    simp only [map_div₀, map_add, map_mul, map_ofNat, Complex.conj_I]; push_cast; ring)
  have : (5 * y : ℤ) = 6 := by exact_mod_cast (by rw [hy]; norm_num : (5 * y : ℚ) = 6)
  omega
theorem specialPoint_sup_gaussian {L : ComplexSubfield} (c : Lie.IsSpecialPoint L) : Lie.IsSpecialPoint (L ⊔ ℚ⟮Complex.I⟯) := by
  have := c.1
  have := adjoin.finiteDimensional (K := ℚ) isIntegral_I.tower_top
  have k : ∀ σ : ℂ ≃+* ℂ, σ Complex.I = Complex.I ∨ σ Complex.I = -Complex.I := fun σ =>
    mul_self_eq_mul_self_iff.1 (by rw [← map_mul, Complex.I_mul_I, map_neg, map_one])
  refine ⟨inferInstance, let ⟨a, m, h⟩ := c.2.1; ⟨a, (le_sup_left : L ≤ _) m, h⟩, fun σ z m => ⟨sup_stable_of_stable (fun z m => (c.2.2 σ z m).1)
    ((adjoin_simple_le_iff (K := ℚ⟮Complex.I⟯.comap σ.toRingHom.toRatAlgHom)).2 ?_) z m,
    charactersAgreeOn_sup (σ := starRingAut.trans σ) (τ := σ.trans starRingAut) (fun z m => (c.2.2 σ z m).2) ((adjoin_simple_le_iff
      (K := (RingHom.eqLocusField (starRingAut.trans σ).toRingHom (σ.trans starRingAut).toRingHom).toIntermediateField fun x =>
        (map_ratCast _ x).trans (map_ratCast _ x).symm)).2 ?_) z m⟩⟩
  · change σ Complex.I ∈ ℚ⟮Complex.I⟯
    rcases k σ with e | e <;> rw [e]
    exacts [mem_adjoin_simple_self _ _, neg_mem (mem_adjoin_simple_self _ _)]
  · change σ (star Complex.I) = star (σ Complex.I)
    rcases k σ with e | e <;> simp [e]
theorem val_nat_le_val_of_dvd (pl : BoundedSplitPrimeForPairs) (v : Val ℂ) {a : ℤ} {q : ℕ} (h : a.natAbs ∣ q) : v.ν q ≤ v.ν a := by
  obtain ⟨k, e⟩ := Int.natAbs_dvd.1 (Int.natCast_dvd_natCast.2 h)
  rw [← Int.cast_natCast, e, Int.cast_mul, map_mul]
  exact mul_le_of_le_one_right (v.ν.nonneg _) ((pl 2).2.1 v _ (isIntegral_intCast k))
theorem killing_level_bound (pl : BoundedSplitPrimeForPairs) (v : Val ℂ) (D : Datum2) {c q : ℕ} (q0 : 0 < q) (h : D.n + 2 ≤ c)
    (d : (2 * c).factorial * (killingMatrix2 D.L ℤ).det.natAbs ∣ q) : withinBounds D.L v c (v.ν q)⁻¹ := ⟨h, by
  have := val_nat_le_val_of_dvd pl v (a := (2 * c).factorial * (killingMatrix2 D.L ℤ).det) (q := q) (by rwa [Int.natAbs_mul, Int.natAbs_natCast])
  rwa [le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne')), mul_one, ← CellAssignment.killingMatrix_map (Int.castRingHom ℂ), ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, ← Int.cast_natCast (Nat.factorial _), eq_intCast, ← Int.cast_mul]⟩
theorem valuation_bound_proj_mulVec (pl : BoundedSplitPrimeForPairs) (v : Val ℂ) {n n' g m p j q : ℕ} {ψ : Matrix (Fin n') (Fin n) ℂ} {e : SquareMatrix n' ℂ} {π : SquareMatrix n ℂ} (q0 : 0 < q)
    (d : m * g ∣ q) (p1 : v.ν p = 1) (hIdem4 : e * e = e) (r : LinearMap.range ψ.mulVecLin = LinearMap.range e.mulVecLin) (z : IsIntegralWithDenom m e)
    (h : ∀ a, AllIntegral (ψ *ᵥ a) → AllIntegral (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ a)) (y : Vec2 n ℂ) (s : ℝ) (s0 : 0 ≤ s) (k : logT v s (ψ *ᵥ y)) :
    logT v ((v.ν q)⁻¹ * s) (ψ *ᵥ π *ᵥ y) := fun i => by
  choose a ha using fun k => r.ge ⟨(m : ℂ) • Pi.single k 1, rfl⟩
  replace ha : ∀ k, ψ *ᵥ a k = e *ᵥ (m : ℂ) • Pi.single k 1 := ha
  have e1 : e *ᵥ ψ *ᵥ y = ψ *ᵥ y := let ⟨x, o⟩ := r.le ⟨y, rfl⟩
    (congrArg (e *ᵥ ·) o).symm.trans ((mulVec_mulVec x e e).trans (hIdem4.symm ▸ o))
  have hProjectedCoordZero : (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) i = 0 := by_contra fun o => by
    have := h (((1 / 2 : ℚ) / (((g * p ^ j : ℕ) : ℂ) • ψ *ᵥ π *ᵥ ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) i : ℂ) •
      ((m : ℂ) • y - ∑ k, (ψ *ᵥ y) k • a k)) (fun i => by
      simp only [mulVec_smul, mulVec_sub, mulVec_sum, ha, smul_comm _ (m : ℂ), ← smul_sum]
      simp only [← mulVec_smul, ← mulVec_sum, ← pi_eq_sum_univ', e1, sub_self, smul_zero]
      exact isIntegral_zero) i
    rw [mulVec_smul, mulVec_smul, smul_comm, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ o] at this
    obtain ⟨y, hy⟩ := cellsFromWires this
    have : (2 * y : ℤ) = 1 := by exact_mod_cast (by rw [hy]; norm_num : (2 * y : ℚ) = 1)
    omega
  simp only [mulVec_sub, mulVec_smul, mulVec_sum, smul_sub, smul_sum, Pi.sub_apply, Finset.sum_apply, sub_eq_zero,
    smul_comm _ ((ψ *ᵥ y) _)] at hProjectedCoordZero
  have := nu_sum_le (v := v) univ s0 fun x _ => (map_mul _ _ _).trans_le ((mul_le_of_le_one_right (v.ν.nonneg _) ((pl 2).2.1 v _
    (h (a x) (fun l => by simpa [ha, mulVec_smul] using z l x) i))).trans (k x))
  rw [le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 q0.ne'))]
  refine le_trans ?_ ((congrArg v.ν hProjectedCoordZero).trans_le this)
  simp only [Pi.smul_apply, smul_eq_mul, map_mul, Nat.cast_mul, Nat.cast_pow, map_pow, p1, one_pow, mul_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by simpa [mul_comm] using val_nat_le_val_of_dvd pl v (a := (m * g : ℕ)) d) (v.ν.nonneg _)

set_option maxHeartbeats 800000 in
theorem boundedAbelianFrameLift_of_parts (hLiftStep3 : BoundedDenominatorStatement) (main_assembly7 : centralIdempotentDataStatement) (psi : RetractionForLocalCharts) (hqMem3 : FieldDegreeStatement) (evalRight : FieldEnlargementBound) (pl : BoundedSplitPrimeForPairs) : boundedAbelianFrameLift := by
  intro D D' hDCondition
  obtain ⟨c₁, hLiftStep3⟩ := hLiftStep3 D hDCondition
  obtain ⟨c₂, main_assembly7⟩ := main_assembly7 D
  obtain ⟨c₃, F₀, f₀, t₀, psi⟩ := psi D D'
  obtain ⟨c₄, hqMem3⟩ := hqMem3
  obtain ⟨d, hd⟩ : ∃ d, d = (D.n + 1) ^ D.n := ⟨_, rfl⟩
  obtain ⟨d', hd'⟩ : ∃ x, x = d * finrank ℚ ℚ⟮Complex.I⟯ * finrank ℚ F₀ := ⟨_, rfl⟩
  refine ⟨D.n + D'.n + 2 + d' * d + d' * c₄, fun c hc f => ?_⟩
  obtain ⟨F', f', hf, t', hqMem3⟩ := hqMem3 f
  have := adjoin.finiteDimensional (K := ℚ) isIntegral_I.tower_top
  obtain ⟨H, hH⟩ := gen (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F'))
  obtain ⟨degreeBound, evalRight⟩ := evalRight (d' * finrank ℚ F')
  obtain ⟨k, hk⟩ : ∃ x, x = (2 * c).factorial * (killingMatrix2 D.L ℤ).det.natAbs := ⟨_, rfl⟩
  obtain ⟨k', hk'⟩ : ∃ x, x = (2 * c).factorial * (killingMatrix2 D'.L ℤ).det.natAbs := ⟨_, rfl⟩
  obtain ⟨a₁, h₁⟩ : ∃ x, x = (c₁ + (H + 2) + 1) * degreeBound := ⟨_, rfl⟩
  obtain ⟨a₂, h₂⟩ : ∃ x, x = c₁ + (c₁ + 1 + 1) * c₂ + (c₃ + 3) + k + k' + 5 + (a₁ + a₁ + 1) := ⟨_, rfl⟩
  refine ⟨(d' + 1) * finrank ℚ F', a₂ * 11, fun P => ?_⟩
  by_cases hP : P.natDegree ≤ D.n
  swap
  · exact ⟨F', ⟨⟩, Nat.le_mul_of_pos_left _ d'.succ_pos, hf, fun y U t E x 𝔱 δ e h =>
      let ⟨_, _, _, _, o, _⟩ := hLiftStep3 y U t E x 𝔱 δ h; (hP (e ▸ o)).elim⟩
  obtain ⟨hPolynomialCondition, hRootSetBound⟩ := rkRoot hP
  obtain ⟨L, hL⟩ : ∃ L : ComplexSubfield, L = adjoin ℚ (P.rootSet ℂ) ⊔ ℚ⟮Complex.I⟯ ⊔ F₀ := ⟨_, rfl⟩
  have fL : FiniteDimensional ℚ L := hL ▸ inferInstance
  have hFinrankLLe : finrank ℚ L ≤ d' := hL ▸ hd' ▸ (finrank_sup_le _ _).trans (Nat.mul_le_mul_right _ ((finrank_sup_le _ _).trans
    (Nat.mul_le_mul_right _ (hd ▸ hRootSetBound))))
  have fr : FiniteDimensional ℚ ↥(L ⊓ withTensor) := .of_injective (inclusion inf_le_left).toLinearMap (inclusion_injective inf_le_left)
  have hFinrankSupLe := (finrank_sup_le L F').trans (Nat.mul_le_mul_right _ hFinrankLLe)
  have hInfSupLeSup : L ⊓ withTensor ⊔ F' ≤ L ⊔ F' := sup_le_sup_right inf_le_left _
  have hInfSupNumberField : NumberField ↥(L ⊓ withTensor ⊔ F') := ⟨⟩
  have hSupNumberField : NumberField ↥(L ⊔ F') := ⟨⟩
  have hNestedSupNumberField : NumberField ↥(L ⊔ (L ⊓ withTensor ⊔ F')) := ⟨⟩
  refine ⟨L ⊓ withTensor ⊔ F', hInfSupNumberField, ((finrank_le_of_le_right hInfSupLeSup).trans hFinrankSupLe).trans (Nat.mul_le_mul_right _ d'.le_succ),
    hf.trans (finrank_le_of_le_right le_sup_right), fun y U t E x 𝔱 δ hDeltaCondition tr => ?_⟩
  subst hDeltaCondition
  obtain ⟨R, q₁, b₁, hRCondition, -, hχ⟩ := hLiftStep3 y U t E x 𝔱 δ tr
  have hAdjoinRootsLeL : adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ≤ L := hL ▸ le_sup_left.trans le_sup_left
  have hDiscrBound : ∀ (K : ComplexSubfield) [NumberField K], K ≤ L ⊔ F' → (discr K).natAbs ≤ (E + 2) ^ a₁ := fun K _ l =>
    (evalRight _ K {z ∈ L ⊔ F' | IsIntegral ℤ z ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ z‖ ≤ (q₁ + H : ℕ)} _ hFinrankSupLe (le_antisymm (by
      have e : L ⊔ F' = adjoin ℚ ((minpoly ℚ δ).rootSet ℂ) ⊔ (ℚ⟮Complex.I⟯ ⊔ (F₀ ⊔ F')) := by rw [hL, sup_assoc, sup_assoc]
      refine e.trans_le (sup_le (adjoin_le_iff.2 fun χ m => ?_) (hH.trans (adjoin.mono _ _ _ fun z m =>
        ⟨(le_sup_right.trans e.ge) m.1, m.2.1, fun σ => (m.2.2 σ).trans (Nat.cast_le.2 (by omega))⟩)))
      rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 hRCondition.pt.2.1.ne') χ]
      refine mul_mem (inv_mem (_root_.natCast_mem _ _)) (subset_adjoin _ _ ⟨mul_mem (_root_.natCast_mem _ _) ((hAdjoinRootsLeL.trans le_sup_left)
        (subset_adjoin _ _ m)), (hχ χ m).1, fun σ => ?_⟩)
      rw [map_mul, map_natCast, norm_mul, (hχ (σ χ) (rootSet_mapsTo σ.toRingHom.toRatAlgHom m)).2, mul_one, Complex.norm_natCast]
      exact Nat.cast_le.2 (by omega)) (adjoin_le_iff.2 fun z m => m.1)) l fun z m => m.2).trans
        (h₁ ▸ pow_le_pow_mul3 ((add_assoc q₁ H 2).trans_le (add_le_pow_succ3 (W := E + 2) (by omega) b₁ (abs_le_bound (by omega) (H + 2)))) _)
  refine ⟨(hDiscrBound _ hInfSupLeSup).trans (Nat.pow_le_pow_right (by omega) (by omega)), fun y' U' B β e e' ψ p p' x' tPrime δ' N gp ex ⟨M', m', hMPrimeCastLe⟩
    slotDegree pp hMulEq6 finiteness_branch_of_auxiliary_results ⟨g, g1, hStepAux5, j, inducedMap⟩ hDeltaBound24 ⟨g', hMulLog, hGammaZero2, j', hClass⟩ ir hN => ?_⟩
  obtain ⟨R', q₂, b₂, hRPrimeCondition, hRPrimeRelation, -⟩ := hLiftStep3 y U t E x' tPrime δ' hDeltaBound24
  obtain ⟨sl, eL, hSLCondition, ε, μ, w, q₃, b₃, hSLBound⟩ := main_assembly7 y U t B E q₁ e x 𝔱 δ R _ gp slotDegree.fac.1 tr hRCondition
  obtain ⟨sl', -, -, _, _, _, _, -, hSLPrimeBound⟩ := main_assembly7 y U t B E q₂ e x' tPrime δ' R' _ gp slotDegree.fac.1 hDeltaBound24 hRPrimeCondition
  obtain ⟨M, m, hMCastLe⟩ := gp.map9.2
  obtain ⟨hPermutation, hPsiRelation, hPsiSpec⟩ := psi y y' U U' β e e' ψ M M' gp.map9.1.1 ex.1 slotDegree hMCastLe hMPrimeCastLe
  obtain ⟨c0, hCoordBound, hCoordSpec⟩ := hPsiSpec _ R sl
  obtain ⟨l, hl⟩ : ∃ l, l = [q₁, q₂, q₃, c₃ * M ^ 2, c₃ * M' ^ 2 * g, c₃ * M' ^ 2 * g', k, k', 5, p * p',
    (discr ↥(L ⊓ withTensor ⊔ F')).natAbs + (discr ↥(L ⊔ (L ⊓ withTensor ⊔ F'))).natAbs] := ⟨_, rfl⟩
  have hFactDetPos : ∀ D : Datum2, 0 < (2 * c).factorial * (killingMatrix2 D.L ℤ).det.natAbs := fun D => mul_pos (Nat.factorial_pos _) (Int.natAbs_pos.2
    fun z => PureShimura2.L.killing_det_ne_zero (R := ℚ) D.mem (by rw [← CellAssignment.killingMatrix_map (Int.castRingHom ℚ), ← RingHom.mapMatrix_apply, ← RingHom.map_det, z, map_zero]))
  have q0 : 0 < l.prod := List.prod_pos (by
    have := hMCastLe.1
    have := hMPrimeCastLe.1
    simp only [hl, List.forall_mem_cons]
    exact ⟨hRCondition.pt.2.1, hRPrimeCondition.pt.2.1, hSLBound.ww.2.2.2.1, by positivity, by positivity, by positivity, hk ▸ hFactDetPos D, hk' ▸ hFactDetPos D', by omega,
      mul_pos pp.pos hMulEq6.pos, Nat.add_pos_left (Int.natAbs_pos.2 (discr_ne_zero _)) _, by simp⟩)
  have hDvdProd : ∀ a ∈ l, a ∣ l.prod := fun a => List.dvd_prod
  generalize hq : l.prod = q at q0 hDvdProd
  simp only [hl, List.forall_mem_cons] at hDvdProd
  obtain ⟨v1, v2, v3, hInitialBound, hValBound, v6, hCountBound, hAux, hAuxPrime, v10, jointHeightCoords, -⟩ := hDvdProd
  have hLieStructure : Lie.IsSpecialPoint L := hL ▸ specialPoint_sup (specialPoint_sup_gaussian hRCondition.pt.2.2) ⟨f₀, t₀⟩
  have eK : entriesInField (L ⊓ withTensor) e := fun a b => ⟨hAdjoinRootsLeL (eL a b), congrFun₂ hSLCondition a b⟩
  have iK : ∀ {a b : Type} (A : Matrix a b ℂ), (∀ σ : ℂ ≃+* ℂ, IsRelated2 F₀ σ (.refl ℂ) → e.map σ = e → A.map σ = A) →
      entriesInField (L ⊓ (L ⊓ withTensor ⊔ F')) A := fun A h a b => (le_inf inf_le_left le_sup_left : L ⊓ withTensor ≤ L ⊓ (L ⊓ withTensor ⊔ F')) (hPartitionFixed fun σ hSigmaFix => congrFun₂ (h σ (fun z o => hSigmaFix z
    ⟨(hL ▸ le_sup_right : F₀ ≤ L) o, (t₀ z o σ).2⟩) (ext fun a b => hSigmaFix _ (eK a b))) a b)
  have hEpsMulMap : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ε * ε.map σ = ε := fun σ o => by
    obtain ⟨z, hz⟩ := hSLBound.fa.2.2.2 _ (CellAssignment.lie_center_map_aut σ hSLBound.fa.2.2.1)
    have := congrArg (· * e) hz
    simp only [mul_assoc, smul_mul_assoc, show ε.map σ * e = e by rw [← o, ← Matrix.map_mul, hSLBound.fa.2.1], hSLBound.fa.2.1] at this
    rw [hz, ← smul_left_injective ℂ (fun z => hSLBound.mu.2.2.2.1 (by rw [z, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
  have pi : ∀ (T : Submodule ℂ _) (R : RootDecomposition D.L T) i, R.π i * R.π i = R.π i := fun T R i => CellAssignment.ext_of_mulVec2 fun y => by
    obtain ⟨s, o⟩ := Submodule.mem_span_singleton.1 ((R.dec y).2 i)
    rw [← mulVec_mulVec, ← o, mulVec_smul, (R.consequence_of_common_and_shared i).2.1]
  refine ⟨q, hq ▸ (List.prod_le_pow_card l ((B + E + p + p' + 2) ^ a₂) ?_).trans_eq (by rw [hl, pow_mul]; rfl),
    ⟨⟨δ, δ', R, R', L, _, ε, μ, w, (3 + 4 * Complex.I) / 5, ⟨hDCondition, gp.map9.1.1, slotDegree, pp, hMulEq6, finiteness_branch_of_auxiliary_results, v10, ir, hN⟩,
    ⟨⟨⟨hRCondition.pt.1, q0, hLieStructure⟩, fun i => let ⟨a, b, c, d, e⟩ := hRCondition.pr i; ⟨a, of_dvd7 b v1, fun x y => hAdjoinRootsLeL (c x y), fun x => hAdjoinRootsLeL (d x), e⟩,
      fun c a m z => ⟨(hRCondition.inducedMap c a m z).1, fun j => hAdjoinRootsLeL ((hRCondition.inducedMap c a m z).2 j)⟩⟩, ⟨⟨hRPrimeCondition.pt.1, q0, hRPrimeCondition.pt.2.2⟩, fun i =>
      ⟨(hRPrimeCondition.pr i).1, of_dvd7 (hRPrimeCondition.pr i).2.1 v2, (hRPrimeCondition.pr i).2.2⟩, hRPrimeCondition.inducedMap⟩, (finrank_sup_le _ _).trans
        ((Nat.mul_le_mul hFinrankLLe (hd ▸ (rkRoot hRPrimeRelation).2)).trans (by omega))⟩,
    ⟨⟨hSLBound.fa, hSLBound.mu, let ⟨a, b, c, _, e, f, g⟩ := hSLBound.ww; ⟨a, b, c, q0, of_dvd7 e v3, of_dvd7 f v3, g⟩⟩, hSLPrimeBound.mu.2.2.2.2.2, hPermutation, sl, sl',
      of_dvd7 hCoordBound hInitialBound⟩, fun v o => ?_, ⟨⟨inferInstance, fun z m σ => ⟨sup_stable_of_stable (L := L ⊓ withTensor) (σ := σ) (fun z m => ⟨(hLieStructure.2.2 σ z m.1).1,
        (hLieStructure.2.2 σ z m.1).2.symm.trans (congrArg σ m.2)⟩) (fun z m => (t' z m σ).1) z m,
      sup_le (c := withTensor) inf_le_right (fun z m => (t' z m σ).2) m⟩⟩, fun z m o => (le_sup_left : L ⊓ withTensor ≤ _) ⟨m, o⟩, iK e fun _ _ => id,
      iK ε fun σ _ o => ?_, iK ψ hPsiRelation, fun l v => ?_, hInfSupNumberField, hNestedSupNumberField, Nat.le_of_dvd q0 jointHeightCoords⟩, ?_, by
        simp only [star_div₀, star_add, star_mul', star_ofNat, Complex.star_def, Complex.conj_I]
        linear_combination (-16 / 25) * Complex.I_mul_I, ?_, fun _ o _ => pythagorean_root_not_torsion o⟩⟩⟩
  · obtain ⟨W, hW⟩ : ∃ W, W = B + E + p + p' + 2 := ⟨_, rfl⟩
    have hPowDiv2 : 2 ≤ W := by omega
    have up : ∀ {x a}, x ≤ W ^ a → a ≤ a₂ → x ≤ W ^ a₂ := fun h o => h.trans (Nat.pow_le_pow_right (by omega) o)
    have hPowMono : ∀ {x a}, x ≤ (E + 2) ^ a → x ≤ W ^ a := fun h => h.trans (Nat.pow_le_pow_left (by omega) _)
    have hCubicBound : ∀ {x y}, x ≤ W → y ≤ W → c₃ * x ^ 2 * y ≤ W ^ a₂ := fun h o => up (a := c₃ + 2 + 1) (by
      rw [pow_succ W, pow_add W]; exact Nat.mul_le_mul (Nat.mul_le_mul (abs_le_bound hPowDiv2 _) (Nat.pow_le_pow_left h 2)) o) (by omega)
    simp only [hl, List.forall_mem_cons, ← hW]
    exact ⟨up (hPowMono b₁) (by omega), up (hPowMono b₂) (by omega), up (b₃.trans (pow_le_pow_mul3 ((by omega : B + q₁ + 2 ≤ q₁ + W).trans
      (add_le_pow_succ3 hPowDiv2 (hPowMono b₁) (pow_one W).ge)) _)) (by omega), mul_one (c₃ * _) ▸ hCubicBound (by omega) (by omega), hCubicBound (by omega) (by omega),
      hCubicBound (by omega) (by omega), up (abs_le_bound hPowDiv2 _) (by omega), up (abs_le_bound hPowDiv2 _) (by omega), up (abs_le_bound hPowDiv2 _) (by omega),
      up (a := 2) ((Nat.mul_le_mul (by omega) (by omega)).trans_eq (sq W).symm) (by omega), up (add_le_pow_succ3 hPowDiv2 (hPowMono (hDiscrBound _ hInfSupLeSup))
        (hPowMono (hDiscrBound _ (sup_le le_sup_left hInfSupLeSup)))) (by omega), by simp⟩
  · have n1 : ∀ a : ℕ, v.ν a ≤ 1 := fun a => (pl 2).2.1 v _ (isIntegral_natCast a)
    replace o : v.ν p * v.ν p' = 1 := (map_mul _ _ _).symm.trans o
    exact ⟨⟨killing_level_bound pl v D q0 (by omega) (hk ▸ hCountBound), killing_level_bound pl v D' q0 (by omega) (hk' ▸ hAux)⟩, ⟨hPermutation, sl, sl'⟩,
      bounded_map_of_denominator v pl q0 (.refl ℂ) (of_dvd7 hCoordBound hInitialBound), bounded_map_of_denominator v pl q0 (.refl ℂ) (of_dvd7 hCoordSpec ((dvd_mul_right _ _).trans hValBound)),
      fun i => bounded_map_of_denominator v pl q0 (.refl ℂ) (of_dvd7 (hRCondition.pr i).2.1 v1), fun i => bounded_map_of_denominator v pl q0 (.refl ℂ) (of_dvd7 (hRPrimeCondition.pr i).2.1 v2),
      fun i => valuation_bound_proj_mulVec pl v q0 hValBound ((n1 p).antisymm (o.ge.trans (mul_le_of_le_one_right (v.ν.nonneg _) (n1 p')))) hPermutation.2.1.1 hPermutation.2.2.2.1 hCoordSpec
        (inducedMap _ (hRCondition.pr i).1 (pi _ R i)), fun i => valuation_bound_proj_mulVec pl v q0 v6 ((n1 p').antisymm (o.ge.trans (mul_le_of_le_one_left (v.ν.nonneg _)
          (n1 p)))) hPermutation.2.1.1 hPermutation.2.2.2.1 hCoordSpec (hClass _ (hRPrimeCondition.pr i).1 (pi _ R' i))⟩
  · have := congrArg (·.map σ) (hEpsMulMap σ.symm (ext fun a b => σ.symm_apply_eq.2 (congrFun₂ o a b).symm))
    simp only [Matrix.map_mul, Matrix.map_map, show ⇑σ ∘ ⇑σ.symm = id from funext σ.apply_symm_apply, Matrix.map_id] at this
    rw [← this, AdelicCongruence.center_elements_commute D.mem (CellAssignment.lie_center_map_aut σ hSLBound.fa.2.2.1) hSLBound.fa.2.2.1, hEpsMulMap σ o]
  · obtain ⟨s, s1, s2⟩ := exists_small_set_of_agreeing_auts L
    obtain ⟨s', s1', s2'⟩ := hqMem3 l v
    classical
    refine ⟨(s ×ˢ s').image fun a => Classical.epsilon fun σ => IsRelated2 L σ a.1 ∧ IsRelated2 F' σ a.2, card_image_le.trans ((card_product _ _).trans_le
      ((Nat.mul_le_mul (s1.trans hFinrankLLe) s1').trans (by omega))), fun σ hSigma => ?_⟩
    obtain ⟨τ, m, a⟩ := s2 σ
    obtain ⟨τ', m', a'⟩ := s2' σ hSigma
    have := Classical.epsilon_spec (p := fun σ => IsRelated2 L σ τ ∧ IsRelated2 F' σ τ') ⟨σ, a, a'⟩
    exact ⟨_, mem_image_of_mem _ (mk_mem_product m m'), charactersAgreeOn_sup (fun z o => (a z o.1).trans (this.1 z o.1).symm)
      fun z o => (a' z o).trans (this.2 z o).symm⟩
  · exact div_mem (add_mem (ofNat_mem _ _) (mul_mem (ofNat_mem _ _) ((hL ▸ le_sup_right.trans le_sup_left : _ ≤ L)
      (mem_adjoin_simple_self _ _)))) (ofNat_mem _ _)
  · obtain ⟨z, rfl⟩ := hAuxPrime
    convert (isIntegral_natCast z).mul ((isIntegral_natCast 3).add ((isIntegral_natCast 4).mul isIntegral_I)) using 1
    push_cast; ring

end PureShimura2.PadicLevelBounds.AbelianFrameLift
