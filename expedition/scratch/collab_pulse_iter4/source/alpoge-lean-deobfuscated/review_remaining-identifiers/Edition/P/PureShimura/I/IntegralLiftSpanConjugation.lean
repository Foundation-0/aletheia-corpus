/- Reading edition
Characterizes rational matrices with bounded denominators via integer-valued scalings,
proves casting identities for matrix–vector products, and shows conjugation acts on powers
of an integer span with controlled error.
-/

import P.PureShimura.L.LieRepresentationLiftLemmas
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModularFunctionBounds.SubmoduleModel
open Matrix Finset NormedSpace Filter Topology
open W (reindexRat realSquareMatrix boundedIntegralGeneratorData isIrreducibleDatum FrameworkConditions Pair hasBoundedDenominator IsReduced2 AdmissibleExtension ExponentVector)
open SubdataAndModularForms (hPolar queryKey neatCompatibleMonoid GaussianFiltrationData nearTwistedFixedPoint)
open SubdataAndModularForms.A
variable {D : Datum2} {m : ℕ} {ρ : Fin D.n → SquareMatrix m ℚ} {ψ a : SquareMatrix m ℚ} {z A B : SquareMatrix m ℝ} {t : Fin 2 → SquareMatrix D.n ℚ} {e : Fin 2 → SquareMatrix m ℚ}
  {g h : SquareMatrix D.n ℝ} {x y : Vec2 D.n ℝ}
open SubdataAndModularForms (boundedBasisAndDisplacement nearbyBoundedFixedPoint)
open ModularFunctionBounds.GaloisTransferData
variable {X : ℕ} {q : ℚ}

theorem denom_bound_iff_smul_mem_int_range {c : SquareMatrix m ℚ} {N : ℕ} : hasBoundedDenominator N c ↔ ∃ k : ℕ, 0 < k ∧ k ≤ N ∧ k • realSquareMatrix c ∈ graphPoint.range :=
  den_dvd_iff_mul_mem_range.trans (exists_congr fun k => and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => by
    choose f hf using fun i j => Subring.mem_bot.1 (h i j)
    exact ⟨of f, Matrix.ext fun i j => by simpa [graphPoint, realSquareMatrix] using congrArg ((↑) : ℚ → ℝ) (hf i j)⟩,
  fun ⟨f, h⟩ i j => Subring.mem_bot.2 ⟨f i j, Rat.cast_injective (α := ℝ) (by simpa [graphPoint, realSquareMatrix] using congrFun₂ h i j)⟩⟩)
theorem cast_intMatrix (A : SquareMatrix m ℤ) : realSquareMatrix (Transfer4.queryKey A) = graphPoint A := Matrix.ext fun _ _ => Rat.cast_intCast _
theorem intMatrix_mulVec_cast {n : ℕ} (γ : SquareMatrix n ℤ) (v : Vec2 n ℤ) : countable_algebraicClosure_rat (matrixCentralizer (γ *ᵥ v)) = graphPoint γ *ᵥ countable_algebraicClosure_rat (matrixCentralizer v) := funext fun i => by
  simp [countable_algebraicClosure_rat, matrixCentralizer, graphPoint, mulVec, dotProduct]
theorem ratMatrix_mulVec_cast {n : ℕ} (α : SquareMatrix n ℚ) (v : Vec2 n ℚ) : realSquareMatrix α *ᵥ countable_algebraicClosure_rat v = countable_algebraicClosure_rat (α *ᵥ v) := funext fun i => by simp [countable_algebraicClosure_rat, realSquareMatrix, mulVec, dotProduct]
variable (ρ a) in
def BoundedRepresentation (d : ℕ) : Set (SquareMatrix m ℝ) := {1, realSquareMatrix a} ∪ Set.range fun v : Vec2 D.n ℤ => d • rhoCombination ρ (countable_algebraicClosure_rat (matrixCentralizer v))
theorem pow_span_conj_congruence {d k r : ℕ} (u : Lift ρ ψ a g A) (i : B * A = 1) (k1_2 : k = 1 ∨ r = 1)
    (h : ∀ v, ∃ v', k • g *ᵥ countable_algebraicClosure_rat (matrixCentralizer v) = countable_algebraicClosure_rat (matrixCentralizer v) + r • countable_algebraicClosure_rat (matrixCentralizer v')) {j : ℕ} : ∀ x ∈ Submodule.span ℤ (BoundedRepresentation ρ a d) ^ j,
    ∃ y ∈ Submodule.span ℤ (BoundedRepresentation ρ a d) ^ j, k ^ j • (A * x * B) = x + r • y := fun x => scale2 (powAct i) k r (by
  have i' := mul_eq_one_comm.1 i
  have f : ∀ x ∈ BoundedRepresentation ρ a d, A * x = x * A → ∃ y ∈ Submodule.span ℤ (BoundedRepresentation ρ a d), k • (A * x * B) = x + r • y := fun x m c =>
    ⟨((k : ℤ) - 1) • x, Submodule.smul_mem _ _ (Submodule.subset_span m), by
      rw [c, mul_assoc, i', mul_one]
      rcases k1_2 with rfl | rfl <;> module⟩
  rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
  exacts [f _ (.inl (.inl rfl)) (by simp), f _ (.inl (.inr rfl)) u.2.1, let ⟨v', e⟩ := h v
    ⟨_, Submodule.subset_span (.inr ⟨v', rfl⟩), show k • (A * (d • _) * B) = d • _ + r • d • _ by
      rw [mul_smul_comm, u.2.2, smul_mul_assoc, mul_assoc, i', mul_one, smul_comm, smul_comm r, ← smul_add, rho_linear_apply, rho_linear_apply, rho_linear_apply,
        ← map_nsmul _ k, e, map_add, map_nsmul]⟩]) k1_2

theorem trace_comm_mul (R : HasLocalFactorNetwork ρ ψ a z y t e X q) (hx : x ∈ D.X) (v) : -(rhoCombination ρ (L.twistMatrix D.L x *ᵥ v) * rhoCombination ρ v).trace ≤ X * hPolar D x v := by
  have k : ∀ v, |(rhoCombination ρ v ^ 2).trace| ≤ X * hPolar D x v := fun v => by
    obtain ⟨u, -, h, -⟩ := exists_nonzero_coeff hx R.cut.2.1
    have l := lift_exp_ad R.pair.1 u
    obtain ⟨i, j, -⟩ := inv_mul_and_det R.pair.1 l
    have := R.trace_height_bound.2.2 (exp (ad D.L ℝ u) *ᵥ v)
    rwa [h, show hPolar D _ _ = hPolar D x v from (isIntertwiner_of_aut (isAut_of_mem_component (exp_ad_mem_component u))).hPolar x v, ← mul_one (_ ^ 2), ← j, sq, ← mul_assoc, mul_assoc _ _ (exp _),
      ← l.2.2, ← mul_assoc, ← l.2.2, trace_mul_comm, ← mul_assoc, ← mul_assoc, i, one_mul, ← sq] at this
  have h := (L.mem_periods_of_mem_domain hx).1
  have n : hPolar D x (L.twistMatrix D.L x *ᵥ v) = hPolar D x v := by
    simpa only [L.involution_mulVec_self] using Is.hPolar (a := D.y₀) (a' := D.y₀) (m := D.mem) (m' := D.mem) ⟨L.involution_mul_self h, L.isAut_involution h⟩ x v
  have k1_2 := (abs_le.1 (k (L.twistMatrix D.L x *ᵥ v + v))).1
  have k2 := (abs_le.1 (k (L.twistMatrix D.L x *ᵥ v - v))).2
  generalize L.twistMatrix D.L x *ᵥ v = u at *
  simp only [hPolar, rho_linear_apply, map_add, map_sub, sq, mul_add, add_mul, mul_sub, sub_mul, trace_add, trace_sub, trace_mul_comm (rhoLinear ρ v) (rhoLinear ρ u),
    mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub] at n k1_2 k2 ⊢
  rw [n] at k1_2 k2
  linarith

theorem exists_uniform_bound5 (hFirstInput5 : boundedBasisAndDisplacement) (hSecondInput7 : nearbyBoundedFixedPoint) (n m : ℕ) : ∃ c : ℕ, ∀ (D : Datum2) ρ ψ a z y t e X q, D.n ≤ n → HasLocalFactorNetwork (D := D) (m := m) ρ ψ a z y t e X q →
    ∃ x d P P' N w w' Δ, P * P' = 1 ∧ realSquareMatrix ψ * expPeriod ρ z x = Pᵀ * P ∧ (∀ b ∈ BoundedRepresentation ρ a d, b ∈ graphPoint.range) ∧ LatticeExpression (N := N) {b | Commute b (realSquareMatrix a)}
      (Submodule.span ℤ (BoundedRepresentation ρ a d) ^ (m * m + 1)) (P * · * P') (X + 2) c w w' Δ := by
  obtain ⟨⟨c1, h1⟩, ⟨c2, h2⟩, hRel, h3⟩ := And.intro (hSecondInput7 n) (And.intro (hFirstInput5 n) (exists_lattice_expression m))
  refine ⟨(n + (2 * c1 + 2) * c2 + 1) * hRel, fun D ρ ψ a z y t e X q l R => ?_⟩
  obtain ⟨p, a0, hPairCondition⟩ := R.pair
  have o : D.EquivariantBasisChanges D 1 := (p.inv 0).2.1 ▸ basisChange_mul (p.inv 0).1 (p.inv 0).1
  obtain ⟨x, ⟨hx, -⟩, hXCondition, -⟩ := h1 D X l R.cut.1 R.cut.2.2.1 1 1 y o (denom_bound_iff_smul_mem_int_range.2 ⟨1, one_pos, le_rfl, 1, by simp [realSquareMatrix_eq_cast]⟩)
    ⟨R.cut.2.1, by simp [realSquareMatrix_eq_cast]⟩
  obtain ⟨⟨U, hU⟩, -⟩ := h2 D X l R.cut.1 R.cut.2.2.1 3 _ x hXCondition
  obtain ⟨P, P', i, hMatrixFactorEq⟩ := posDef_eq_transpose_mul_self (show (realSquareMatrix ψ * expPeriod ρ z x).PosDef from posDef_condition_transfer p R.cut.2.1 hPairCondition hx)
  have i' := mul_eq_one_comm.1 i
  choose k hK6 k1_2 k2 using fun j => denom_bound_iff_smul_mem_int_range.1 (R.den.1 j)
  have hTwoLeXAddTwo : (2 : ℝ) ≤ X + 2 := le_add_of_nonneg_left X.cast_nonneg
  obtain ⟨d, d0, d1, d2⟩ : ∃ d : ℕ, 0 < d ∧ (d : ℝ) ≤ (X + 2) ^ n ∧ ∀ j, d • realSquareMatrix (ρ j) ∈ graphPoint.range := ⟨∏ j, k j, prod_pos fun j _ => hK6 j,
    by exact_mod_cast (prod_le_pow_card _ _ _ fun j _ => (k1_2 j).trans (le_add_right le_rfl)).trans
        (Nat.pow_le_pow_right (by omega) (by simpa using l)),
    fun j => by rw [← prod_erase_mul _ _ (mem_univ j), mul_smul]; exact nsmul_mem (k2 j) _⟩
  have int : ∀ b ∈ BoundedRepresentation ρ a d, b ∈ graphPoint.range := by
    rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
    · exact one_mem _
    · obtain ⟨k, u, v, w⟩ := denom_bound_iff_smul_mem_int_range.1 R.den.2.2.2.1
      rwa [le_antisymm v u, one_smul] at w
    · simp only [rhoCombination, smul_sum, smul_comm d, countable_algebraicClosure_rat, matrixCentralizer, Rat.cast_intCast, Int.cast_smul_eq_zsmul]
      exact sum_mem fun j _ => zsmul_mem (d2 j) _
  let s := {1, realSquareMatrix a} ∪ Set.range fun j => d • rhoCombination ρ (countable_algebraicClosure_rat (matrixCentralizer (U.1ᵀ j)))
  have s1 : s ⊆ BoundedRepresentation ρ a d := Set.union_subset_union_right _ (Set.range_subset_iff.2 fun j => ⟨_, rfl⟩)
  have aQ : (realSquareMatrix a)ᵀ * (Pᵀ * P) = Pᵀ * P * -realSquareMatrix a := by
    rw [← hMatrixFactorEq, ← mul_assoc, transpose_mul_form_neg p, neg_mul, mul_neg, mul_assoc, mul_assoc, (commute_copyTailWeight p (.refl _) (commute_productMultiplicity_a p x).symm).eq]
  have ad : (Algebra.adjoin ℝ s : Set (SquareMatrix m ℝ)) = {b | Commute b (realSquareMatrix a)} := Set.ext fun b => ⟨fun u =>
    (Algebra.commute_of_mem_adjoin_of_forall_mem_commute u (by
      rintro _ ((rfl | rfl) | ⟨v, rfl⟩)
      exacts [.one_right _, .refl _, (commute_productMultiplicity_a p _).symm.smul_right _])).symm, fun u => Algebra.adjoin_le (Set.forall_mem_image.2
        (Set.forall_mem_insert.2 ⟨Algebra.subset_adjoin (.inl (.inr rfl)), Set.forall_mem_range.2 fun j => by
      rw [← realSquareMatrix_eq_cast, ← productMultiplicity_single, ← one_mulVec (Pi.single j 1), ← map_one graphPoint, ← U.mul_inv, map_mul, ← mulVec_mulVec, mulVec_eq_sum, rho_linear_apply, map_sum]
      refine sum_mem fun k _ => ?_
      rw [op_smul_eq_smul, map_smul, ← inv_smul_smul₀ (Nat.cast_ne_zero.2 d0.ne' : (d : ℝ) ≠ 0) (rhoLinear ρ _), Nat.cast_smul_eq_nsmul]
      exact Subalgebra.smul_mem _ (Subalgebra.smul_mem _ (Algebra.subset_adjoin (.inr ⟨k, congrArg (d • rhoCombination ρ ·)
        (funext fun _ => Rat.cast_intCast _)⟩)) _) _⟩)) (mem_adjoin_of_commute_a p hPairCondition R.hCommutant2 u)⟩
  have T1 : ∀ k, (X + 2 : ℝ) ≤ (X + 2) ^ (k + 1) := fun k => le_self_pow₀ (by linarith) k.succ_ne_zero
  obtain ⟨N, w, w', Δ, W⟩ := h3 s (powAct i') ((X + 2) ^ (n + (2 * c1 + 2) * c2 + 1)) (hTwoLeXAddTwo.trans (T1 _)) (.inl (.inl rfl))
    (fun b => (trace_mul_cycle P b P').trans (by rw [i', one_mul])) (fun b u => ⟨int b (s1 u), by
      rcases u with (rfl | rfl) | ⟨j, rfl⟩
      · rw [map_one]
        exact fun p q => le_trans (by rw [one_apply]; split_ifs <;> simp) (one_le_pow₀ (one_le_pow₀ (by linarith)))
      · refine linear_approach_of_trace_bound i aQ (by positivity) (le_trans ?_ ((T1 _).trans (le_self_pow₀ (one_le_pow₀ (by linarith)) two_ne_zero)))
        have : ((-(a * a).trace : ℚ) : ℝ) ≤ (X : ℚ) := Rat.cast_le.2 R.den.2.2.2.2.1
        exact le_add_of_le_of_nonneg (by simpa [realSquareMatrix, trace, mul_apply] using this) two_pos.le
      refine linear_approach_of_trace_bound (y := -(d • rhoCombination ρ (L.twistMatrix D.L x *ᵥ countable_algebraicClosure_rat (matrixCentralizer (U.1ᵀ j))))) i (by
        simp only [← hMatrixFactorEq, transpose_smul, smul_mul_assoc, ← mul_assoc, transpose_mul_eq_neg2 p, neg_mul, mul_neg, mul_smul_comm, smul_neg]
        rw [mul_assoc, productMultiplicity_mul_copyTailWeight p hx, mul_assoc]) (by positivity) ?_
      have hProductBound := (trace_comm_mul R hx _).trans (mul_le_mul (le_add_of_nonneg_right two_pos.le) ((hU j).trans (pow_le_pow_left₀ (by positivity)
        (?_ : _ ≤ (X + 2 : ℝ) ^ (2 * c1 + 2)) c2)) (domainPairMatrix_nonneg hx _) (by positivity))
      · simp only [neg_mul, smul_mul_assoc, mul_smul_comm, trace_neg, trace_smul, nsmul_eq_mul d (_ : ℝ), ← mul_neg]
        refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hProductBound d.cast_nonneg) d.cast_nonneg).trans
          ((mul_le_mul d1 (mul_le_mul_of_nonneg_right d1 (by positivity)) (by positivity) (by positivity)).trans ?_)
        rw [← pow_mul, ← pow_mul, ← pow_succ', ← pow_add, ← pow_add]
        exact pow_le_pow_of_le6 hTwoLeXAddTwo (by omega)
      · have : ((X : ℝ) + 1 + 2) ^ c1 ≤ (X + 2) ^ (2 * c1) := pow_mul (X + 2 : ℝ) 2 c1 ▸ pow_le_pow_left₀ (by positivity) (by nlinarith) _
        have := one_le_pow₀ (n := 2 * c1) (one_le_two.trans hTwoLeXAddTwo)
        push_cast
        rw [pow_add]
        nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : (X + 2 : ℝ) + 1 ≤ (X + 2) ^ 2) (one_pos.le.trans this),
          mul_nonneg (sub_nonneg.2 this) (two_pos.le.trans hTwoLeXAddTwo)]⟩) fun b u v => by
      have e1 : bᵀ * (Pᵀ * P) = Pᵀ * P * (P' * P'ᵀ * bᵀ * (Pᵀ * P)) := by
        simp only [← mul_assoc, mul_assoc _ P P', i, mul_one, ← transpose_mul P' P, i', transpose_one, one_mul]
      generalize P' * P'ᵀ * bᵀ * (Pᵀ * P) = y at e1
      have c : (realSquareMatrix a)ᵀ * bᵀ = bᵀ * (realSquareMatrix a)ᵀ := by rw [← transpose_mul, ← transpose_mul, (ad.le u).eq]
      have hGramIsUnit : IsUnit (Pᵀ * P) := ((isUnit_transpose P).2 (.of_mul_eq_one _ i)).mul (.of_mul_eq_one _ i)
      have e2 := (hTransfer5 i e1).symm.trans ((trace_mul_comm _ _).trans (v _ (ad.ge (show y * realSquareMatrix a = realSquareMatrix a * y from hGramIsUnit.mul_left_cancel (by
        linear_combination (norm := noncomm_ring) bᵀ * aQ - e1 * realSquareMatrix a - aQ * y - (realSquareMatrix a)ᵀ * e1 + c * (Pᵀ * P))))))
      simp only [sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _, sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _,
        mem_univ, true_imp_iff, pow_eq_zero_iff two_ne_zero] at e2
      rw [← one_mul b, ← mul_one (1 * b), ← i', mul_assoc P', mul_assoc P', ← mul_assoc _ P', show P * b * P' = 0 from
        Matrix.ext fun p q => e2 q p, zero_mul, mul_zero]
  have le := pow_le_pow_left' (Submodule.span_mono (R := ℤ) s1) (m * m + 1)
  exact ⟨x, d, P, P', N, w, w', Δ, i, hMatrixFactorEq, int, ⟨W.le.1.trans (Nat.le_mul_of_pos_left _ (by omega)), W.le.2.1, pow_mul (X + 2 : ℝ) _ _ ▸
    W.le.2.2⟩, fun j => ⟨le (W.mem j).1, le (W.mem j).2.1, fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.1 p q,
      fun p q => pow_mul (X + 2 : ℝ) _ _ ▸ (W.mem j).2.2.2.1 p q, (W.mem j).2.2.2.2⟩, ad ▸ W.eq⟩

end PureShimura2.ModularFunctionBounds.SubmoduleModel
