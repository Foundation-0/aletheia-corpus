/- Reading edition
Tracks the exponent through the inductive model construction to obtain an explicit
exponent bound, then combines it with the shearing and height estimates to prove explicit
model existence statements.
-/

import P.AdditionalResults.P.PolynomialGrowthPredicate
import P.Siegel.E.ExplicitBoundVersionsOfModelHypotheses
import P.Siegel.I.InductiveConstructionOfModels
import P.Siegel.S.ShearingRootsIntoBoundedModels
set_option autoImplicit false
noncomputable section
section
namespace Siegel2.FrobeniusProjectiveFiltration.Height3
open MvPolynomial
theorem exponent_recursion_bound {m C C' a e : ℕ} (he : e ≤ 64) (ha : a ≤ 2 * C + 5) (h : C' ≤ (512 * 64 ^ m * (e * C + 1)) ^ m) :
    a * C' * e + 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ (m + 1) := by
  have p : 1 ≤ 64 ^ m := Nat.one_le_pow _ _ (by norm_num)
  have h1 : 512 * 64 ^ m * (e * C + 1) ≤ 512 * 64 ^ (m + 1) * (C + 1) := by
    rw [pow_succ, mul_assoc, mul_assoc, mul_assoc]
    gcongr
    nlinarith
  have h2 := h.trans (Nat.pow_le_pow_left h1 m)
  have h3 : 320 * (C + 1) + 1 ≤ 512 * 64 ^ (m + 1) * (C + 1) := by rw [pow_succ]; nlinarith
  have h4 : 1 ≤ (512 * 64 ^ (m + 1) * (C + 1)) ^ m := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ (512 * 64 ^ (m + 1) * (C + 1))]
  generalize (512 * 64 ^ (m + 1) * (C + 1)) ^ m = V at h2 h4
  have h5 : a * C' * e ≤ 5 * (C + 1) * V * 64 := by gcongr; omega
  nlinarith [Nat.mul_le_mul_left V h3]
theorem exists_bounded_exponent_reduction (h1 : hMulBound6) (hS : ShearToMonicLeadingTerm) (h0 : GlobalSections2) (h4 : HeightBoundStatement4) : ∃ e : ℕ, e ≤ 64 ∧ ∀ (m : ℕ) (F : Type) [Field F] [CharZero F]
    [IsAlgClosed F] (S : Fin (m + 1) → F) (f : MvPolynomial (Fin (m + 1)) ℤ) (Y : ℕ), f ≠ 0 → productCoeff f Y → aeval S f = 0 →
    ∃ S' : Fin m → F, ∀ (σ L : Type) [Fintype σ] [Field L] [CharZero L] [IsAlgClosed L] (T : σ → L) (baseHom2 : Fin m → L)
      (ev : integralClosureSubring T →+* F) (N X Z : ℕ), 2 ≤ X → (Y + 2) * Y + Y ≤ X → ImportedModel S' X Z T baseHom2 ev N →
      X ≤ X ^ e ∧ ∃ (ξ : Fin (m + 1) → L) (N' : ℕ), ImportedModel S (X ^ e) Z T ξ ev N' := by
  have p2 := GrowthBounds.PolyBoundedBy.id2.add GrowthBounds.PolyBoundedBy.id2
  have pr : GrowthBounds.PolyBoundedBy _ fun X => scaledRootBound (X + X) := ((((((GrowthBounds.PolyBoundedBy.const 2).mul p2).mul p2).add p2).add (GrowthBounds.PolyBoundedBy.const 1)).add
    (p2.mul ((p2.mul p2).add p2))).add p2
  obtain ⟨e, e₁, he⟩ := GrowthBounds.PolyBoundedBy.ex <| (pr.add (p2.mul p2)).add ((GrowthBounds.PolyBoundedBy.const 8).mul GrowthBounds.PolyBoundedBy.id2)
  refine ⟨e, by rw [e₁]; decide, fun m F _ _ _ S f Y hAtZero3 hf hS0 => ?_⟩
  clear e₁ pr
  obtain ⟨c, N₁, Q, hQProp, hc, nd, hNatDeg, lc, hQ, hQLast⟩ := exists_bounded_shear_poly h1 hS hAtZero3 hf
  refine ⟨fun j => c 0 * S j.succ - c j.succ * S 0, fun σ L _ _ _ _ T baseHom2 ev N X Z hXProp hZProp M => ?_⟩
  have he : scaledRootBound (X + X) + (X + X) * (X + X) + 8 * X ≤ X ^ e := he X hXProp
  refine ⟨by omega, ?_⟩
  have hCoeffLe : ∀ i, c i ≤ 2 ^ X := fun i => le_two_pow_of_le_of_exponent_le (hc i).2 (by omega)
  have c0 : (c 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  have hc0Ne : (c 0 : F) ≠ 0 := Nat.cast_ne_zero.2 (hc 0).1.ne'
  obtain ⟨w, hw0, hwSucc⟩ : ∃ w : Fin (m + 1) → L, w 0 = 0 ∧ ∀ j : Fin m, c 0 * w j.succ = baseHom2 j :=
    ⟨Fin.cons 0 fun j => baseHom2 j / c 0, rfl, fun j => mul_div_cancel₀ _ c0⟩
  have hPos35 : 0 < N * c 0 := Nat.mul_pos M.pos (hc 0).1
  have hν := mul_le_of_factor_bounds2 M.le (hCoeffLe 0)
  have hw : ∀ i, IsBoundedAlgebraic T ((N * c 0 : ℕ) * w i) (X + X) := Fin.cases (by rw [hw0, mul_zero]; exact zero_boundedAlgebraic) fun j => by
    rw [Nat.cast_mul, mul_assoc, hwSucc]; exact boundedAlgebraic_mono (M.hs j) (Nat.le_add_right _ _)
  have hWMem : ∀ i, w i ∈ integralClosureSubring T := fun i => mem_of_natCast_mul_mem2 hPos35 (hw i).mem_adjoin
  have hValW : ∀ i, val ev (w i) + c i * (S 0 / c 0) = S i := Fin.cases (by rw [hw0, val_zero2]; field_simp; simp) fun j => by
    have := M.ev_eq_matrix_expression j
    rw [← hwSucc, val_mul52 ev (natCast_mem _ _) (hWMem _), val_natCast2] at this
    field_simp
    linear_combination this
  obtain ⟨p, pm, pd, pc, hCoeffSpec15⟩ := exists_monic_of_nonzero_lead w (s := 0) nd lc hQProp (by simp)
  simp only [map_zero, Polynomial.coeff_zero, sub_zero] at pc
  obtain ⟨t, htFirst, ht, htLast⟩ := (h0 σ L T M.basis F).2 ev p (S 0 / c 0) pm
    (fun k => pc k ▸ mul_mem (aeval_mem _ hWMem _) (rat_mem_rational_hull T _)) (by
      have a := hQLast F (fun i => val ev (w i)) (S 0 / c 0)
      simp only [hValW] at a
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le (Polynomial.natDegree_map_le.trans (nd.trans pd.symm).le))] at a
      have b := congrArg (· * (((N₁ : ℚ)⁻¹ : ℚ) : F)) (a.trans hS0)
      simp only [Finset.sum_mul, zero_mul] at b
      refine Eq.trans (Finset.sum_congr rfl fun k _ => ?_) b
      rw [pc, val_mul52 ev (aeval_mem _ hWMem _) (rat_mem_rational_hull T _), val_aeval6 ev hWMem, val_ratCast3, Polynomial.coeff_map, eval_hom_apply]
      ring)
  have hQ' : ∀ k, productCoeff (Q.coeff k) (X + X) := fun k => permutation_expansion_mono (hQ k) (by omega)
  have hr := isBoundedAlgebraic_scaled_root2 h1 h4 M.basis nd (by omega) lc hQProp hQ' hPos35 hν hw zero_boundedAlgebraic (by simp) ((hCoeffSpec15 t).1 ht)
  have hA := pow_mul_le_two_pow hν (natAbs_le_of_const_polyBounded (lc ▸ hQ' _))
  have hProdPos : 0 < (N * c 0) ^ (X + X) * N₁.natAbs := Nat.mul_pos (pow_pos hPos35 _) (Int.natAbs_pos.2 hQProp)
  generalize (N * c 0) ^ (X + X) * N₁.natAbs = A at hr hA hProdPos
  have sq : (X + X) * (X + X) = 4 * (X * X) := by ring
  refine ⟨fun i => w i + c i * t, N * c 0 * A, M.basis, Nat.mul_pos hPos35 hProdPos, le_two_pow_of_le_of_exponent_le (mul_le_of_factor_bounds2 hν hA) (by omega), fun i => ?_,
    fun i => ?_, fun j => ?_, (finrank_le_of_bound _ ?_).2, M.indep⟩
  · have e1 : ((N * c 0 * A : ℕ) : L) * (w i + c i * t) =
        A * ((N * c 0 : ℕ) * w i) + (N * c 0 * c i : ℕ) * (A * t) := by push_cast; ring
    rw [e1]
    exact boundedAlgebraic_mono (isBoundedAlgebraic_add2 (Y := scaledRootBound (X + X) + (X + X) * (X + X) + 4 * X) (boundedAlgebraic_mono (isBoundedAlgebraic_mul2 (natCast_boundedAlgebraic hA) (hw i)) (by omega))
      (boundedAlgebraic_mono (isBoundedAlgebraic_mul2 (natCast_boundedAlgebraic (mul_le_of_factor_bounds2 hν (hCoeffLe i))) hr) (by omega))) (by omega)
  · rw [val_add20 ev (hWMem i) (mul_mem (natCast_mem _ _) htFirst), val_mul52 ev (natCast_mem _ _) htFirst, val_natCast2, htLast, hValW]
  · obtain ⟨G, hG, hGEq⟩ := M.poly j
    have hExpand : (X + 1 + 1) * X = X * X + 2 * X := by ring
    refine ⟨_, permutation_expansion_mono (polyBounded_aeval_comp hG fun i => coeffBound_linear_combo (hCoeffLe 0) (hCoeffLe i.succ) i.succ 0) (by omega), ?_⟩
    rw [comp_aeval_apply, ← hGEq]
    congr 2
    funext i
    simp [hw0, ← hwSucc]
    ring
  · have al : Algebra.IsAlgebraic (baseKernel T) L := M.basis.isAlgebraic_field
    have := finiteDimensional_adjoin_range (K := baseKernel T) baseHom2
    have hwMemAdjoin : ∀ i, w i ∈ IntermediateField.adjoin (baseKernel T) (Set.range baseHom2) :=
      Fin.cases (hw0 ▸ zero_mem _) fun j => by
        rw [eq_div_of_mul_eq c0 ((mul_comm _ _).trans (hwSucc j))]
        exact div_mem (IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩) (natCast_mem _ _)
    have r1 := spannedByAtMost_adjoin_root (K := IntermediateField.adjoin (baseKernel T) (Set.range baseHom2)) pm.ne_zero (fun k => by
      rw [range_algebraMap_eq, pc]; exact mul_mem (aeval_mem _ hwMemAdjoin _) (SubfieldClass.ratCast_mem _ _)) ht
    rw [range_algebraMap_eq] at r1
    refine ((taggedMatrixRank_finrank _).trans r1).mono subset_rfl (adjoin_subset_of_subfield (E := (IntermediateField.adjoin _ {t}).toSubfield)
      (fun a => IntermediateField.algebraMap_mem _ (⟨a, IntermediateField.algebraMap_mem _ a⟩ :
        IntermediateField.adjoin (baseKernel T) (Set.range baseHom2))) (Set.range_subset_iff.2 fun i => add_mem
        (IntermediateField.algebraMap_mem _ (⟨w i, hwMemAdjoin i⟩ : IntermediateField.adjoin (baseKernel T) (Set.range baseHom2)))
        (mul_mem (natCast_mem _ _) (IntermediateField.mem_adjoin_simple_self _ t))))
      ((Nat.mul_le_mul (show p.natDegree ≤ X by omega) M.rank).trans (by omega))
theorem explicit_model_existence_bound (h1 : hMulBound6) (hS : ShearToMonicLeadingTerm) (h0 : GlobalSections2) (h4 : HeightBoundStatement4) : ∀ m C : ℕ, ∃ C' : ℕ, C' ≤ (512 * 64 ^ m * (C + 1)) ^ m ∧
    ∀ (F : Type) [Field F] [CharZero F] [IsAlgClosed F] (S : Fin m → F) (P : ℕ),
    2 ≤ P → ∃ (r X : ℕ) (L : Type) (_ : Field L) (_ : CharZero L) (_ : IsAlgClosed L) (T : Fin r → L) (ξ : Fin m → L)
      (ev : integralClosureSubring T →+* F) (N : ℕ), r ≤ m ∧ P ≤ X ∧ X ≤ P ^ C' ∧ ImportedModel S X (X ^ C) T ξ ev N := by
  obtain ⟨e, b₀, st⟩ := exists_bounded_exponent_reduction h1 hS h0 h4
  intro m
  induction m with
  | zero =>
    refine fun C => ⟨1, by simp, fun F _ _ _ S P BinaryPolynomial2 => ?_⟩
    obtain ⟨L, _, _, _, T, ev, M⟩ := generic2 h0 S (Z := P ^ C) BinaryPolynomial2 fun f _ hf => by
      rw [eq_C_of_isEmpty f] at hf ⊢
      rw [show f.coeff 0 = 0 by simpa using hf, map_zero]
    exact ⟨0, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, by simp, M⟩
  | succ m ih =>
    intro C
    obtain ⟨C', b₁, ih⟩ := ih (e * C)
    have hPowBound2 : GrowthBounds.PolyBoundedBy C fun P => P ^ C := fun _ _ => le_rfl
    obtain ⟨a, e₁, ha⟩ := GrowthBounds.PolyBoundedBy.ex <| (((hPowBound2.add (GrowthBounds.PolyBoundedBy.const 2)).mul hPowBound2).add hPowBound2).add GrowthBounds.PolyBoundedBy.id2
    refine ⟨a * C' * e + 1, exponent_recursion_bound b₀ (by omega) b₁, fun F _ _ _ S P BinaryPolynomial2 => ?_⟩
    clear e₁ b₁
    by_cases h : Indep S (P ^ C)
    · obtain ⟨L, _, _, _, T, ev, M⟩ := generic2 h0 S BinaryPolynomial2 h
      exact ⟨m + 1, P, L, _, _, inferInstance, T, T, ev, 1, le_rfl, le_rfl, Nat.le_self_pow (by omega) P, M⟩
    unfold Indep at h
    push Not at h
    obtain ⟨f, hf, e0, hAtZero3⟩ := h
    obtain ⟨S', st⟩ := st m F S f _ hAtZero3 hf e0
    have ha : (P ^ C + 2) * P ^ C + P ^ C + P ≤ P ^ a := ha P BinaryPolynomial2
    obtain ⟨r, X, L, _, _, _, T, baseHom2, ev, N, hRankLe11, hDegLe42, hEvalSpec12, M⟩ := ih F S' (P ^ a) (by omega)
    obtain ⟨stWitness, ξ, N', M'⟩ := st _ L T baseHom2 ev N X _ (by omega) (by omega) M
    rw [pow_mul] at M'
    refine ⟨r, X ^ e, L, _, _, inferInstance, T, ξ, ev, N', by omega, by omega, ?_, M'⟩
    refine (Nat.pow_le_pow_left hEvalSpec12 e).trans ?_
    rw [← pow_mul, ← pow_mul, ← mul_assoc]
    exact Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
theorem explicit_model_existence (h1 : hMulBound6) (hS : ShearToMonicLeadingTerm) (h0 : GlobalSections2) (h4 : HeightBoundStatement4) : ExplicitModelExistence := fun m C R₀ hR hm₀ hC₀ =>
  let ⟨C', b, h⟩ := explicit_model_existence_bound h1 hS h0 h4 m C
  ⟨C', b.trans (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hm₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hC₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), h⟩
end Siegel2.FrobeniusProjectiveFiltration.Height3
end

section
namespace Siegel2.FrobeniusProjectiveFiltration
open Polynomial
variable {σ τ L : Type} [Field L] [CharZero L] {T : σ → L}
theorem explicit_model_with_generator (p1 : hMulBound6) (sh : ShearToMonicLeadingTerm) (h3 : MinpolyLiftBound) (h6 : EqualizerValuationBound) (main_theorem_of_components4 : ExplicitModelExistence) : ExplicitModelWithGenerator := by
  intro m C R₀ hR hm₀ hC₀
  let chartBound : ℕ → ℕ := fun X => (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3
  let tensorCoordBound : ℕ → ℕ := fun X => 8 * (chartBound X * chartBound X)
  obtain ⟨c, b₀, hc⟩ : ∃ c, c ≤ R₀ ∧ ∀ W, 2 ≤ W → (fun X => 4 * (tensorCoordBound X * X) + 4 * (X * chartBound X) + 4 * chartBound X) W ≤ W ^ c := by
    have hIdMulId := GrowthBounds.PolyBoundedBy.id2.mul GrowthBounds.PolyBoundedBy.id2
    have hPolyBound : GrowthBounds.PolyBoundedBy _ chartBound := (((((hIdMulId.add (GrowthBounds.PolyBoundedBy.const 2)).mul hIdMulId).add ((GrowthBounds.PolyBoundedBy.id2.add (GrowthBounds.PolyBoundedBy.const 1)).mul GrowthBounds.PolyBoundedBy.id2)).add hIdMulId).add
      GrowthBounds.PolyBoundedBy.id2).add (GrowthBounds.PolyBoundedBy.const 3)
    refine ⟨_, ?_, (((GrowthBounds.PolyBoundedBy.const 4).mul (((GrowthBounds.PolyBoundedBy.const 8).mul (hPolyBound.mul hPolyBound)).mul GrowthBounds.PolyBoundedBy.id2)).add ((GrowthBounds.PolyBoundedBy.const 4).mul (GrowthBounds.PolyBoundedBy.id2.mul hPolyBound))).add
      ((GrowthBounds.PolyBoundedBy.const 4).mul hPolyBound)⟩
    exact le_trans (by decide) hR
  obtain ⟨C', b₁, main_theorem_of_components4⟩ := main_theorem_of_components4 m (c * (C + 1)) _ (hR.E 1) (GrowthBounds.le_E_of_le 1 hm₀) (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 b₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 0 hC₀)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 0) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done))
  rw [GrowthBounds.E_comp] at b₁
  refine ⟨C' * c, (by
    have exists_injective_family_of_distinct_fibers := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.le_E_of_le 4 b₀)
    have b1 := fun j => GrowthBounds.Le.pairSub (j := j) (GrowthBounds.up (k := 4) b₁)
    refine GrowthBounds.up (GrowthBounds.le_E_succ_of_Le (k := 4) hR ?_)
    repeat' first
      | with_reducible exact exists_injective_family_of_distinct_fibers _
      | with_reducible exact b1 _
      | with_reducible apply GrowthBounds.Le.add
      | with_reducible apply GrowthBounds.Le.mul
      | with_reducible apply GrowthBounds.Le.pow
      | with_reducible apply GrowthBounds.Le.factorial3
      | with_reducible apply GrowthBounds.Le.max
      | with_reducible apply GrowthBounds.AbsLe.nat_ceil_le
      | with_reducible apply GrowthBounds.AbsLe.splitting_map
      | with_reducible apply GrowthBounds.AbsLe.add
      | with_reducible apply GrowthBounds.AbsLe.mul
      | with_reducible apply GrowthBounds.AbsLe.pow
      | with_reducible apply GrowthBounds.AbsLe.max
      | with_reducible apply GrowthBounds.Le.card_prod_self_le
      | with_reducible apply GrowthBounds.Le.card_prod_prod_le
      | (apply GrowthBounds.Le.of_nat2; decide)
      | (apply GrowthBounds.AbsLe.of_nat2; norm_num; done)), ?_⟩
  clear b₁
  intro F _ _ _ S i₀ P hS hP
  obtain ⟨r, X, L, _, _, _, T, ξ, ev, N, hRankLe11, hDegLe42, hEvalSpec12, M⟩ := main_theorem_of_components4 F S P hP
  have hc : 4 * (tensorCoordBound X * X) + 4 * (X * chartBound X) + 4 * chartBound X ≤ X ^ c := hc X (by omega)
  have hXPowLe : X ^ c ≤ P ^ (C' * c) := by rw [pow_mul]; exact Nat.pow_le_pow_left hEvalSpec12 c
  have hA : chartBound X = (X * X + 2) * (X * X) + (X + 1) * X + X * X + X + 3 := rfl
  have hB : tensorCoordBound X = 8 * (chartBound X * chartBound X) := rfl
  generalize chartBound X = A at *
  have := M.basis.isAlgebraic_field
  choose polys3 scaleOfGrowthBound hGEq using M.poly
  have hXiMem : ∀ i, ξ i ∈ integralClosureSubring T := fun i => mem_of_natCast_mul_mem M.pos (M.hs i).mem_adjoin
  have : FiniteDimensional (baseKernel T) (IntermediateField.adjoin (baseKernel T) (Set.range ξ)) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  have dg : indexWeight T (N * ξ i₀) ≤ X := (minpoly_natDegree_le_finrank2 (mul_mem (natCast_mem _ N)
    (IntermediateField.subset_adjoin (baseKernel T) _ (Set.mem_range_self i₀)))).trans M.rank
  obtain ⟨p, -, pd, hCoeffSpec15, hOrderAux⟩ := h3 _ L T M.basis _ (M.hs i₀).1
  have hOrderAux : ∀ k, HasPermutationExpansion (p.coeff k) (X * X) (2 ^ ((X + 1) * X)) := fun k => (hOrderAux X _ (one_le_two_pow2 X) (M.hs i₀) k).mono
    (Nat.mul_le_mul_right X (by omega)) ((Control.eq_zero_of_zsmul_eq_zero X).pow dg).2
  have hCoeffZeroNe : p.coeff 0 ≠ 0 := fun e => by
    have h := congrArg (coeff · 0) hCoeffSpec15
    simp only [coeff_map, e, map_zero] at h
    have := (minpoly.coeff_zero_eq_zero (Algebra.IsIntegral.isIntegral _)).1 ((map_eq_zero _).1 h.symm)
    exact hS (by rw [← M.ev_eq_matrix_expression, (mul_eq_zero.1 this).resolve_left (Nat.cast_ne_zero.2 M.pos.ne'), val_zero2])
  have cG : ∀ f, MvPolynomial.aeval ξ (MvPolynomial.aeval polys3 f) = intPolyEval T f := fun f => by
    rw [MvPolynomial.comp_aeval_apply]; simp only [hGEq]; rfl
  have bN := Control.of_dist_le2 M.le
  have xA := Nat.mul_le_mul_left X (show X * X ≤ A by omega)
  obtain ⟨Q, sQ, hQEval⟩ : ∃ Q, HasPermutationExpansion Q (X ^ c) (2 ^ X ^ c) ∧ intPolyEval T (p.coeff 0) = ξ i₀ * MvPolynomial.aeval ξ Q := by
    have hConstExpansion : ∀ n : ℤ, n.natAbs = N → HasPermutationExpansion (MvPolynomial.C n : MvPolynomial (Fin m) ℤ) 0 (2 ^ X) := fun n hn =>
      (HasPermutationExpansion.C n).mono le_rfl (by rw [← Int.cast_abs, ← Nat.cast_natAbs, hn]; exact bN.2)
    refine ⟨MvPolynomial.C (-N : ℤ) * ∑ k ∈ Finset.range X, MvPolynomial.aeval polys3 (p.coeff (k + 1)) *
      (MvPolynomial.C (N : ℤ) * MvPolynomial.X i₀) ^ k, ((hConstExpansion _ (by simp)).mul (HasPermutationExpansion.sum2 _ fun k hk =>
        ((hOrderAux (k + 1)).comp (one_le_two_pow2 X) scaleOfGrowthBound).mul ((((hConstExpansion _ (by simp)).mul (HasPermutationExpansion.X i₀)).pow k).mono (D' := X) (B' := 2 ^ (X * X))
          (by simpa using (Finset.mem_range.1 hk).le)
          (by rw [mul_one]; exact ((Control.htPos2 X).pow (Finset.mem_range.1 hk).le).2)))).mono (by omega)
      (((Control.htPos2 X).mul ((Control.exists_aux_bound_of_ack_estimates (Finset.card_range X).le).mul (((Control.htPos2 _).mul ((Control.htPos2 X).pow le_rfl)).mul
        (Control.htPos2 _)))).le (by omega)), ?_⟩
    have e : p.eval₂ (intPolyEval T) (N * ξ i₀) = 0 := by rw [← eval_map, hCoeffSpec15, eval_map_algebraMap, minpoly.aeval]
    rw [eval₂_eq_sum_range' _ (show p.natDegree < X + 1 by omega), Finset.sum_range_succ', pow_zero, mul_one] at e
    simp only [map_mul, map_sum, map_pow, cG, MvPolynomial.aeval_C, MvPolynomial.aeval_X, Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp; ring
  have hCoeffZeroSpec := hOrderAux 0
  generalize p.coeff 0 = G at hCoeffZeroNe hQEval hCoeffZeroSpec
  by_cases d0 : G.totalDegree = 0
  · obtain ⟨g, hg⟩ : ∃ g, G = MvPolynomial.C g := ⟨_, MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 d0⟩
    refine .inl ⟨g, Q, fun e => hCoeffZeroNe (by rw [hg, e, map_zero]), ?_, ?_⟩
    · have := ((hg ▸ hCoeffZeroSpec : HasPermutationExpansion (MvPolynomial.C g) _ _).mono le_rfl ((Control.htPos2 _).le (b := P ^ (C' * c)) (by omega)))
        0 1 le_rfl (by simp)
      have h : |(g : ℝ)| ≤ 2 ^ P ^ (C' * c) := by simpa using this
      exact_mod_cast h
    · have := congrArg (val ev) hQEval
      rw [hg, val_mul52 ev (hXiMem _) (aeval_mem _ hXiMem Q), val_aeval6 ev hXiMem] at this
      simpa [M.ev_eq_matrix_expression] using this
  obtain rfl | ⟨n, rfl⟩ := r.eq_zero_or_eq_succ_pred.imp id fun e => (⟨_, e⟩ : ∃ n, r = n + 1)
  · exact absurd (by rw [MvPolynomial.eq_C_of_isEmpty G, MvPolynomial.totalDegree_C]) d0
  obtain ⟨e, ν, hPos35, he, hBoundedDefinable, hExistsScalars, hEvalAdEqNeg⟩ := sh _ G hCoeffZeroNe
  have hFirstPart := (p1 _ _ _ _ hCoeffZeroSpec).1
  let H : Fin (n + 1) → MvPolynomial (Fin (n + 1)) ℤ := Fin.cons G fun j =>
    MvPolynomial.C (e 0 : ℤ) * MvPolynomial.X j.succ - MvPolynomial.C (e j.succ : ℤ) * MvPolynomial.X 0
  have hHExpansion : ∀ j, HasPermutationExpansion (H j) A (2 ^ A) := by
    have : ∀ i k : Fin (n + 1), HasPermutationExpansion (MvPolynomial.C (e i : ℤ) * MvPolynomial.X k) A (2 ^ (X * X + 1)) := fun i k =>
      ((HasPermutationExpansion.C _).mul (HasPermutationExpansion.X k)).mono (by omega) (by simpa using (Control.exists_aux_bound_of_ack_estimates ((he i).2.trans (Nat.succ_le_succ hFirstPart))).2)
    exact Fin.cases (hCoeffZeroSpec.mono (by omega) ((Control.htPos2 _).le (by omega))) fun j =>
      ((this _ _).sub2 (this _ _)).mono le_rfl (((Control.htPos2 _).add (Control.htPos2 _)).le (by omega))
  let T' : Fin (n + 1) → L := fun j => intPolyEval T (H j)
  let b : Fin (n + 1) → L := Fin.cons 0 fun j => T' j.succ / e 0
  have e0 : (e 0 : L) ≠ 0 := Nat.cast_ne_zero.2 (by have := (he 0).1; omega)
  have eT : ∀ i, T i = b i + e i * (T 0 / e 0) := Fin.cases (by simp [b]; field_simp) fun j => by
    simp [b, T', H]; field_simp; ring
  have hScaled := eval_aeval_affine_shift e G b (T 0 / e 0)
  simp only [← eT] at hScaled
  change _ = T' 0 at hScaled
  obtain ⟨N', n0, n1, hReduction⟩ := exists_denom_sheared_root_bound (T := T') p1 (b := b) (c := e) (N := e 0) (X := A) (by omega) (he 0).1
    (((he 0).2.trans (by omega)).trans Nat.lt_two_pow_self.le) (Fin.cases (by simpa [b] using diagonalEqualizer.topPath (by positivity))
      fun j => by simpa [b, mul_div_cancel₀ _ e0] using (diagonalEqualizer.coord3 (T := T') j.succ).mono (by omega) (one_le_two_pow2 A))
    (fun i => (he i).2.trans (by omega)) hPos35 (Nat.pos_of_ne_zero d0) (by omega) hBoundedDefinable hExistsScalars (fun k => (hEvalAdEqNeg _ _ hCoeffZeroSpec k).mono
      (by omega) (by
        have := (((Control.exists_aux_bound_of_ack_estimates (le_refl (X * X + 2))).pow (le_refl (X * X))).mul (Control.htPos2 ((X + 1) * X))).le (b := A) (by omega)
        exact_mod_cast this)) ((diagonalEqualizer.coord3 0).mono (by omega) (one_le_two_pow2 A)) hScaled
  simp only [← eT, ← hB] at n1 hReduction
  have hTMem : ∀ i, T i ∈ integralClosureSubring T' := fun i => mem_of_natCast_mul_mem n0 (hReduction i).mem_adjoin
  have eA : integralClosureSubring T' = integralClosureSubring T := le_antisymm
    (fun a ha => mem_rational_hull_iff.2 fun O h1 h2 => mem_rational_hull_iff.1 ha O (fun j => aeval_mem O h1 _) h2)
    fun a ha => mem_rational_hull_iff.2 fun O h1 h2 => mem_rational_hull_iff.1 ha O (fun j => mem_rational_hull_iff.1 (hTMem j) O h1 h2) h2
  have bs := isTranscendenceBasis_of_mem_integralClosure M.basis hTMem
  obtain ⟨evalHom, hEvalHomEq⟩ : ∃ evalHom : integralClosureSubring T' →+* F, ∀ a, val evalHom a = val ev a := by
    rw [eA]; exact ⟨ev, fun _ => rfl⟩
  have hBaseKernelLe : baseKernel T' ≤ baseKernel T := baseKernel_le fun j => aeval_mem _ (var_mem_adjoin T) _
  have hKernelLeXi : baseKernel T ≤ baseKernel ξ := baseKernel_le fun j => hGEq j ▸ aeval_mem _ (var_mem_adjoin ξ) _
  have hBMem : ∀ i, b i ∈ baseKernel T' := Fin.cases (zero_mem _) fun j => div_mem (var_mem_adjoin T' _) (natCast_mem _ _)
  have bN' := Control.of_dist_le2 n1
  refine .inr ⟨n, X ^ c, L, _, ‹_›, ‹_›, T', ξ, evalHom, N' ^ X * N, hRankLe11, by omega, hXPowLe, ⟨bs, Nat.mul_pos (pow_pos n0 X) M.pos,
    by exact_mod_cast ((bN'.pow (le_refl X)).mul bN).le (b := X ^ c) (by omega), fun i => ?_,
    fun i => (hEvalHomEq _).trans (M.ev_eq_matrix_expression i), fun j => ⟨_, ((hHExpansion j).comp (one_le_two_pow2 X) scaleOfGrowthBound).mono (by omega)
      (((Control.htPos2 A).mul ((Control.htPos2 X).pow le_rfl)).le (by omega)), cG _⟩, ?_, fun f sf hf => ?_⟩, Q, sQ, hQEval⟩
  · rw [Nat.cast_mul, mul_assoc]
    exact (diagonalEqualizer_pow_mul_of_valuation_bound n0 (one_le_two_pow2 _) hReduction ((h6 _ L T M.basis _ X _ (one_le_two_pow2 X)).1 (M.hs i)) (eA ▸ (M.hs i).2)).mono (by omega)
      (((bN'.pow le_rfl).mul ((Control.htPos2 X).mul ((Control.htPos2 _).pow le_rfl))).le (by omega))
  · have r1 := finrank_le_of_bound hBaseKernelLe (div_mem (var_mem_adjoin T 0) (natCast_mem _ (e 0))) hBMem eT (p := map (intPolyEval b) _ - Polynomial.C (T' 0))
      (fun h => by
        have := congrArg (coeff · G.totalDegree) h
        simp only [coeff_sub, coeff_map, hExistsScalars, coeff_C_of_ne_zero d0] at this
        simp [hPos35] at this)
      (fun k => by
        rw [coeff_sub, coeff_map, coeff_C]
        exact sub_mem (aeval_mem _ hBMem _) (by split_ifs; exacts [var_mem_adjoin T' 0, zero_mem _]))
      ((eval_sub _ _ _).trans (sub_eq_zero.2 (((eval_map _ _).trans hScaled).trans eval_C.symm)))
    rw [natDegree_sub_C] at r1
    have r2 := M.rank
    rw [finrank_adjoin_eq_relfinrank hKernelLeXi] at r2
    rw [finrank_adjoin_eq_relfinrank (hBaseKernelLe.trans hKernelLeXi), ← IntermediateField.relfinrank_mul_relfinrank hBaseKernelLe hKernelLeXi, mul_comm]
    exact (Nat.mul_le_mul r2 (r1.trans (natDegree_map_le.trans (hBoundedDefinable.trans_le hFirstPart)))).trans (by omega)
  · have hPowBound : (A + 1) * (X ^ c) ^ C ≤ X ^ (c * (C + 1)) := by
      rw [pow_mul, pow_succ']; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at hPowBound
    have := M.indep _ ((sf.comp (one_le_two_pow2 A) hHExpansion).mono (by omega) (((Control.htPos2 _).mul ((Control.htPos2 A).pow le_rfl)).le (by omega))) (by
      rw [MvPolynomial.comp_aeval_apply, ← hf]
      simp only [hEvalHomEq]
      simp only [T', eval_hom_apply, val_aeval6 ev (var_mem_rational_hull T)])
    refine eval_hom_injective bs.1 ?_
    have h := congrArg (MvPolynomial.aeval T) this
    rw [MvPolynomial.comp_aeval_apply] at h
    exact h.trans ((map_zero _).trans (map_zero _).symm)
end Siegel2.FrobeniusProjectiveFiltration
end
