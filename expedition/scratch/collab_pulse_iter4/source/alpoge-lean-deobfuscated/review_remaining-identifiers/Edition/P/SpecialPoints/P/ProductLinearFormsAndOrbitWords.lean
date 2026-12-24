/- Reading edition
Studies products of linear forms evaluated at small integer points, showing nonvanishing,
proportionality of factors, a norm lower bound and height bounds, alongside bounded word
lengths for orbit representatives.
-/

import P.SpecialPoints.H.HomogeneousIntegralityAndRationality
import P.SpecialPoints.P.ProjectiveClosureAndFixedPointCriteria
import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds
import P.SpecialPoints.P.PredicateBoundsAndQuantifierRules

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousCoordinateAlgebra
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
open PureShimura2 PureShimura2.Datum2 PureShimuraBounds2.K MvPolynomial Matrix PureShimura2.ModelValuationsAndHeights.K PureShimura2.EntrywiseAnalyticAt.P
open EntrywiseAnalyticAt (certificateBoxes domainActionMatrix)
open SubdataAndModularForms (coefficientSpace GradingRep)
open SubdataAndModularForms.IsFreeSeparatingTheta (mem_coefficientSpace_iff2 isAut_unipotent_real certificateBoxes_arithmeticAction slash_eq_self_of_mem)
theorem exists_bounded_word_smul_eq {G Q : Type} [Group G] [MulAction G Q] [Finite Q] {S : Set G} (q₀ : Q) (tr : ∀ q, ∃ g ∈ Subgroup.closure S, g • q₀ = q)
    {P : ℕ → G → Prop} (p0 : ∀ n, P n 1) (p1 : ∀ n g s, P n g → s = 1 ∨ s ∈ S ∨ s⁻¹ ∈ S → P (n + 1) (s * g)) (q : Q) :
    ∃ g, P (Nat.card Q) g ∧ g • q₀ = q := by
  let A := fun n => {q | ∃ g, P n g ∧ g • q₀ = q}
  have st : ∀ n s, s = 1 ∨ s ∈ S ∨ s⁻¹ ∈ S → ∀ q ∈ A n, s • q ∈ A (n + 1) := by
    rintro n s h _ ⟨g, a, rfl⟩
    exact ⟨_, p1 n g s a h, mul_smul _ _ _⟩
  have hMono : ∀ n, A n ⊆ A (n + 1) := fun n q m => one_smul G q ▸ st n 1 (.inl rfl) q m
  have k : ∀ n, (∀ q, q ∈ A n) ∨ n ≤ (A n).ncard := fun n => by
    induction n with
    | zero => exact .inr (Nat.zero_le _)
    | succ n ih =>
      by_cases e : A (n + 1) ⊆ A n
      · refine .inl fun q => hMono n ?_
        obtain ⟨g, m, rfl⟩ := tr q
        induction m using Subgroup.closure_induction_left with
        | one => exact ⟨1, p0 n, rfl⟩
        | mul_left x a y _ b => exact mul_smul x y q₀ ▸ e (st n x (.inr (.inl a)) _ b)
        | inv_mul_cancel x a y _ b => exact mul_smul x⁻¹ y q₀ ▸ e (st n x⁻¹ (.inr (.inr (by rwa [inv_inv]))) _ b)
      · exact ih.imp (fun a q => hMono n (a q)) fun a => a.trans_lt (Set.ncard_lt_ncard ⟨hMono n, e⟩)
  exact (k _).elim (· q) fun a => (Set.eq_of_subset_of_ncard_le (Set.subset_univ (A (Nat.card Q))) (by rwa [Set.ncard_univ])).ge (Set.mem_univ q)
theorem matrix_entry_bound_mul {n a b : ℕ} {s g : IntGL n} (h : CellAssignment a s) (k : CellAssignment b g) : CellAssignment (n * a * b) (s * g) := by
  have e : ∀ {X Y : Matrix (Fin n) (Fin n) ℤ} {a b : ℕ}, (∀ i j, |X i j| ≤ a) → (∀ i j, |Y i j| ≤ b) → ∀ i j, |(X * Y) i j| ≤ n * (a * b) :=
    fun u v i j => by
      rw [mul_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun l _ => (abs_mul _ _).trans_le
        (mul_le_mul (u i l) (v l j) (abs_nonneg _) (Nat.cast_nonneg _))).trans_eq (by simp))
  refine fun i j => ⟨(e (fun i j => (h i j).1) (fun i j => (k i j).1) i j).trans_eq (by push_cast; ring), ?_⟩
  rw [_root_.mul_inv_rev]
  exact (e (fun i j => (k i j).2) (fun i j => (h i j).2) i j).trans_eq (by push_cast; ring)
section
variable {Q κ : Type} [Fintype Q] [Fintype κ] [DecidableEq κ] {v v' : Q → κ → ℂ}
def selectCoordinateBlock (v : Q → κ → ℂ) (a : κ → Fin (Fintype.card Q + 1)) : ℂ := ∏ q, (fun i => ((a i : ℕ) : ℂ)) ⬝ᵥ v q
theorem prod_dot_product_eq_of_coeff_eq_smul {s : ℂ} (h : ∀ a, selectCoordinateBlock v' a = s * selectCoordinateBlock v a) (x : κ → ℂ) : ∏ q, x ⬝ᵥ v' q = s * ∏ q, x ⬝ᵥ v q := by
  have e : ∀ (v : Q → κ → ℂ) x, eval x (∏ q, SubdataAndModularForms.FieldPredicate2.L (fun p => v p.1 p.2) q) = ∏ q, x ⬝ᵥ v q := fun v x => by
    simp only [map_prod, SubdataAndModularForms.FieldPredicate2.eval_linearForm2, dotProduct_comm x]; rfl
  have d : ∀ v : Q → κ → ℂ, (∏ q, SubdataAndModularForms.FieldPredicate2.L (fun p => v p.1 p.2) q).IsHomogeneous (Fintype.card Q) := fun v => by
    simpa using IsHomogeneous.prod Finset.univ _ (fun _ => 1) fun q _ => SubdataAndModularForms.FieldPredicate2.linearForm_isHomogeneous_one3 (fun p => v p.1 p.2) q
  have := congrArg (eval x) (eq_zero_of_eval_zero_at_prod_finset _ (fun _ => (Finset.range (Fintype.card Q + 1)).image Nat.cast)
    (fun i => by
      rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
      exact Nat.lt_succ_of_le ((degreeOf_le_totalDegree _ i).trans ((d v').sub ((d v).C_mul s)).totalDegree_le)) fun x m => by
      choose a a1 a2 using fun i => Finset.mem_image.1 (m i)
      rw [map_sub, map_mul, eval_C, e, e, ← funext a2]
      exact sub_eq_zero.2 (h fun i => ⟨a i, Finset.mem_range.1 (a1 i)⟩))
  rwa [map_sub, map_mul, eval_C, e, e, map_zero, sub_eq_zero] at this
omit [DecidableEq κ] in
theorem hyp (H : Submodule ℂ (κ → ℂ)) (h : ∀ x ∈ H, ∏ q, x ⬝ᵥ v q = 0) : ∃ q, ∀ x ∈ H, v q ⬝ᵥ x = 0 := by
  classical
  by_contra! n
  refine Subspace.biUnion_ne_univ_of_top_notMem (s := Finset.univ.image fun q => (LinearMap.ker (dotProductBilin ℂ ℂ (v q))).comap H.subtype)
    (fun m => ?_) (Set.eq_univ_of_forall fun x => ?_)
  · obtain ⟨q, -, e⟩ := Finset.mem_image.1 m
    obtain ⟨x, a, b⟩ := n q
    exact b (e.ge (Submodule.mem_top (x := ⟨x, a⟩)))
  · obtain ⟨q, a, b⟩ := Finset.prod_eq_zero_iff.1 (h x x.2)
    exact Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_image_of_mem _ a)) ((dotProduct_comm _ _).trans b)
theorem product_coeff_ne_zero_of_forall_ne_zero (h : ∀ q, v q ≠ 0) : selectCoordinateBlock v ≠ 0 := by
  intro e
  obtain ⟨q, a⟩ := hyp (v := v) ⊤ fun x _ => (prod_dot_product_eq_of_coeff_eq_smul (v := v) (s := 0) (fun a => by rw [e, zero_mul]; rfl) x).trans (zero_mul _)
  exact h q (dotProduct_eq_zero _ fun x => a x trivial)
theorem exists_proportional_factor {s : ℂ} (h : ∀ a, selectCoordinateBlock v' a = s * selectCoordinateBlock v a) (s0 : s ≠ 0) (q' : Q) : ∃ q, ∃ c : ℂ, v q = c • v' q' := by
  obtain ⟨q, a⟩ := hyp (v := v) (LinearMap.ker (dotProductBilin ℂ ℂ (v' q'))) fun x m => (mul_eq_zero.1 ((prod_dot_product_eq_of_coeff_eq_smul h x).symm.trans
    (Finset.prod_eq_zero (Finset.mem_univ q') ((dotProduct_comm _ _).trans m)))).resolve_left s0
  obtain ⟨c, e⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 (mem_span_of_iInf_ker_le_ker (L := fun _ : Unit => dotProductBilin ℂ ℂ (v' q'))
    (K := dotProductBilin ℂ ℂ (v q)) fun x m => a x ((Submodule.mem_iInf _).1 m ()))
  exact ⟨q, c (), dotProduct_eq _ _ fun x => by simpa using (LinearMap.congr_fun e x).symm⟩
variable (Q κ) in
theorem exists_norm_prod_lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ v : Q → κ → ℂ, (∀ q, v q ≠ 0) → c * ∏ q, ‖v q‖ ≤ ‖selectCoordinateBlock v‖ := by
  obtain ⟨c, c0, h⟩ := (isCompact_univ_pi fun _ : Q => isCompact_sphere (0 : κ → ℂ) 1).exists_forall_le' (f := fun v => ‖selectCoordinateBlock v‖)
    (Continuous.norm (f := selectCoordinateBlock) (by unfold selectCoordinateBlock; fun_prop)).continuousOn fun v m => norm_pos_iff.2 (product_coeff_ne_zero_of_forall_ne_zero fun q e => by simpa [e] using m q trivial)
  refine ⟨c, c0, fun v n => ?_⟩
  have := h (fun q => ((‖v q‖ : ℂ))⁻¹ • v q) fun q _ => by simp [norm_smul, n q]
  rw [show selectCoordinateBlock (fun q => ((‖v q‖ : ℂ))⁻¹ • v q) = (∏ q, (‖v q‖ : ℂ))⁻¹ • selectCoordinateBlock v from funext fun a => by
    simp [selectCoordinateBlock, Finset.prod_mul_distrib], norm_smul, norm_inv, norm_prod, ← div_eq_inv_mul,
    le_div_iff₀ (Finset.prod_pos fun q _ => by simp [n q])] at this
  simpa using this
theorem bounded_selectCoordinateBlock {R : ℕ} (b : ScaleAtLeast65536 R) (l : Fintype.card Q ≤ R) (l' : Fintype.card κ ≤ R) (h : hasBoundedCoords ℂ R v) (a) : flagWeightsSatisfy (A 9 R) (selectCoordinateBlock v a) := by
  have : levelPowerOperator (hcLe3 b) (Fintype.card Q) 0 := ⟨l⟩
  have : levelPowerOperator (hcLe3 b) (Fintype.card κ) 0 := ⟨l'⟩
  have : ∀ i, levelPowerOperator (hcLe3 b) (a i) 0 := fun i => ⟨(Nat.lt_succ_iff.1 (a i).2).trans l⟩
  have : smallCols ℂ (hcLe3 b) v 0 := ⟨h⟩
  exact K.degreeBlock (K := ℂ) (hcLe3 b) 9 (b := ∏ q, ∑ i, ((a i : ℕ) : ℂ) * v q i) (by decide) ()
end

def ArithmeticActionHeightBound : Prop := ∀ (D : Datum2) M Z (γ : IntGL D.n) y, ScaleAtLeast65536 Z → D.n ≤ Z → γ ∈ D.level2 M → (∀ i j, |γ.1 i j| ≤ Z) → fiberTranslationCentralizer D Z y → fiberTranslationCentralizer D (A 1 Z) (act2 γ y)
variable {D : Datum2} {F : ℕ → ℕ} {Γ : Subgroup (IntGL D.n)} {M B k r : ℕ} {u : Vec2 D.n ℝ → Fin r → ℂ}
theorem exists_finite_coset_reps (L : Γ.relIndex (D.level2 M) ≠ 0) (l : Γ.relIndex (D.level2 M) ≤ k) (g : congruenceGeneration D M B) (q : D.level2 M ⧸ Γ.subgroupOf (D.level2 M)) :
    ∃ γ : D.level2 M, CellAssignment ((D.n * (B + 1) + 1) ^ k) γ.1 ∧ (γ : D.level2 M ⧸ Γ.subgroupOf (D.level2 M)) = q := by
  have := Subgroup.fintypeOfIndexNeZero L
  have o : ∀ a, 0 < a → CellAssignment a (1 : IntGL D.n) := fun a p i j => by
    simp only [inv_one, Units.val_one, one_apply, and_self]
    split_ifs <;> simp [Nat.one_le_cast.2 p]
  obtain ⟨γ, a, b⟩ := exists_bounded_word_smul_eq (G := D.level2 M) (S := {γ | CellAssignment B γ.1}) (P := fun n γ => CellAssignment ((D.n * (B + 1) + 1) ^ n) γ.1) (↑(1 : D.level2 M))
    (fun q => ⟨q.out, by
      rw [← Subgroup.mem_map_iff_mem (D.level2 M).subtype_injective, MonoidHom.map_closure]
      exact Subgroup.closure_mono (fun γ m => by exact ⟨⟨γ, m.1⟩, m.2, rfl⟩) (g.1 q.out.2), by simp⟩) (fun n => o _ (by positivity))
    (fun n γ s a h => cellAssignment_mono (matrix_entry_bound_mul (a := B + 1) (by
      rcases h with rfl | h | h
      exacts [o _ B.succ_pos, cellAssignment_mono h B.le_succ, cellAssignment_mono (fun i j => (h i j).symm) B.le_succ]) a)
        (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (Nat.le_succ _))) q
  exact ⟨γ, cellAssignment_mono a (Nat.pow_le_pow_right (Nat.succ_pos _) l), by simpa using b⟩
theorem exists_bounded_projective_coordinates (cn : EntrywiseAnalyticAt.ProjectiveThetaImageInvariance) (hEntrywiseAnalytic : EntrywiseAnalyticAt.automorphicFormsClosure) (complexDimension2 : HeightDominationExtension) (isAlgebraic_of_galois_equivariant : ArithmeticActionHeightBound) (g : MonotoneWithAckermannLowerBound F) (sd : isBoundedDatum D B) (v : logT M B) (ge : congruenceGeneration D M (F B)) (l : Γ ≤ D.level2 M)
    (S : ModularEmbeddingData F D B Γ k u) : ∃ (w r : ℕ) (z : _ → Fin r → ℂ), SeparatingHomogeneousCoordinates D M w z ∧ w ≤ F^[4] B ∧ r ≤ F^[4] B ∧ Val F^[9] D B z := by
  obtain ⟨⟨L, sz, va⟩, ⟨hLSpec, huSpec5⟩, g2⟩ := S
  obtain ⟨u0, hU0Ne⟩ := complexDimension2 D k _ u huSpec5
  have hPlacement := ModularFunctionBounds.GradedRelations.grading_rep (D := D) v.1 v.2.1
  have i0 := mt (Subgroup.relIndex_eq_zero_of_le_right (H := Γ) hPlacement.1) L.2.1.ne'
  have hIndexLe := (Subgroup.relIndex_le_of_le_right hPlacement.1 L.2.1.ne').trans L.2.2
  have _ := Subgroup.fintypeOfIndexNeZero i0
  choose ρ r1 r2 using exists_finite_coset_reps i0 hIndexLe ge
  replace hIndexLe := Nat.card_eq_fintype_card.ge.trans hIndexLe
  have hRhoMem := fun γ : D.level2 M => isAut_unipotent_real (hPlacement.1 γ.2)
  have J := fun (γ : D.level2 M) y m n => pow_ne_zero n (finite_coord_valuations_below_one cn (hRhoMem γ) (y := y) m).1
  obtain ⟨V, hV⟩ : ∃ V : _ → _ → Fin r → ℂ, V = fun y q i => certificateBoxes D ((ρ q)⁻¹ : D.level2 M) k (u · i) y := ⟨_, rfl⟩
  have hVEq : ∀ y q, V y q = (D.idx5 (domainActionMatrix D ((ρ q)⁻¹ : D.level2 M)) y ^ k)⁻¹ • u (act2 ((ρ q)⁻¹ : D.level2 M) y) := fun y q =>
    hV ▸ funext fun i => div_eq_inv_mul _ _
  have hVNe : ∀ y ∈ D.X, ∀ q, V y q ≠ 0 := fun y m q => hVEq y q ▸ smul_ne_zero (inv_ne_zero (J _ y m k)) (u0 _ (arithmeticAction_mem_of_terms (hRhoMem _) m))
  have hVEquiv : ∀ γ : D.level2 M, ∀ y ∈ D.X, ∀ q, V (act2 γ y) q = D.idx5 (domainActionMatrix D γ) y ^ k • V y (γ⁻¹ • q) := fun γ y m q => funext fun i => by
    have h : (ρ (γ⁻¹ • q))⁻¹ * (γ⁻¹ * ρ q) ∈ Γ.subgroupOf (D.level2 M) := QuotientGroup.eq.1 (by
      rw [r2, ← smul_eq_mul, ← MulAction.Quotient.smul_coe, r2])
    have := (slash_eq_self_of_mem cn L.1 (hLSpec i) h (arithmeticAction_mem_of_terms (hRhoMem ((ρ q)⁻¹ * γ)) m)).symm.trans (certificateBoxes_arithmeticAction cn _ (hPlacement.1 ((ρ q)⁻¹ * γ).2) m)
    rw [hV]
    refine (certificateBoxes_arithmeticAction cn _ (hPlacement.1 γ.2) m).trans (congrArg _ ((div_eq_iff (J ((ρ q)⁻¹ * γ) y m k)).2 (this.trans ((mul_comm _ _).trans ?_))))
    congr 2
    simp [mul_assoc]
  let e := (Fintype.equivFin (Fin r → Fin (Fintype.card (D.level2 M ⧸ Γ.subgroupOf (D.level2 M)) + 1))).symm
  have z0 : ∀ y ∈ D.X, selectCoordinateBlock (V y) ∘ e ≠ 0 := fun y m a => product_coeff_ne_zero_of_forall_ne_zero (hVNe y m) (funext (e.surjective.forall.2 (congrFun a)))
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) k 1 := ⟨le_of_add_le_left sz⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) r 1 := ⟨le_of_add_le_right sz⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) _ 1 := ⟨hIndexLe⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) (F B) 1 := ⟨le_rfl⟩
  have : levelPowerOperator (scaleOfGrowthBound g sd.1) D.n 0 := ⟨sd.2.1.1⟩
  refine ⟨k * Fintype.card (D.level2 M ⧸ Γ.subgroupOf (D.level2 M)), _, fun y => selectCoordinateBlock (V y) ∘ e, ⟨v.1, v.2.1, Nat.mul_pos huSpec5.1 Fintype.card_pos,
    fun a => ⟨?_, fun γ m y x => ?_⟩, z0, fun j f hf => ?_,
    fun x m x' m' ⟨t, t0, p⟩ => ?_⟩, le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) _ 4, le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) _ 4, fun B' b y c => ?_⟩
  · exact mem_polynomialGrowth_of_eqOn ((relMatrix D).prod_mem (t := Finset.univ) fun q _ => (relMatrix D).sum_mem (t := Finset.univ) fun i _ => (relMatrix D).smul_mem
      (((hEntrywiseAnalytic D).2.2 _ k _ (hRhoMem (ρ q)⁻¹)).1 (mem_coefficientSpace_iff2.1 (hLSpec i)).1) ((e a i : ℕ) : ℂ)) fun y _ => by simp [selectCoordinateBlock, hV, dotProduct]
  · simp only [Function.comp, selectCoordinateBlock, hVEquiv ⟨γ, m⟩ y x, dotProduct_smul, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, ← pow_mul]
    exact congrArg _ (Equiv.prod_comp (MulAction.toPerm (⟨γ, m⟩⁻¹ : D.level2 M)) fun q => (fun i => ((e a i : ℕ) : ℂ)) ⬝ᵥ V y q)
  · obtain ⟨C, hC⟩ := hU0Ne _ _ _ f hPlacement (mem_coefficientSpace_iff2.2 (mul_assoc k _ j ▸ hf))
    obtain ⟨c, c0, hc⟩ := exists_norm_prod_lower_bound (D.level2 M ⧸ Γ.subgroupOf (D.level2 M)) (Fin r)
    refine ⟨|C| / c ^ j, fun y m => ?_⟩
    obtain ⟨q, -, a⟩ := Finset.exists_min_image Finset.univ (fun q => ‖V y q‖) Finset.univ_nonempty
    have h1 := hC _ (arithmeticAction_mem_of_terms (hRhoMem (ρ q)⁻¹) m)
    rw [show f _ = D.idx5 (domainActionMatrix D _) y ^ _ * f y from hf.2 _ ((ρ q)⁻¹).2 y m, ← (eq_inv_smul_iff₀ (J _ y m k)).1 (hVEq y q), norm_smul, mul_pow, norm_mul,
      ← norm_pow, ← pow_mul, mul_assoc k, mul_left_comm C] at h1
    rw [div_mul_eq_mul_div, mul_div_assoc, ← div_pow, e.surjective.pi_norm_comp]
    refine (le_of_mul_le_mul_left h1 (norm_pos_iff.2 (J _ y m _))).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
    rw [pow_mul]
    refine pow_le_pow_left₀ (by positivity) (le_trans ?_ ((le_div_iff₀' c0).2 (hc _ (hVNe y m)))) j
    exact (Finset.prod_const _).ge.trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) a)
  · obtain ⟨q, c, a⟩ := exists_proportional_factor (v := V x) (v' := V x') (e.surjective.forall.2 (congrFun p)) t0 default
    have c0 := left_ne_zero_of_smul (a.symm.trans_ne (hVNe x m q))
    rw [hVEq, hVEq, smul_smul, ← inv_smul_eq_iff₀ (mul_ne_zero c0 (inv_ne_zero (J _ x' m' k))), smul_smul] at a
    obtain ⟨δ, d1, d2⟩ := g2 _ (arithmeticAction_mem_of_terms (hRhoMem (ρ q)⁻¹) m) _ (arithmeticAction_mem_of_terms (hRhoMem (ρ default)⁻¹) m')
      ⟨_, mul_ne_zero (inv_ne_zero (mul_ne_zero c0 (inv_ne_zero (J _ x' m' k)))) (inv_ne_zero (J _ x m k)), a.symm⟩
    refine ⟨_, mul_mem (ρ default).2 (mul_mem (l d1) ((ρ q)⁻¹).2), ?_⟩
    rw [EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, EntrywiseAnalyticAt.P.arithmeticAction_mul_apply, ← d2, ← EntrywiseAnalyticAt.P.arithmeticAction_mul_apply]
    simp [EntrywiseAnalyticAt.P.arithmeticAction_one_apply]
  · have hBLe : ∀ j, B ≤ F^[j] B' := fun j => le_trans b (ground_iterate_mono_index g j.zero_le B')
    have a1 : A 1 (F^[5] B') ≤ F^[6] B' := (ack_iterate_mono_index2 (by omega) _).trans ((g.le _).trans (Function.iterate_succ_apply' F 5 B').ge)
    choose t t0 t1 using fun q => (va _ (hBLe 6) _ ((isAlgebraic_of_galois_equivariant D M _ _ y (le_trans sd.1 (hBLe 5)) (sd.2.1.1.trans (hBLe 5)) ((ρ q)⁻¹).2 (fun i j =>
      (cellAssignment_mono (r1 q) ((le_affineLineGrading_of_le (scaleOfGrowthBound g sd.1) _ 5).trans (ground_iterate_monotone g 5 b)) i j).2) (c.mono (ground_iterate_mono_index g (Nat.zero_le 5) B'))).mono a1)).2
    refine ⟨z0 y c.1.1, ∏ q, t q * D.idx5 (domainActionMatrix D ((ρ q)⁻¹ : D.level2 M)) y ^ k, Finset.prod_ne_zero_iff.2 fun q _ =>
      mul_ne_zero (t0 q) (J _ y c.1.1 k), fun a => ?_⟩
    convert weight_mono4 (bounded_selectCoordinateBlock (v := fun q => t q • u (act2 ((ρ q)⁻¹ : D.level2 M) y)) (le_trans sd.1 ((hBLe 6).trans (le_apply_of_ground_relation g _)))
      (hIndexLe.trans (g.mono (hBLe 6))) ((Fintype.card_fin r).le.trans ((le_of_add_le_right sz).trans (g.mono (hBLe 6)))) (fun p => t1 p.1 p.2.1) (e a))
      ((g.le _).trans ((Function.iterate_add_apply F 2 6 B').ge.trans (ground_iterate_mono_index g (show 2 + 6 ≤ 9 by omega) B'))) using 1
    simp only [Function.comp, selectCoordinateBlock, hVEq, ← Finset.prod_mul_distrib, dotProduct_smul, smul_eq_mul]
    exact Finset.prod_congr rfl fun q _ => by rw [mul_assoc, mul_inv_cancel_left₀ (J _ y c.1.1 k)]

end PureShimuraBounds2.ThetaCoordinateBounds.HomogeneousCoordinateAlgebra
