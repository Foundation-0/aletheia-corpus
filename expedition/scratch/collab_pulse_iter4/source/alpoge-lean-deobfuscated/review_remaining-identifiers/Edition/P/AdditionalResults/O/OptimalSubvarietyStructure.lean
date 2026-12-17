/- Reading edition
Proves maximality, orbit and dimension lemmas for subvarieties, homogeneous polynomial
dehomogenization facts, finite generation of ratios, and assembles these into uniform and
two-variety bounds for optimal subvarieties.
-/

import P.AdditionalResults.A.AtypicalIntersectionStatements
import P.AdditionalResults.U.UniformBoundsFromCountingAndProjection
import P.AdditionalResults.T.TowerAndAckermannComparisons

set_option autoImplicit false
noncomputable section
namespace GrowthBounds.Y
open Siegel2 Matrix MvPolynomial Polynomial5
variable {g : ℕ} {𝓕 : Set (CoordinateFamily g → ℂ)} {Γ : Subgroup (SubFamily g)} {S V W W' : Set (CoordinateFamily g)}

theorem sub2 (h : Closed2 𝓕 W) : W ⊆ siegelProof g := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ h => h.1

theorem bddAbove_chains (h : FinitenessConditions 𝓕 Γ) (W) : BddAbove (chains2 𝓕 W) :=
  h.2.2.1.bddAbove.mono (by rintro _ ⟨c, h1, h2⟩; exact ⟨c, h1, fun i => ⟨(h2 i).1, sub2 (h2 i).1.1⟩⟩)

theorem ring_krull_dim_le_of_trdeg_le (h : FinitenessConditions 𝓕 Γ) (s : W ⊆ W') : dim 𝓕 W ≤ dim 𝓕 W' :=
  csSup_le_csSup' (bddAbove_chains h _) fun _ ⟨c, h1, h2⟩ => ⟨c, h1, fun i => ⟨(h2 i).1, (h2 i).2.trans s⟩⟩

theorem dim_lt_of_ssubset (h : FinitenessConditions 𝓕 Γ) (a : Subvariety2 𝓕 W) (b : Subvariety2 𝓕 W') (s : W ⊂ W') :
    dim 𝓕 W < dim 𝓕 W' := by
  obtain ⟨c, h1, h2⟩ := Nat.sSup_mem (s := chains2 𝓕 W)
    ⟨0, fun _ => W, Subsingleton.strictMono (α := Fin 1) _, fun _ => ⟨a, subset_rfl⟩⟩ (bddAbove_chains h W)
  unfold dim
  generalize sSup (chains2 𝓕 W) = n at c h1 h2
  refine le_csSup (bddAbove_chains h W') ⟨Fin.snoc c W', Fin.strictMono_iff_lt_succ.2 fun i => ?_, fun i => ?_⟩
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last]
      exact (h2 _).2.trans_ssubset s
    · rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
      exact h1 Fin.castSucc_lt_succ
  · refine i.lastCases ?_ fun j => ?_
    · rw [Fin.snoc_last]; exact ⟨b, subset_rfl⟩
    · rw [Fin.snoc_castSucc]; exact ⟨(h2 j).1, (h2 j).2.trans s.subset⟩

theorem exists_maximal_superset (h : FinitenessConditions 𝓕 Γ) {P : Set (CoordinateFamily g) → Prop} (hP : ∀ Y, P Y → Subvariety2 𝓕 Y) (a : P W) :
    ∃ W', W ⊆ W' ∧ Maximal P W' := by
  have b : BddAbove (dim 𝓕 '' {Y | P Y ∧ W ⊆ Y}) :=
    ⟨_, Set.forall_mem_image.2 fun Y hY => ring_krull_dim_le_of_trdeg_le h (sub2 (hP Y hY.1).1)⟩
  obtain ⟨Y, h1, h2⟩ := Nat.sSup_mem (Set.Nonempty.image _ (by exact ⟨W, a, subset_rfl⟩)) b
  exact ⟨Y, h1.2, h1.1, fun Y' p s => by_contra fun n => (dim_lt_of_ssubset h (hP _ h1.1) (hP _ p) ⟨s, n⟩).not_ge
    (h2 ▸ le_csSup b ⟨Y', ⟨p, h1.2.trans s⟩, rfl⟩)⟩

theorem action_one3 (τ : CoordinateFamily g) : act2 (1 : MatrixFamily g ℤ) τ = τ := by
  rw [act2, den, Matrix.map_one _ Int.cast_zero Int.cast_one, ← fromBlocks_one, toBlocks_fromBlocks₁₁,
    toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
  simp

theorem orbit_subset_of_closed (h : FinitenessConditions (forms2 Γ) Γ) (c : Closed2 (forms2 Γ) W) {τ} (hτ : τ ∈ W) :
    {τ' | ∃ γ ∈ Γ, τ' = act2 γ.1 τ} ⊆ W := fun τ' h' => by
  obtain ⟨T, t, rfl⟩ := c
  refine ⟨sub2 (h.1 τ hτ.1).1 h', fun f hf => ?_⟩
  obtain ⟨γ, hγ, rfl⟩ := h'
  obtain ⟨k, hk⟩ := t hf
  rw [hk.inv γ hγ τ hτ.1, hτ.2 f hf, mul_zero]

theorem exists_optimal_smaller_dim (h : FinitenessConditions (forms2 Γ) Γ) (hV : Subvariety2 (forms2 Γ) V) (l : IsLeast {S | IsSpecialSet Γ S ∧ V ⊆ S} S) {T τ}
    (t : IsSpecialSet Γ T) (d : dim (forms2 Γ) V + dim (forms2 Γ) T < dim (forms2 Γ) S) (hτ : τ ∈ V ∩ T) :
    ∃ W, Optimal2 (forms2 Γ) Γ V W ∧ τ ∈ W ∧ dim (forms2 Γ) W < dim (forms2 Γ) V := by
  obtain ⟨W, hSubsetW, ⟨a, b, c⟩, hWMaximal⟩ := exists_maximal_superset h (P := fun Y => Subvariety2 (forms2 Γ) Y ∧ Y ⊆ V ∧
    sectionMassDefect (forms2 Γ) Γ Y ≤ dim (forms2 Γ) T) (fun _ p => p.1) ⟨h.1 τ (sub2 hV.1 hτ.1), orbit_subset_of_closed h hV.1 hτ.1, by
      have := Nat.sInf_le (s := {n | ∃ S, IsSpecialSet Γ S ∧ {τ' | ∃ γ ∈ Γ, τ' = act2 γ.1 τ} ⊆ S ∧ dim (forms2 Γ) S = n})
        ⟨T, t, orbit_subset_of_closed h (h.2.1 T t).1 hτ.2, rfl⟩
      simp only [sectionMassDefect]
      omega⟩
  refine ⟨W, ⟨a, b, fun Y y s1 s2 => not_le.1 fun n => s1.2 (hWMaximal ⟨y, s2, n.trans c⟩ s1.1)⟩, hSubsetW ⟨1, Γ.one_mem, (action_one3 τ).symm⟩,
    dim_lt_of_ssubset h a hV ⟨b, fun e => ?_⟩⟩
  obtain rfl := b.antisymm e
  obtain ⟨S', a', b', k⟩ := Nat.sInf_mem (s := {n | ∃ S, IsSpecialSet Γ S ∧ W ⊆ S ∧ dim (forms2 Γ) S = n}) ⟨_, S, l.1.1, l.1.2, rfl⟩
  have := ring_krull_dim_le_of_trdeg_le h (l.2 ⟨a', b'⟩)
  simp only [sectionMassDefect] at c
  omega

theorem eval_smul_homogeneous {ι : Type} {P : MvPolynomial ι ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (c : ℂ) (x : ι → ℂ) :
    eval (fun i => c * x i) P = c ^ k * eval x P := by
  simp only [eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have h : ∑ i ∈ d.support, d i = k := by
    show d.degree = k
    rw [Finsupp.degree_eq_weight_one]; exact hP (mem_support_iff.1 hd)
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, h]
  ring
theorem eval_dehomogenize {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k) {x : Fin (r + 1) → ℂ} (h : x 0 ≠ 0) :
    eval x P = x 0 ^ k * eval (Fin.cons 1 fun i => x i.succ / x 0) P := by
  rw [← eval_smul_homogeneous hP]
  congr 2
  funext i
  refine i.cases (by simp) fun i => ?_
  rw [Fin.cons_succ, mul_div_cancel₀ _ h]
theorem eq_zero_of_dehomogenized_zero {r k : ℕ} {P : MvPolynomial (Fin (r + 1)) ℂ} (hP : P.IsHomogeneous k)
    (h : ∀ x : Fin r → ℂ, eval (Fin.cons 1 x) P = 0) : P = 0 := by
  refine (mul_eq_zero.1 (MvPolynomial.funext (p := X 0 * P) (q := 0) fun x => ?_)).resolve_left (X_ne_zero _)
  by_cases h0 : x 0 = 0
  · simp [h0]
  · rw [map_mul, eval_dehomogenize hP h0, h, mul_zero, mul_zero, map_zero]
theorem ratio_finitely_generated (K : Subfield ℂ) {e : ℕ} {P : MvPolynomial (Fin 2) ℂ} (h0 : P ≠ 0) (hP : CoordDual K e P) {x : Fin 2 → ℂ}
    (hx : x 0 ≠ 0) (h : eval x P = 0) : FinitelyGeneratedOfDegree2.GeneralPosition2 K e {x 1 / x 0} := by
  obtain ⟨⟨k, ke, hk⟩, hc⟩ := hP
  let p : Polynomial K := ∑ m ∈ P.support, Polynomial.monomial (m 1) ⟨P.coeff m, hc m⟩
  have ev : ∀ y : Fin 1 → ℂ, Polynomial.aeval (y 0) p = eval (Fin.cons 1 y) P := fun y => by
    simp only [p, map_sum, Polynomial.aeval_monomial, eval_eq']
    refine Finset.sum_congr rfl fun m _ => congrArg _ (Eq.trans ?_ (Fin.prod_univ_two _).symm)
    exact ((congrArg (· * _) (one_pow _)).trans (one_mul _)).symm
  have p0 : p ≠ 0 := fun e => h0 (eq_zero_of_dehomogenized_zero hk fun y => by rw [← ev, e, map_zero])
  have p1 : Polynomial.aeval (x 1 / x 0) p = 0 := (ev fun i => x i.succ / x 0).trans
    ((mul_eq_zero.1 ((eval_dehomogenize hk hx).symm.trans h)).resolve_left (pow_ne_zero _ hx))
  have hi : IsIntegral K (x 1 / x 0) := IsAlgebraic.isIntegral ⟨p, p0, p1⟩
  refine ⟨_, IntermediateField.adjoin.finiteDimensional hi, ?_, IntermediateField.subset_adjoin _ _⟩
  rw [IntermediateField.adjoin.finrank hi]
  refine (Polynomial.natDegree_le_of_dvd (minpoly.dvd K _ p1) p0).trans (Polynomial.natDegree_sum_le_of_forall_le _ _
    fun m hm => (Polynomial.natDegree_monomial_le _).trans ?_)
  exact ((Finsupp.le_degree 1 m).trans (le_totalDegree hm)).trans (hk.totalDegree_le.trans ke)
theorem image_finitely_generated_pow (K : Subfield ℂ) {ι : Type} (s : Finset ι) (x : ι → ℂ) {n : ℕ} (h : ∀ i, FinitelyGeneratedOfDegree2.GeneralPosition2 K n {x i}) :
    FinitelyGeneratedOfDegree2.GeneralPosition2 K (n ^ s.card) (x '' s) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨⊥, inferInstance, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨L, _, l1, hFinrank11⟩ := ih
    obtain ⟨L', _, hContains6, hFieldProp⟩ := h a
    refine ⟨L ⊔ L', inferInstance, (IntermediateField.finrank_sup_le L L').trans ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha, pow_succ]; exact Nat.mul_le_mul l1 hContains6
    · rw [Finset.coe_insert, Set.image_insert_eq]
      exact Set.insert_subset ((le_sup_right : L' ≤ _) (hFieldProp rfl)) fun y hy => (le_sup_left : L ≤ _) (hFinrank11 hy)
theorem rename_coeff_mem (K : Subfield ℂ) {ι ι' : Type} (f : ι → ι') {P : MvPolynomial ι ℂ} (h : ∀ m, P.coeff m ∈ K) (m) :
    (rename f P).coeff m ∈ K := by
  classical
  rw [P.as_sum, map_sum, coeff_sum]
  refine sum_mem fun d _ => ?_
  rw [rename_monomial, coeff_monomial]
  split_ifs
  exacts [h d, zero_mem K]

variable {K : IntermediateField ℚ ℂ} {M : ℕ} {ω ω' : ℝ} {𝒯 : Finset (Finset (LayeredIndex g M))}

theorem finiteOptimalCover_of (h : FinitenessConditions (forms2 Γ) Γ) (f : FewOptimal2 Γ K M ω ω' V) : FiniteOptimalCover Γ K M ω ω' V := by
  have o : {Q | Maximal (fun Y => IsSpecialSet Γ Y ∧ Y ⊆ V) Q} ⊆ {W | Optimal2 (forms2 Γ) Γ V W} := fun Q hQ => by
    refine ⟨h.2.1 Q hQ.1.1, hQ.1.2, fun W w s1 s2 => ?_⟩
    have k1_2 := Nat.sInf_le (s := {n | ∃ S, IsSpecialSet Γ S ∧ Q ⊆ S ∧ dim (forms2 Γ) S = n})
      ⟨Q, hQ.1.1, subset_rfl, rfl⟩
    obtain ⟨S₀, l, -⟩ := h.2.2.2 W w
    obtain ⟨S, a, b, k2⟩ := Nat.sInf_mem (s := {n | ∃ S, IsSpecialSet Γ S ∧ W ⊆ S ∧ dim (forms2 Γ) S = n})
      ⟨_, S₀, l.1, l.2, rfl⟩
    have := dim_lt_of_ssubset h w (h.2.1 S a) ⟨b, fun c => s1.2 (b.trans (hQ.2 ⟨a, c.trans s2⟩ (s1.1.trans b)))⟩
    simp only [sectionMassDefect]
    omega
  refine ⟨(f.1.subset o).toFinset, le_trans (Nat.cast_le.2 ?_) f.2.1, fun Q hQ => ?_, fun S a b => ?_⟩
  · rw [← Set.ncard_eq_toFinset_card _ (f.1.subset o)]; exact Set.ncard_le_ncard o f.1
  · have hQ := (Set.Finite.mem_toFinset _).1 hQ
    obtain ⟨d, S, l, c⟩ := f.2.2 Q (o hQ)
    exact ⟨hQ.1.1, hQ.1.2, d, (l.2 ⟨hQ.1.1, subset_rfl⟩).antisymm l.1.2 ▸ c⟩
  · obtain ⟨Q, hSubsetQ, hQMaximal⟩ := exists_maximal_superset h (P := fun Y => IsSpecialSet Γ Y ∧ Y ⊆ V) (fun Y p => h.2.1 Y p.1) ⟨a, b⟩
    exact ⟨Q, (Set.Finite.mem_toFinset _).2 hQMaximal, hSubsetQ⟩

theorem few_optimal_variant (h : FinitenessConditions (forms2 Γ) Γ) (hn : ∀ τ ∈ siegelProof g, thetaConstantAtLevel M τ ≠ 0) (f : FewOptimal2 Γ K M ω ω' V) :
    CurveOrbitFiniteness Γ K M ω ω' V := fun hV d S l => by
  classical
  choose! p hp using fun (W : Set (CoordinateFamily g)) (hW : Optimal2 (forms2 Γ) Γ V W) => hW.1.2.1
  refine ⟨f.1.toFinset.image p, le_trans (Nat.cast_le.2 (Finset.card_image_le.trans
    (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1, Finset.forall_mem_image.2 fun W hW =>
      (f.1.mem_toFinset.1 hW).2.1 (hp W (f.1.mem_toFinset.1 hW)), fun T t s d' τ hτ => ?_⟩
  obtain ⟨W, o, m, w⟩ := exists_optimal_smaller_dim h hV l t (by omega) hτ
  have e : ∀ x ∈ W, W ⊆ {τ' | ∃ γ ∈ Γ, τ' = act2 γ.1 x} := fun x hx => by_contra fun n => by
    have := dim_lt_of_ssubset h (h.1 _ (sub2 o.1.1 hx)) o.1 ⟨orbit_subset_of_closed h o.1.1 hx, n⟩
    omega
  obtain ⟨hDimProp, T₀, l₀, c⟩ := f.2.2 W o
  rw [show dim (forms2 Γ) W = 0 by omega] at hDimProp
  refine ⟨⟨p W, Finset.mem_image_of_mem p ((Set.Finite.mem_toFinset _).2 o), e _ (hp W o) m⟩, ?_, T₀,
    ⟨⟨l₀.1.1, l₀.1.2 m⟩, fun T' t' => l₀.2 ⟨t'.1, (e τ m).trans (orbit_subset_of_closed h (h.2.1 T' t'.1).1 t'.2)⟩⟩, c⟩
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hn τ (sub2 hV.1 hτ.1))
  obtain ⟨L, l1, hFinrank11, hContains6⟩ := image_finitely_generated_pow K.toSubfield Finset.univ (valueRatio M c₀ τ) (n := ⌊ω⌋₊) fun i => by
    obtain ⟨k, P, k1_2, k2, hLower8, hPowEq19⟩ := hDimProp ![c₀, i]
    obtain ⟨L, a, b, c⟩ := ratio_finitely_generated K.toSubfield k2 hLower8 (x := thetaConstantAtLevel M τ ∘ ![c₀, i]) h0 (hPowEq19 τ m)
    exact ⟨L, a, b.trans (Nat.le_floor k1_2), c⟩
  refine ⟨L, l1, by simpa [two_mul] using hFinrank11, fun c₁ c => ?_⟩
  have := div_mem (hContains6 ⟨c, Finset.mem_univ c, rfl⟩) (hContains6 ⟨c₁, Finset.mem_univ c₁, rfl⟩)
  rwa [valueRatio, valueRatio, div_div_div_cancel_right₀ h0] at this

theorem exists_independent_coordinates (f : IsTrivialOn) (hl : GradingRep g M 𝒯) (hG : NormalizedThetaGaloisAtLevel g M) (hΓ : Over Γ M) (hV : Subvariety2 (forms2 Γ) V) :
    ∃ c : Fin (dim (forms2 Γ) V + 1) → LayeredIndex g M, ∀ (k : ℕ) (P : MvPolynomial (Fin (dim (forms2 Γ) V + 1)) ℂ), P.IsHomogeneous k →
      (∀ τ ∈ V, eval (thetaConstantAtLevel M τ ∘ c) P = 0) → P = 0 := by
  have hInput := f.bounded8 g M 𝒯 hl
  obtain ⟨hno, hAux⟩ := f.hFieldInput _ _ _ _ _ hInput
  obtain ⟨-, -, hidx, -, hTransform, hinv, -, -⟩ := f.hSecondAux2 g M 𝒯 hl
  obtain ⟨τ₀, h₀⟩ := hV.2.1
  obtain ⟨W, o, m, d⟩ := (FixedField.exists_optimal_lift_of_saturated (a := fun (γ : SubFamily g) τ => act2 γ.1 τ) (W' := V) (f.dimEq2 g M 𝒯 hl Γ hΓ) f.hNSucc hno
    (fun τ hτ => ⟨arithmetic_action_one3 f.hLTwo τ, fun γ _ => ⟨arithmeticAction_mem_of_terms f.hLTwo γ hτ, fun δ _ => arithmetic_action_mul3 f.hLTwo δ γ hτ⟩⟩)
    (fun W hW => ⟨translates_finite f.hLTwo hidx hinv Γ hW, fun γ _ => hTransform γ W hW⟩)
    (fun S hS γ _ => (f.reduction_spec g M 𝒯 hl).2.1 S hS γ) (special_iff_exists_level_special f.hLTwo hl hΓ)
    (f.hDyadicTheta _ _ _ _ _ _ _ _ _ hInput (f.hSiegelLift g M 𝒯 hl hG)).1 hV.1 ⟨hV, subset_rfl, fun _ _ a b => (a.2 b).elim⟩).2 τ₀ h₀
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (hInput.ne τ₀ (sub2 hV.1 h₀))
  obtain ⟨j, hj⟩ := ((f.hAdjointPairs _ _ (((f.hAnticommutators _ _ _ _ _ hInput).2 c₀).1 W o.1 ⟨τ₀, m, h0⟩).1).1 (dim (forms2 Γ) V)).1
    (d.symm.trans (hAux W c₀ o.1 ⟨τ₀, m, h0⟩)).le
  refine ⟨Fin.cons c₀ j, fun k P hP h => eq_zero_of_dehomogenized_zero hP fun x => ?_⟩
  have ev : ∀ y : Fin (dim (forms2 Γ) V) → ℂ, aeval y (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 y) P := fun y => by
    rw [aeval_bind₁]
    refine congrArg (fun z => eval z P) (funext fun i => ?_)
    exact i.cases (by simp) fun i => by simp
  rw [← ev, hj (bind₁ (Fin.cons 1 X) P) ?_, map_zero]
  rintro _ ⟨τ, ⟨t1, t2⟩, rfl⟩
  rw [aeval_rename, ev]
  exact (mul_eq_zero.1 ((eval_dehomogenize hP (x := thetaConstantAtLevel M τ ∘ Fin.cons c₀ j) t2).symm.trans (h τ (o.2.1 t1)))).resolve_left
    (pow_ne_zero _ t2)

theorem optimal_bound_of_few_optimal (x : IsTrivialOn) (hl : GradingRep g M 𝒯) (hG : NormalizedThetaGaloisAtLevel g M) (hΓ : Over Γ M) (h : FinitenessConditions (forms2 Γ) Γ)
    (f : FewOptimal2 Γ K M ω ω' V) : AuxiliaryPolynomialExists3 Γ K M ω V := fun hV S l => by
  classical
  obtain ⟨c, hc⟩ := exists_independent_coordinates x hl hG hΓ hV
  let s := f.1.toFinset.filter fun W => dim (forms2 Γ) W < dim (forms2 Γ) V
  have key : ∀ W ∈ s, ∃ (k : ℕ) (P : MvPolynomial (Fin (dim (forms2 Γ) V + 1)) ℂ), (k : ℝ) ≤ ω ∧ P ≠ 0 ∧ P.IsHomogeneous k ∧
      (∀ m, P.coeff m ∈ K.toSubfield) ∧ ∀ τ ∈ W, eval (thetaConstantAtLevel M τ ∘ c) P = 0 := fun W hW => by
    obtain ⟨a, b⟩ := Finset.mem_filter.1 hW
    have le : dim (forms2 Γ) W + 2 ≤ dim (forms2 Γ) V + 1 := by omega
    obtain ⟨e, P, k1_2, k2, ⟨⟨k, hLower8, hPowEq19⟩, hMulLe⟩, hPFinal⟩ := (f.2.2 W (f.1.mem_toFinset.1 a)).1 (c ∘ Fin.castLE le)
    exact ⟨k, rename (Fin.castLE le) P, (Nat.cast_le.2 hLower8).trans k1_2, fun e => k2 (rename_injective _ (Fin.castLE_injective le)
      (e.trans (map_zero _).symm)), hPowEq19.rename_isHomogeneous, rename_coeff_mem K.toSubfield _ hMulLe, fun τ hτ => by
        rw [eval_rename]; exact hPFinal τ hτ⟩
  choose! k P p1 p2 hStep16 hSucc hAux12 using key
  have hom := IsHomogeneous.prod s P k hStep16
  refine ⟨∑ W ∈ s, k W, rename c (∏ W ∈ s, P W), ?_, ⟨⟨_, le_rfl, hom.rename_isHomogeneous⟩,
    rename_coeff_mem K.toSubfield _ (PrimeFiltrationFamily.coeff_prod_mem (K := K.toSubfield) s P hSucc)⟩, ?_, fun T t _ d τ hτ => ?_⟩
  · have a : (s.card : ℝ) ≤ ω := le_trans (Nat.cast_le.2 ((Finset.card_filter_le _ _).trans
      (Set.ncard_eq_toFinset_card _ f.1).ge)) f.2.1
    rw [Nat.cast_sum, sq]
    refine (Finset.sum_le_card_nsmul _ _ _ p1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right a ((Nat.cast_nonneg _).trans a)
  · by_contra! n
    exact Finset.prod_ne_zero_iff.2 p2 (hc _ _ hom fun τ hτ => by rw [← eval_rename]; exact n τ hτ)
  · obtain ⟨W, o, m, w⟩ := exists_optimal_smaller_dim h hV l t d hτ
    have hW : W ∈ s := Finset.mem_filter.2 ⟨f.1.mem_toFinset.2 o, w⟩
    rw [eval_rename, map_prod]
    exact Finset.prod_eq_zero hW (hAux12 W hW τ m)

theorem coordinate_bounds_upgrade (x : IsTrivialOn) (zp : ZilberPink2) (hl : GradingRep g M 𝒯) (hG : NormalizedThetaGaloisAtLevel g M) {C κ} (b : UniformCoordinateBounds g M C κ) : UniformZilberPinkBounds g M C κ := by
  rintro Γ hΓ V hV δ D e K he hK hc _ _ rfl rfl
  have h := (zp g Γ ⟨M, hl.1, hΓ⟩).1
  have f := (b Γ hΓ V hV).2 δ D e K he hK hc
  exact ⟨finiteOptimalCover_of h f, optimal_bound_of_few_optimal x hl hG hΓ h f, few_optimal_variant h (x.bounded8 g M 𝒯 hl).ne f⟩

theorem uniform_of_explicit_tower_bounds (x : IsTrivialOn) (zp : ZilberPink2) (hG : NormalizedThetaGaloisExistence) (u : GrowthBounds.Uniform3) : Uniform3 := fun g => by
  obtain ⟨M₀, h₀, h⟩ := ((x.equicontinuity g).conj2 (hG g)).conj2 (u g)
  refine ⟨M₀, h₀, fun M hM hd => ?_⟩
  obtain ⟨⟨⟨𝒯, l⟩, ga⟩, C, κ, b⟩ := h M hM hd
  exact ⟨C, κ, coordinate_bounds_upgrade x zp l ga b⟩
theorem combine_explicit_coordinate_bounds (x : IsTrivialOn) (zp : ZilberPink2) (good : unipotentGrowth) (e : GrowthBounds.CombinedExplicitBoundsForm) : CombinedExplicitBoundsForm := fun g M hM hd =>
  coordinate_bounds_upgrade x zp (good g M hM hd).grading_rep (good g M hM hd).is_galois_of_algebraic_alg_closed (e g M hM hd)

theorem two_variety_result_of_hypotheses (x : IsTrivialOn) (hq : ∀ g M, 0 < M → ∀ T, T ∈ admissibleFamilies g M ↔ uniformHeightOrSubspace.IsCharacteristicCover T) (good : unipotentGrowth) (hTheta26 : ExplicitProjectionEntryBound) (exists_scheme_bound_of_orthogonality : KernelAndDescentFromGrowthBounds)
    (eqn : ThetaRatioEquationsFromGrowthBounds) (ht : algebraicRelationHeightBound) (hcLe2 : torsionLevelFromDescentBounds) : MinimalSpecialSetComplexityBound := by
  intro g M hM hd Γ hΓ d τ hτ hTauAux
  have hGoodAtM := good g M hM hd
  generalize hb : E 20 M = b at hGoodAtM
  have hGoodComponent := hGoodAtM.hundred_le_lam
  obtain ⟨e1, e2⟩ := exists_scheme_bound_of_orthogonality g M b hGoodAtM
  have lv : uniformHeightOrSubspace.logT g M := ⟨dvd_trans ⟨4, rfl⟩ hGoodAtM.dvd, ⟨_, hGoodAtM.grading_rep, hq g M hM⟩, hGoodAtM.is_galois_of_algebraic_alg_closed, _, e1⟩
  have h := ht g M _ lv ⟨hGoodAtM.mono (le_E 30 b), e1, (eqn g M b hGoodAtM lv).mono (up le_rfl)⟩
  rw [E_comp] at h
  have c := hcLe2 g M _ (hGoodComponent.E _) (le_E_of_le _ hGoodAtM.le_bound) hM (le_E_of_le _ hGoodAtM.le.1) (e1.mono (up le_rfl)) (e2.mono (up le_rfl)) h
  rw [E_comp] at c
  have hNValuePos : (0 : ℝ) < N.reduce2 g := by exact_mod_cast N.siegelConstant_pos g
  have hEstimate : projectionEntryBound g (1 / N.reduce2 g) (E (3 + (40 + 30)) b) := (hTheta26 g _ b hGoodComponent hGoodAtM.le_bound (one_div_pos.2 hNValuePos)
    (by rw [one_div, inv_inv]; exact_mod_cast hGoodAtM.red.2.2)).mono (real_le_E_of_le_E le_rfl)
  have k : 2 * E (3 + (40 + 30)) b + 3 ≤ ackermannBound2 M := by
    refine le_trans (le_E_succ_of_Le hGoodComponent (Le.add (Le.mul Le.discriminant_estimates_le_bound (Le.pairSub le_rfl)) Le.discriminant_estimates_le_bound)) ?_
    rw [← hb, E_comp]
    exact (iterate_le_ack_five (lt_ack_right 5 M).le _).trans (ack_le_ack le_rfl (by norm_num))
  clear h e1 e2 hb
  generalize E (3 + (40 + 30)) b = B at c hEstimate k
  generalize ackermannBound2 M = κ at k
  obtain ⟨𝔥, n, h1, h2, h3, h4⟩ := c d τ hτ hTauAux
  obtain ⟨-, t1, t2⟩ := x.reduction_spec g M _ hGoodAtM.grading_rep
  obtain ⟨l, -, hlProp⟩ := t2 τ hτ
  have d1 : 1 ≤ d := by
    obtain ⟨L, _, hFinrankLe, -⟩ := hTauAux
    exact Module.finrank_pos.trans_le hFinrankLe
  refine ⟨orbitSet Γ (pointSpecialClosure M τ), ⟨⟨(special_iff_exists_level_special x.hLTwo hGoodAtM.grading_rep hΓ _).2 ⟨_, l.1.1, rfl⟩, 1, Γ.one_mem, τ, l.1.2, (action_one3 τ).symm⟩,
    fun S' hS' => ?_⟩, complexity_bound_of_orbit_count x hGoodAtM.grading_rep hΓ (fun τ hτ => (hGoodAtM.red.1 τ hτ).imp fun _ => hGoodAtM.red.2.1 _) hEstimate
      ((hlProp n).2 ⟨𝔥, h1, h2, h3⟩) ?_⟩
  · obtain ⟨S₀, s0, rfl⟩ := (special_iff_exists_level_special x.hLTwo hGoodAtM.grading_rep hΓ _).1 hS'.1
    obtain ⟨γ, hγ, τ₀, m, e⟩ := hS'.2
    rintro _ ⟨δ, hδ, y, hy, rfl⟩
    obtain ⟨z, hz, rfl⟩ := l.2 ⟨t1 S₀ s0 γ, τ₀, m, e.symm⟩ hy
    refine ⟨δ * γ, mul_mem hδ hγ, z, hz, (arithmetic_action_mul3 x.hLTwo δ γ ?_).symm⟩
    obtain ⟨_, -, rfl⟩ := s0
    obtain ⟨ε, -, z', hz', rfl⟩ := hz
    exact arithmeticAction_mem_of_terms x.hLTwo ε hz'.1
  · have : B * n ^ 2 ≤ (κ * d) ^ κ :=
      calc B * n ^ 2 ≤ B * (B * d ^ B) ^ 2 := by gcongr
        _ = B ^ 3 * d ^ (2 * B) := by ring
        _ ≤ κ ^ κ * d ^ κ := Nat.mul_le_mul ((Nat.pow_le_pow_left (by omega) 3).trans
          (Nat.pow_le_pow_right (by omega) (by omega))) (Nat.pow_le_pow_right d1 (by omega))
        _ = _ := (mul_pow _ _ _).symm
    exact_mod_cast this

end GrowthBounds.Y
