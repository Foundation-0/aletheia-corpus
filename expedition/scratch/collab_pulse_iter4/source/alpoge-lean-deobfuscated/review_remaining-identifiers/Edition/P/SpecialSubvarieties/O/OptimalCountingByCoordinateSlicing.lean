/- Reading edition
Combines finite union estimates, logarithmic inequalities, and height bounds for adjoining
integer parameters to derive optimal subvariety bounds from pointwise estimates.
-/

import P.SpecialSubvarieties.B.BoundedExceptionalCoordinateSlices
import P.AdditionalResults.P.PolynomialGrowthPredicate

set_option autoImplicit false
noncomputable section
namespace ZilberPink3.A
open Siegel2 MvPolynomial GrowthBounds GrowthBounds.U.IterationCountBound
open MixedShimura2.Special2 (ht coordinateRatio)

theorem ncard_biUnion_le_card_mul {α β : Type} {s : Set α} (hs : s.Finite) (f : α → Set β) {b : ℕ} (h : ∀ a ∈ s, (f a).ncard ≤ b) :
    (⋃ a ∈ s, f a).ncard ≤ s.ncard * b := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simp
  | insert ha hs ih =>
    rw [Set.biUnion_insert, Set.ncard_insert_of_notMem ha hs, add_mul, one_mul, add_comm]
    exact (Set.ncard_union_le _ _).trans (add_le_add (h _ (.inl rfl)) (ih fun a m => h a (.inr m)))

theorem solve {Z x : ℝ} {a m β : ℕ} (hDataZ : 2 ≤ Z) (hm : 0 < m) (h : Z ^ (2 * m * (4 * a * m + β + 1)) < x) :
    (Z + a * Real.log (x + β)) ^ m < x := by
  have x1 : 1 ≤ x := (one_le_pow₀ (by linarith)).trans h.le
  obtain ⟨r, hRNonneg, rfl⟩ : ∃ r : ℝ, 0 ≤ r ∧ r ^ (2 * m) = x :=
    ⟨x ^ (((2 * m : ℕ) : ℝ)⁻¹), by positivity, Real.rpow_inv_natCast_pow (by linarith) (by omega)⟩
  rw [mul_comm, pow_mul] at h
  have h1 := lt_of_pow_lt_pow_left₀ _ hRNonneg h
  have h2 : ((4 * a * m + β : ℕ) : ℝ) + 1 ≤ Z ^ (4 * a * m + β) :=
    le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two hDataZ _)
  push_cast at h2
  have p1 : (0 : ℝ) ≤ 4 * a * m := by positivity
  have p2 : (0 : ℝ) ≤ β := by positivity
  have h3 : Z + 4 * a * m + β < r := by rw [pow_succ] at h1; nlinarith
  have h4 : r ≤ r ^ (2 * m) := le_self_pow₀ (by linarith) (by omega)
  have h5 : Real.log (r ^ (2 * m) + β) ≤ (2 * m : ℕ) * (2 * r) := by
    refine (Real.log_le_log (by linarith) (y := (2 * r) ^ (2 * m)) ?_).trans ?_
    · have : (2 : ℝ) ≤ 2 ^ (2 * m) := le_self_pow₀ one_le_two (by omega)
      rw [mul_pow]; nlinarith
    · rw [Real.log_pow]; gcongr; exact Real.log_le_self (by linarith)
  rw [pow_mul] at h5 x1 ⊢
  have := Real.log_nonneg (show 1 ≤ (r ^ 2) ^ m + β by linarith)
  refine pow_lt_pow_left₀ ?_ (by positivity) hm.ne'
  have hMulLe := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg a)
  push_cast at hMulLe
  nlinarith

theorem RelationInput.scaled_adjoint_product_nonneg {ι : Type} [Fintype ι] {a : ι → ℂ} {d : ℕ} {H : ℝ} (h : RelationInput a d H) : (2 : ℝ) ≤ d + H + 2 := by
  obtain ⟨k, _, y, -, -, h⟩ := h
  have : 0 ≤ ht y := div_nonneg (Finset.sum_nonneg fun i _ => Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) d]
theorem RelationInput.cons_nat_cast {μ : ℕ} {a : Fin μ → ℂ} {d : ℕ} {H : ℝ} (h : RelationInput a d H) (t : ℕ) :
    RelationInput (Fin.cons (t : ℂ) a : Fin (μ + 1) → ℂ) d (H + Real.log t) := by
  obtain ⟨k, _, y, h1, h2, h3⟩ := h
  refine ⟨k, ‹_›, Fin.cons t y, h1, fun i => by refine Fin.cases (by simp) h2 i, ?_⟩
  have := Height.logHeight₁_sum_le (Finset.range t) fun _ => (1 : k)
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, Height.logHeight₁_one, mul_zero, add_zero,
    NumberField.totalWeight_eq_finrank] at this
  rw [ht, Fin.sum_univ_succ, add_div, add_comm]
  exact add_le_add h3 (div_le_of_le_mul₀ (Nat.cast_nonneg _) (Real.log_natCast_nonneg t) (this.trans_eq (mul_comm _ _)))

variable {A κ : Type} [Fintype κ] {Y : Set A} {θ : A → κ → ℂ} {𝒯 : Finset (Finset κ)}
theorem degree_bound_of_rank_presentation {μ : Type} [Fintype μ] {R : ℕ} {𝒢 : Set (MvPolynomial (μ ⊕ κ) ℤ)} (h : RankPresentation R 𝒢) (K : Subfield ℂ) (a : μ → K) :
    IsCutOutByHomogeneousEquations Y θ K R (StepFiber Y θ 𝒢 fun i => (a i : ℂ)) := by
  let φ : MvPolynomial (μ ⊕ κ) ℤ →ₐ[ℤ] MvPolynomial κ K := aeval (Sum.elim (fun i => C (a i)) X)
  have ev : ∀ (x : κ → ℂ) F, eval x (map (algebraMap K ℂ) (φ F)) = aeval (Sum.elim (fun i => (a i : ℂ)) x) F := fun x F => by
    rw [eval_map, ← aeval_def]
    exact (comp_aeval_apply _ (aeval x : MvPolynomial κ K →ₐ[K] ℂ).toRingHom.toIntAlgHom F).trans
      (congrArg (aeval · F) (_root_.funext fun o => by cases o <;> simp <;> rfl))
  refine ⟨(fun F => map (algebraMap K ℂ) (φ F)) '' 𝒢, Set.forall_mem_image.2 fun F hF => ⟨?_, fun m => by
    rw [coeff_map]; exact Subtype.coe_prop _⟩, by simp only [StepFiber, Set.forall_mem_image, ev]⟩
  obtain ⟨h1, k, h2⟩ := h F hF
  have dg : F.totalDegree ≤ R := (Finset.sup_mono (support_map_of_injective F (RingHom.injective_int (algebraMap ℤ ℂ))).ge).trans
    (ThetaAlgebraicity.total_degree_le_of_growth (P := map (algebraMap ℤ ℂ) F) fun t ρ u v => by rw [eval_map, ← aeval_def]; exact h1 t ρ u v)
  refine ⟨min k R, min_le_right _ _, IsHomogeneous.map ?_ _⟩
  rw [F.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun m hm => ?_
  have e : ∑ i, m (.inr i) = k := by
    rw [← h2 (mem_support_iff.1 hm), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  have l := (le_totalDegree hm).trans dg
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, e] at l
  rw [min_eq_left (by omega), aeval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fintype.prod_sum_type, ← e]
  simp only [Sum.elim_inl, Sum.elim_inr, ← map_pow, ← map_prod, MvPolynomial.algebraMap_apply]
  exact ((IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X_pow i _).C_mul _).C_mul _

set_option maxHeartbeats 1600000 in
theorem all (fx : IsTrivialOn) (ext : FrobeniusProjectiveFiltration.ResiduePowerLifting) : BoundedFormProperty := by
  intro A κ _ Y θ 𝒯 specialSet sp kernelTestBounds ζ R c weightedMonomial hS hR hn hc hY ex mono deg pt
  classical
  obtain ⟨n1, hNSpec, -, hFiber2, hDimSpec⟩ := fx.hNSucc A Y _ (fx.hFieldInput _ _ _ _ _ weightedMonomial).1
  obtain ⟨⟨-, hExistsS⟩, hLift, -⟩ := fx.hDyadicTheta _ _ _ _ _ _ _ _ _ weightedMonomial hS
  have hAlgClosed : IsAlgClosed F.AlgNumbers := (algebraicClosure.isAlgClosure ℚ ℂ).isAlgClosed
  have qc : (F.AlgNumbers : Set ℂ).Countable := Algebraic.countable ℚ ℂ |>.mono fun x h => mem_algebraicClosure_iff.1 h
  have hTop := (hS.sub Y hS.top).2
  have differentiableOn_eval_mvPolynomial : ∀ {W S}, IsLeast {S | specialSet S ∧ W ⊆ S} S → F.sectionMassDefect Y (F.coordForm θ) specialSet W = F.dim Y (F.coordForm θ) S - F.dim Y (F.coordForm θ) W :=
    fun {W S} h => by
      have : IsLeast {n | ∃ S, specialSet S ∧ W ⊆ S ∧ F.dim Y (F.coordForm θ) S = n} (F.dim Y (F.coordForm θ) S) := ⟨⟨S, h.1.1, h.1.2, rfl⟩, by
        rintro _ ⟨T, a, b, rfl⟩; exact hFiber2 _ _ (h.2 ⟨a, b⟩)⟩
      rw [F.sectionMassDefect, this.csInf_eq]
  have derivation_compat_of_discriminant : ∀ {W T}, F.Subvariety2 Y (F.coordForm θ) W → specialSet T → W ⊆ T →
      F.sectionMassDefect Y (F.coordForm θ) specialSet W ≤ F.dim Y (F.coordForm θ) T - F.dim Y (F.coordForm θ) W := fun a b c => by
    obtain ⟨S, h⟩ := hExistsS _ a
    have := hFiber2 _ _ (h.2 ⟨b, c⟩)
    rw [differentiableOn_eval_mvPolynomial h]; omega
  have hMaximal : ∀ (P : Set A → Prop) W, P W → (∀ W, P W → F.Subvariety2 Y (F.coordForm θ) W) → ∃ W', P W' ∧ ∀ W'', P W'' → ¬ W' ⊂ W'' :=
    fun P W h s => by
      have hBddAbove : BddAbove {n | ∃ W, P W ∧ F.dim Y (F.coordForm θ) W = n} := ⟨F.dim Y (F.coordForm θ) Y, by
        rintro _ ⟨W, w, rfl⟩; exact hFiber2 _ _ (by obtain ⟨T, -, e⟩ := (s W w).1; exact fun _ h => (e.le h).1)⟩
      obtain ⟨W', w, e⟩ := Nat.sSup_mem (by exact ⟨_, W, h, rfl⟩) hBddAbove
      exact ⟨W', w, fun W'' a b => ((hDimSpec _ (s _ w)).2 _ (s _ a) b).not_ge (e ▸ le_csSup hBddAbove ⟨_, a, rfl⟩)⟩
  have hLeastSpecialIntersection : ∀ {V W S}, F.Optimal2 Y (F.coordForm θ) specialSet V W → IsLeast {S | specialSet S ∧ W ⊆ S} S → tailComplementSum Y θ (V ∩ S) W := fun h l =>
    ⟨⟨h.1, Set.subset_inter h.2.1 l.1.2⟩, fun W' a b => by_contra fun z => by
      have k1_2 := h.2.2 W' a.1 ⟨b, z⟩ fun _ m => (a.2 m).1
      have k2 := derivation_compat_of_discriminant a.1 l.1.1 fun _ m => (a.2 m).2
      have hDimEq := (hDimSpec _ h.1).2 _ a.1 ⟨b, z⟩
      rw [differentiableOn_eval_mvPolynomial l] at k1_2; omega⟩
  have c0 : 65536 ≤ c := le_trans hR hc
  have hCardBound := thirty_two_sq_le_step_count (Fintype.card κ)
  have hE := effective_bound_of_degree fx weightedMonomial (hS.sub Y hS.top).1 (le_trans (by omega) (Nat.le_self_pow (show c ≠ 0 by omega) (c + 2)))
    ((deg c).2 Y hS.top hY)
  have hLeFive : Le 5 c (levelStepCount (Fintype.card κ)) := by
    have := hn.trans hc
    exact Le.mul (Le.pow .discriminant_estimates_le_bound (Le.mul (Le.add (.pairSub this) .discriminant_estimates_le_bound) (Le.add (.pairSub this) .discriminant_estimates_le_bound)))
      (Le.pow (Le.add (.pairSub this) .discriminant_estimates_le_bound) .discriminant_estimates_le_bound)
  have hDim := fun W => @hShiftPartition A κ _ Y θ 𝒯 fx weightedMonomial W
  have co := fun δ => @maximal_components_count_le A κ _ Y θ 𝒯 fx weightedMonomial _ δ hE
  have sl := fun W => @slice A κ _ Y θ 𝒯 fx ext weightedMonomial hTop W
  obtain ⟨β, hLeNine, hBetaGe, hCAddTwoLe⟩ : ∃ β, Le 9 c β ∧ ((c + 2) ^ c) ^ levelStepCount (Fintype.card κ) + 1 ≤ β ∧ c + 2 ≤ β :=
    ⟨_ + (c + 2), Le.add (Le.add (Le.pow (Le.pow (Le.add (.pairSub le_rfl) .discriminant_estimates_le_bound) (.pairSub le_rfl)) hLeFive.mono) .discriminant_estimates_le_bound)
      (Le.add (.pairSub le_rfl) .discriminant_estimates_le_bound), Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  generalize ((c + 2) ^ c) ^ levelStepCount (Fintype.card κ) = b at co hBetaGe
  generalize levelStepCount (Fintype.card κ) = k at hCardBound hLeFive hDim co sl
  have k1_2 : k ≠ 0 := by rintro rfl; simp at hCardBound
  have hPowGe : ∀ {u}, β ≤ u → β ≤ u ^ k := fun h => h.trans (Nat.le_self_pow k1_2 _)
  have ub : ∀ N, β ≤ (N + β) ^ c ∧ (N + 2) ^ c ≤ (N + β) ^ c := fun N =>
    ⟨(Nat.le_add_left _ _).trans (Nat.le_self_pow (by omega) _), Nat.pow_le_pow_left (by omega) _⟩
  have bounded_normalized_point : ∀ {V}, IsCutOutByHomogeneousEquations Y θ Set.univ R V → ∀ N, let 𝒞 := ⋃ T ∈ {S | specialSet S ∧ kernelTestBounds S N}, {W | tailComplementSum Y θ (V ∩ T) W}
      𝒞.Finite ∧ 𝒞.ncard ≤ (N + β) ^ c * (((N + β) ^ c) ^ k) ^ k ∧
        ∀ W ∈ 𝒞, F.Subvariety2 Y (F.coordForm θ) W ∧ CoordinateRelationDegreeBound θ (F.dim Y (F.coordForm θ) W) ((((N + β) ^ c) ^ k) ^ k) W := fun {V} hV N => by
    have u := ub N
    have := hPowGe u.1
    have h := fun T (h : T ∈ {S | specialSet S ∧ kernelTestBounds S N}) => co _ (by omega) (by omega) (defined_by_inter (degree_bound_mono hV (by omega))
      (hDim T (hS.sub T h.1).1 (by omega) (CoordinateRelationDegreeBound.mono ((deg N).2 T h.1 h.2) u.2)))
    refine ⟨(hS.fin N).biUnion fun T h => (hNSpec _ (n1 _ _ (hV.closure_subset2 subset_rfl) (hS.sub T h.1).1.1)).1,
      (ncard_biUnion_le_card_mul (hS.fin N) _ fun T t => (h T t).1).trans (Nat.mul_le_mul_right _ ((deg N).1.trans u.2)), fun W hW => ?_⟩
    obtain ⟨T, t, w⟩ := Set.mem_iUnion₂.1 hW
    exact ⟨w.1.1, (h T t).2 W w⟩
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = 8 * (c * (k * k * k * k * 4)) + 2 * β + 2 + c := ⟨_, rfl⟩
  have main : ∀ i μ, μ + i ≤ E 1 R → ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ κ) ℤ), RankPresentation R 𝒢 → ∀ a d (H : ℝ), RelationInput a d H →
      Module.finrank ℂ (Submodule.span ℂ (θ '' StepFiber Y θ 𝒢 a)) < i → ∀ W S, F.Optimal2 Y (F.coordForm θ) specialSet (StepFiber Y θ 𝒢 a) W →
      IsLeast {S | specialSet S ∧ W ⊆ S} S → ∃ N : ℕ, (N : ℝ) ≤ (d + H + 2) ^ γ ^ 3 ^ i ∧ kernelTestBounds S N := by
    intro i
    induction i with
    | zero => exact fun _ _ _ _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)
    | succ i ih =>
    intro μ hμ 𝒢 h𝒢 a d H ha hi W S hW hl
    have MatrixSubspaceSizeProperties := RelationInput.scaled_adjoint_product_nonneg ha
    have hGammaPos : 0 < γ := by omega
    obtain hw | ⟨w, hw⟩ : F.dim Y (F.coordForm θ) W = 0 ∨ ∃ w, F.dim Y (F.coordForm θ) W = w + 1 :=
      (Nat.eq_zero_or_pos _).imp id fun h => ⟨_, (Nat.sub_add_cancel h).symm⟩
    · obtain ⟨T, t1, t2⟩ := (degree_bound_of_rank_presentation (Y := Y) (θ := θ) h𝒢 F.AlgNumbers fun i => ⟨a i, by
        obtain ⟨k, _, y, -, e, -⟩ := ha
        exact mem_algebraicClosure_iff.2 (e i ▸ (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (y i)).algebraMap)⟩).closure_subset2 subset_rfl
      obtain ⟨p, hp, hg⟩ := (fx.binaryTag _ _ _ _ _ weightedMonomial).1 W _ hW.1 qc
      have hgp := (hg hp).1
      obtain ⟨l1, hL1⟩ := (fx.binaryTag _ _ _ _ _ weightedMonomial).2 hTop _ hAlgClosed p hgp
      obtain ⟨hLiftFst, hLiftSnd⟩ := hLift _ hAlgClosed p hgp
      have e : W = F.pointClosureOver Y θ F.AlgNumbers p := by_contra fun z => by
        have k1_2 := hW.2.2 _ l1 (hg.ssubset_of_ne z) fun τ h => t2.ge ⟨h.1, fun f m => h.2 f (t1 m) ((t2.le (hW.2.1 hp)).2 f m)⟩
        have k2 := (hDimSpec _ hW.1).2 _ l1 (hg.ssubset_of_ne z)
        rw [hLiftSnd W hp hg, hLiftSnd _ (hg hp) subset_rfl] at k1_2; omega
      obtain rfl : S = sp p := (hl.2 ⟨(hS.least p hgp).1.1, hg.trans hLiftFst⟩).antisymm ((hS.least p hgp).2 ⟨hl.1.1, hl.1.2 hp⟩)
      obtain ⟨N, a1, a2⟩ := pt μ ((Nat.le_add_right _ _).trans hμ) 𝒢 (fun F m => ⟨permutation_expansion_mono (h𝒢 F m).1 (le_E 1 R), (h𝒢 F m).2⟩)
        a d H ha p (hW.2.1 hp) (fun i => by
          by_cases z : θ p i.2 = 0
          · simp only [coordinateRatio, z, div_zero]; exact isAlgebraic_zero
          by_contra u
          have := ((hL1 i.2 z).2 1).2 ⟨fun _ => i.1, algebraicIndependent_unique_type_iff.2
            (Transcendental.algebraicClosure u)⟩
          rw [← e, hw] at this; omega) (by
          rintro ⟨W', hWidthBound, periodVector3, cube_apply_eq_zero, hScaleLe4, hWSpec⟩
          obtain ⟨U, u1, hLeMul3⟩ := (hNSpec _ (n1 _ _ hW.1.1 hWidthBound.1)).2.le ⟨hp, periodVector3⟩
          have hSubset45 : W ⊆ U := by_contra fun z => by
            have := (hDimSpec _ u1.1.1).2 _ hW.1 ⟨fun _ m => (u1.1.2 m).1, z⟩
            omega
          have k1_2 := hW.2.2 W' hWidthBound ⟨fun _ m => (u1.1.2 (hSubset45 m)).2, fun z => by have := hFiber2 _ _ z; omega⟩ cube_apply_eq_zero
          obtain ⟨q, hq, hg'⟩ := (fx.binaryTag _ _ _ _ _ weightedMonomial).1 W' _ hWidthBound qc
          have := hWSpec q hq
          rw [hLiftSnd W hp hg, (hLift _ hAlgClosed q (hg' hq).1).2 W' hq hg'] at k1_2; omega)
      exact ⟨N, a1.trans (pow_le_pow_right₀ (by linarith) (le_trans (by omega) (Nat.le_self_pow (by positivity) γ))), a2⟩
    have hV : IsCutOutByHomogeneousEquations Y θ Set.univ R (StepFiber Y θ 𝒢 a) := degree_bound_of_rank_presentation h𝒢 ⊤ fun i => ⟨a i, trivial⟩
    refine ⟨Nat.find (ex S hl.1.1), not_lt.1 fun lt => ?_, Nat.find_spec (ex S hl.1.1)⟩
    have hFindSpec := Nat.find_spec (ex S hl.1.1)
    have minorDet3 : ∀ N, N < Nat.find (ex S hl.1.1) → ¬ kernelTestBounds S N := fun N => Nat.find_min _
    generalize Nat.find (ex S hl.1.1) = x at lt hFindSpec minorDet3
    have hSolve := solve (a := c * (k * k * k * k * 4)) (β := β) MatrixSubspaceSizeProperties (Nat.pow_pos (n := 3 ^ i) hGammaPos) (lt_of_le_of_lt
      (pow_le_pow_right₀ (by linarith) (by
        have m1 : γ ≤ γ ^ 3 ^ i := Nat.le_self_pow (by positivity) γ
        rw [pow_succ 3, pow_mul]
        generalize γ ^ 3 ^ i = m at m1 ⊢
        generalize c * (k * k * k * k * 4) = α at hγ ⊢
        calc _ = m * (8 * α * m + (2 * β + 2) * 1) := by ring
          _ ≤ m * (8 * α * m + (2 * β + 2) * m) := by gcongr; omega
          _ = m * m * (8 * α + 2 * β + 2) := by ring
          _ ≤ m * m * m := by gcongr; omega
          _ = _ := by ring)) lt)
    obtain ⟨f1, f2, hCover47⟩ := bounded_normalized_point hV x
    have u0 := (ub x).1
    have hLogPow : Real.log (((((((x + β) ^ c) ^ k) ^ k) ^ k) ^ k) ^ 4 : ℕ) = (c * (k * k * k * k * 4) : ℕ) * Real.log (x + β) := by
      simp only [← pow_mul]; push_cast; rw [Real.log_pow]; push_cast; ring
    generalize (x + β) ^ c = u at f2 hCover47 u0 hLogPow
    have hLeMul3 := hPowGe (hPowGe u0)
    have hSubset45 := hPowGe hLeMul3
    have hMemUnion := (hCover47 W (Set.mem_iUnion₂.2 ⟨S, ⟨hl.1.1, hFindSpec⟩, hLeastSpecialIntersection hW hl⟩)).2
    obtain ⟨c₀, c₁, hC0Spec, hC1Spec, hCSpec⟩ := sl W hW.1 hw (by omega) (hw ▸ hMemUnion)
    set 𝒞 := ⋃ T ∈ {S | specialSet S ∧ kernelTestBounds S x}, {W | tailComplementSum Y θ (StepFiber Y θ 𝒢 a ∩ T) W}
    let B : Set A → Set ℂ := fun U => {t | (∀ p ∈ U, θ p c₁ = t * θ p c₀) ∧ ∃ p ∈ U, θ p c₀ ≠ 0}
    have hSubsingleton : ∀ U, (B U).Subsingleton := fun U t ⟨a, p, m, z⟩ t' b => mul_right_cancel₀ z ((a p m).symm.trans (b.1 p m))
    have g1 : (⋃ Y' ∈ 𝒞, {U | tailComplementSum Y θ (W ∩ Y') U}).Finite := f1.biUnion fun Y' m => (hNSpec _ (n1 _ _ hW.1.1 (hCover47 _ m).1.1)).1
    have g2 := ncard_biUnion_le_card_mul f1 (fun Y' => {U | tailComplementSum Y θ (W ∩ Y') U}) fun Y' m => (co _ (by omega) (by omega)
      (defined_by_inter (hDim W hW.1 (by omega) hMemUnion) (hDim Y' (hCover47 _ m).1 (by omega) (hCover47 _ m).2))).1
    have hNcard := ncard_biUnion_le_card_mul g1 B fun U _ => (Set.ncard_le_one (hSubsingleton U).finite).2 fun a h b h' => hSubsingleton U h h'
    have v1 : ((u ^ k) ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := Nat.le_self_pow k1_2 _
    have v2 : (u ^ k) ^ k ≤ (((u ^ k) ^ k) ^ k) ^ k := (Nat.le_self_pow k1_2 _).trans v1
    have v3 : u ≤ (((u ^ k) ^ k) ^ k) ^ k := ((Nat.le_self_pow k1_2 _).trans (Nat.le_self_pow k1_2 _)).trans v2
    replace f2 := f2.trans (Nat.mul_le_mul v3 v2)
    replace hC1Spec := hC1Spec.trans v1
    have hTwoLePow : 2 ≤ (((u ^ k) ^ k) ^ k) ^ k := by omega
    generalize (((u ^ k) ^ k) ^ k) ^ k = v at g2 f2 hC1Spec hTwoLePow hLogPow
    obtain ⟨_, ⟨t, t0, rfl⟩, tb⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (t := (Nat.cast : ℕ → ℂ) '' Set.Iic (v ^ 4))
      (s := hC0Spec ∪ ⋃ U ∈ ⋃ Y' ∈ 𝒞, {U | tailComplementSum Y θ (W ∩ Y') U}, B U) (by
        rw [Set.ncard_image_of_injective _ Nat.cast_injective, ← Finset.coe_Iic, Set.ncard_coe_finset, Nat.card_Iic]
        refine Nat.lt_succ_of_le ((Set.ncard_union_le _ _).trans ?_)
        rw [Set.ncard_coe_finset]
        calc _ ≤ v + v * v * v * 1 := add_le_add hC1Spec (hNcard.trans (Nat.mul_le_mul_right _ (g2.trans (Nat.mul_le_mul_right _ f2))))
          _ ≤ v * v * v + v * v * v * 1 := by gcongr; nlinarith
          _ = v * v * v * 2 := by ring
          _ ≤ v * v * v * v := by gcongr
          _ = _ := by ring) (hC0Spec.finite_toSet.union (g1.biUnion fun U _ => (hSubsingleton U).finite))
    obtain ⟨⟨q, hBoundedDefinable, hScalarsFormula⟩, hExists⟩ := hCSpec t
    obtain ⟨W₁, hWidthBound, periodVector3, cube_apply_eq_zero, hScaleLe4⟩ := hExists fun h => tb (.inl h)
    let 𝒢' : Set (MvPolynomial (Fin (μ + 1) ⊕ κ) ℤ) :=
      insert (X (.inr c₁) - X (.inl 0) * X (.inr c₀)) (rename (Sum.map Fin.succ id) '' 𝒢)
    have e : ∀ p, p ∈ StepFiber Y θ 𝒢' (Fin.cons t a) ↔ p ∈ StepFiber Y θ 𝒢 a ∧ θ p c₁ = t * θ p c₀ := fun p => by
      simp only [StepFiber, 𝒢', Set.mem_setOf_eq, Set.forall_mem_insert, Set.forall_mem_image, aeval_rename, Sum.elim_comp_map,
        map_sub, map_mul, aeval_X, Sum.elim_inl, Sum.elim_inr, Fin.cons_zero, sub_eq_zero]
      exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2⟩⟩
    have p' : RankPresentation R 𝒢' := by
      rintro _ (rfl | ⟨F, m, rfl⟩)
      · refine ⟨permutation_expansion_mono (b := 2) (fun s ρ r1 r2 => ?_) (le_trans (by norm_num) hR), 1, ?_⟩
        · simp only [map_sub, map_mul, aeval_X]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_mul]
          nlinarith [r2 (.inr c₁), mul_le_mul (r2 (.inl 0)) (r2 (.inr c₀)) (norm_nonneg _) (by linarith)]
        · exact (weightedHomogeneousSubmodule ℤ _ 1).sub_mem (isWeightedHomogeneous_X ℤ _ _)
            ((isWeightedHomogeneous_X ℤ _ _).mul (isWeightedHomogeneous_X ℤ _ _))
      · obtain ⟨h1, n, h2⟩ := h𝒢 F m
        refine ⟨fun s ρ r1 r2 => by rw [aeval_rename]; exact h1 _ ρ r1 fun i => r2 _, n, fun m' hm => ?_⟩
        obtain ⟨m₀, rfl, h₀⟩ := coeff_rename_ne_zero _ _ _ hm
        rw [← h2 h₀, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) fun _ _ _ => add_smul _ _ _]
        exact Finsupp.sum_congr fun i _ => by cases i <;> rfl
    obtain ⟨U, ⟨hOneLeIOne, hThreeLe, hOneLeCo, hKCoLe⟩, hCubicLe⟩ := hMaximal (fun U => F.Subvariety2 Y (F.coordForm θ) U ∧ U ⊆ StepFiber Y θ 𝒢' (Fin.cons t a) ∧ W₁ ⊆ U ∧
      F.sectionMassDefect Y (F.coordForm θ) specialSet U ≤ F.sectionMassDefect Y (F.coordForm θ) specialSet W₁) W₁
      ⟨hWidthBound, fun p m => (e p).2 ⟨hW.2.1 (cube_apply_eq_zero p m).1, (cube_apply_eq_zero p m).2⟩, subset_rfl, le_rfl⟩ fun _ h => h.1
    obtain ⟨T, hT⟩ := hExistsS U hOneLeIOne
    obtain ⟨N, a1, a2⟩ := ih (μ + 1) (by omega) 𝒢' p' _ d _ (RelationInput.cons_nat_cast ha t) (lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt
      (lt_of_le_not_ge (Submodule.span_mono (Set.image_mono fun p m => ((e p).1 m).1)) fun z => hScalarsFormula (by
        have := (Submodule.span_le (p := LinearMap.ker ((LinearMap.proj c₁ : (κ → ℂ) →ₗ[ℂ] ℂ) - (t : ℂ) • LinearMap.proj c₀))).2
          (by rintro _ ⟨p, m, rfl⟩; simpa [sub_eq_zero] using ((e p).1 m).2) (z (Submodule.subset_span ⟨q, hW.2.1 hBoundedDefinable, rfl⟩))
        simpa [sub_eq_zero] using this))) (Nat.le_of_lt_succ hi)) U T
      ⟨hOneLeIOne, hThreeLe, fun U' a b c => not_le.1 fun z => hCubicLe U' ⟨a, c, hOneLeCo.trans b.1, z.trans hKCoLe⟩ b⟩ hT
    have hNLtX : N < x := by
      have hLogNonneg := Real.log_natCast_nonneg t
      have l1 : Real.log t ≤ Real.log (v ^ 4 : ℕ) := by
        rcases t.eq_zero_or_pos with rfl | z
        · simpa using Real.log_natCast_nonneg v
        · exact Real.log_le_log (Nat.cast_pos.2 z) (Nat.cast_le.2 t0)
      exact_mod_cast (a1.trans (pow_le_pow_left₀ (by linarith) (by linarith) _)).trans_lt hSolve
    obtain ⟨Y', ⟨hOneLeY, y2⟩, hYMax⟩ := hMaximal (fun Y' => (F.Subvariety2 Y (F.coordForm θ) Y' ∧ Y' ⊆ StepFiber Y θ 𝒢 a ∩ T) ∧ U ⊆ Y') U
      ⟨⟨hOneLeIOne, fun p m => ⟨((e p).1 (hThreeLe m)).1, hT.1.2 m⟩⟩, subset_rfl⟩ fun _ h => h.1.1
    have hYMem : Y' ∈ 𝒞 := Set.mem_iUnion₂.2 ⟨T, ⟨hT.1.1, mono T N x hNLtX.le a2⟩, hOneLeY, fun Z a b =>
      by_contra fun z => hYMax Z ⟨a, y2.trans b⟩ ⟨b, z⟩⟩
    have hWSubY : W ⊆ Y' := by_contra fun z => tb (.inr (Set.mem_iUnion₂.2 ⟨W₁, Set.mem_iUnion₂.2 ⟨Y', hYMem,
      ⟨hWidthBound, fun p m => ⟨(cube_apply_eq_zero p m).1, y2 (hOneLeCo m)⟩⟩, fun Z a b => by_contra fun z' => by
        have k1_2 := (hDimSpec _ hWidthBound).2 _ a.1 ⟨b, z'⟩
        have k2 := (hDimSpec _ a.1).2 _ hW.1 ⟨fun _ m => (a.2 m).1, fun s => z fun _ m => (a.2 (s m)).2⟩
        omega⟩, fun p m => (cube_apply_eq_zero p m).2, hScaleLe4⟩))
    have d1 := (hDimSpec _ hOneLeIOne).2 _ hOneLeY.1 ⟨y2, fun z => hScalarsFormula ((e q).1 (hThreeLe (z (hWSubY hBoundedDefinable)))).2⟩
    have d2 := derivation_compat_of_discriminant hWidthBound hl.1.1 fun p m => hl.1.2 (cube_apply_eq_zero p m).1
    have d3 := derivation_compat_of_discriminant hOneLeY.1 hT.1.1 fun p m => (hOneLeY.2 m).2
    rw [differentiableOn_eval_mvPolynomial hT] at hKCoLe
    have hYSubW : Y' ⊆ W := by_contra fun z => by
      have := hW.2.2 Y' hOneLeY.1 ⟨hWSubY, z⟩ fun p m => (hOneLeY.2 m).1
      rw [differentiableOn_eval_mvPolynomial hl] at this; omega
    have hFiber := hFiber2 _ _ hYSubW
    have ST : S ⊆ T := hl.2 ⟨hT.1.1, fun p m => (hOneLeY.2 (hWSubY m)).2⟩
    refine minorDet3 N hNLtX ((ST.antisymm (by_contra fun z => ?_)).symm ▸ a2)
    have := (hDimSpec _ (hS.sub S hl.1.1).1).2 _ (hS.sub T hT.1.1).1 ⟨ST, z⟩
    omega
  intro μ hμ 𝒢 h𝒢 a d H ha
  have MatrixSubspaceSizeProperties := RelationInput.scaled_adjoint_product_nonneg ha
  have minorDet3 := main (R + 1) μ (le_E_one_of_Le hR (Le.add (.pairSub hμ) (Le.add (.pairSub le_rfl) .discriminant_estimates_le_bound))) 𝒢 h𝒢 a d H ha
    (Nat.lt_succ_of_le ((Submodule.finrank_le _).trans (by simpa using hn)))
  have hLeTwenty : Le 20 c (γ ^ 3 ^ (R + 1)) := by
    rw [hγ]
    repeat' first | exact Le.pairSub hc | exact Le.pairSub le_rfl | exact Le.mono hLeFive (by decide) | exact Le.mono hLeNine (by decide) | (apply Le.of_nat2; decide) | apply Le.add | apply Le.mul | apply Le.pow
  generalize γ ^ 3 ^ (R + 1) = m at minorDet3 hLeTwenty
  have fl := Nat.floor_le (pow_nonneg (show (0 : ℝ) ≤ d + H + 2 by linarith) m)
  have hKernelBound : ∀ W S, _ → _ → kernelTestBounds S ⌊(d + H + 2 : ℝ) ^ m⌋₊ := fun W S a b =>
    let ⟨N, h1, h2⟩ := minorDet3 W S a b; mono S N _ (Nat.le_floor h1) h2
  generalize ⌊(d + H + 2 : ℝ) ^ m⌋₊ = N at fl hKernelBound
  obtain ⟨f1, f2, hCover47⟩ := bounded_normalized_point (degree_bound_of_rank_presentation h𝒢 ⊤ fun i => ⟨a i, trivial⟩ : IsCutOutByHomogeneousEquations Y θ Set.univ R (StepFiber Y θ 𝒢 a)) N
  have hChoose := fun W (h : W ∈ {W | F.Optimal2 Y (F.coordForm θ) specialSet (StepFiber Y θ 𝒢 a) W}) => (hExistsS W h.1).elim fun S l =>
    (Set.mem_iUnion₂.2 ⟨S, ⟨l.1.1, hKernelBound W S h l⟩, hLeastSpecialIntersection h l⟩ : W ∈ ⋃ T ∈ {S | specialSet S ∧ kernelTestBounds S N}, {W | tailComplementSum Y θ (StepFiber Y θ 𝒢 a ∩ T) W})
  have u0 : 0 < (N + β) ^ c := Nat.pow_pos (by omega)
  refine ⟨_, ?_, f1.subset hChoose, (Set.ncard_le_ncard hChoose f1).trans f2, fun W h => ⟨CoordinateRelationDegreeBound.mono (hCover47 W (hChoose W h)).2
    (Nat.le_mul_of_pos_left _ u0), (hExistsS W h.1).imp fun S l => ⟨l, mono S N _ (((Nat.le_add_right _ β).trans
      (Nat.le_self_pow (by omega) _)).trans (Nat.le_mul_of_pos_right _ (by positivity))) (hKernelBound W S h l)⟩⟩⟩
  have h1 : (β : ℝ) + 1 ≤ (d + H + 2) ^ β := le_trans (by exact_mod_cast Nat.lt_two_pow_self) (pow_le_pow_left₀ zero_le_two MatrixSubspaceSizeProperties _)
  have h2 : (1 : ℝ) ≤ (d + H + 2) ^ m := one_le_pow₀ (by linarith)
  have h3 : (N : ℝ) + β ≤ (d + H + 2) ^ (m + β) := by rw [pow_add]; nlinarith [Nat.cast_nonneg (α := ℝ) β]
  rw [← pow_mul, ← pow_mul, ← pow_add]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) h3 _).trans ?_
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith) (up (le_E_one_of_Le c0 (Le.mul (Le.add hLeTwenty.mono hLeNine.mono)
    (Le.add (.pairSub le_rfl) (Le.mul (.pairSub le_rfl) (Le.mul hLeFive.mono hLeFive.mono))))))

end ZilberPink3.A
