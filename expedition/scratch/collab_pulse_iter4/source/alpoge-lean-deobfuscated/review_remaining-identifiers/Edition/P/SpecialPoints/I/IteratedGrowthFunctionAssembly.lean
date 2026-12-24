/- Reading edition
Develops monotonicity facts for iterates of a ground growth function F and combines them
with structural hypotheses to derive double exponential bounds and the main statement for
large iterates of F.
-/

import P.SpecialPoints.M.MonotonicityOfTorsionValueBounds

set_option autoImplicit false
namespace PureShimuraBounds2.ThetaCoordinateBounds.LevelChoiceProof
open PureShimura2 PureShimura2.Datum2
variable {F G : ℕ → ℕ} {D : Datum2} {R B j k : ℕ} {κ : Type}

theorem iter_ninety_nine_iterate_eq (F : ℕ → ℕ) (j : ℕ) : hxPolar F^[j] = F^[j * 99] := (Function.iterate_mul F j 99).symm
theorem ground_le_iterated_scale (g : MonotoneWithAckermannLowerBound F) (h : j ≤ k) : F^[j] ≤ F^[k] := ground_iterate_mono_index g h
theorem le_iterate_of_pos (g : MonotoneWithAckermannLowerBound F) (h : 0 < k) : F ≤ F^[k] := ground_iterate_mono_index g (j := 1) h
theorem adapted_basis_iterate_of_pos (g : MonotoneWithAckermannLowerBound F) (h : AdaptedPolynomialBasis F) (p : 0 < k) : AdaptedPolynomialBasis F^[k] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero p.ne'
  exact preliminary_consequence_iterate g h k
theorem val_iterate_succ_of_val (g : MonotoneWithAckermannLowerBound F) {u : _ → κ → ℂ} (h : Val F^[j] D (F B) u) : Val F^[j + 1] D B u :=
  fun B' b y c => h (F B') (g.mono b) y (c.mono (le_apply_of_ground_relation g _))
theorem coordinate_columns_iterate_succ (g : MonotoneWithAckermannLowerBound F) (h : HasCoordinateColumns F^[j] D (F R)) : HasCoordinateColumns F^[j + 1] D R := fun B b M m =>
  let ⟨Γ, a, k, r, u, c⟩ := h (F B) (g.mono b) M (level_bound_mono2 m (le_apply_of_ground_relation g _))
  ⟨Γ, a, k, r, u, ⟨c.sz.1, c.sz.2.1, val_iterate_succ_of_val g c.sz.2.2⟩, c.coordForm, c.sep⟩
theorem twice_last_radius_le_twice_total (g : MonotoneWithAckermannLowerBound F) (b : ℕ) : b + b ≤ F b := by
  have h : (b + 3) ^ 2 ≤ (b + 3) ^ (b + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : b + b ≤ (b + 3) ^ 2 := by nlinarith
  exact h2.trans (h.trans ((ack_iterate_le b).trans ((ack_iterate_mono_index2 (by norm_num) b).trans (g.le b))))

theorem double_exp_bound_of_ingredients (g : MonotoneWithAckermannLowerBound F) (en : BoundedPeriodDichotomy F) (sr : ColumnsFromBoundedPeriods F) (hIrredBounds : IrreducibleFormBounds F) (sp : SubFamilyStable F) (de : BoundedIrreducibleDecomposition F) (gatherAt : AdaptedPolynomialBasis F)
    (H : ∀ G, MonotoneWithAckermannLowerBound G → (SubFamilyStable G → RankEmbeddingsFromSampling G) ∧ (AdaptedPolynomialBasis G → ColumnTransferFromRankEmbeddings G) ∧ BlockDiagonalFactorization G ∧ FaithfulEmbeddingsFromColumns G ∧ NormalizedThetaFromFaithful G) (a : ℕ) (e : F^[a] = hxPolar F) (p : 0 < a)
    (h : (a * 99 + 1) * 99 * 99 * 99 * 99 ≤ k) : BoundedFormProperty F^[k] := by
  have s1 : ∀ D R, isBoundedDatum D R → W.isIrreducibleDatum D → BoundedFormData F^[a * 99 + 1] D R ∧ HasCoordinateColumns F^[a * 99 + 1] D R := by
    intro D R s t
    refine ⟨(hIrredBounds D R s t).mono (le_iterate_of_pos g (by omega)) le_rfl, coordinate_columns_iterate_succ g ?_⟩
    have s' := isBoundedDatum_mono3 s (le_apply_of_ground_relation g R)
    rcases en D R s t with c | ⟨D', ι, a1, a2, a3, hMulLeftLe, hConj12⟩
    · exact (sr D _ s' t c).mono (le_iterate_of_pos g (by omega)) le_rfl
    · have em := (H F g).1 sp D' _ (hIrredBounds D' _ a1 a2) hConj12
      rw [← e] at em
      have := (H _ (ground_iterated_scale g p)).2.1 (adapted_basis_iterate_of_pos g gatherAt p) D D' ι _ s' a1 t a2 a3 hMulLeftLe em
      rwa [iter_ninety_nine_iterate_eq] at this
  generalize hb : a * 99 + 1 = b at s1 h
  have pb : 0 < b := by omega
  intro D R s
  obtain ⟨hPredsDefinable, hScalarsFormula⟩ := (H _ (ground_iterated_scale g pb)).2.2.1 (de.mono (le_iterate_of_pos g pb)) (adapted_basis_iterate_of_pos g gatherAt pb) s1 D R s
  rw [iter_ninety_nine_iterate_eq] at hPredsDefinable hScalarsFormula
  have hBoundStep := (H _ (ground_iterated_scale g (by omega : 0 < b * 99))).2.2.2.1 D R hPredsDefinable hScalarsFormula
  rw [iter_ninety_nine_iterate_eq] at hBoundStep
  have hBoundNext := (H _ (ground_iterated_scale g (by omega : 0 < b * 99 * 99))).2.2.2.2 D R (hPredsDefinable.mono (ground_le_iterated_scale g (by omega)) le_rfl) hBoundStep
  rw [iter_ninety_nine_iterate_eq, iter_ninety_nine_iterate_eq] at hBoundNext
  exact ⟨hPredsDefinable.mono (ground_le_iterated_scale g (by omega)) le_rfl, hBoundNext.mono (ground_le_iterated_scale g h) le_rfl fun _ _ _ _ u => u⟩

theorem holds_of_iterNinetyNine (F : ℕ → ℕ) : NormalizedThetaBoundsReduction F := fun g en sr hIrredBounds sp de gatherAt H => by
  rw [iterNinetyNine_iterate]
  exact double_exp_bound_of_ingredients g en sr hIrredBounds sp de gatherAt H 99 rfl (by norm_num) (by norm_num)

theorem hyPolar (g : MonotoneWithAckermannLowerBound F) (s : isBoundedDatum D R) (h : Has2 F D (NormalizedExpansion D) R) :
    ∃ Y : depth4 D, Condition F^[1 + 1] Y R ∧ ∀ M, 0 < M → 3 ∣ M → ‖Y.η M D.y₀‖ = 1 := by
  have hRLarge : 65536 ≤ R := s.1
  have l := le_apply_of_ground_relation g R
  obtain ⟨ternaryWeights, hImageEq, hEtaMulLe, -, hIndexCardLe, finiteness_branch_of_auxiliary_results, v3⟩ := h R le_rfl 3 1 ⟨by omega, dvd_rfl, by omega⟩ one_pos (by omega)
  have key : ∀ M, ∃ (w r : ℕ) (η : Vec2 D.n ℝ → Fin r → ℂ), (M = 3 → w = ternaryWeights) ∧ (0 < M → 3 ∣ M → ternaryWeights ∣ w ∧
      w + r ≤ F (max (F R) M) ∧ NormalizedExpansion D M w η ∧ Val F D (max (F R) M) η) := by
    intro M
    have l' : R ≤ max (F R) M := l.trans (le_max_left _ _)
    by_cases e : M = 3
    · subst e
      exact ⟨ternaryWeights, hImageEq, hEtaMulLe, fun _ => rfl, fun _ _ => ⟨dvd_rfl, hIndexCardLe.trans (g.mono l'), finiteness_branch_of_auxiliary_results, v3.mono le_rfl l'⟩⟩
    by_cases m : 0 < M ∧ 3 ∣ M
    · obtain ⟨w, r, η, a⟩ := h _ l' M ternaryWeights ⟨m.1, m.2, le_max_right _ _⟩ finiteness_branch_of_auxiliary_results.1.2.1
        ((Nat.le_add_right _ _).trans (hIndexCardLe.trans (le_max_left _ _)))
      exact ⟨w, r, η, fun u => (e u).elim, fun _ _ => a⟩
    · exact ⟨ternaryWeights, hImageEq, hEtaMulLe, fun _ => rfl, fun a b => (m ⟨a, b⟩).elim⟩
  choose w r η k1_2 k2 using key
  refine ⟨⟨w, r, η, fun M a b => ⟨(k1_2 3 rfl).symm ▸ (k2 M a b).1, (k2 M a b).2.2.1.1⟩⟩, fun B b M m => ?_,
    fun M a b => (k2 M a b).2.2.1.2⟩
  have u : max (F R) M ≤ F B := max_le (g.mono b) (m.2.2.trans (le_apply_of_ground_relation g B))
  obtain ⟨-, x, -, z⟩ := k2 M m.1 m.2.1
  exact ⟨x.trans (g.mono u), val_iterate_succ_of_val (j := 1) g (z.mono le_rfl u)⟩

theorem evaluation_eq_and_mem_of_height_bounds (g : MonotoneWithAckermannLowerBound F) (cn : scaleFactor5.GenusTransferExists) (ch : scaleFactor5.LocalChartsExist) (al : BoundedFormProperty F) (H : ∀ G, MonotoneWithAckermannLowerBound G → CompatibleLiftsFromNormalizedTheta G ∧ GaloisDescentProperty G) (a : ℕ) (e : 1 + 1 = a)
    (h : a * 99 * 99 * 99 ≤ k) (D : Datum2) : ∃ C : D.ThetaFamilyData, ∀ R M, isBoundedDatum D R → logT M R → IsPlaneNorm C M (F^[k] R) ∧
      ∃ w, w + C.r M ≤ F^[a] R ∧ scaleFactor5.ExpansionTermIndex M w (C.θ M) ∧ Val F^[a] D R (C.θ M) := by
  classical
  by_cases ex : ∃ R, isBoundedDatum D R
  swap
  · exact ⟨(cn D).some, fun R _ s => (ex ⟨R, s⟩).elim⟩
  have s := Nat.find_spec ex
  have hFindMin : ∀ R, isBoundedDatum D R → Nat.find ex ≤ R := fun R => Nat.find_min' ex
  generalize Nat.find ex = R₀ at s hFindMin
  obtain ⟨q, hs⟩ := al D R₀ s
  obtain ⟨Y, hYSpec, sc⟩ := hyPolar g s hs
  rw [e] at hYSpec
  have p : 0 < a := by omega
  obtain ⟨K⟩ := ch D
  have hBaseCase := (H _ (ground_iterated_scale g p)).1 D R₀ (q.mono (le_iterate_of_pos g p) le_rfl) (hs.mono (le_iterate_of_pos g p) le_rfl fun _ _ _ _ u => u) K Y hYSpec
  rw [iter_ninety_nine_iterate_eq, iter_ninety_nine_iterate_eq] at hBaseCase
  have p' : 0 < a * 99 * 99 := by omega
  obtain ⟨C, c1, c2, finiteness_branch_of_auxiliary_results⟩ := (H _ (ground_iterated_scale g p')).2 D R₀ (q.mono (le_iterate_of_pos g p') le_rfl) K Y hBaseCase
  rw [iter_ninety_nine_iterate_eq] at finiteness_branch_of_auxiliary_results
  obtain ⟨w, r, η, bs⟩ := Y
  dsimp only at c1 c2 sc
  subst c1
  obtain rfl := eq_of_heq c2
  refine ⟨C, fun R M t m => ?_⟩
  obtain ⟨x, v⟩ := hYSpec R (hFindMin R t) M m
  obtain ⟨z, o⟩ := finiteness_branch_of_auxiliary_results R (hFindMin R t) M m
  have x : w M + C.r M ≤ F^[a] R := x
  have l : F^[a] R ≤ F^[k] R := ground_iterate_mono_index g (by omega) R
  exact ⟨⟨by omega, ⟨w M, by omega, (bs M m.1 m.2.1).2⟩, o, weight_mono4 z (ground_iterate_mono_index g h R), sc M m.1 m.2.1⟩, w M, x, (bs M m.1 m.2.1).2, v⟩

theorem main_property_of_iterate_bounds (g : MonotoneWithAckermannLowerBound F) (cn : scaleFactor5.GenusTransferExists) (ch : scaleFactor5.LocalChartsExist) (al : BoundedFormProperty F) (de : BoundedIrreducibleDecomposition F) (ignoreExtra : CongruenceLiftFixingCentralizer F)
    (H : ∀ G, MonotoneWithAckermannLowerBound G → FiniteSetPullbackReduction G ∧ ProjectiveThetaImageInvariance G ∧ ThetaPairInvarianceReduction G ∧ CompatibleLiftsFromNormalizedTheta G ∧ GaloisDescentProperty G) (a b : ℕ) (e : 1 + 1 = a) (e' : F^[b] = hxPolar F) (p : a ≤ b)
    (h : a * 99 * 99 * 99 ≤ k) (h' : b * 99 + (a + 1) ≤ k) : existsAdmissibleThetaChoice F^[k] := by
  choose C hC using evaluation_eq_and_mem_of_height_bounds g cn ch al (fun G u => (H G u).2.2.2) a e h
  have ld := (H F g).1 de ignoreExtra fun D R s => (al D R s).2
  rw [← e'] at ld
  have pb : 0 < b := by omega
  have hFormulaStep := (H _ (ground_iterated_scale g pb)).2.2.1 ld (H _ (ground_iterated_scale g pb)).2.1
  refine ⟨⟨C⟩, fun D M R s m => (hC D R M s m).1, fun D D' α z M M' R s s' m m' sα sz mp => ?_⟩
  obtain ⟨w, x, bs, v⟩ := (hC D R M s m).2
  obtain ⟨w', x', bs', v'⟩ := (hC D' R M' s' m').2
  have l : R ≤ F^[a + 1] R := ground_iterate_mono_index g (Nat.zero_le _) R
  have t : F^[a] R + F^[a] R ≤ F^[a + 1] R := by rw [Function.iterate_succ_apply']; exact twice_last_radius_le_twice_total g _
  have := hFormulaStep D D' α z M' _ (isBoundedDatum_mono3 s l) (isBoundedDatum_mono3 s' l) (level_bound_mono2 m' l) (rational_matrix_bound_mono sα l) (bounded_coords_mono sz l) mp M w w' _ _ _ _
    ((al D R s).1.mono (le_iterate_of_pos g pb) l) (level_bound_mono2 m l) (by omega) bs bs' (v.mono (ground_le_iterated_scale g p) l) (v'.mono (ground_le_iterated_scale g p) l)
  rw [iter_ninety_nine_iterate_eq, ← Function.iterate_add_apply] at this
  exact complex_invariant_mono this (ground_iterate_mono_index g h' R)

theorem adjoin_eq_top_of_tower_generators (F : ℕ → ℕ) : AutomorphicZilberPinkReduction F := fun g cn ch al de ignoreExtra H => by
  rw [iterNinetyNine_iterate]
  exact main_property_of_iterate_bounds g cn ch al de ignoreExtra H 2 99 rfl rfl (by norm_num) (by norm_num) (by norm_num)

end PureShimuraBounds2.ThetaCoordinateBounds.LevelChoiceProof
