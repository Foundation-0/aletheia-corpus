/- Reading edition
Defines structure-preserving embeddings of a rational dimension theory into a saturated
system, constructs one from generating data with rank matching, and derives preservation
of top, bottom, meets, saturated joins and relative distances.
-/

module
public import P.Auxiliary.G.GroupActionsOnClosedTheories
public import P.Analytic.S.SingleModuleReexportA
import P.Auxiliary.S.SaturatedEvaluationOfPresentations

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
open SubmoduleModel.Sub Closed2 SubmodulePresentations
universe u

structure PlaceEmbedding (M : FiniteRankModel.{0} ℚ) (T : Closed2) where
  placeImage : ∀ {ι : Type} [Fintype ι], M.Sub ι →o T.Sub ι
  pure : ∀ {ι} [Fintype ι] (S : M.Sub ι), T.isIntegralSaturated (placeImage S) ∧ T.growthRate (placeImage S) = FiniteRankModel.size2 S
  blockSum : ∀ {ι κ} [Fintype ι] [Fintype κ] (S : M.Sub ι) (S' : M.Sub κ),
    placeImage (S.blockSum S' : M.Sub (ι ⊕ κ)) = (placeImage S).blockSum (placeImage S')
  comap : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
    placeImage (S ⊓ S'.comap2 (intMatrixCast ℚ t)) = placeImage S ⊓ (placeImage S').comap2 t
  map : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
    (placeImage S).map t ≤ placeImage (S.map (intMatrixCast ℚ t))

private theorem map_comap_unit_smul_eq {ι κ : Type} [Fintype ι] [Fintype κ] {M : FiniteRankModel.{0} ℚ} {c : ℚ} (hc : IsUnit c)
    (t : Matrix κ ι ℚ) (A : M.Sub ι) (B : M.Sub κ) : A.map (c • t) = A.map t ∧ B.comap2 (c • t) = B.comap2 t :=
  ⟨Subtype.ext (by simp [arithmeticAction_smul, Submodule.map_smul, hc.ne_zero]),
    Subtype.ext (by simp [arithmeticAction_smul, Submodule.comap_smul, hc.ne_zero])⟩

theorem exists_placeEmbedding_of_rank_eq (M : FiniteRankModel.{0} ℚ) (hm : M.mass2 = 1) (T : Closed2) {A : Type} (U : A → M.Sub Unit)
    (V : A → T.Sub Unit) (gen : ∀ (ι : Type) [Fintype ι], M.approxClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.isIntegralSaturated (V a)) (top : ∃ a, U a = ⊤ ∧ V a = T.o)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.growthRate (T.hom_isSaturated (SubmoduleModel.Sub.columnImageSpan v fun i => V (a i))) = FiniteRankModel.size2 (columnSpan v fun i => U (a i))) :
    ∃ b : PlaceEmbedding M T, ∀ a, b.placeImage (U a) = V a := by
  obtain ⟨f, hU, hrk, hinf, hFSpec⟩ := exists_val_preserving_lift gen pure (top.imp fun _ h => h.1) rk
  have hi : ∀ {ι : Type} [Fintype ι] (S S' : M.Sub ι), (f ι (S ⊓ S')).1 = (f ι S).1 ⊓ (f ι S').1 :=
    fun S S' => congrArg Subtype.val (hinf _ S S')
  have mono : ∀ {ι : Type} [Fintype ι] {S S' : M.Sub ι}, S ≤ S' → (f ι S).1 ≤ (f ι
      S').1 := fun h => by
    rw [← inf_eq_left.2 h, hi]; exact inf_le_right
  have hs : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      T.hom_isSaturated ((f ι S).1.map t) = (f κ (S.map (intMatrixCast ℚ t))).1 := fun t S => by rw [hFSpec]; rfl
  have hle : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
      (f ι S).1.map t ≤ (f κ (S.map (intMatrixCast ℚ t))).1 := fun t S => hs t S ▸
    (saturation_and_growth_limit (T.mapMem t _ (f _ S).2.1) (map_le_pow_of_le t (f _ S).2.2.1)).2.1
  have hSubPairMap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι) (S' : M.Sub κ),
      S.map (intMatrixCast ℚ t) ≤ S' → (f ι S).1 ≤ (f κ S').1.comap2 t := fun t S S' h =>
    map_le_iff_le_comap2.1 ((hle t S).trans (mono h))
  refine ⟨⟨⟨fun S => (f _ S).1, fun _ _ h => mono h⟩, fun S => ⟨(f _ S).2, hrk _ S⟩, fun S S' => ?_,
    fun t S S' => ?_, fun t S => ?_⟩, hU⟩
  · have hp := (f _ S).2.blockSum (f _ S').2
    show (f _ _).1 = ((f _ S).1).blockSum (f _ S').1
    refine isIntegralSaturated.eq_of_bound (f _ _).2 hp.1 ?_ (by rw [hp.2, hrk, hrk, hrk, FiniteRankModel.dim_sum])
    rw [prod_eq_inf_comap (f _ S).1]
    refine le_inf (hSubPairMap _ _ _ ?_) (hSubPairMap _ _ _ ?_) <;> rw [castMatrix_selectionMatrix, map_le_iff_le_comap2, prod_eq_inf_comap]
    exacts [inf_le_left, inf_le_right]
  · have hX := (f _ S).2
    have hY := (f _ S').2
    show (f _ _).1 = (f _ S).1 ⊓ ((f _ S').1).comap2 t
    refine isIntegralSaturated.eq_of_bound (f _ _).2 (hX.inf_comap t hY) (le_inf (mono inf_le_left) (hSubPairMap _ _ _
        (map_le_iff_le_comap2.2 inf_le_right))) ?_
    have e1 := growthRate_eq_image_add_kernel (hX.inf_comap t hY) t
    rw [inf_assoc, ← SubmoduleModel.Sub.comap_inf2, inf_bot_eq, map_inf_comap, saturation_inf (T.mapMem t _ hX.1)
        (map_le_pow_of_le t hX.2.1) hY.1 hY.2.1,
      saturate_eq_of_integralSaturated hY, hs, ← hi, hrk] at e1
    have e2 := growthRate_eq_image_add_kernel hX t
    rw [hs, hrk, hrk] at e2
    have m1 := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) (S ⊓ S'.comap2 (intMatrixCast ℚ t))
    rw [map_inf_comap, inf_assoc, ← SubmoduleModel.Sub.comap_inf2, inf_bot_eq] at m1
    have hDimensionBound := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S
    rw [hrk]; linarith
  · exact hle t S

namespace PlaceEmbedding
variable {M : FiniteRankModel.{0} ℚ} {T : Closed2} (b : PlaceEmbedding M T) {ι κ : Type} [Fintype ι] [Fintype κ]
theorem lift_top2 (hm : M.mass2 = 1) : b.placeImage (⊤ : M.Sub ι) = T.o.pow ι :=
  isIntegralSaturated.eq_of_bound (b.pure ⊤).1 saturated_origin_pow_growth_rate.1 (b.pure ⊤).1.2.1 (by rw [(b.pure ⊤).2, FiniteRankModel.dim_top, hm,
      mul_one, saturated_origin_pow_growth_rate.2])
theorem lift_bot : b.placeImage (⊥ : M.Sub ι) = ⊥ :=
  (isIntegralSaturated.eq_of_bound saturated_bot_growth_rate.1 (b.pure ⊥).1 bot_le (by rw [(b.pure ⊥).2, FiniteRankModel.dim_bot,
      saturated_bot_growth_rate.2])).symm
theorem lift_inf2 (S S' : M.Sub ι) : b.placeImage (S ⊓ S') = b.placeImage S ⊓ b.placeImage S' := by
  classical
  simpa [castMatrix_one] using b.comap (1 : Matrix ι ι ℤ) S S'
theorem lift_sup_eq_saturation (S S' : M.Sub ι) : b.placeImage (S ⊔ S') = T.hom_isSaturated (b.placeImage S ⊔ b.placeImage S') := by
  have hX := (b.pure S).1
  have hY := (b.pure S').1
  have hC := (T.C ι).sup_mem hX.1 hY.1
  have e := growth_rate_saturation_modular hX.1 hX.2.1 hY.1 hY.2.1
  rw [saturate_eq_of_integralSaturated hX, saturate_eq_of_integralSaturated hY, saturate_eq_of_integralSaturated (hX.inf2 hY), ← b.lift_inf2, (b.pure (S ⊓ S')).2, (b.pure S).2,
      (b.pure S').2] at e
  refine (isIntegralSaturated.eq_of_bound (saturation_and_growth_limit hC (sup_le hX.2.1 hY.2.1)).1 (b.pure _).1
    (saturation_le_of_le_saturated hC (b.pure _).1 (sup_le (b.placeImage.mono le_sup_left) (b.placeImage.mono le_sup_right))) ?_).symm
  rw [(b.pure _).2]; linarith [FiniteRankModel.dim_sup_add_dim_inf S S']
theorem rel_le_mul_growth_rate_sub_inf (S S' : M.Sub ι) {φ : ℝ} (hφ : 0 ≤ φ) :
    T.rel (b.placeImage S) (T.joinShiftedUnit φ (b.placeImage S')) ≤ ENNReal.ofReal φ * M.rel S S' := by
  have h := (b.pure S).1.rel_le_mul_growth_rate_sub_inf (b.pure S').1 hφ
  rw [← b.lift_inf2, (b.pure S).2, (b.pure (S ⊓ S')).2] at h
  refine h.trans_eq ?_
  rw [FiniteRankModel.rel_eq_ofReal, ← ENNReal.ofReal_mul hφ]; rfl
private theorem lift_map_eq_saturation (t : Matrix κ ι ℤ) (S : M.Sub ι) :
    b.placeImage (S.map (intMatrixCast ℚ t)) = T.hom_isSaturated ((b.placeImage S).map t) := by
  have hX := (b.pure S).1
  have hC := T.mapMem t _ hX.1
  refine (isIntegralSaturated.eq_of_bound (saturation_and_growth_limit hC (map_le_pow_of_le t hX.2.1)).1 (b.pure _).1 (saturation_le_of_le_saturated hC (b.pure _).1
      (b.map t S)) ?_).symm
  have e := growthRate_eq_image_add_kernel hX t
  have k := b.comap t S ⊥
  rw [b.lift_bot] at k
  rw [← k, (b.pure S).2, (b.pure _).2] at e
  have m := FiniteRankModel.dim_eq_map_add_ker (intMatrixCast ℚ t) S
  rw [(b.pure _).2]; linarith

section GroupAction2
variable {Γ : Type} [Group Γ] (a : SubmoduleModel.GroupAction2 Γ M.toSubmoduleModel) (a' : T.GroupAction2 Γ) (g : Γ)
private theorem equivariant_on_generated (hm : M.mass2 = 1) {𝒰 : Set (M.Sub Unit)}
    (h : ∀ U ∈ 𝒰, a'.app g (b.placeImage U) = b.placeImage ((a.hom g).app Unit U)) {S : M.Sub ι} (hS : SubmoduleModel.Generated 𝒰 ι S) :
    a'.app g (b.placeImage S) = b.placeImage ((a.hom g).app ι S) := by
  have hSubMap : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (X : M.Sub κ),
      b.placeImage (X.comap2 (intMatrixCast ℚ t)) = T.o.pow ι ⊓ (b.placeImage X).comap2 t := fun t X => by
    have := b.comap t ⊤ X; rwa [top_inf_eq, b.lift_top2 hm] at this
  induction hS with
  | gen hU => exact h _ hU
  | bot => rw [b.lift_bot, a'.map_const_bot, SubmoduleModel.Hom.app_bot, b.lift_bot]
  | @inf ι _ A B _ _ ihx2 hIndRight =>
    rw [b.lift_inf2, a'.inf2 g (b.pure A).1.1 (b.pure B).1.1, ihx2, hIndRight, SubmoduleModel.Hom.app_inf, b.lift_inf2]
  | @sup ι _ A B _ _ ihx2 hIndRight =>
    have hX := (b.pure A).1
    have hY := (b.pure B).1
    rw [b.lift_sup_eq_saturation, a'.hom_isSaturated g ((T.C ι).sup_mem hX.1 hY.1) (sup_le hX.2.1 hY.2.1), a'.sup g _
        hX.1 _ hY.1, ihx2, hIndRight,
      SubmoduleModel.Hom.app_sup, b.lift_sup_eq_saturation]
  | @map ι κ _ _ t A _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_intMatrix t
    have hX := (b.pure A).1
    rw [(a.hom g).mapComm, (map_comap_unit_smul_eq hc _ _ ⊥).1, (map_comap_unit_smul_eq hc _ _ ⊥).1, b.lift_map_eq_saturation, b.lift_map_eq_saturation,
      a'.hom_isSaturated g (T.mapMem _ _ hX.1) (map_le_pow_of_le _ hX.2.1), a'.map g _ _ hX.1, ih]
  | @comap ι κ _ _ t B _ ih =>
    obtain ⟨c, t', hc, rfl⟩ := exists_unit_smul_intMatrix t
    rw [(a.hom g).comapComm, (map_comap_unit_smul_eq hc _ ⊥ _).2, (map_comap_unit_smul_eq hc _ ⊥ _).2, hSubMap, hSubMap,
      a'.inf_comap g _ _ base_pow_mem_closed _ (b.pure B).1.1, a'.o, ih]
end GroupAction2

theorem action_frobenius_lift_comm (hm : M.mass2 = 1) {Γ : Type} [Group Γ] (a : SubmoduleModel.GroupAction2 Γ M.toSubmoduleModel)
    (ha : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteRankModel.size2 (M := M) ((a.hom g).app ι S) = FiniteRankModel.size2 S) (a' : T.GroupAction2 Γ)
    {𝒰 : Set (M.Sub Unit)} (gen : ∀ (ι : Type) [Fintype ι], M.approxClosure 𝒰 ι = Set.univ)
    (h : ∀ g, ∀ U ∈ 𝒰, a'.app g (b.placeImage U) = b.placeImage ((a.hom g).app Unit U)) (g : Γ) (S : M.Sub ι) :
    a'.app g (b.placeImage S) = b.placeImage ((a.hom g).app ι S) := by
  let P := fun F : M.Sub ι → T.Sub ι => (∀ S, F S ∈ T.C ι) ∧
    ∀ S S' (φ : ℕ), T.rel (F S) (T.joinShiftedUnit φ (F S')) ≤ ENNReal.ofReal φ * M.rel S S'
  have key : ∀ F G, P F → P G → (∀ B, SubmoduleModel.Generated 𝒰 ι B → F B = G B) → ∀ S, F S ≤ G S := by
    rintro F G ⟨hF, lF⟩ ⟨hG, hGCompat⟩ e S
    refine le_of_le_joinShiftedUnit (hF S) (hG S) fun φ => T.strict (le_antisymm (ENNReal.le_of_forall_pos_le_add
        fun ε hε _ => ?_) bot_le)
    obtain ⟨δ, hDeltaPos, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ φ * δ ≤ ε := ⟨ε / (φ + 1), by positivity, by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [ε.coe_nonneg]⟩
    obtain ⟨B, hB, hd⟩ := (gen ι ▸ Set.mem_univ S : S ∈ M.approxClosure 𝒰 ι) δ hDeltaPos
    have w : T.rel (T.joinShiftedUnit φ (G B)) (T.joinShiftedUnit φ (G S)) ≤ T.rel (G B) (T.joinShiftedUnit φ (G S)) := by
      simpa [Closed2.joinShiftedUnit, sup_assoc] using MeasuredSystem.rel_sup_le _ (G B) (T.joinShiftedUnit φ (G S)) (T.scale2 φ
          (T.o.pow ι))
    calc T.rel (F S) (T.joinShiftedUnit φ (G S)) ≤ T.rel (F S) (T.joinShiftedUnit φ (G B)) + T.rel (T.joinShiftedUnit φ (G B)) (T.joinShiftedUnit φ
        (G S)) :=
          MeasuredSystem.rel_triangle _ _ _ _
      _ ≤ ENNReal.ofReal φ * M.rel S B + ENNReal.ofReal φ * M.rel B S :=
          add_le_add (e B hB ▸ lF S B φ) (w.trans (hGCompat B S φ))
      _ ≤ 0 + ε := by
          rw [← mul_add, FiniteRankModel.rel_eq_ofReal, FiniteRankModel.rel_eq_ofReal, ← ENNReal.ofReal_add
            (ValuedLattice.rel_nonneg _ _) (ValuedLattice.rel_nonneg _ _), ← ValuedLattice.valDist_eq_rel_add_rel,
            ← ENNReal.ofReal_mul (by positivity), zero_add, ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_left hd.le (by positivity)).trans hδ)
  have hPAppFrobenius : P fun S => a'.app g (b.placeImage S) := ⟨fun S => a'.mem g _ (b.pure S).1.1, fun S S' φ => by
    dsimp only
    have hw := (T.C ι).sup_mem (b.pure S').1.1 (T.tensorPow_mem φ _ base_pow_mem_closed)
    rw [Closed2.joinShiftedUnit, ← a'.app_tensorPow_base g φ, ← a'.sup g _ (b.pure S').1.1 _ (T.tensorPow_mem _ _ base_pow_mem_closed), a'.rel g
        _ (b.pure S).1.1 _ hw]
    exact b.rel_le_mul_growth_rate_sub_inf S S' (Nat.cast_nonneg φ)⟩
  have hPFrobeniusApp : P fun S => b.placeImage ((a.hom g).app ι S) := ⟨fun S => (b.pure _).1.1, fun S S' φ =>
    (b.rel_le_mul_growth_rate_sub_inf _ _ (Nat.cast_nonneg φ)).trans_eq (by rw [FiniteRankModel.PreservesDim.rel (ha g)])⟩
  have e := fun B (hB : SubmoduleModel.Generated 𝒰 ι B) => equivariant_on_generated b a a' g hm (h g) hB
  exact le_antisymm (key _ _ hPAppFrobenius hPFrobeniusApp e S) (key _ _ hPFrobeniusApp hPAppFrobenius (fun B hB => (e B hB).symm) S)
end PlaceEmbedding

end AuxiliaryTheory
