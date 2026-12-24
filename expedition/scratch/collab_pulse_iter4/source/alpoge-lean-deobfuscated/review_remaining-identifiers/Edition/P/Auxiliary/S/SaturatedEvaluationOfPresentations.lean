/- Reading edition
Evaluates matrix presentations into saturated subobjects, proves compatibility with meets,
maps, and generators, and constructs a dimension-preserving family of saturated subobjects
from generating data with rank matching.
-/

module
public import P.Auxiliary.S.SubmodulePresentationMatrices
public import P.Auxiliary.S.SaturatedSubobjectLattice
public import P.Analytic.S.SingleModuleReexportA

@[expose] public section

noncomputable section
namespace AuxiliaryTheory
namespace SubmodulePresentations
open SubmoduleModel SubmoduleModel.Sub Matrix Closed2

variable {M : FiniteRankModel.{0} ℚ} {T : Closed2} {A : Type} {U : A → M.Sub Unit} {V : A → T.Sub Unit}
  {ι κ : Type} [Fintype ι] [Fintype κ]

section
variable (pure : ∀ a, T.isIntegralSaturated (V a))
include pure

theorem combine_mem {ρ : Type} [Fintype ρ] (v : Matrix ρ κ ℤ) (a : κ → A) :
    (columnImageSpan v fun i => V (a i)) ∈ T.C ρ ∧ (columnImageSpan v fun i => V (a i)) ≤ T.o.pow ρ :=
  ⟨Finset.sup_induction (T.bot_mem' ρ) (fun _ h _ => (T.C ρ).sup_mem h) fun i _ =>
    T.mapMem _ _ (pure (a i)).1, columnSpan_le_pow v fun i => (pure (a i)).2.1.trans_eq (Closed2.pow_unit _)⟩

omit pure in
theorem eval_eq_map_inf_kernel (d : MatrixPresentation A ι) : d.eval V = ((columnImageSpan d.v fun i => V (d.a i)) ⊓ comap2 d.k ⊥).map d.p := by
  simp only [MatrixPresentation.eval, castMatrix_int]

theorem eval_mem2 (d : MatrixPresentation A ι) : d.eval V ∈ T.C ι ∧ d.eval V ≤ T.o.pow ι := by
  obtain ⟨hC, ho⟩ := combine_mem pure d.v d.a
  exact eval_eq_map_inf_kernel d ▸ ⟨T.mapMem _ _ (T.inf_comap _ _ hC _ (T.bot_mem' _)),
    map_le_pow_of_le _ (inf_le_left.trans ho)⟩

theorem growthRate_saturated_eval_eq_sub (d : MatrixPresentation A ι) : T.growthRate (T.hom_isSaturated (d.eval V)) =
    T.growthRate (T.hom_isSaturated (columnImageSpan (fromRows d.k d.p * d.v) fun i => V (d.a i))) -
      T.growthRate (T.hom_isSaturated (columnImageSpan (d.k * d.v) fun i => V (d.a i))) := by
  obtain ⟨hC, ho⟩ := combine_mem pure d.v d.a
  have h₁ := growth_rate_saturation_rank_nullity (fromRows d.k d.p) hC ho
  have h₂ := growth_rate_saturation_rank_nullity d.k hC ho
  simp only [map_combine, comap_fromRows_bot, ← inf_assoc] at h₁ h₂
  rw [eval_eq_map_inf_kernel]
  linarith [growth_rate_saturation_rank_nullity d.p (T.inf_comap d.k _ hC ⊥ (T.bot_mem' _)) (inf_le_left.trans ho)]

def saturatedEval (d : MatrixPresentation A ι) : IntegralSaturatedSub T ι := saturateSub (d.eval V) (eval_mem2 pure d).1 (eval_mem2 pure d).2

theorem saturatedEval_gen (a : A) : (saturatedEval pure (MatrixPresentation.gen a)).1 = V a :=
  (congrArg T.hom_isSaturated (MatrixPresentation.eval_gen V a)).trans (saturate_eq_of_integralSaturated (pure a))

theorem saturatedEval_inf (d d' : MatrixPresentation A ι) : saturatedEval pure (d.inf2 d') = saturatedEval pure d ⊓ saturatedEval pure d' :=
  Subtype.ext <| (congrArg T.hom_isSaturated (MatrixPresentation.eval_inf V d d')).trans <|
    saturation_inf (eval_mem2 pure d).1 (eval_mem2 pure d).2 (eval_mem2 pure d').1 (eval_mem2 pure d').2

theorem saturatedEval_map (t : Matrix κ ι ℤ) (d : MatrixPresentation A ι) : saturatedEval pure (d.map t) = saturatedMap t (saturatedEval pure d) := by
  refine Subtype.ext ((congrArg T.hom_isSaturated ((MatrixPresentation.eval_map2 V t d).trans ?_)).trans
    (saturation_map_saturation t (eval_mem2 pure d).1 (eval_mem2 pure d).2).symm)
  rw [castMatrix_int]
end

theorem valDist_map_le (t : Matrix κ ι ℚ) (S S' : M.Sub ι) :
    ValuedLattice.dist2 (S.map t : M.Sub κ) (S'.map t) ≤ ValuedLattice.dist2 S S' :=
  ValuedLattice.dist_le_of_val_sub_le (fun _ _ => SubmoduleModel.Sub.map_mono2 t)
    (fun X Y h => by
      show FiniteRankModel.size2 _ - FiniteRankModel.size2 _ ≤ FiniteRankModel.size2 _ - FiniteRankModel.size2 _
      linarith [FiniteRankModel.dim_eq_map_add_ker t X, FiniteRankModel.dim_eq_map_add_ker t Y, FiniteRankModel.dim_mono (inf_le_inf_right (comap2 t (⊥ : M.Sub κ)) h)]) S S'

private theorem columnSpan_eq_span_intMatrixCast {ρ μ : Type} [Fintype ρ] [Fintype μ] (v : Matrix ρ μ ℤ) (W : μ → M.Sub Unit) :
    columnSpan v W = columnImageSpan (intMatrixCast ℚ v) W := by rw [FiniteRankModel.combine_eq_iSup]; rfl

theorem exists_val_preserving_lift (gen : ∀ (ι : Type) [Fintype ι], M.approxClosure (Set.range U) ι = Set.univ)
    (pure : ∀ a, T.isIntegralSaturated (V a)) (top : ∃ a, U a = ⊤)
    (rk : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ ℤ) (a : κ → A),
      T.growthRate (T.hom_isSaturated (columnImageSpan v fun i => V (a i))) = FiniteRankModel.size2 (columnSpan v fun i => U (a i))) :
    ∃ f : ∀ (ι : Type) [Fintype ι], M.Sub ι → IntegralSaturatedSub T ι, (∀ a, (f Unit (U a)).1 = V a) ∧
      (∀ (ι : Type) [Fintype ι] (S : M.Sub ι), T.growthRate (f ι S).1 = FiniteRankModel.size2 S) ∧
      (∀ (ι : Type) [Fintype ι] (S S' : M.Sub ι), f ι (S ⊓ S') = f ι S ⊓ f ι S') ∧
      ∀ (ι κ : Type) [Fintype ι] [Fintype κ] (t : Matrix κ ι ℤ) (S : M.Sub ι),
        f κ (S.map (intMatrixCast ℚ t)) = saturatedMap t (f ι S) := by
  have dense (ι : Type) [Fintype ι] (S : M.Sub ι) : S ∈ ValuedLattice.valClosure {S | ∃ d : MatrixPresentation A ι, d.eval U = S} :=
    fun ε hε => ((gen ι).ge trivial ε hε).imp fun _ ⟨hB, controlled_approx_of_same_point⟩ => ⟨MatrixPresentation.exists_presentation_of_generated top hB, controlled_approx_of_same_point⟩
  have key (ι : Type) [Fintype ι] : ∃ f : M.Sub ι → IntegralSaturatedSub T ι, (∀ d : MatrixPresentation A ι, f (d.eval U) = saturatedEval pure d) ∧
      (∀ S, ValuedLattice.val (f S) = ValuedLattice.val S) ∧ ∀ S S', f (S ⊓ S') = f S ⊓ f S' := by
    obtain ⟨f, ext, val, inf⟩ := ValuedLattice.reduction_baseChange (L := M.Sub ι) (L' := IntegralSaturatedSub T ι)
      (P := fun S X => ∃ d : MatrixPresentation A ι, d.eval U = S ∧ saturatedEval pure d = X)
      (by
        rintro _ _ ⟨d, rfl, rfl⟩
        show T.growthRate (T.hom_isSaturated _) = FiniteRankModel.size2 _
        rw [growthRate_saturated_eval_eq_sub pure, MatrixPresentation.exists_dim_formula U d, rk, rk, columnSpan_eq_span_intMatrixCast, columnSpan_eq_span_intMatrixCast])
      (by
        rintro _ _ _ _ ⟨d, rfl, rfl⟩ ⟨d', rfl, rfl⟩
        exact ⟨d.inf2 d', MatrixPresentation.eval_inf U d d', saturatedEval_inf pure d d'⟩)
      (fun S ε hε => (dense ι S ε hε).elim fun B ⟨⟨d, hd⟩, controlled_approx_of_same_point⟩ => ⟨B, ⟨_, d, hd, rfl⟩, controlled_approx_of_same_point⟩)
    exact ⟨f, fun d => ext _ _ ⟨d, rfl, rfl⟩, val, inf⟩
  have iso (ι : Type) [Fintype ι] (S S' : M.Sub ι) :
      ValuedLattice.dist2 ((key ι).choose S) ((key ι).choose S') = ValuedLattice.dist2 S S' := by
    obtain ⟨-, val, inf⟩ := (key ι).choose_spec
    simp only [ValuedLattice.dist_eq_val_sub_two_inf, ← inf, val]
  refine ⟨fun ι _ => (key ι).choose, fun a => ?_, fun ι _ => (key ι).choose_spec.2.1,
    fun ι _ => (key ι).choose_spec.2.2, fun ι κ _ _ t S => ValuedLattice.eq_of_agree_on_dense (dense ι)
      (fun X Y => (iso κ _ _).trans_le (valDist_map_le _ X Y)) (fun X Y => (dist_saturatedMap_le t _ _).trans_eq (iso ι X Y)) ?_ S⟩
  · dsimp only
    rw [← MatrixPresentation.eval_gen U a, (key Unit).choose_spec.1, saturatedEval_gen]
  · rintro _ ⟨d, rfl⟩
    rw [← MatrixPresentation.eval_map2, (key κ).choose_spec.1, (key ι).choose_spec.1, saturatedEval_map]

end SubmodulePresentations
end AuxiliaryTheory
