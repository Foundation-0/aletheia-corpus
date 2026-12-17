/- Reading edition
Characterizes endomorphism-invariant submodules as images of split matrices, computes
dimensions of stacks and injective images, defines the doubling construction with halved
dimension, and proves dimension preservation and independence results.
-/

module
public import P.Auxiliary.I.IndependentSystemsGenericFiberAdditivity
public import P.Auxiliary.P.PowerSubmoduleSystemsViaFlattening
public import P.Auxiliary.I.InvariantSubspacesAndIdempotents
import P.Auxiliary.D.DimensionPreservingHomTransfer

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinaryValuation
open LocalModels SubmoduleModel FiniteRankModel
variable {K : Type} [Field K] {ι μ κ : Type} [Fintype ι] [Fintype μ] [Fintype κ]

theorem exists_split_matrix_of_invariant {W : Type} [AddCommGroup W] [Module K W] (T : Submodule K (μ → W))
    (hT : ∀ f : Module.End K W, ∀ x ∈ T, (fun i => f (x i)) ∈ T) :
    ∃ (r : ℕ) (t : Matrix μ (Fin r) K) (s : Matrix (Fin r) μ K), s * t = 1 ∧ T = Submodule.map (act2 W t) ⊤ := by
  classical
  let L : W → (μ → K) →ₗ[K] (μ → W) := fun w => LinearMap.pi fun i => (LinearMap.proj i).smulRight w
  let B := ⨅ w, T.comap (L w)
  let b := Module.finBasis K B
  let t : Matrix μ (Fin (Module.finrank K B)) K := Matrix.of fun i j => (b j : μ → K) i
  have inj : LinearMap.ker (Matrix.toLin' t) = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun v v' e => b.equivFun.symm.injective (Subtype.ext (funext fun i => ?_))
    simpa [Matrix.mulVec, dotProduct, mul_comm, t] using congrFun e i
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective _ inj
  refine ⟨_, t, LinearMap.toMatrix' g, by
    rw [← LinearMap.toMatrix'_toLin' t, ← LinearMap.toMatrix'_comp, hg, LinearMap.toMatrix'_id], ?_⟩
  have hU : ∀ c ∈ B, ∀ w : W, (fun i => c i • w) ∈ Submodule.map (act2 W t) ⊤ := fun c hc w => by
    refine ⟨fun j => b.repr ⟨c, hc⟩ j • w, trivial, funext fun i => ?_⟩
    have h := congrFun (congrArg Subtype.val (b.sum_repr ⟨c, hc⟩)) i
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    simp [arithmeticAction_apply, ← h, Finset.sum_smul, smul_smul, t, mul_comm]
  refine le_antisymm (fun x hx => ?_) ?_
  · let E := Submodule.span K (Set.range x)
    have : Module.Finite K E := FiniteDimensional.span_of_finite K (Set.finite_range x)
    let e := Module.finBasis K E
    choose φ hφ using fun k => LinearMap.exists_extend (e.coord k)
    have hx' : x = ∑ k, fun i => φ k (x i) • (e k : W) := funext fun i => by
      have h := congrArg Subtype.val (e.sum_repr ⟨x i, Submodule.subset_span ⟨i, rfl⟩⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h
      conv_lhs => rw [← h]
      simp [Finset.sum_apply, ← e.coord_apply, ← LinearMap.congr_fun (hφ _)]
    exact hx' ▸ Submodule.sum_mem _ fun k _ => hU _ ((Submodule.mem_iInf _).2 fun w => hT ((φ k).smulRight w) x hx) _
  · rintro _ ⟨y, -, rfl⟩
    convert T.sum_mem (t := Finset.univ) fun j _ => (Submodule.mem_iInf _).1 (b j).2 (y j)
    funext i
    simp [arithmeticAction_apply, t, L, Finset.sum_apply]

theorem mem_vectorTimesRow_iff {M : SubmoduleModel.{0} K} {S : M.Sub ι} {T : M.Sub μ} {x : ι × μ → M.W} :
    x ∈ (S.vectorTimesRow T).1 ↔ (∀ k, (fun i => x (i, k)) ∈ S.1) ∧ ∀ i, (fun k => x (i, k)) ∈ T.1 := by
  show x ∈ (Sub.stack fun _ => S).1 ∧ x ∈ (Sub.comap2 _ (Sub.stack fun _ => T)).1 ↔ _
  refine and_congr Sub.mem_pi2 (Sub.mem_comap2.trans (Sub.mem_pi2.trans (forall_congr' fun i =>
    iff_of_eq (congrArg (· ∈ T.1) (funext fun k => ?_)))))
  change ∑ q : ι × μ, _ = _
  rw [Finset.sum_eq_single (i, k) (fun q _ h => by simp [Prod.ext_iff] at h ⊢; tauto) (by simp)]
  simp

variable {M : FiniteRankModel.{0} K} {ρ : Type} [Fintype ρ]

open Classical in
def blockDiagonalLift (ι : Type) (t : Matrix (μ × κ) ρ K) : Matrix ((ι × μ) × κ) (ι × ρ) K :=
  fun p q => if q.1 = p.1.1 then t (p.1.2, p.2) q.2 else 0

omit [Fintype μ] [Fintype κ] in
theorem blockDiagonalLift_apply_slice (t : Matrix (μ × κ) ρ K) (z : ι × ρ → M.W) (i : ι) :
    (fun q : μ × κ => act2 M.W (blockDiagonalLift ι t) z ((i, q.1), q.2)) = act2 M.W t fun j => z (i, j) := by
  funext q
  simp only [arithmeticAction_apply, blockDiagonalLift, Fintype.sum_prod_type, ite_smul, zero_smul]
  rw [Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)]
  simp

omit [Fintype ι] in
theorem arithmeticAction_mem_of_terms {A : M.Sub ι} (c : ρ → K) {z : ι → ρ → M.W} (hz : ∀ j, (fun i => z i j) ∈ A.1) :
    (fun i => ∑ j, c j • z i j) ∈ A.1 := by
  convert A.1.sum_mem (t := Finset.univ) fun j _ => A.1.smul_mem (c j) (hz j)
  simp [Finset.sum_apply]

variable [DecidableEq ρ] {t : Matrix (μ × κ) ρ K} {s : Matrix ρ (μ × κ) K}

private theorem eq_zero_of_left_inverse_matrix {W : Type} [AddCommGroup W] [Module K W] {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq β] {a : Matrix α β K} {c : Matrix β α K} (h : c * a = 1) (x : β → W) (hx : act2 W a x = 0) :
    x = 0 := by
  rw [← arithmeticAction_one_apply (R := K) x, ← h, ← arithmeticAction_comp_apply, hx, map_zero]

theorem flat_tensor_eq_blockDiagonal_map (h : s * t = 1) (A : M.Sub ι) {T : (M.toSubmoduleModel.power2 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    flat ((replicateSub κ A).vectorTimesRow T) = (Sub.stack fun _ : ρ => A).map (blockDiagonalLift ι t) := by
  refine Sub.ext fun y => ⟨fun hy => ?_, ?_⟩
  · obtain ⟨hc, hr⟩ := mem_vectorTimesRow_iff.1 (mem_flat.1 hy)
    choose z _ hz using fun i =>
      Sub.mem_map2.1 (hT ▸ (mem_flat.2 (hr i) : (fun q : μ × κ => y ((i, q.1), q.2)) ∈ (flat T).1))
    refine ⟨fun p => z p.1 p.2, Sub.mem_pi2.2 fun j => ?_, funext fun p => ?_⟩
    · convert arithmeticAction_mem_of_terms (A := A) (s j) (z := fun i q => y ((i, q.1), q.2)) fun q => mem_replicate_sub.1 (hc q.1) q.2
      rw [← arithmeticAction_one_apply (R := K) (z _), ← h, ← arithmeticAction_comp_apply, hz]; rfl
    · exact congrFun ((blockDiagonalLift_apply_slice t (fun p => z p.1 p.2) p.1.1).trans (hz p.1.1)) (p.1.2, p.2)
  · rintro ⟨z, hz, rfl⟩
    refine mem_flat.2 (mem_vectorTimesRow_iff.2 ⟨fun m => mem_replicate_sub.2 fun k => ?_, fun i => ?_⟩)
    · convert arithmeticAction_mem_of_terms (t (m, k)) fun j => Sub.mem_pi2.1 hz j using 1
      exact funext fun i => congrFun (blockDiagonalLift_apply_slice t z i) (m, k)
    · have : (fun q : μ × κ => act2 M.W (blockDiagonalLift ι t) z ((i, q.1), q.2)) ∈ (flat T).1 := by
        rw [hT]; exact ⟨_, trivial, (blockDiagonalLift_apply_slice t z i).symm⟩
      exact mem_flat.1 this

theorem dim_stack_const (ρ : Type) [Fintype ρ] (A : M.Sub ι) :
    size2 (M := M) (Sub.stack fun _ : ρ => A) = Fintype.card ρ * size2 A := by
  simp [dim_prod]

theorem dim_map_of_injective (t : Matrix μ ι K) (h : ∀ x, act2 M.W t x = 0 → x = 0) (A : M.Sub ι) :
    size2 (M := M) (A.map t) = size2 A := by
  have e : Sub.comap2 t (⊥ : M.Sub μ) = ⊥ := Sub.ext fun x => by
    simpa [Sub.mem_bot2, Sub.mem_comap2] using ⟨h x, fun hx => hx ▸ map_zero _⟩
  rw [dim_eq_map_add_ker t A, e, inf_bot_eq, dim_bot, add_zero]

theorem dim_flat_tensor_of_split_image (h : s * t = 1) (A : M.Sub ι) {T : (M.toSubmoduleModel.power2 κ).Sub μ} (hT : flat T = Sub.map t ⊤) :
    size2 (M := M) (flat ((replicateSub κ A).vectorTimesRow T)) = Fintype.card ρ * size2 A := by
  rw [flat_tensor_eq_blockDiagonal_map h A hT, dim_map_of_injective _ (fun z hz => funext fun p => congrFun (eq_zero_of_left_inverse_matrix h _
    ((blockDiagonalLift_apply_slice t z p.1).symm.trans (funext fun q => congrFun hz _))) p.2), dim_stack_const]

theorem dim_map_top_of_left_inverse (h : s * t = 1) : size2 (M := M) (Sub.map t ⊤) = Fintype.card ρ * M.mass2 := by
  rw [dim_map_of_injective t (eq_zero_of_left_inverse_matrix h) ⊤, dim_top]

def doubledModel (M : FiniteRankModel.{0} K) : FiniteRankModel.{0} K := (M.power2 (Fin 2)).rescale (1 / 2) (by norm_num)

theorem dim_doubled_eq_half_flat (A : (M.toSubmoduleModel.power2 (Fin 2)).Sub ι) : size2 (M := doubledModel M) A = size2 (M := M) (flat A) / 2 :=
  (dimension_rescale (M.power2 (Fin 2)) (1 / 2) _ A).trans (by rw [dimension_power_eq_flat]; push_cast; ring)

def doublingHom (M : FiniteRankModel.{0} K) : M.toSubmoduleModel.Hom (doubledModel M).toSubmoduleModel := replicateHom M.toSubmoduleModel (Fin 2)

theorem dim_doublingHom (A : M.Sub ι) : size2 (M := doubledModel M) ((doublingHom M).app ι A) = size2 A := by
  refine (dim_doubled_eq_half_flat (M := M) ((doublingHom M).app ι A)).trans ?_
  show size2 (flat (replicateSub (Fin 2) A)) / 2 = _
  simp [flat_replicate_sub, dim_stack_const]

theorem indep_doublingHom_of_invariant (hM : M.mass2 = 1) {𝒰 : Set ((doubledModel M).Sub Unit)}
    (h : ∀ f : Module.End K M.W, ∀ U ∈ 𝒰, U.BoundedTensorSublattice (f.compLeft (Fin 2))) :
    Indep (Set.range ((doublingHom M).app Unit)) 𝒰 := by
  intro ι' μ' _ _ S T hS hT
  obtain ⟨A, -, rfl⟩ := exists_generated_preimage2 (doublingHom M) (𝒱 := Set.univ) (𝒰 := Set.range ((doublingHom M).app Unit))
    (fun U hU => let ⟨V, e⟩ := hU; ⟨V, trivial, e⟩) hS
  obtain ⟨r, t, s, hst, e⟩ := exists_split_matrix_of_invariant (flat T).1 fun f x hx =>
    Generated.bounded_images_form_sublattice (h f) hT (fun m k => x (m, k)) hx
  have hT' : flat T = Sub.map t ⊤ := Subtype.ext e
  rw [dim_doublingHom, dim_doubled_eq_half_flat (M := M) T, dim_doubled_eq_half_flat (M := M) (((doublingHom M).app ι' A).vectorTimesRow T)]
  change size2 (flat ((replicateSub (Fin 2) A).vectorTimesRow T)) / 2 = _
  rw [dim_flat_tensor_of_split_image hst A hT', hT', dim_map_top_of_left_inverse hst, hM]; ring
end AuxiliaryTheory.PrimeCoordinates.BinaryValuation
