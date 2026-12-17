/- Reading edition
Defines stacked submodules over a product of submodule systems, shows the construction
commutes with lattice operations, maps and sigma constructions, and builds rank
realizations via ultraproducts and finite restrictions.
-/

module

public import P.Auxiliary.S.SigmaMatrixSubmoduleIdentities

@[expose] public section

open Matrix Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace AuxiliaryTheory.PlanarValuation.OrderedRankRealization
open SubmoduleModel SubmoduleModel.Sub

section prod
variable {I : Type} {M : I → SubmoduleModel.{0} ℚ} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

def stackSubmodules (S : ∀ i, (M i).Sub ι) : (SubmoduleModel.stack M).Sub ι :=
  ⟨Submodule.comap (LinearMap.pi fun i => LinearMap.pi fun k =>
      (LinearMap.proj i : (∀ i, (M i).W) →ₗ[ℚ] (M i).W) ∘ₗ LinearMap.proj k)
      (Submodule.pi Set.univ fun i => (S i).1),
    S, fun _ => ⟨fun h i => h i trivial, fun h i _ => h i⟩⟩

omit [Fintype ι] in
theorem mem_stack_submodules (S : ∀ i, (M i).Sub ι) (x : ι → ∀ i, (M i).W) :
    x ∈ (stackSubmodules S).1 ↔ ∀ i, (fun k => x k i) ∈ (S i).1 :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩

omit [Fintype κ] in
theorem matrix_action_apply_component (t : Matrix κ ι ℚ) (x : ι → ∀ i, (M i).W) (i : I) :
    (fun k => act2 (∀ i, (M i).W) t x k i) = act2 (M i).W t fun k => x k i := by
  funext k; simp [act2, Finset.sum_apply]

theorem stack_submodules_bot : stackSubmodules (fun i => (⊥ : (M i).Sub ι)) = ⊥ :=
  ext2 fun x => (mem_stack_submodules _ x).trans <| by
    simp [funext_iff, forall_comm (α := I)]
    exact ⟨fun h k => funext (h k), fun h k i => congrFun (h k) i⟩

theorem stack_submodules_top : stackSubmodules (fun i => (⊤ : (M i).Sub ι)) = ⊤ :=
  ext2 fun x => (mem_stack_submodules _ x).trans (by simp)

theorem stack_submodules_inf (S T : ∀ i, (M i).Sub ι) :
    stackSubmodules (fun i => S i ⊓ T i) = stackSubmodules S ⊓ stackSubmodules T :=
  ext2 fun x => (mem_stack_submodules _ x).trans <| by
    simp [forall_and]; exact (and_congr (mem_stack_submodules S x) (mem_stack_submodules T x)).symm

theorem stack_submodules_sup (S T : ∀ i, (M i).Sub ι) :
    stackSubmodules (fun i => S i ⊔ T i) = stackSubmodules S ⊔ stackSubmodules T := by
  refine ext2 fun x => (mem_stack_submodules _ x).trans ?_
  simp only [val_sup, Submodule.mem_sup]
  constructor
  · intro h; choose y hy z hz e using h
    exact ⟨fun k i => y i k, (mem_stack_submodules S _).2 hy, fun k i => z i k, (mem_stack_submodules T _).2 hz,
      funext fun k => funext fun i => congrFun (e i) k⟩
  · rintro ⟨y, hy, z, hz, rfl⟩ i
    exact ⟨_, (mem_stack_submodules S y).1 hy i, _, (mem_stack_submodules T z).1 hz i, rfl⟩

theorem stack_submodules_map (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub ι) :
    stackSubmodules (fun i => (S i).map t) = (stackSubmodules S).map t := by
  refine ext2 fun x => (mem_stack_submodules _ x).trans ?_
  simp only [val_map, Submodule.mem_map]
  constructor
  · intro h; choose y hy e using h
    refine ⟨fun k i => y i k, (mem_stack_submodules S _).2 hy, funext fun k => funext fun i => ?_⟩
    exact (congrFun (matrix_action_apply_component t (fun k i => y i k) i) k).trans (congrFun (e i) k)
  · rintro ⟨y, hy, rfl⟩ i
    exact ⟨_, (mem_stack_submodules S y).1 hy i, (matrix_action_apply_component t y i).symm⟩

theorem stack_submodules_comap (t : Matrix κ ι ℚ) (S : ∀ i, (M i).Sub κ) :
    stackSubmodules (fun i => (S i).comap2 t) = (stackSubmodules S).comap2 t :=
  ext2 fun x => (mem_stack_submodules _ x).trans <| Iff.symm <| (mem_stack_submodules S _).trans <|
    forall_congr' fun i => by
      rw [show (fun k => act2 (SubmoduleModel.stack M).W t x k i) = _ from matrix_action_apply_component t x i]; rfl

private theorem stack_submodules_finset_sup {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    stackSubmodules (fun i => s.sup fun j => F j i) = s.sup fun j => stackSubmodules (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact stack_submodules_bot
  | cons a s _ ih => simp only [Finset.sup_cons]; rw [stack_submodules_sup, ih]

private theorem stack_submodules_finset_inf {J : Type} (s : Finset J) (F : J → ∀ i, (M i).Sub ι) :
    stackSubmodules (fun i => s.inf fun j => F j i) = s.inf fun j => stackSubmodules (F j) := by
  induction s using Finset.cons_induction with
  | empty => exact stack_submodules_top
  | cons a s _ ih => simp only [Finset.inf_cons]; rw [stack_submodules_inf, ih]

theorem stack_column_image (q : Matrix μ ι ℚ) (U : ι → ∀ i, (M i).Sub Unit) :
    stackSubmodules (fun i => span2 q fun j => U j i) = span2 q fun j => stackSubmodules (U j) :=
  (stack_submodules_finset_sup _ _).trans (congrArg _ (funext fun _ => stack_submodules_map _ _))

theorem stack_row_preimage (p : Matrix κ μ ℚ) (K : κ → ∀ i, (M i).Sub Unit) :
    stackSubmodules (fun i => matrixComapInf p fun j => K j i) = matrixComapInf p fun j => stackSubmodules (K j) :=
  (stack_submodules_finset_inf _ _).trans (congrArg _ (funext fun _ => stack_submodules_comap _ _))
end prod

variable {C R : Type} [Preorder C] [Preorder R] (r : OrderedMatrixRank C R)

theorem realization_of_eventual_relations {I : Type} (𝒰 : Ultrafilter I)
    (hc : ∃ s : ℕ → Set I, (∀ n, s n ∈ 𝒰) ∧ ⋂ n, s n = ∅)
    (M : I → MeasuredSystem.{0} ℚ) (U : C → ∀ i, (M i).toSubmoduleModel.Sub Unit) (K : R → ∀ i, (M i).toSubmoduleModel.Sub Unit)
    (hU : ∀ a a', a ≤ a' → ∀ᶠ i in (𝒰 : Filter I), U a i ≤ U a' i)
    (hK : ∀ b b', b ≤ b' → ∀ᶠ i in (𝒰 : Filter I), K b i ≤ K b' i)
    (hN : ∀ {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] (a : ι → C) (b : κ → R)
      (p : Matrix κ μ ℚ) (q : Matrix μ ι ℚ), ∀ᶠ i in (𝒰 : Filter I),
        (M i).rel (span2 q fun j => U (a j) i) (matrixComapInf p fun k => K (b k) i) = r.N b a (p * q)) :
    Nonempty (RankRealization r) := by
  obtain ⟨N, φ, -, hφ⟩ := FiniteRankModel.exists_strict_limit_rel_of_mem_iff 𝒰 M hc
  have lim {ι : Type} [Fintype ι] (S T : ∀ i, (M i).toSubmoduleModel.Sub ι) (v : ℝ≥0∞)
      (h : ∀ᶠ i in (𝒰 : Filter I), (M i).rel (S i) (T i) = v) :
      N.rel (φ.app ι (stackSubmodules S)) (φ.app ι (stackSubmodules T)) = v :=
    tendsto_nhds_unique (hφ ι S T _ _ (mem_stack_submodules S) (mem_stack_submodules T))
      (tendsto_const_nhds.congr' (h.mono fun _ e => e.symm))
  refine ⟨⟨N, fun a => φ.app Unit (stackSubmodules (U a)), fun b => φ.app Unit (stackSubmodules (K b)),
    fun a a' e => N.strict (lim _ _ 0 ((hU a a' e).mono fun _ => (M _).rel_eq_zero_of_le)),
    fun b b' e => N.strict (lim _ _ 0 ((hK b b' e).mono fun _ => (M _).rel_eq_zero_of_le)),
    fun a b p q => ?_⟩⟩
  exact (congrArg₂ N.rel (by rw [stack_column_image, hom_column_image]; rfl)
    (by rw [stack_row_preimage, hom_apply_row_constraints]; rfl)).trans (lim _ _ _ (hN a b p q))

def genericFiberProjection (s : Finset C) : s →o C := ⟨Subtype.val, fun _ _ h => h⟩

theorem realization_of_finite_restrictions
    (h : ∀ (s : Finset C) (t : Finset R), Nonempty (RankRealization (r.pull (genericFiberProjection s) (genericFiberProjection t)))) :
    Nonempty (RankRealization r) := by
  classical
  let ρ := fun i : Finset C × Finset R × ℕ => (h i.1 i.2.1).some
  let 𝒰 := Ultrafilter.of (atTop : Filter (Finset C × Finset R × ℕ))
  have ev (x : Finset C × Finset R × ℕ) : ∀ᶠ i in (𝒰 : Filter _), x ≤ i :=
    Ultrafilter.of_le _ (eventually_ge_atTop x)
  refine realization_of_eventual_relations r 𝒰 ⟨fun n => {i | n ≤ i.2.2}, fun n => (ev (∅, ∅, n)).mono
      fun _ e => e.2.2, Set.eq_empty_of_forall_notMem fun i hi => by
        simpa using Set.mem_iInter.1 hi (i.2.2 + 1)⟩ (fun i => (ρ i).M.toMeasuredSystem)
    (fun a i => if ha : a ∈ i.1 then (ρ i).U ⟨a, ha⟩ else ⊥)
    (fun b i => if hb : b ∈ i.2.1 then (ρ i).K ⟨b, hb⟩ else ⊤) (fun a a' e => ?_) (fun b b' e => ?_)
    fun a b p q => ?_
  · filter_upwards [ev ({a, a'}, ∅, 0)] with i hi
    simp only [hi.1 (by simp : a ∈ _), hi.1 (by simp : a' ∈ _), ↓reduceDIte]
    exact (ρ i).monoLeft e
  · filter_upwards [ev (∅, {b, b'}, 0)] with i hi
    simp only [hi.2.1 (by simp : b ∈ _), hi.2.1 (by simp : b' ∈ _), ↓reduceDIte]
    exact (ρ i).monoRight e
  · filter_upwards [ev (Finset.univ.image a, Finset.univ.image b, 0)] with i hi
    have ha j : a j ∈ i.1 := hi.1 (by simp)
    have hb k : b k ∈ i.2.1 := hi.2.1 (by simp)
    simp only [ha, hb, ↓reduceDIte]
    exact (ρ i).rel_eq (fun j => ⟨a j, ha j⟩) (fun k => ⟨b k, hb k⟩) p q

end AuxiliaryTheory.PlanarValuation.OrderedRankRealization
