/- Reading edition
Proves closure properties and an induction principle for generated subobjects of a cone
input, shows that finiteness of basic filtrations survives standard operations, and checks
that reduction at a prime commutes with these constructions.
-/

module

public import P.Auxiliary.C.ConeInputHeightAxiomsPart2
import P.Auxiliary.G.GeneratedFamilyFiniteLatticeClosure
import P.Auxiliary.C.ClosureUnderIntegerMatrixOperations
import P.Auxiliary.F.FiltrationSupportAndDensity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem top_mem_basicSubs (A : ArithmeticModel) : (⊤ : A.M.Sub Unit) ∈ A.basicSubs := A.toEquivariantModel.top_mem_basicSubs
theorem bot_mem_basicSubs (A : ArithmeticModel) : (⊥ : A.M.Sub Unit) ∈ A.basicSubs := A.toEquivariantModel.bot_mem_basicSubs
theorem generated_of_mem {U : A.M.Sub Unit} (h : U ∈ A.basicSubs) : A.Generated U := .gen h
theorem generated_bot : A.Generated (⊥ : A.M.Sub ι) := .bot ι
theorem generated_top : A.Generated (⊤ : A.M.Sub ι) := .top ι
theorem generated_inf {S S' : A.M.Sub ι} (h : A.Generated S) (h' : A.Generated S') : A.Generated (S ⊓ S') := h.inf h'
theorem generated_sup {S S' : A.M.Sub ι} (h : A.Generated S) (h' : A.Generated S') : A.Generated (S ⊔ S') := h.sup h'
theorem generated_map (t : Matrix κ ι ℚ) {S : A.M.Sub ι} (h : A.Generated S) : A.Generated (S.map t : A.M.Sub κ) :=
  h.map t
theorem generated_comap (t : Matrix κ ι ℚ) {S : A.M.Sub κ} (h : A.Generated S) :
    A.Generated (S.comap2 t : A.M.Sub ι) :=
  h.comap t
theorem generated_inf_ker (t : Matrix κ ι ℤ) {S : A.M.Sub ι} (h : A.Generated S) : A.Generated (infKer t S) :=
  h.inf (.comap _ (.bot _))
theorem generated_direct_sum {S : A.M.Sub ι} {S' : A.M.Sub κ} (h : A.Generated S) (h' : A.Generated S') :
    A.Generated (blockSum2 S S') :=
  h.blockSum h'
theorem generated_stack {J : Type} [Fintype J] {S : J → A.M.Sub ι} (h : ∀ j, A.Generated (S j)) :
    A.Generated (SubmoduleModel.Sub.stack S : A.M.Sub (ι × J)) := .stack h
theorem generated_iInf {J : Type} [Finite J] {S : J → A.M.Sub ι} (h : ∀ j, A.Generated (S j)) :
    A.Generated (⨅ j, S j) := by
  have := Fintype.ofFinite J; exact Finset.inf_univ_eq_iInf S ▸ .finset_inf _ fun j _ => h j
theorem generated_sigma_tensor2 {U : ι → A.M.Sub Unit} (h : ∀ j, A.Generated (U j)) : A.Generated (LocalModels.productSub U) :=
  generated_iInf fun j => (h j).comap _
theorem generated_action (g : finiteRenamingGroup CoordSlot) {S : A.M.Sub ι} (h : A.Generated S) : A.Generated ((A.act.hom g).app ι S) :=
  h.act2 g
theorem generated_induction {P : ∀ (ι : Type) [Fintype ι], A.M.Sub ι → Prop}
    (step : ∀ U ∈ A.basicSubs, P Unit U)
    (hsum : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub ι) (S' : A.M.Sub κ),
      A.Generated S → A.Generated S' →
      P ι S → P κ S' → P (ι ⊕ κ) (blockSum2 S S'))
    (hReindex8 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (S : A.M.Sub ι),
      A.Generated S → P ι S → P κ (perm_matrix e S))
    (hCommutantTop : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) (S : A.M.Sub ι), A.Generated S →
      Function.Injective g.mulVec → P ι S → P κ (mapIntMatrix g S))
    (hCut3 : ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (S : A.M.Sub (ι ⊕ κ)), A.Generated S → P (ι ⊕ κ) S →
      P κ (flat S) ∧ P ι (sharp_inequalities_and_all_degrees S))
    {S : A.M.Sub ι} (h : A.Generated S) : P ι S := by
  have hQ : GenerationClosure fun ι [Fintype ι] S => A.Generated S ∧ P ι S :=
    ⟨⟨generated_top, step _ A.toEquivariantModel.top_mem_basicSubs⟩,
      fun ⟨a, p⟩ ⟨b, q⟩ => ⟨a.blockSum b, hsum _ _ a b p q⟩,
      fun e _ ⟨a, p⟩ => ⟨a.map _, hReindex8 e _ a p⟩, fun g _ hg ⟨a, p⟩ => ⟨a.map _, hCommutantTop g _ a hg p⟩,
      fun ⟨a, p⟩ => ⟨a.comap _, (hCut3 _ a p).1⟩, fun ⟨a, p⟩ => ⟨a.map _, (hCut3 _ a p).2⟩⟩
  exact (hQ.of_generated (fun U hU => ⟨.gen hU, step U hU⟩) h).2
variable {y z : A.M.F}
theorem isFiniteBasic.of_finite_step_set {s : Set (A.M.Sub Unit)} (fin : s.Finite) (hs : ∀ S ∈ s, A.Generated S)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ y.step a ∈ s) : A.isFiniteBasic y :=
      ⟨((fin.insert ⊥).insert ⊤).subset (Set.range_subset_iff.2 fun a => by
  rcases h a with e | e | e <;> simp [e]),
  fun a => by rcases h a with e | e | e <;> simp_all [generated_top, generated_bot]⟩
theorem isFiniteBasic.of_step_range_subset (hz : A.isFiniteBasic z)
    (h : ∀ a, y.step a = ⊤ ∨ y.step a = ⊥ ∨ ∃ b, z.step b = y.step a) :
    A.isFiniteBasic y := isFiniteBasic.of_finite_step_set hz.1 (Set.forall_mem_range.2 hz.2) h
theorem isFiniteBasic.topPath : A.isFiniteBasic 0 := isFiniteBasic.of_finite_step_set Set.finite_empty (by simp) fun a => by
  rw [Filtration2.zero_step]; split_ifs <;> simp
theorem isFiniteBasic.indicator2 {S : A.M.Sub Unit} (h : A.Generated S) : A.isFiniteBasic (Filtration2.indicator2 S) :=
  isFiniteBasic.of_finite_step_set (Set.finite_singleton S) (by simpa) fun a => by
  rw [Filtration2.step_indicator]; aesop
theorem isFiniteBasic.smul (h : A.isFiniteBasic y) (ξ : ℝ≥0) : A.isFiniteBasic (ξ • y) := h.of_step_range_subset fun a => by
  rcases eq_or_ne ξ 0 with rfl | hξ
  · rw [MetricCone.zero_smul2, Filtration2.zero_step]; split_ifs <;> simp
  · exact .inr (.inr ⟨_, (Filtration2.smul_step_of_ne_zero hξ y a).symm⟩)
theorem isFiniteBasic.translate2 (h : A.isFiniteBasic y) (c : ℝ) : A.isFiniteBasic (y.translate2 c) :=
  h.of_step_range_subset fun a => .inr (.inr ⟨_, rfl⟩)
theorem isFiniteBasic.truncate2 (h : A.isFiniteBasic y) (a : ℝ≥0) : A.isFiniteBasic (y.truncate2 a) := h.of_step_range_subset fun a => by
  rw [Filtration2.step_truncate]; aesop
theorem isFiniteBasic.discretize (h : A.isFiniteBasic y) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) : A.isFiniteBasic (y.discretize δ θ hδ) :=
  h.of_step_range_subset fun a => .inr (.inr ⟨_, rfl⟩)
theorem isFiniteBasic.modularAction (h : A.isFiniteBasic y) (g : finiteRenamingGroup CoordSlot) : A.isFiniteBasic (A.toEquivariantModel.modularAction g y) :=
  ⟨(h.1.image _).subset (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩),
    fun a => (h.2 a).act2 g⟩
theorem isFiniteBasic.box (h : A.isFiniteBasic y) (h' : A.isFiniteBasic z) : A.isFiniteBasic (y ⊞₂ z) := ⟨Filtration2.merge_finite_range h.1 h'.1,
  Filtration2.merge_step_mem (fun _ => FiniteRankModel.generated_sSup) (fun _ => FiniteRankModel.generated_sInf) h.1 h'.1 h.2 h'.2⟩
theorem eventually_generated {S : A.M.Sub ι} (h : A.Generated S) :
    ∀ᶠ I : Finset CoordSlot in atTop, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I) ι S := by
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact eventually_atTop.2 ⟨I, fun J hILeJ => .gen ⟨x, a, ⟨I, on⟩, on.mono2 hILeJ, e⟩⟩
  | bot => exact .of_forall fun _ => .bot _
  | inf _ _ a b => exact (a.and b).mono fun _ c => c.1.inf c.2
  | sup _ _ a b => exact (a.and b).mono fun _ c => c.1.sup c.2
  | map t _ a => exact a.mono fun _ c => c.map t
  | comap t _ a => exact a.mono fun _ c => c.comap t
theorem isFiniteBasic.exists_on (h : A.isFiniteBasic y) :
    ∃ I : Finset CoordSlot, ∀ I' ⊇ I, ∀ a, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I') Unit (y.step a) := by
  have key : ∀ U ∈ Set.range y.step, ∀ᶠ I in atTop, SubmoduleModel.Generated (supportedSteps PartitionPath.IsFinitelyAdapted A.F I) Unit U := by
    rintro _ ⟨a, rfl⟩; exact eventually_generated (h.2 a)
  obtain ⟨I, hI⟩ := eventually_atTop.1 (h.1.eventually_all.2 key)
  exact ⟨I, fun I' hI' a => hI I' hI' _ ⟨a, rfl⟩⟩
variable (P : Nat.Primes)
theorem step_reduce (y : A.M.F) (a : ℝ) : (A.restrictValue P y).step a = A.red P (y.step a) := rfl
theorem reduce_smul (ξ : ℝ≥0) (y : A.M.F) : A.restrictValue P (ξ • y) = ξ • A.restrictValue P y :=
  Filtration2.map_smul2 _ _ _ ξ y
theorem reduce_translate (y : A.M.F) (c : ℝ) : A.restrictValue P (y.translate2 c) = (A.restrictValue P y).translate2 c := rfl
theorem reduce_truncate (y : A.M.F) (a : ℝ≥0) : A.restrictValue P (y.truncate2 a) = (A.restrictValue P y).truncate2 a :=
  Filtration2.map_truncate _ _ _ a y
theorem reduce_discretize (y : A.M.F) {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) :
    A.restrictValue P (y.discretize δ θ hδ) = (A.restrictValue P y).discretize δ θ hδ := rfl
theorem reduce_action (g : finiteRenamingGroup CoordSlot) (y : A.M.F) :
    A.restrictValue P (A.toEquivariantModel.modularAction g y) = (A.res P).modularAction g (A.restrictValue P y) :=
  Filtration2.ext (funext fun a => A.map_renaming_eq_action P g Unit _)
theorem reduce_F_of_admissible {x : PartitionPath CoordSlot} (h : x.IsFinitelyAdapted) : A.restrictValue P (A.F x) = (A.res P).F x := A.reduce_filtration_of_adapted P h
theorem reduce_indicator (S : A.M.Sub Unit) : A.restrictValue P (Filtration2.indicator2 S) = Filtration2.indicator2 (A.red P S) :=
  Filtration2.map_indicator _ _ _ S
theorem measure_reduce (y : A.M.F) : (A.restrictValue P y).extendedGroupLaw = y.extendedGroupLaw := Filtration2.distribution_map _ _ _ y
theorem degree_reduce (y : A.M.F) : (A.restrictValue P y).mean2 = y.mean2 := Filtration2.degree_map2 _ _ _ y
theorem norm_reduce (y : A.M.F) : norm2 (A.restrictValue P y) = norm2 y := (Filtration2.inner_le_map_and_norm_map _ _ _ y y).2
theorem lipschitz_reduce : LipschitzWith 1 (A.restrictValue P) := Filtration2.lipschitz_map _ (A.dim_red P) (A.reduction_top P)
theorem inner_le_inner_reduce (y z : A.M.F) : pairing2 y z ≤ pairing2 (A.restrictValue P y) (A.restrictValue P z) :=
  (Filtration2.inner_le_map_and_norm_map _ _ _ y z).1
theorem bounded_by_reduce {y : A.M.F} {R : ℕ} (h : LocalModels.IsIntegerStep y R) : LocalModels.IsIntegerStep (A.restrictValue P y) R :=
  ⟨fun a => congrArg (A.red P) (h.1 a), (congrArg (A.red P) h.2.1).trans (A.reduction_top P),
  (congrArg (A.red P) h.2.2).trans (Filtration2.map_bot_of_val_eq _ (A.dim_red P))⟩
end ArithmeticModel
end AuxiliaryTheory
