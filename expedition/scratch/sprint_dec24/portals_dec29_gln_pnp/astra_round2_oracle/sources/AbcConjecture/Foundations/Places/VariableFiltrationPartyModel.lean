module

public import AbcConjecture.Foundations.Models.FiltrationModel
public import AbcConjecture.Foundations.Places.VariableFiltrationCalculus
public import AbcConjecture.Foundations.Places.Tensor
public import AbcConjecture.Foundations.Places.JoinDegree
public import AbcConjecture.Foundations.Places.FixedSets
import AbcConjecture.Foundations.Places.AlphabetModels.Model
import AbcConjecture.Foundations.Places.VariableConjugacy.Conjugacy
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

structure LeveledPartitionPartyModel (K : Type) [Field K] where
  M : FiniteLengthSystem.{0} K
  mass : M.mass = 1
  F : LeveledPartitionParty Name → M.F
  act : PP.Act (GG Name) M.toPP
  act_length : ∀ g ι [Fintype ι] (S : M.Sub ι), FiniteLengthSystem.lg (M := M) ((act.hom g).app ι S) = FiniteLengthSystem.lg S
  act_F : ∀ (g : GG Name) (x : LeveledPartitionParty Name) a, x.Plus → (act.hom g).app Unit ((F x).step a) = (F (x.move g.1)).step a
  chain : ChainNormal LeveledPartitionParty.Plus F
  normal : ∀ x x' : LeveledPartitionParty Name, x.Plus → x'.Plus → ∃ p q r, ∀ a b,
    FiniteLengthSystem.lg (M := M) ((F x).step a ⊓ (F x').step b) = normalCorner p q r a b
  scale : ∀ (ξ : ℝ≥0) (x : LeveledPartitionParty Name), ξ ≠ 0 → x.Plus → F (x.scale ξ) = ξ • F x
  add : ∀ I I' (x x' : LeveledPartitionParty Name), x.IsOn I → x'.IsOn I' → Disjoint I I' → F (x.add x') = F x ⊞₂ F x'
  lift : ∀ (ϱ : ℝ≥0) I (x : LeveledPartitionParty Name), x.IsOn I → F (x.lift ϱ I) = (ϱ • F (LeveledPartitionParty.F (fine I))) ⊞₂ F x
  lift_dist : ∀ (ϱ : ℝ≥0) I (x x' : LeveledPartitionParty Name), x.IsOn I → x'.IsOn I →
    dist (F (x.lift ϱ I)) (F (x'.lift ϱ I)) = dist (F x) (F x')
  power : ∀ {m} (c : Copies m) {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K)
    (x : κ → Fin m → LeveledPartitionParty Name) (a : κ → ℝ), (∀ i j, (x i j).IsOn (c.I j)) →
    FiniteLengthSystem.lg (M := M) (⨆ i, PP.Sub.col (fun r => v r i) ((F (c.pow (x i))).step (a i))) =
      FiniteLengthSystem.lg (M := M) (⨆ i, PP.Sub.col (fun r => v r i)
        ((F (LeveledPartitionParty.addList (List.ofFn (x i)))).step (a i)))

namespace LeveledPartitionPartyModel
variable {K : Type} [Field K] (A : LeveledPartitionPartyModel K)
def mv (g : GG Name) (y : A.M.F) : A.M.F := FiniteLengthSystem.mapFiltration₂ (A.act.hom g) (A.act_length g Unit) y
theorem mv_step (g : GG Name) (y : A.M.F) (a : ℝ) : (A.mv g y).step a = (A.act.hom g).app Unit (y.step a) := rfl
theorem mv_one (y : A.M.F) : A.mv 1 y = y := Fil.ext (funext fun _ => A.act.one Unit _)
theorem mv_mul (g h : GG Name) (y : A.M.F) : A.mv (g * h) y = A.mv g (A.mv h y) :=
  Fil.ext (funext fun _ => A.act.mul g h Unit _)
instance : MulAction (GG Name) A.M.F where
  smul := A.mv
  one_smul := A.mv_one
  mul_smul := A.mv_mul
theorem smul_def (g : GG Name) (y : A.M.F) : g • y = A.mv g y := rfl
theorem isometry_mv (g : GG Name) : Isometry (A.mv g) := FiniteLengthSystem.isometry_mapFiltration₂ _ _
instance : IsIsometricSMul (GG Name) A.M.F := ⟨A.isometry_mv⟩
theorem mv_F (g : GG Name) {x : LeveledPartitionParty Name} (h : x.Plus) : A.mv g (A.F x) = A.F (x.move g.1) :=
  Fil.ext (funext fun a => A.act_F g x a h)
theorem mv_zero (g : GG Name) : A.mv g 0 = 0 := FiniteLengthSystem.mapFiltration_zero₂ _ _
theorem mv_box (g : GG Name) (y z : A.M.F) : A.mv g (y ⊞₂ z) = A.mv g y ⊞₂ A.mv g z :=
  FiniteLengthSystem.mapFiltration_box _ _ y z
theorem mv_smul (g : GG Name) (ξ : ℝ≥0) (y : A.M.F) : A.mv g (ξ • y) = ξ • A.mv g y :=
  FiniteLengthSystem.mapFiltration_smul₂ _ _ ξ y
theorem mv_addConst (g : GG Name) (y : A.M.F) (c : ℝ) : A.mv g (y.addConst c) = (A.mv g y).addConst c := rfl
theorem mean_mv (g : GG Name) (y : A.M.F) : (A.mv g y).mean = y.mean := by
  rw [Fil.mean, mv, FiniteLengthSystem.law_mapFiltration, Fil.mean]
theorem inner_move_move₃ (g : GG Name) (y z : A.M.F) : ip (A.mv g y) (A.mv g z) = ip y z := FiniteLengthSystem.product_mapF _ _ y z
def steps : Set (A.M.Sub Unit) := {U | ∃ x a, LeveledPartitionParty.Plus x ∧ U = (A.F x).step a}
def Word {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop := PP.Word A.steps ι S
theorem F_zero : A.F LeveledPartitionParty.zero = 0 := (ChainNormal.facts A.mass isLeveledPartitionPartyClass_plus A.chain).1
theorem top_mem_steps : ⊤ ∈ A.steps :=
  ⟨.zero, 0, isLeveledPartitionPartyClass_plus.zero, by rw [A.F_zero, Fil.zero_step, ite_eq_left le_rfl]⟩
theorem bot_mem_steps : ⊥ ∈ A.steps :=
  ⟨.zero, 1, isLeveledPartitionPartyClass_plus.zero, by rw [A.F_zero, Fil.zero_step, ite_eq_right one_pos.not_ge]⟩
theorem Word.act {A : LeveledPartitionPartyModel K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Word S) (g : GG Name) :
    A.Word ((A.act.hom g).app ι S) :=
  (A.act.hom g).word (𝒰 := A.steps) (𝒱 := A.steps)
    (fun _ ⟨x, a, hx, e⟩ => .gen ⟨_, a, hx.move g.2, e ▸ A.act_F g x a hx⟩) h
theorem mean_F {x : LeveledPartitionParty Name} (h : x.Plus) : (A.F x).mean = 0 ∧ nrm (A.F x) = x.norm :=
  have facts := (ChainNormal.facts A.mass isLeveledPartitionPartyClass_plus A.chain).2.1 x h
  ⟨facts.1, facts.2.1⟩
theorem length_step_of_plus {x : LeveledPartitionParty Name} (h : x.Plus) (b : ℝ) : FiniteLengthSystem.lg ((A.F x).step b) = normalTail x.norm b :=
  ((ChainNormal.facts A.mass isLeveledPartitionPartyClass_plus A.chain).2.1 x h).2.2.1 b
theorem inner_eq_entropyInner_of_oneChain {I : Finset Name} {x x' : LeveledPartitionParty Name} (h : LeveledPartitionParty.OneChain I x x') :
    ip (A.F x) (A.F x') = LeveledPartitionParty.entropyInner I x x' :=
  ((ChainNormal.facts A.mass isLeveledPartitionPartyClass_plus A.chain).2.2 I x x' ⟨I, h.1⟩ ⟨I, h.2.1⟩ h).1
theorem inner_eq_zero_of_disjoint₂ {I I' : Finset Name} {x x' : LeveledPartitionParty Name} (h : x.IsOn I) (h' : x'.IsOn I')
    (hd : Disjoint I I') : ip (A.F x) (A.F x') = 0 := by
  have sum := nrm_box_sq (A.F x) (A.F x')
  rw [← A.add I I' x x' h h' hd, (A.mean_F ⟨_, h.add h' hd⟩).2, (A.mean_F ⟨I, h⟩).2, (A.mean_F ⟨I', h'⟩).2,
    LeveledPartitionParty.norm_add_sq h h' hd] at sum
  linarith
theorem opp_top (I : Finset Name) : Fil.Opp (A.F (LeveledPartitionParty.F (fine I))) (A.F (LeveledPartitionParty.FT ⊤ I)) := by
  have lift := A.lift 1 I _ (LeveledPartitionParty.isOn_variablePartition le_top)
  rw [NNReal.coe_one, LeveledPartitionParty.lift_topPartition_eq_zero, A.F_zero, one_smul] at lift
  exact lift.symm
theorem top_keeps {I I' : Finset Name} {x x' : LeveledPartitionParty Name} (h : x.IsOn I) (h' : x'.IsOn I')
    (hd : Disjoint I I') : Fil.Keeps (A.F (LeveledPartitionParty.F (fine I))) (A.F (LeveledPartitionParty.FT ⊤ I)) (A.F (x.add x')) := by
  have top : (LeveledPartitionParty.F (fine I)).IsOn I := LeveledPartitionParty.isOn_F le_rfl
  have top' : (LeveledPartitionParty.FT ⊤ I).IsOn I := LeveledPartitionParty.isOn_variablePartition le_top
  have chain := (h.oneChain_lift le_rfl le_rfl).2
  rw [h.lift_zero] at chain
  have par : Par (A.F (LeveledPartitionParty.F (fine I))) (A.F (LeveledPartitionParty.FT ⊤ I)) (A.F x) := by
    rw [Par, A.inner_eq_entropyInner_of_oneChain chain.1, A.inner_eq_entropyInner_of_oneChain chain.2, LeveledPartitionParty.entropyInner_comm I x (.FT ⊤ I), LeveledPartitionParty.entropyInner_FT_top h,
      LeveledPartitionParty.entropyInner_comm I x, add_neg_cancel]
  have par' : Par (A.F (LeveledPartitionParty.F (fine I))) (A.F (LeveledPartitionParty.FT ⊤ I)) (A.F x') := by
    rw [Par, A.inner_eq_zero_of_disjoint₂ h' top hd.symm, A.inner_eq_zero_of_disjoint₂ h' top' hd.symm, add_zero]
  rw [(A.opp_top I).keeps_iff_par, A.add I I' x x' h h' hd]
  exact par.box (A.opp_top I) par'
private theorem nrm_var_sq {I : Finset Name} {Y : Var Name} (h : Y.IsVariableOn I) : nrm (A.F (LeveledPartitionParty.F Y)) ^ 2 = ent I Y := by
  rw [(A.mean_F ⟨I, LeveledPartitionParty.isOn_F h⟩).2, (LeveledPartitionParty.isOn_F h).norm_sq, (LeveledPartitionParty.oneChain_F h le_rfl).2]
private theorem dist_sq_of_le {I : Finset Name} {Y Y' : Var Name} (h : Y.IsVariableOn I) (le : Y ≤ Y') :
    dist (A.F (LeveledPartitionParty.F Y)) (A.F (LeveledPartitionParty.F Y')) ^ 2 = ent I Y - ent I Y' := by
  rw [dist_sq_eq, A.nrm_var_sq h, A.nrm_var_sq (h.trans le), A.inner_eq_entropyInner_of_oneChain (LeveledPartitionParty.oneChain_F h le).1,
    (LeveledPartitionParty.oneChain_F h le).2]
  ring
private theorem inner_eq_zero_of_entropy_add {I : Finset Name} {Y Y' : Var Name} (h : Y.IsVariableOn I) (h' : Y'.IsVariableOn I)
    (e : ent I (Y ⊓ Y') = ent I Y + ent I Y') : ip (A.F (LeveledPartitionParty.F Y)) (A.F (LeveledPartitionParty.F Y')) = 0 := by
  obtain ⟨g, I', hd, keep, on⟩ := VarConjugacy.exists_disjoint_of_indep h h' e
  rw [← A.inner_move_move₃ g, A.mv_F g ⟨I, LeveledPartitionParty.isOn_F h⟩, A.mv_F g ⟨I, LeveledPartitionParty.isOn_F h'⟩, LeveledPartitionParty.move_F, LeveledPartitionParty.move_F, keep,
    A.inner_eq_zero_of_disjoint₂ (LeveledPartitionParty.isOn_F h) (LeveledPartitionParty.isOn_F on) hd]
theorem dist_F_le {I : Finset Name} {Y Y' : Var Name} (h : Y.IsVariableOn I) (h' : Y'.IsVariableOn I) :
    dist (A.F (LeveledPartitionParty.F Y)) (A.F (LeveledPartitionParty.F Y')) ≤
      √(ent I (Y ⊓ Y') - ent I Y') + √(ent I (Y ⊓ Y') - ent I Y) := by
  rw [← A.dist_sq_of_le (le_inf h h') inf_le_left, ← A.dist_sq_of_le (le_inf h h') inf_le_right,
    Real.sqrt_sq dist_nonneg, Real.sqrt_sq dist_nonneg, add_comm]
  exact dist_triangle_left _ _ _
theorem dist_F_sq {I : Finset Name} {Y Y' : Var Name} (h : Y.IsVariableOn I) (h' : Y'.IsVariableOn I)
    (hc : Y ≤ Y' ∨ Y' ≤ Y ∨ ent I (Y ⊓ Y') = ent I Y + ent I Y') :
    dist (A.F (LeveledPartitionParty.F Y)) (A.F (LeveledPartitionParty.F Y')) ^ 2 = 2 * ent I (Y ⊓ Y') - ent I Y - ent I Y' := by
  rcases hc with le | ge | e
  · rw [A.dist_sq_of_le h le, inf_eq_left.2 le]
    ring
  · rw [dist_comm, A.dist_sq_of_le h' ge, inf_eq_right.2 ge]
    ring
  · rw [dist_sq_eq, A.nrm_var_sq h, A.nrm_var_sq h', A.inner_eq_zero_of_entropy_add h h' e, e]
    ring
private def WordOn (I : Finset Name) {ι : Type} [Fintype ι] (S : A.M.Sub ι) : Prop :=
  PP.Word (stepsOn LeveledPartitionParty.Plus A.F I) ι S
private theorem WordOn.mono {A : LeveledPartitionPartyModel K} {I J : Finset Name} {ι : Type} [Fintype ι] {S : A.M.Sub ι}
    (h : A.WordOn I S) (le : I ⊆ J) : A.WordOn J S :=
  PP.Word.mono (𝒰 := stepsOn LeveledPartitionParty.Plus A.F I) (𝒱 := stepsOn LeveledPartitionParty.Plus A.F J)
    (fun _ ⟨x, a, hx, on, e⟩ => .gen ⟨x, a, hx, on.mono_set le, e⟩) h
private theorem Word.exists_on {A : LeveledPartitionPartyModel K} {ι : Type} [Fintype ι] {S : A.M.Sub ι} (h : A.Word S) :
    ∃ I, A.WordOn I S := by
  have both : ∀ {ι : Type} [Fintype ι] {S T : A.M.Sub ι}, (∃ I, A.WordOn I S) → (∃ I, A.WordOn I T) →
      ∃ I, A.WordOn I S ∧ A.WordOn I T := fun ⟨I, a⟩ ⟨J, b⟩ =>
    ⟨I ∪ J, a.mono Finset.subset_union_left, b.mono Finset.subset_union_right⟩
  induction h with
  | gen hU =>
    obtain ⟨x, a, ⟨I, on⟩, e⟩ := hU
    exact ⟨I, .gen ⟨x, a, ⟨I, on⟩, on, e⟩⟩
  | bot => exact ⟨∅, .bot _⟩
  | inf _ _ a b => exact (both a b).imp fun _ c => .inf c.1 c.2
  | sup _ _ a b => exact (both a b).imp fun _ c => .sup c.1 c.2
  | map t _ a => exact a.imp fun _ a => .map t a
  | comap t _ a => exact a.imp fun _ a => .comap t a
private theorem exists_far (prod : ProductLaw LeveledPartitionParty.Plus A.F) {y : A.M.F} (fin : (Set.range y.step).Finite)
    (words : ∀ a, A.Word (y.step a)) (mean : y.mean = 0) : ∃ g, dist y (A.mv g y) ^ 2 = 2 * nrm y ^ 2 := by
  choose! J hJ using fun (S : A.M.Sub Unit) (hS : A.Word S) => hS.exists_on
  obtain ⟨I', g, hd, -, fine', off'⟩ := VarConjugacy.exists_move_off (fin.toFinset.biUnion J)
  have on : ∀ a, A.WordOn (fin.toFinset.biUnion J) (y.step a) := fun a =>
    (hJ _ (words a)).mono (Finset.subset_biUnion_of_mem J (fin.mem_toFinset.2 ⟨a, rfl⟩))
  have on' : ∀ a, A.WordOn I' ((A.mv g y).step a) := fun a =>
    (A.act.hom g).word (𝒰 := stepsOn LeveledPartitionParty.Plus A.F _) (fun _ ⟨x, b, hx, hI, e⟩ =>
      .gen ⟨_, b, hx.move g.2, hI.move fine' off', e ▸ A.act_F g x b hx⟩) (on a)
  have zero : ∀ I a, A.WordOn I ((0 : A.M.F).step a) := fun I a => by
    rw [Fil.zero_step]
    split_ifs
    exacts [PP.Word.top _, PP.Word.bot _]
  have far := FiniteLengthSystem.Indep.dist_box_sq (prod.indep hd) (PP.closed_word _) (PP.closed_word _) A.mass on (zero _)
    (zero _) on' (mean.trans Fil.mean_zero.symm)
  rw [box_zero, zero_box, dist_comm 0, ← nrm, ← nrm, ← coneInner_self (A.mv g y), A.inner_move_move₃, coneInner_self] at far
  exact ⟨g, far.trans (two_mul _).symm⟩
theorem fixed_eq_zero (prod : ProductLaw LeveledPartitionParty.Plus A.F)
    (dense : ∀ S : A.M.Sub Unit, ∀ ε > 0, ∃ S', A.Word S' ∧ ValLat.d1 S S' < ε)
    (y : A.M.F) (h : ∀ g : GG Name, A.mv g y = y) : y.ctr = 0 := by
  have mass : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have fix : ∀ g, A.mv g y.ctr = y.ctr := fun g => by rw [Fil.ctr, A.mv_addConst, h]
  refine nrm_eq_zero.1 (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (nrm_nonneg _))
  obtain ⟨z, near, fin, words⟩ := Metric.dense_iff.1 (Fil.dense_finite (𝒟 := {S | PP.Word A.steps Unit S})
    (.top _) (.bot _) (fun _ a _ b => a.sup b) dense) y (ε / 3) (by positivity)
  have near' : dist z.ctr y.ctr ≤ ε / 3 := (Fil.dist_centered_le₂ mass z y).trans (Metric.mem_ball.1 near).le
  obtain ⟨g, far⟩ := A.exists_far prod (y := z.ctr) (fin.subset fun _ ⟨_, e⟩ => ⟨_, e⟩)
    (fun _ => words _) (Fil.mean_centered mass z)
  have close : dist z.ctr (A.mv g z.ctr) ≤ 2 * (ε / 3) := by
    have moved : dist (A.mv g z.ctr) y.ctr = dist z.ctr y.ctr := by rw [← (A.isometry_mv g).dist_eq z.ctr, fix]
    linarith [dist_triangle_right z.ctr (A.mv g z.ctr) y.ctr]
  have small : nrm z.ctr ≤ dist z.ctr (A.mv g z.ctr) :=
    (abs_le_of_sq_le_sq' (by linarith [sq_nonneg (nrm z.ctr)]) dist_nonneg).2
  have through := dist_triangle_left y.ctr 0 z.ctr
  simp only [nrm] at small ⊢
  linarith
end LeveledPartitionPartyModel

end AbcFoundations
