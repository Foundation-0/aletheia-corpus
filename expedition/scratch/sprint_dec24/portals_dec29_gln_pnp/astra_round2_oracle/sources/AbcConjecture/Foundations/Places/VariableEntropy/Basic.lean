module

public import AbcConjecture.Foundations.HadamardValuedLattices
public import AbcConjecture.Foundations.Places.Groups
import AbcConjecture.Foundations.Places.VariableCalculus.Entropy
import AbcConjecture.Foundations.Places.VariableCalculus.Reading

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
variable {N : Type} [Alphabet N] [DecidableEq N]

theorem ent_eq_H (I : Finset N) (Y : Var N) :
    ent I Y = FiniteEntropy₂.H fun a : (n : I) → Fin (Alphabet.size (n : N)) => Quotient.mk Y (extend I a) :=
  VarCalculus.ent_eq_H I Y
theorem ent_nonneg (I : Finset N) (Y : Var N) : 0 ≤ ent I Y :=
  (ent_eq_H I Y).symm ▸ FiniteEntropy₂.H_nonneg _
theorem ent_top (I : Finset N) : ent I (⊤ : Var N) = 0 :=
  VarCalculus.ent_top I
theorem ent_anti (I : Finset N) {Y Y' : Var N} (h : Y ≤ Y') : ent I Y' ≤ ent I Y :=
  VarCalculus.ent_anti I h
theorem ent_eq_imp {I : Finset N} {Y Y' : Var N} (hY : Y.IsVariableOn I) (h : Y ≤ Y') (e : ent I Y ≤ ent I Y') :
    Y = Y' :=
  VarCalculus.ent_eq_imp hY h e
theorem ent_of_subset {I I' : Finset N} (h : I ⊆ I') {Y : Var N} (hY : Y.IsVariableOn I) : ent I' Y = ent I Y :=
  VarCalculus.ent_of_subset h hY
theorem ent_inf_of_disjoint {I I' : Finset N} (h : Disjoint I I') {Y Y' : Var N} (hY : Y.IsVariableOn I)
    (hY' : Y'.IsVariableOn I') : ent (I ∪ I') (Y ⊓ Y') = ent I Y + ent I' Y' :=
  VarCalculus.ent_inf_of_disjoint h hY hY'

namespace LeveledPartitionParty
variable {I I' : Finset N} {x x' y : LeveledPartitionParty N}
theorem IsOn.mono_set (h : x.IsOn I) (le : I ⊆ I') : x.IsOn I' :=
  Supp.isOn_mono h le
theorem IsOn.inter (h : x.IsOn I) (h' : x.IsOn I') : x.IsOn (I ∩ I') :=
  VarCalculus.isOn_inter h h'
theorem exists_common {κ : Type} [Finite κ] (x : κ → LeveledPartitionParty N) (h : ∀ i, (x i).Plus) : ∃ I, ∀ i, (x i).IsOn I := by
  have := Fintype.ofFinite κ
  choose A hA using h
  exact ⟨Finset.univ.biUnion A, fun i => (hA i).mono_set (Finset.subset_biUnion_of_mem A (Finset.mem_univ i))⟩
theorem isOn_F {Y : Var N} (h : Y.IsVariableOn I) : (F Y).IsOn I :=
  VarCalculus.F_eq Y I ▸ (VarCalculus.shows_two h 0 1 zero_le_one).isOn
theorem isOn_variablePartition {Y : Var N} (h : Y.IsVariableOn I) : (FT Y I).IsOn I :=
  VarCalculus.FT_eq_ofRead_step Y I ▸ (VarCalculus.shows_two h (-1) 0 neg_one_lt_zero.le).isOn
theorem isOn_zero : (zero : LeveledPartitionParty N).IsOn I :=
  isOn_F le_top
theorem chain_F {Y : Var N} (h : Y.IsVariableOn I) : (F Y).Chain :=
  ⟨⟨I, isOn_F h⟩, fun _ ht => ite_eq_left ht⟩
theorem IsOn.scale (h : x.IsOn I) {ξ : ℝ} (hξ : 0 < ξ) : (x.scale ξ).IsOn I := by
  rw [← VarCalculus.ofRead_read h, VarCalculus.scale_ofRead hξ]
  exact ((VarCalculus.shows_read h).comp (continuous_id.div_const ξ) (fun _ _ st => div_le_div_of_nonneg_right st hξ.le)
    fun t => ⟨t * ξ, mul_div_cancel_right₀ t hξ.ne'⟩).isOn
theorem IsOn.add (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') : (x.add x').IsOn (I ∪ I') :=
  VarCalculus.add_eq h h' hd ▸ ((VarCalculus.shows_read h).inf (VarCalculus.shows_read h')).isOn
theorem IsOn.move (h : x.IsOn I) {g : Equiv.Perm (Omega N)} (h₁ : (fine I).move g = fine I')
    (h₂ : (off I).move g = off I') : (x.move g).IsOn I' := by
  rw [← VarCalculus.ofRead_read h, VarCalculus.move_ofRead h₂]
  exact ((VarCalculus.shows_read h).move h₁).isOn
theorem Plus.move (h : x.Plus) {g : Equiv.Perm (Omega N)} (hg : IsRenaming g) : (x.move g).Plus :=
  Supp.plus_move h hg (hg.imp fun _ => Renaming.inv)
theorem IsOn.move_of_disjoint (h : x.IsOn I') {g : Equiv.Perm (Omega N)} (hg : Renaming g I)
    (hd : Disjoint I I') : x.move g = x := by
  rw [← VarCalculus.ofRead_read h, VarCalculus.move_ofRead (VarCalculus.move_off_of_disjoint hg hd)]
  congr 1
  exact funext fun t => hg.move_of_disjoint hd (VarCalculus.read_on x I' t)
theorem IsOn.lift (h : x.IsOn I) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) : (x.lift ϱ I).IsOn I :=
  ((VarCalculus.shows_read h).comp (continuous_sub_right ϱ) (fun _ _ st => sub_le_sub_right st ϱ)
    fun t => ⟨t + ϱ, add_sub_cancel_right t ϱ⟩).isOn
theorem IsOn.eventually_chain_lift (h : x.IsOn I) : ∀ᶠ ϱ : ℝ in atTop, (x.lift ϱ I).Chain := by
  obtain ⟨t₀, ht₀⟩ := (VarCalculus.shows_read h).low
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (-t₀)] with ϱ h₀ h₁
  refine ⟨⟨I, h.lift h₀⟩, fun t ht => (ite_eq_left ht).trans (VarCalculus.inf_off_eq_bot ?_)⟩
  exact ((VarCalculus.shows_read h).mono (by linarith)).trans ht₀
theorem add_comm' (x x' : LeveledPartitionParty N) : x.add x' = x'.add x :=
  funext fun t => by rw [add, add, sup_comm, inf_comm]
theorem add_zero' (x : LeveledPartitionParty N) : x.add zero = x := by
  funext t
  simp only [add, Supp.zero_apply]
  split_ifs
  exacts [sup_bot_eq _, inf_top_eq _]
theorem scale_one (x : LeveledPartitionParty N) : x.scale 1 = x :=
  funext fun t => congrArg x (div_one t)
theorem scale_scale (ξ ξ' : ℝ) (x : LeveledPartitionParty N) : (x.scale ξ').scale ξ = x.scale (ξ * ξ') :=
  funext fun t => congrArg x (div_div t ξ ξ')
theorem leveledPartitionParty_scale_zero {ξ : ℝ} (hξ : 0 < ξ) : (zero : LeveledPartitionParty N).scale ξ = zero := by
  funext t
  simp only [scale, Supp.zero_apply, VarCalculus.div_nonpos_iff_of_pos hξ]
theorem scale_add {ξ : ℝ} (hξ : 0 < ξ) (x x' : LeveledPartitionParty N) : (x.add x').scale ξ = (x.scale ξ).add (x'.scale ξ) := by
  funext t
  simp only [scale, add, VarCalculus.div_nonpos_iff_of_pos hξ]
theorem move_scale (g : Equiv.Perm (Omega N)) (ξ : ℝ) (x : LeveledPartitionParty N) :
    (x.scale ξ).move g = (x.move g).scale ξ := rfl
theorem move_add (g : Equiv.Perm (Omega N)) (x x' : LeveledPartitionParty N) :
    (x.add x').move g = (x.move g).add (x'.move g) := by
  funext t
  simp only [move, add]
  split_ifs
  exacts [Var.move_sup g _ _, Var.move_inf g _ _]
theorem move_zero (g : Equiv.Perm (Omega N)) : (zero : LeveledPartitionParty N).move g = zero := by
  funext t
  simp only [move, Supp.zero_apply]
  split_ifs
  exacts [VarCalculus.move_bot g, VarCalculus.move_top g]
theorem move_F (g : Equiv.Perm (Omega N)) (Y : Var N) : (F Y).move g = F (Y.move g) := by
  funext t
  simp only [move, F]
  split_ifs
  exacts [VarCalculus.move_bot g, rfl, VarCalculus.move_top g]
theorem IsOn.lift_zero (h : x.IsOn I) : x.lift 0 I = x := by
  simp only [VarCalculus.lift_eq, sub_zero]
  exact VarCalculus.ofRead_read h
theorem IsOn.lift_lift (h : x.IsOn I) (ϱ ϱ' : ℝ) : (x.lift ϱ I).lift ϱ' I = x.lift (ϱ + ϱ') I := by
  rw [VarCalculus.lift_eq ϱ', VarCalculus.lift_eq ϱ, VarCalculus.lift_eq, VarCalculus.read_ofRead fun _ => VarCalculus.read_on x I _]
  simp only [sub_sub, add_comm ϱ' ϱ]
theorem lift_topPartition_eq_zero : (FT ⊤ I).lift 1 I = (zero : LeveledPartitionParty N) := by
  rw [zero, VarCalculus.F_eq ⊤ I, VarCalculus.FT_eq_ofRead_step, VarCalculus.lift_eq,
    VarCalculus.read_ofRead (VarCalculus.shows_two le_top (-1) 0 neg_one_lt_zero.le).on]
  simp only [ite_self, sub_le_iff_le_add, neg_add_cancel]
theorem lift_add (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    (x.add x').lift ϱ (I ∪ I') = (x.lift ϱ I).add (x'.lift ϱ I') := by
  rw [VarCalculus.add_eq h h' hd, VarCalculus.lift_eq, VarCalculus.lift_eq, VarCalculus.lift_eq,
    VarCalculus.read_ofRead ((VarCalculus.shows_read h).inf (VarCalculus.shows_read h')).on,
    VarCalculus.ofRead_add (fun _ => VarCalculus.read_on x I _) (fun _ => VarCalculus.read_on x' I' _) hd]
theorem scale_lift {ξ : ℝ} (hξ : 0 < ξ) (ϱ : ℝ) (x : LeveledPartitionParty N) :
    (x.lift ϱ I).scale ξ = (x.scale ξ).lift (ξ * ϱ) I := by
  rw [VarCalculus.lift_eq, VarCalculus.lift_eq, VarCalculus.scale_ofRead hξ]
  simp only [read, scale, sub_div, mul_div_cancel_left₀ ϱ hξ.ne']
theorem move_lift {g : Equiv.Perm (Omega N)} (hg : Renaming g I) (ϱ : ℝ) (x : LeveledPartitionParty N) :
    (x.lift ϱ I).move g = (x.move g).lift ϱ I := by
  rw [VarCalculus.lift_eq, VarCalculus.lift_eq, VarCalculus.move_ofRead hg.move_fine.2]
  simp only [read, move, Var.move_sup, hg.move_fine.1]

def sum {J : Type} (s : Finset J) (x : J → LeveledPartitionParty N) : LeveledPartitionParty N :=
  fun t => if t ≤ 0 then s.sup fun j => x j t else s.inf fun j => x j t
theorem sum_empty {J : Type} (x : J → LeveledPartitionParty N) : sum ∅ x = zero :=
  funext fun t => by rw [sum, Supp.zero_apply, Finset.sup_empty, Finset.inf_empty]
theorem sum_insert {J : Type} [DecidableEq J] (s : Finset J) (j : J) (x : J → LeveledPartitionParty N) :
    sum (insert j s) x = (x j).add (sum s x) := by
  funext t
  simp only [sum, add, Finset.sup_insert, Finset.inf_insert]
  split_ifs <;> rfl
private theorem disjoint_biUnion_of_insert {J : Type} [DecidableEq J] {s : Finset J} {j : J} {A : J → Finset N}
    (hj : j ∉ s) (hd : ((insert j s : Finset J) : Set J).PairwiseDisjoint A) : Disjoint (A j) (s.biUnion A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun _ hi =>
    hd (Finset.mem_insert_self j s) (Finset.mem_insert_of_mem hi) fun e => hj (e ▸ hi)
theorem isOn_sum {J : Type} (s : Finset J) (x : J → LeveledPartitionParty N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).IsOn (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (sum s x).IsOn (s.biUnion A) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact sum_empty x ▸ isOn_zero
  | insert j s hj ih =>
    rw [sum_insert, Finset.biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) (hd.subset (Finset.subset_insert j s)))
      (disjoint_biUnion_of_insert hj hd)
private theorem sum_congr {J : Type} {s : Finset J} {x y : J → LeveledPartitionParty N} (h : ∀ j ∈ s, x j = y j) :
    sum s x = sum s y := by
  funext t
  rw [sum, sum, Finset.sup_congr rfl fun j hj => congrFun (h j hj) t,
    Finset.inf_congr rfl fun j hj => congrFun (h j hj) t]
private theorem sum_zero {J : Type} (s : Finset J) : sum s (fun _ => (zero : LeveledPartitionParty N)) = zero := by
  funext t
  simp only [sum, Supp.zero_apply]
  split_ifs
  exacts [Finset.sup_bot s, Finset.inf_top s]
private theorem sum_scale {J : Type} (s : Finset J) (x : J → LeveledPartitionParty N) {ξ : ℝ} (hξ : 0 < ξ) :
    sum s (fun j => (x j).scale ξ) = (sum s x).scale ξ := by
  funext t
  simp only [sum, scale, VarCalculus.div_nonpos_iff_of_pos hξ]
private theorem sum_add {J : Type} (s : Finset J) (x y : J → LeveledPartitionParty N) :
    sum s (fun j => (x j).add (y j)) = (sum s x).add (sum s y) := by
  funext t
  simp only [sum, add]
  split_ifs
  exacts [Finset.sup_sup, Finset.inf_inf]
private theorem scale_comm (ξ ξ' : ℝ) (x : LeveledPartitionParty N) : (x.scale ξ').scale ξ = (x.scale ξ).scale ξ' := by
  rw [scale_scale, scale_scale, mul_comm]
private theorem exists_move_sum {J : Type} (s : Finset J) (A : J → Finset N)
    (hd : (s : Set J).PairwiseDisjoint A) (g : J → Equiv.Perm (Omega N)) (hg : ∀ j ∈ s, Renaming (g j) (A j)) :
    ∃ g', Renaming g' (s.biUnion A) ∧ ∀ x : J → LeveledPartitionParty N, (∀ j ∈ s, (x j).IsOn (A j)) →
      sum s (fun j => (x j).move (g j)) = (sum s x).move g' := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.one _, fun x _ => by rw [sum_empty, sum_empty, move_one]⟩
  | insert j s hj ih =>
    have hds := hd.subset (Finset.subset_insert j s)
    have hdj := disjoint_biUnion_of_insert hj hd
    have hgj := hg j (Finset.mem_insert_self j s)
    obtain ⟨g', hg', hx⟩ := ih hds fun i hi => hg i (Finset.mem_insert_of_mem hi)
    rw [Finset.biUnion_insert]
    refine ⟨g j * g', (hgj.mono Finset.subset_union_left).mul (hg'.mono Finset.subset_union_right), fun x h => ?_⟩
    have hs : ∀ i ∈ s, (x i).IsOn (A i) := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have hrest := (isOn_sum s x A hs hds).move hg'.move_fine.1 hg'.move_fine.2
    rw [sum_insert, sum_insert, hx x hs, move_mul, move_add, move_add,
      (h j (Finset.mem_insert_self j s)).move_of_disjoint hg' hdj.symm, hrest.move_of_disjoint hgj hdj]

end LeveledPartitionParty

structure IsLeveledPartitionClass (Q : LeveledPartitionParty N → Prop) : Prop where
  plus : ∀ {x}, Q x → x.Plus
  zero : Q LeveledPartitionParty.zero
  scale : ∀ {x} {ξ : ℝ}, Q x → 0 < ξ → Q (x.scale ξ)
  add : ∀ {x x' I I'}, Q x → Q x' → x.IsOn I → x'.IsOn I' → Disjoint I I' → Q (x.add x')
  move : ∀ {x g}, Q x → IsRenaming g → Q (x.move g)
theorem isLeveledPartitionPartyClass_chain : IsLeveledPartitionClass (LeveledPartitionParty.Chain : LeveledPartitionParty N → Prop) := by
  refine ⟨And.left, LeveledPartitionParty.chain_F (I := ∅) le_top, fun h hξ => ⟨h.1.imp fun _ h => h.scale hξ, fun t ht => ?_⟩,
    fun hx hx' h h' hd => ⟨⟨_, h.add h' hd⟩, fun t ht => ?_⟩, fun h hg => ⟨h.1.move hg, fun t ht => ?_⟩⟩
  · exact h.2 _ ((VarCalculus.div_nonpos_iff_of_pos hξ).2 ht)
  · rw [LeveledPartitionParty.add, ite_eq_left ht, hx.2 t ht, hx'.2 t ht, sup_idem]
  · rw [LeveledPartitionParty.move, h.2 t ht, VarCalculus.move_bot]
theorem isLeveledPartitionPartyClass_plus : IsLeveledPartitionClass (LeveledPartitionParty.Plus : LeveledPartitionParty N → Prop) :=
  ⟨id, ⟨∅, LeveledPartitionParty.isOn_zero⟩, fun h hξ => h.imp fun _ h => h.scale hξ, fun _ _ h h' hd => ⟨_, h.add h' hd⟩,
    fun h hg => h.move hg⟩

namespace LeveledPartitionParty
variable {I : Finset Name} {x x' : LeveledPartitionParty Name}
def addList (l : List (LeveledPartitionParty Name)) : LeveledPartitionParty Name := l.foldr LeveledPartitionParty.add LeveledPartitionParty.zero
theorem addList_ofFn {n : ℕ} (x : Fin n → LeveledPartitionParty Name) : addList (List.ofFn x) = sum Finset.univ x := by
  induction n with
  | zero => exact (sum_empty x).symm
  | succ n ih =>
    rw [List.ofFn_succ, addList, List.foldr_cons, ← addList, ih, Fin.univ_succ]
    funext t
    simp only [sum, add, Finset.sup_cons, Finset.inf_cons, Finset.sup_map, Finset.inf_map]
    split_ifs <;> rfl
theorem IsOn.copy (h : x.IsOn I) (c : ℕ) : (x.copy c).IsOn (I.image (Name.emb c)) := by
  obtain ⟨g, h₁, h₂, hg⟩ := exists_renaming_copy c I
  exact hg x h ▸ h.move h₁ h₂
theorem copy_zero (c : ℕ) : (zero : LeveledPartitionParty Name).copy c = zero := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy c ∅
  rw [hg _ isOn_zero, move_zero]
theorem copy_scale (c : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (x : LeveledPartitionParty Name) : (x.scale ξ).copy c = (x.copy c).scale ξ := by
  funext t
  simp only [copy, scale, VarCalculus.div_nonpos_iff_of_pos hξ]
theorem copy_add (c : ℕ) {I' : Finset Name} (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') :
    (x.add x').copy c = (x.copy c).add (x'.copy c) := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_copy c (I ∪ I')
  rw [hg _ (h.add h' hd), hg _ (h.mono_set Finset.subset_union_left),
    hg _ (h'.mono_set Finset.subset_union_right), move_add]
end LeveledPartitionParty

structure Copies (m : ℕ) where
  I : Fin m → Finset Name
  disj : Pairwise fun j j' => Disjoint (I j) (I j')
  q : Fin m → ℕ
  pos : ∀ j, 0 < q j
  g : ∀ j, Fin (q j) → GG Name
  I' : ∀ j, Fin (q j) → Finset Name
  moves : ∀ j k, Var.move (g j k).1 (fine (I j)) = fine (I' j k)
  moves_off : ∀ j k, Var.move (g j k).1 (off (I j)) = off (I' j k)
  disj' : Pairwise fun a b : Σ j, Fin (q j) => Disjoint (I' a.1 a.2) (I' b.1 b.2)

def Copies.pow {m : ℕ} (c : Copies m) (x : Fin m → LeveledPartitionParty Name) : LeveledPartitionParty Name :=
  LeveledPartitionParty.addList (List.ofFn fun j =>
    (LeveledPartitionParty.addList (List.ofFn fun k => (x j).move (c.g j k).1)).scale (1 / √(c.q j)))

namespace Copies
variable {m : ℕ} (c : Copies m) {x : Fin m → LeveledPartitionParty Name}
private theorem weight_pos (j : Fin m) : 0 < 1 / √(c.q j : ℝ) :=
  one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))
theorem plus_pow (h : ∀ j, (x j).IsOn (c.I j)) : (c.pow x).Plus ∧ (LeveledPartitionParty.addList (List.ofFn x)).Plus := by
  simp only [pow, LeveledPartitionParty.addList_ofFn]
  refine ⟨⟨_, LeveledPartitionParty.isOn_sum _ _ (fun j => Finset.univ.biUnion (c.I' j)) (fun j _ => ?_) fun j _ j' _ ne => ?_⟩,
    ⟨_, LeveledPartitionParty.isOn_sum _ _ c.I (fun j _ => h j) fun _ _ _ _ ne => c.disj ne⟩⟩
  · refine (LeveledPartitionParty.isOn_sum _ _ _ (fun k _ => (h j).move (c.moves j k) (c.moves_off j k)) fun k _ k' _ ne => ?_).scale
      (c.weight_pos j)
    exact c.disj' (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by simpa using e)
  · refine (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2 fun k' _ => ?_
    exact c.disj' (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
theorem pow_scale {ξ : ℝ} (hξ : 0 < ξ) (x : Fin m → LeveledPartitionParty Name) :
    c.pow (fun j => (x j).scale ξ) = (c.pow x).scale ξ ∧
      LeveledPartitionParty.addList (List.ofFn fun j => (x j).scale ξ) = (LeveledPartitionParty.addList (List.ofFn x)).scale ξ := by
  simp only [pow, LeveledPartitionParty.addList_ofFn, LeveledPartitionParty.move_scale, LeveledPartitionParty.sum_scale _ _ hξ, LeveledPartitionParty.scale_comm _ ξ, and_self]
theorem pow_zero : c.pow (fun _ => LeveledPartitionParty.zero) = LeveledPartitionParty.zero ∧
    LeveledPartitionParty.addList (List.ofFn fun _ : Fin m => LeveledPartitionParty.zero) = LeveledPartitionParty.zero := by
  simp only [pow, LeveledPartitionParty.addList_ofFn, LeveledPartitionParty.move_zero, LeveledPartitionParty.sum_zero, LeveledPartitionParty.leveledPartitionParty_scale_zero (c.weight_pos _),
    and_self]
end Copies

structure CopyWord where
  s : Finset ℕ
  w : ℕ → ℝ
  pos : ∀ c ∈ s, 0 < w c
  sq : ∑ c ∈ s, w c ^ 2 = 1

namespace CopyWord
variable (W : CopyWord) {I I' : Finset Name} {x x' : LeveledPartitionParty Name}
def ap (x : LeveledPartitionParty Name) : LeveledPartitionParty Name := LeveledPartitionParty.sum W.s fun c => (x.copy c).scale (W.w c)
def names (I : Finset Name) : Finset Name := W.s.biUnion fun c => I.image (Name.emb c)
private theorem disjoint_copies (I : Finset Name) :
    (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (Name.emb c) := fun c _ c' _ ne => by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
  exact ne (Name.emb_inj e).1.symm
theorem isOn_ap (h : x.IsOn I) : (W.ap x).IsOn (W.names I) :=
  LeveledPartitionParty.isOn_sum _ _ _ (fun c hc => (h.copy c).scale (W.pos c hc)) (W.disjoint_copies I)
theorem disjoint_names_of_disjoint₂ (h : Disjoint I I') : Disjoint (W.names I) (W.names I') := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  simp only [names, Finset.mem_biUnion, Finset.mem_image] at hn hn'
  obtain ⟨c, -, a, ha, rfl⟩ := hn
  obtain ⟨c', -, b, hb, e⟩ := hn'
  exact Finset.disjoint_left.1 h ha ((Name.emb_inj e).2 ▸ hb)
theorem ap_zero : W.ap LeveledPartitionParty.zero = LeveledPartitionParty.zero :=
  (LeveledPartitionParty.sum_congr fun c hc => by rw [LeveledPartitionParty.copy_zero, LeveledPartitionParty.leveledPartitionParty_scale_zero (W.pos c hc)]).trans
    (LeveledPartitionParty.sum_zero W.s)
theorem ap_scale {ξ : ℝ} (hξ : 0 < ξ) (x : LeveledPartitionParty Name) : W.ap (x.scale ξ) = (W.ap x).scale ξ :=
  (LeveledPartitionParty.sum_congr fun c _ => by rw [LeveledPartitionParty.copy_scale c hξ, LeveledPartitionParty.scale_comm]).trans (LeveledPartitionParty.sum_scale W.s _ hξ)
theorem ap_add (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') :
    W.ap (x.add x') = (W.ap x).add (W.ap x') :=
  (LeveledPartitionParty.sum_congr fun c hc => by rw [LeveledPartitionParty.copy_add c h h' hd, LeveledPartitionParty.scale_add (W.pos c hc)]).trans
    (LeveledPartitionParty.sum_add W.s _ _)
theorem exists_move {g : Equiv.Perm (Omega Name)} (hg : Renaming g I) :
    ∃ g', IsRenaming g' ∧ ∀ x : LeveledPartitionParty Name, x.IsOn I → W.ap (x.move g) = (W.ap x).move g' := by
  choose r h₁ h₂ hr using fun c => exists_renaming_copy c I
  obtain ⟨g', hg', hsum⟩ := LeveledPartitionParty.exists_move_sum W.s _ (W.disjoint_copies I)
    (fun c => (r c).1 * g * (r c).1⁻¹) fun c _ => VarCalculus.renaming_conj hg (h₁ c) (h₂ c)
  refine ⟨g', ⟨_, hg'⟩, fun x hx => ?_⟩
  rw [ap, ap, ← hsum _ fun c hc => (hx.copy c).scale (W.pos c hc)]
  refine LeveledPartitionParty.sum_congr fun c _ => ?_
  rw [LeveledPartitionParty.move_scale, hr c _ (hx.move hg.move_fine.1 hg.move_fine.2), hr c x hx, ← LeveledPartitionParty.move_mul,
    ← LeveledPartitionParty.move_mul, inv_mul_cancel_right]
end CopyWord

end AbcFoundations
