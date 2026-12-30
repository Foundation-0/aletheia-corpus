module

public import AbcConjecture.Foundations.Places.VariableEntropy.Basic
import AbcConjecture.Foundations.Places.VariableEntropy.Chain.Level
import AbcConjecture.Foundations.Models.PartiesVariablesAndSystems

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
set_option warn.classDefReducibility false
universe u

set_option linter.unusedSectionVars false
variable {N : Type} [Alphabet N] [DecidableEq N]

namespace LeveledPartitionParty
open LeveledPartitionPartyLevels
variable {I I' : Finset N} {x x' y : LeveledPartitionParty N}
theorem OneChain.symm (h : OneChain I x x') : OneChain I x' x := oneChain_symm h
theorem IsOn.oneChain_scale (h : x.IsOn I) {ξ ξ' : ℝ} (hξ : 0 < ξ) (hξ' : 0 < ξ') :
    OneChain I (x.scale ξ) (x.scale ξ') :=
  ⟨h.scale hξ, h.scale hξ', fun _ _ => (oneChain_self h).2.2 _ _⟩
theorem IsOn.oneChain_zero (h : x.IsOn I) : OneChain I x zero :=
  ⟨h, isOn_zero, fun s t => read_zero (I := I) t ▸ comparable_ite (read_on x I s) _⟩
theorem OneChain.lift' (h : OneChain I x x') {ϱ ϱ' : ℝ} (hϱ : 0 ≤ ϱ) (hϱ' : 0 ≤ ϱ') :
    OneChain I (x.lift ϱ I) (x'.lift ϱ' I) :=
  ⟨h.1.lift hϱ, h.2.1.lift hϱ', fun s t => by rw [read_lift, read_lift]; exact h.2.2 _ _⟩
theorem IsOn.oneChain_lift (h : x.IsOn I) {ϱ ϱ' : ℝ} (hϱ : 0 ≤ ϱ) (hϱ' : 0 ≤ ϱ') :
    OneChain I (x.lift ϱ I) (x.lift ϱ' I) ∧ OneChain I (x.lift ϱ I) (F (fine I)) ∧
      OneChain I x (FT ⊤ I) :=
  ⟨(oneChain_self h).lift' hϱ hϱ',
    ⟨h.lift hϱ, isOn_F le_rfl, fun s t => read_F_fine (I := I) t ▸ comparable_ite (read_on _ I s) _⟩,
    ⟨h, isOn_variablePartition le_top, fun s t => read_topPartition (I := I) t ▸ comparable_ite (read_on x I s) _⟩⟩
theorem OneChain.lift (h : OneChain I x x') {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    OneChain I (x.lift ϱ I) (x'.lift ϱ I) ∧ entropyDist I (x.lift ϱ I) (x'.lift ϱ I) = entropyDist I x x' := by
  refine ⟨h.lift' hϱ hϱ, congrArg Real.sqrt (LeveledPartitionPartyLevels.integral_congr fun r hr => ?_)⟩
  rw [level_lift h.1 ϱ hr, level_lift h.2.1 ϱ hr, add_sub_add_left_eq_sub]
theorem entropyInner_scale (x x' : LeveledPartitionParty N) {ξ ξ' : ℝ} (hξ : 0 < ξ) (hξ' : 0 < ξ') :
    entropyInner I (x.scale ξ) (x'.scale ξ') = ξ * ξ' * entropyInner I x x' := by
  simp only [entropyInner, level_scale _ hξ, level_scale _ hξ', mul_mul_mul_comm ξ _ ξ',
    intervalIntegral.integral_const_mul]
theorem OneChain.scale (h : OneChain I x x') {ξ ξ' : ℝ} (hξ : 0 < ξ) (hξ' : 0 < ξ') :
    OneChain I (x.scale ξ) (x'.scale ξ') ∧ entropyInner I (x.scale ξ) (x'.scale ξ') = ξ * ξ' * entropyInner I x x' :=
  ⟨⟨h.1.scale hξ, h.2.1.scale hξ', fun _ _ => h.2.2 _ _⟩, entropyInner_scale x x' hξ hξ'⟩
theorem oneChain_F {Y Y' : Var N} (h : Y.IsVariableOn I) (le : Y ≤ Y') :
    OneChain I (F Y) (F Y') ∧ entropyInner I (F Y) (F Y') = ent I Y' := by
  have h' : Y'.IsVariableOn I := h.trans le
  refine ⟨⟨isOn_F h, isOn_F h', fun s t => ?_⟩, entropyInner_F h le⟩
  rw [read_F h, read_F h']
  split_ifs
  exacts [.inl le_rfl, .inl h', .inl le_top, .inr h, .inl le, .inl le_top, .inr le_top, .inr le_top, .inl le_rfl]
theorem entropyInner_congr (h : OneChain I x x') (h' : OneChain I' x x') : entropyInner I x x' = entropyInner I' x x' :=
  (entropyInner_of_subset (h.1.inter h'.1) (h.2.1.inter h'.2.1) Finset.inter_subset_left h).trans
    (entropyInner_of_subset (h.1.inter h'.1) (h.2.1.inter h'.2.1) Finset.inter_subset_right h').symm
theorem entropyInner_comm (I : Finset N) (x x' : LeveledPartitionParty N) : entropyInner I x x' = entropyInner I x' x := by
  simp only [entropyInner, mul_comm]
theorem entropyDist_sq (h : x.IsOn I) (h' : x'.IsOn I) :
    entropyDist I x x' ^ 2 = entropyInner I x x + entropyInner I x' x' - 2 * entropyInner I x x' := by
  have := (profile h).integral_sub_sq (profile h') 1
  simp only [one_mul, one_pow, mul_one] at this
  rw [entropyDist, Real.sq_sqrt (intervalIntegral.integral_nonneg (ent_nonneg _ _) fun _ _ => sq_nonneg _)]
  exact this
theorem entropyInner_sq_le (h : x.IsOn I) (h' : x'.IsOn I) :
    entropyInner I x x' ^ 2 ≤ entropyInner I x x * entropyInner I x' x' := (profile h).integral_mul_sq_le (profile h')
set_option linter.unusedVariables false in
theorem entropyInner_lift (h : x.IsOn I) (h' : x'.IsOn I) {ϱ : ℝ} (hϱ : 0 ≤ ϱ) :
    entropyInner I (x.lift ϱ I) x' = ϱ * entropyInner I (F (fine I)) x' + entropyInner I x x' := by
  have top := ((profile (isOn_F (I := I) le_rfl)).intervalIntegrable_mul (profile h')).const_mul ϱ
  have pair := (profile h).intervalIntegrable_mul (profile h')
  simp only [← level_eq_profileQuantile] at top pair
  rw [entropyInner, entropyInner, entropyInner, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add top pair]
  refine LeveledPartitionPartyLevels.integral_congr fun r hr => ?_
  rw [level_lift h ϱ hr, level_of_drop read_F_fine hr, one_mul, add_mul]
set_option linter.unusedVariables false in
theorem entropyInner_FT_top (h : x.IsOn I) : entropyInner I (FT ⊤ I) x = -entropyInner I (F (fine I)) x := by
  rw [entropyInner, entropyInner, ← intervalIntegral.integral_neg]
  refine LeveledPartitionPartyLevels.integral_congr fun r hr => ?_
  rw [level_of_drop read_topPartition hr, level_of_drop read_F_fine hr, neg_mul]

open Classical in
def norm (x : LeveledPartitionParty N) : ℝ := if h : x.Plus then √(entropyInner h.choose x x) else 0
theorem norm_nonneg (x : LeveledPartitionParty N) : 0 ≤ x.norm := by
  rw [norm]
  split_ifs
  exacts [Real.sqrt_nonneg _, le_rfl]
theorem IsOn.norm_sq (h : x.IsOn I) : x.norm ^ 2 = entropyInner I x x := by
  have plus : x.Plus := ⟨I, h⟩
  rw [norm, dite_eq_left plus, entropyInner_congr (oneChain_self plus.choose_spec) (oneChain_self h), Real.sq_sqrt]
  exact intervalIntegral.integral_nonneg (ent_nonneg _ _) fun _ _ => mul_self_nonneg _
theorem leveledPartitionParty_norm_zero : (zero : LeveledPartitionParty N).norm = 0 :=
  pow_eq_zero_iff two_ne_zero |>.1 ((isOn_zero (I := ∅)).norm_sq.trans (entropyInner_zero_right _))
theorem Plus.norm_eq_zero (h : x.Plus) : x.norm = 0 ↔ x = zero := by
  obtain ⟨I, h⟩ := h
  exact ⟨fun h₀ => eq_zero_of_entropyInner_self h (by rw [← h.norm_sq, h₀, zero_pow two_ne_zero]),
    fun h₀ => h₀ ▸ leveledPartitionParty_norm_zero⟩
theorem Plus.norm_scale (h : x.Plus) {ξ : ℝ} (hξ : 0 < ξ) : (x.scale ξ).norm = ξ * x.norm := by
  obtain ⟨I, h⟩ := h
  rw [← pow_left_inj₀ (norm_nonneg _) (mul_nonneg hξ.le (norm_nonneg _)) two_ne_zero, (h.scale hξ).norm_sq,
    entropyInner_scale x x hξ hξ, mul_pow, h.norm_sq, sq]
theorem Plus.norm_move (h : x.Plus) {g : Equiv.Perm (Omega N)} (hg : IsRenaming g) : (x.move g).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  obtain ⟨J, hg⟩ := hg
  have on : x.IsOn (I ∪ J) := h.mono_set Finset.subset_union_left
  have ren : Renaming g (I ∪ J) := hg.mono Finset.subset_union_right
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, on.norm_sq,
    (on.move ren.move_fine.1 ren.move_fine.2).norm_sq, entropyInner, entropyInner, level_move ren]
theorem norm_add_sq (h : x.IsOn I) (h' : x'.IsOn I') (hd : Disjoint I I') :
    (x.add x').norm ^ 2 = x.norm ^ 2 + x'.norm ^ 2 := by
  rw [(h.add h' hd).norm_sq, h.norm_sq, h'.norm_sq, entropyInner_add_self h h' hd]
theorem IsOn.entropyDist_scale (h : x.IsOn I) {ξ ξ' : ℝ} (hξ : 0 < ξ) (hξ' : 0 < ξ') :
    entropyDist I (x.scale ξ) (x.scale ξ') = |ξ - ξ'| * x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ entropyDist I _ _ from Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    two_ne_zero, entropyDist_sq (h.scale hξ) (h.scale hξ'), entropyInner_scale x x hξ hξ, entropyInner_scale x x hξ' hξ',
    entropyInner_scale x x hξ hξ', mul_pow, sq_abs, h.norm_sq]
  ring
theorem IsOn.entropyDist_zero (h : x.IsOn I) : entropyDist I x zero = x.norm := by
  rw [← pow_left_inj₀ (show 0 ≤ entropyDist I _ _ from Real.sqrt_nonneg _) (norm_nonneg _) two_ne_zero,
    entropyDist_sq h isOn_zero, entropyInner_zero_right, entropyInner_zero_right, h.norm_sq]
  ring

theorem norm_sum_sq {J : Type} (s : Finset J) (x : J → LeveledPartitionParty N) (A : J → Finset N) (h : ∀ j ∈ s, (x j).IsOn (A j))
    (hd : (s : Set J).PairwiseDisjoint A) : (sum s x).norm ^ 2 = ∑ j ∈ s, (x j).norm ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty, leveledPartitionParty_norm_zero, Finset.sum_empty, zero_pow two_ne_zero]
  | insert j s hj ih =>
    have sub : (s : Set J) ⊆ (insert j s : Finset J) := Finset.coe_subset.2 (Finset.subset_insert j s)
    have on : ∀ k ∈ s, (x k).IsOn (A k) := fun k hk => h k (sub hk)
    have disj : Disjoint (A j) (s.biUnion A) := (Finset.disjoint_biUnion_right _ _ _).2 fun k hk =>
      hd (Finset.mem_insert_self j s) (sub hk) fun e => hj (e ▸ hk)
    rw [sum_insert, norm_add_sq (h j (Finset.mem_insert_self j s)) (isOn_sum s x A on (hd.subset sub)) disj,
      ih on (hd.subset sub), Finset.sum_insert hj]
end LeveledPartitionParty

open LeveledPartitionParty in
theorem Copies.norm_pow {m : ℕ} (c : Copies m) {x : Fin m → LeveledPartitionParty Name}
    (h : ∀ j, (x j).IsOn (c.I j)) :
    (c.pow x).norm = (LeveledPartitionParty.addList (List.ofFn x)).norm := by
  have apart : ∀ {j j'} (k : Fin (c.q j)) (k' : Fin (c.q j')), (⟨j, k⟩ : Σ j, Fin (c.q j)) ≠ ⟨j', k'⟩ →
      Disjoint (c.I' j k) (c.I' j' k') := fun _ _ ne => c.disj' ne
  have inner : ∀ j, ((Finset.univ : Finset (Fin (c.q j))) : Set _).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => apart k k' fun e => ne (by simpa using e)
  have copy : ∀ j k, ((x j).move (c.g j k).1).IsOn (c.I' j k) := fun j k => (h j).move (c.moves j k) (c.moves_off j k)
  have block : ∀ j, (sum Finset.univ fun k => (x j).move (c.g j k).1).IsOn (Finset.univ.biUnion (c.I' j)) :=
    fun j => isOn_sum _ _ _ (fun k _ => copy j k) (inner j)
  have q_pos : ∀ j, (0 : ℝ) < c.q j := fun j => Nat.cast_pos.2 (c.pos j)
  have w_pos : ∀ j, 0 < 1 / √(c.q j) := fun j => one_div_pos.2 (Real.sqrt_pos.2 (q_pos j))
  have outer : ((Finset.univ : Finset (Fin m)) : Set _).PairwiseDisjoint fun j => Finset.univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (Finset.disjoint_biUnion_left _ _ _).2 fun k _ => (Finset.disjoint_biUnion_right _ _ _).2
      fun k' _ => apart k k' fun e => ne (congrArg Sigma.fst e)
  simp only [Copies.pow, addList_ofFn]
  rw [← pow_left_inj₀ (LeveledPartitionParty.norm_nonneg _) (LeveledPartitionParty.norm_nonneg _) two_ne_zero,
    norm_sum_sq _ _ _ (fun j _ => (block j).scale (w_pos j)) outer,
    norm_sum_sq _ _ c.I (fun j _ => h j) fun j _ j' _ ne => c.disj ne]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Plus.norm_scale ⟨_, block j⟩ (w_pos j), mul_pow, norm_sum_sq _ _ _ (fun k _ => copy j k) (inner j)]
  simp only [fun k => Plus.norm_move ⟨_, h j⟩ (c.g j k).2]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_pow, Real.sq_sqrt (q_pos j).le,
    one_pow, ← mul_assoc, one_div_mul_cancel (q_pos j).ne', one_mul]

open LeveledPartitionParty in
theorem CopyWord.norm_ap (W : CopyWord) {x : LeveledPartitionParty Name} (h : x.Plus) : (W.ap x).norm = x.norm := by
  obtain ⟨I, h⟩ := h
  have copy : ∀ c, (x.copy c).norm = x.norm := fun c => by
    obtain ⟨g, -, -, hg⟩ := exists_renaming_copy c I
    rw [hg x h, Plus.norm_move ⟨I, h⟩ g.2]
  have apart : (W.s : Set ℕ).PairwiseDisjoint fun c => I.image (Name.emb c) := fun c _ c' _ ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨b, -, e⟩ := Finset.mem_image.1 hn'
      exact ne (Name.emb_inj e).1.symm
  rw [← pow_left_inj₀ (LeveledPartitionParty.norm_nonneg _) (LeveledPartitionParty.norm_nonneg _) two_ne_zero, CopyWord.ap,
    norm_sum_sq _ _ _ (fun c hc => (h.copy c).scale (W.pos c hc)) apart,
    Finset.sum_congr rfl fun c hc => by rw [Plus.norm_scale ⟨_, h.copy c⟩ (W.pos c hc), copy, mul_pow],
    ← Finset.sum_mul, W.sq, one_mul]

end AbcFoundations
