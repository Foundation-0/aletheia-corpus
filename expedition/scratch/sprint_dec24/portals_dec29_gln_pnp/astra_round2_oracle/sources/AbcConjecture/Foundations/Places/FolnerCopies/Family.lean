module

public import AbcConjecture.Foundations.Places.FolnerCopies.Blocks

@[expose] public section

open Finset
noncomputable section
namespace AbcFoundations.FolnerCopies
set_option warn.classDefReducibility false

section Sum
variable {A A' : Type} (s : Finset A) (y : A → LeveledPartitionParty Name)

theorem sum_scale {ξ : ℝ} (hξ : 0 < ξ) : (LeveledPartitionParty.sum s y).scale ξ = LeveledPartitionParty.sum s fun a => (y a).scale ξ := by
  funext t
  simp only [LeveledPartitionParty.scale, LeveledPartitionParty.sum, div_le_iff₀ hξ, zero_mul]

theorem sum_move (g : Equiv.Perm (Omega Name)) : (LeveledPartitionParty.sum s y).move g = LeveledPartitionParty.sum s fun a => (y a).move g := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [LeveledPartitionParty.sum_empty, LeveledPartitionParty.sum_empty, LeveledPartitionParty.move_zero]
  | insert a s _ ih => rw [LeveledPartitionParty.sum_insert, LeveledPartitionParty.sum_insert, LeveledPartitionParty.move_add, ih]

theorem sum_congr {s : Finset A} {y y' : A → LeveledPartitionParty Name} (h : ∀ a ∈ s, y a = y' a) :
    LeveledPartitionParty.sum s y = LeveledPartitionParty.sum s y' := by
  funext t
  rw [LeveledPartitionParty.sum, LeveledPartitionParty.sum, sup_congr rfl fun a ha => congrFun (h a ha) t,
    inf_congr rfl fun a ha => congrFun (h a ha) t]

theorem sum_union [DecidableEq A] (s' : Finset A) :
    LeveledPartitionParty.sum (s ∪ s') y = (LeveledPartitionParty.sum s y).add (LeveledPartitionParty.sum s' y) := by
  funext t
  by_cases ht : t ≤ 0 <;> simp only [LeveledPartitionParty.sum, LeveledPartitionParty.add, ht, ite_true, ite_false, sup_union, inf_union]

theorem sum_image [DecidableEq A'] (e : A → A') (y : A' → LeveledPartitionParty Name) :
    LeveledPartitionParty.sum (s.image e) y = LeveledPartitionParty.sum s fun a => y (e a) := by
  funext t
  simp only [LeveledPartitionParty.sum, sup_image, inf_image, Function.comp_def]

theorem sum_sigma {T : A → Type} (t : ∀ a, Finset (T a)) (y : Sigma T → LeveledPartitionParty Name) :
    LeveledPartitionParty.sum (s.sigma t) y = LeveledPartitionParty.sum s fun a => LeveledPartitionParty.sum (t a) fun b => y ⟨a, b⟩ := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [LeveledPartitionParty.sum, hr, ite_true, ite_false, sup_sigma, inf_sigma]

theorem sum_product (t : Finset A') (y : A × A' → LeveledPartitionParty Name) :
    LeveledPartitionParty.sum (s ×ˢ t) y = LeveledPartitionParty.sum s fun a => LeveledPartitionParty.sum t fun b => y (a, b) := by
  funext r
  by_cases hr : r ≤ 0 <;> simp only [LeveledPartitionParty.sum, hr, ite_true, ite_false, sup_product_left, inf_product_left]

variable {s y} {B : A → Finset Name}

private theorem sum_induction [DecidableEq A] (h : ∀ a ∈ s, (y a).IsOn (B a)) (hd : (s : Set A).PairwiseDisjoint B)
    {p : Finset A → Prop} (empty : p ∅) (step : ∀ a s I I', a ∉ s → (y a).IsOn I → (LeveledPartitionParty.sum s y).IsOn I' →
      Disjoint I I' → p s → p (insert a s)) : p s := by
  induction s using Finset.induction_on with
  | empty => exact empty
  | insert a s ha ih =>
    have h' := fun b hb => h b (mem_insert_of_mem hb)
    have hd' : (s : Set A).PairwiseDisjoint B := hd.subset (by simp)
    exact step a s _ _ ha (h a (mem_insert_self _ _)) (LeveledPartitionParty.isOn_sum s y B h' hd')
      ((disjoint_biUnion_right _ _ _).2 fun b hb => hd (by simp) (by simp [hb]) fun e => ha (e ▸ hb)) (ih h' hd')

theorem norm_sum_sq (h : ∀ a ∈ s, (y a).IsOn (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    (LeveledPartitionParty.sum s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2 := by
  classical
  refine sum_induction h hd (p := fun s => (LeveledPartitionParty.sum s y).norm ^ 2 = ∑ a ∈ s, (y a).norm ^ 2) ?_ ?_
  · rw [LeveledPartitionParty.sum_empty, (LeveledPartitionParty.Plus.norm_eq_zero ⟨∅, LeveledPartitionParty.isOn_zero⟩).2 rfl]
    simp
  · intro a s I I' ha on on' hd ih
    rw [LeveledPartitionParty.sum_insert, LeveledPartitionParty.norm_add_sq on on' hd, ih, sum_insert ha]

theorem ap_sum (W : CopyWord) (h : ∀ a ∈ s, (y a).IsOn (B a)) (hd : (s : Set A).PairwiseDisjoint B) :
    W.ap (LeveledPartitionParty.sum s y) = LeveledPartitionParty.sum s fun a => W.ap (y a) := by
  classical
  refine sum_induction h hd (p := fun s => W.ap (LeveledPartitionParty.sum s y) = LeveledPartitionParty.sum s fun a => W.ap (y a)) ?_ ?_
  · rw [LeveledPartitionParty.sum_empty, LeveledPartitionParty.sum_empty, W.ap_zero]
  · intro a s I I' _ on on' hd ih
    rw [LeveledPartitionParty.sum_insert, LeveledPartitionParty.sum_insert, W.ap_add on on' hd, ih]
end Sum

variable {m : ℕ}

structure Family (I : Fin m → Finset Name) (A : Type) where
  s : Finset A
  j : A → Fin m
  w : A → ℝ
  φ : A → LeveledPartitionParty Name → LeveledPartitionParty Name
  B : A → Finset Name
  pos : ∀ a ∈ s, 0 < w a
  copy : ∀ a ∈ s, IsCopy (φ a) (I (j a)) (B a)
  disj : (s : Set A).PairwiseDisjoint B

namespace Family
variable {I : Fin m → Finset Name} {A A' : Type} (𝓕 : Family I A) {t : Finset A} {x : Fin m → LeveledPartitionParty Name}

def ap (t : Finset A) (x : Fin m → LeveledPartitionParty Name) : LeveledPartitionParty Name :=
  LeveledPartitionParty.sum t fun a => (𝓕.φ a (x (𝓕.j a))).scale (𝓕.w a)

private theorem isOn_term (hx : ∀ j, (x j).IsOn (I j)) {a : A} (ha : a ∈ 𝓕.s) :
    ((𝓕.φ a (x (𝓕.j a))).scale (𝓕.w a)).IsOn (𝓕.B a) := ((𝓕.copy a ha).isOn (hx _)).scale (𝓕.pos a ha)

theorem isOn_ap (hx : ∀ j, (x j).IsOn (I j)) (ht : t ⊆ 𝓕.s) : (𝓕.ap t x).IsOn (t.biUnion 𝓕.B) :=
  LeveledPartitionParty.isOn_sum t _ _ (fun _ ha => 𝓕.isOn_term hx (ht ha)) (𝓕.disj.subset ht)

theorem norm_ap_sq (hx : ∀ j, (x j).IsOn (I j)) (ht : t ⊆ 𝓕.s) :
    (𝓕.ap t x).norm ^ 2 = ∑ a ∈ t, 𝓕.w a ^ 2 * (x (𝓕.j a)).norm ^ 2 := by
  rw [ap, norm_sum_sq (fun _ ha => 𝓕.isOn_term hx (ht ha)) (𝓕.disj.subset ht)]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [LeveledPartitionParty.Plus.norm_scale ⟨_, (𝓕.copy a (ht ha)).isOn (hx _)⟩ (𝓕.pos a (ht ha)), (𝓕.copy a (ht ha)).norm (hx _),
    mul_pow]

theorem ap_split [DecidableEq A] (ht : t ⊆ 𝓕.s) (x : Fin m → LeveledPartitionParty Name) :
    𝓕.ap 𝓕.s x = (𝓕.ap t x).add (𝓕.ap (𝓕.s \ t) x) := by
  rw [ap, ap, ap, ← sum_union, union_sdiff_of_subset ht]

theorem disjoint_split [DecidableEq A] (ht : t ⊆ 𝓕.s) : Disjoint (t.biUnion 𝓕.B) ((𝓕.s \ t).biUnion 𝓕.B) :=
  (disjoint_biUnion_left _ _ _).2 fun _ ha => (disjoint_biUnion_right _ _ _).2 fun _ hb =>
    𝓕.disj (ht ha) (mem_sdiff.1 hb).1 fun e => (mem_sdiff.1 hb).2 (e ▸ ha)

theorem exists_renaming [DecidableEq A'] (𝓖 : Family I A') (ht : t ⊆ 𝓕.s) {e : A → A'} (inj : Function.Injective e)
    (mem : t.image e ⊆ 𝓖.s) (hj : ∀ a ∈ t, 𝓖.j (e a) = 𝓕.j a) (hw : ∀ a ∈ t, 𝓖.w (e a) = 𝓕.w a) :
    ∃ g, IsRenaming g ∧ ∀ x : Fin m → LeveledPartitionParty Name, (∀ j, (x j).IsOn (I j)) →
      (𝓕.ap t x).move g = 𝓖.ap (t.image e) x := by
  have mem' : ∀ a ∈ t, e a ∈ 𝓖.s := fun a ha => mem (mem_image_of_mem e ha)
  obtain ⟨g, ren, hg⟩ := exists_renaming_copies (I := fun a => I (𝓕.j a)) (φ' := fun a => 𝓖.φ (e a))
    (B' := fun a => 𝓖.B (e a)) (fun a ha => 𝓕.copy a (ht ha)) (fun a ha => hj a ha ▸ 𝓖.copy _ (mem' a ha))
    (𝓕.disj.subset ht) fun a ha b hb ne => 𝓖.disj (mem' a ha) (mem' b hb) (inj.ne ne)
  refine ⟨g, ren, fun x hx => ?_⟩
  rw [ap, ap, sum_move, sum_image]
  exact sum_congr fun a ha => by rw [LeveledPartitionParty.move_scale, hg a ha _ (hx _), hj a ha, hw a ha]
end Family

private theorem disjoint_image_emb {I I' : Finset Name} {c c' : ℕ} (h : Disjoint I I' ∨ c ≠ c') :
    Disjoint (I.image (Name.emb c)) (I'.image (Name.emb c')) := by
  simp only [disjoint_left, mem_image]
  rintro _ ⟨n, hn, rfl⟩ ⟨n', hn', e⟩
  obtain ⟨rfl, rfl⟩ := Name.emb_inj e
  exact h.elim (fun h => disjoint_left.1 h hn hn') fun h => h rfl

variable (W : CopyWord) (c : Copies m) {x : Fin m → LeveledPartitionParty Name}

theorem disjoint_plain : ((univ ×ˢ W.s : Finset (Fin m × ℕ)) : Set (Fin m × ℕ)).PairwiseDisjoint
    fun a => (c.I a.1).image (Name.emb a.2) := by
  rintro ⟨j, n⟩ - ⟨j', n'⟩ - ne
  exact disjoint_image_emb (or_iff_not_imp_right.2 fun e => c.disj fun e' => ne (Prod.ext e' (not_not.1 e)))

def plain : Family c.I (Fin m × ℕ) where
  s := univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2
  φ a := LeveledPartitionParty.copy a.2
  B a := (c.I a.1).image (Name.emb a.2)
  pos _ ha := W.pos _ (mem_product.1 ha).2
  copy _ _ := isCopy_copy _ _
  disj := disjoint_plain W c

theorem ap_plain (hx : ∀ j, (x j).IsOn (c.I j)) :
    W.ap (LeveledPartitionParty.addList (List.ofFn x)) = (plain W c).ap (plain W c).s x := by
  rw [LeveledPartitionParty.addList_ofFn, ap_sum W (fun j _ => hx j) fun _ _ _ _ ne => c.disj ne]
  exact (sum_product univ W.s fun a => ((x a.1).copy a.2).scale (W.w a.2)).symm

theorem disjoint_power (s : Set (Σ j, Fin (c.q j) × ℕ)) :
    s.PairwiseDisjoint fun a => (c.I' a.1 a.2.1).image (Name.emb a.2.2) := by
  rintro ⟨j, k, n⟩ - ⟨j', k', n'⟩ - ne
  refine disjoint_image_emb (or_iff_not_imp_right.2 fun e => c.disj' (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e' => ne ?_)
  cases e'
  cases not_not.1 e
  rfl

theorem inv_sqrt_pos (j : Fin m) : 0 < 1 / √(c.q j) := one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 (c.pos j)))

def power : Family c.I (Σ j, Fin (c.q j) × ℕ) where
  s := univ.sigma fun _ => univ ×ˢ W.s
  j a := a.1
  w a := W.w a.2.2 * (1 / √(c.q a.1))
  φ a x := (x.move (c.g a.1 a.2.1).1).copy a.2.2
  B a := (c.I' a.1 a.2.1).image (Name.emb a.2.2)
  pos _ ha := mul_pos (W.pos _ (mem_product.1 (mem_sigma.1 ha).2).2) (inv_sqrt_pos c _)
  copy _ _ := (isCopy_copy _ _).comp (isCopy_move c _ _)
  disj := disjoint_power c _

theorem ap_power (hx : ∀ j, (x j).IsOn (c.I j)) : W.ap (c.pow x) = (power W c).ap (power W c).s x := by
  have on : ∀ j k, ((x j).move (c.g j k).1).IsOn (c.I' j k) := fun j k => (isCopy_move c j k).isOn (hx j)
  have disj : ∀ j, ((univ : Finset (Fin (c.q j))) : Set (Fin (c.q j))).PairwiseDisjoint (c.I' j) :=
    fun j k _ k' _ ne => c.disj' (i := ⟨j, k⟩) (j := ⟨j, k'⟩) fun e => ne (by cases e; rfl)
  have disj' : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j => univ.biUnion (c.I' j) :=
    fun j _ j' _ ne => (disjoint_biUnion_left _ _ _).2 fun k _ => (disjoint_biUnion_right _ _ _).2 fun k' _ =>
      c.disj' (i := ⟨j, k⟩) (j := ⟨j', k'⟩) fun e => ne (congrArg Sigma.fst e)
  simp only [Copies.pow, LeveledPartitionParty.addList_ofFn]
  rw [ap_sum W (fun j _ => (LeveledPartitionParty.isOn_sum _ _ _ (fun k _ => on j k) (disj j)).scale (inv_sqrt_pos c j)) disj']
  refine Eq.trans (sum_congr fun j _ => ?_) (sum_sigma _ _ _).symm
  rw [W.ap_scale (inv_sqrt_pos c j), ap_sum W (fun k _ => on j k) (disj j), sum_scale _ _ (inv_sqrt_pos c j),
    sum_product]
  refine sum_congr fun k _ => ?_
  rw [CopyWord.ap, sum_scale _ _ (inv_sqrt_pos c j)]
  exact sum_congr fun n _ => by rw [LeveledPartitionParty.scale_scale, mul_comm]; rfl

end AbcFoundations.FolnerCopies
