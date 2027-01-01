import MLResidual

/-! An initial binary string as a pure condition in column 1. -/
namespace UniversalDet.MitchellChoice.Cut
noncomputable section
open ZFSet Iteration Forcing Search.Code Search.Code.Collapse Tri TA
variable {M I J X Y K p q x y z i : Z} {κ δ : Ord}

def one : Z := {∅}
def cells (K : Z) : Z := prod K {one}
def location (i : Z) := pair i one
open Classical in
def bit (X i : Z) : Z := if i ∈ X then one else ∅

theorem one_eq : one = (1 : Ord).toZFSet := by
  simpa [one] using (Ordinal.toZFSet_add_one (0 : Ord)).symm

theorem one_rank : one.rank = 1 := by
  rw [one,rank_singleton,rank_empty]
  simp

theorem one_ne : one ≠ ∅ := by
  intro h
  have c := one_rank
  rw [h,rank_empty] at c
  exact zero_ne_one c

theorem bit_eq : bit X i = bit Y i ↔ (i ∈ X ↔ i ∈ Y) := by
  by_cases u : i ∈ X <;> by_cases v : i ∈ Y <;>
    simp [bit,u,v,one_ne,one_ne.symm]

theorem unit_mem (m : ModelsZF M) : one ∈ M := by
  simpa only [one,pair_eq_singleton] using m.pair _ m.empty _ m.empty

theorem cells_mem (m : ModelsZF M) (hk : K ∈ M) : cells K ∈ M :=
  m.product hk (by simpa only [pair_eq_singleton] using m.pair _ (unit_mem m) _ (unit_mem m))

theorem pos_iff : location i ∈ cells K ↔ i ∈ K := by
  simp [location,cells]

theorem loc_mem (m : ModelsZF M) (hi : i ∈ M) : location i ∈ M :=
  m.ordered hi (unit_mem m)

def block (I X : Z) : Z := filterPairs (prod (cells I) {∅,one}) fun u z =>
  ∃ i ∈ I, u = location i ∧ ((i ∈ X ∧ z = one) ∨ (i ∉ X ∧ z = ∅))

theorem block_mem (m : ModelsZF M) (hi : I ∈ M) (hx : X ∈ M) : block I X ∈ M := by
  have t : Definable (α := Fin 4) (fun _ v u z =>
      ∃ i ∈ v 0, u = pair i (v 1) ∧ ((i ∈ v 2 ∧ z = v 1) ∨ (i ∉ v 2 ∧ z = v 3))) := by
    intro α f u z
    firstOrder
  exact internal_pairs m (m.product (cells_mem m hi) (m.pair _ m.empty _ (unit_mem m))) (@t)
    (v := ![I,one,X,∅]) (by intro i; fin_cases i; exact hi; exact unit_mem m; exact hx; exact m.empty)

theorem in_block : pair x z ∈ block I X ↔ ∃ i ∈ I, x = location i ∧ z = bit X i := by
  rw [block,pair_filterPairs]
  constructor
  · rintro ⟨_,i,h,rfl,v⟩
    refine ⟨i,h,rfl,?_⟩
    rcases v with ⟨u,rfl⟩|⟨u,rfl⟩ <;> simp [bit,u]
  rintro ⟨i,h,rfl,rfl⟩
  refine ⟨pair_mem_prod.mpr ⟨pos_iff.mpr h,?_⟩,i,h,rfl,?_⟩ <;>
    by_cases e : i ∈ X <;> simp [bit,e]

theorem read_bit (hi : i ∈ I) : pair (location i) (bit X i) ∈ block I X :=
  in_block.mpr ⟨i,hi,rfl,rfl⟩

theorem block_form (k : z ∈ block I X) :
    ∃ i ∈ I, z = pair (location i) (bit X i) := by
  obtain ⟨x,_,y,_,rfl⟩ := mem_prod.mp ((show block I X ⊆ prod (cells I) {∅,one} from
    by unfold block filterPairs; exact sep_subset) k)
  obtain ⟨i,h,rfl,rfl⟩ := in_block.mp k
  exact ⟨i,h,rfl⟩

theorem block_uv : UniqueValues (block I X) := by
  intro u v w a b
  obtain ⟨i,_,rfl,rfl⟩ := in_block.mp a
  obtain ⟨j,_,e,rfl⟩ := in_block.mp b
  rw [(pair_inj.mp e).1]

theorem block_order : block I X ⊆ block J Y ↔ I ⊆ J ∧ Agree I X Y := by
  constructor
  · intro s
    have a (i : Z) (hi : i ∈ I) : i ∈ J ∧ (i ∈ X ↔ i ∈ Y) := by
      obtain ⟨j,h,e,v⟩ := in_block.mp (s (read_bit hi))
      obtain rfl := (pair_inj.mp e).1
      exact ⟨h,bit_eq.mp v⟩
    exact ⟨fun i hi => (a i hi).1,fun i hi => (a i hi).2⟩
  rintro ⟨sub,b⟩ z k
  obtain ⟨i,h,rfl⟩ := block_form k
  exact in_block.mpr ⟨_,sub h,rfl,bit_eq.mpr (b i h)⟩

theorem block_small (m : ModelsZF M) (hk : κ.toZFSet ∈ M) (lt : I ∈ κ.toZFSet) :
    SmallDomain M κ (Columns.args (block I X)) := by
  have hi := m.trans _ hk lt
  let f := filterPairs (prod I (cells I)) fun i t => t = location i
  have code : Definable (α := Fin 1) (fun _ v i t => t = pair i (v 0)) := by
    intro α v i t
    firstOrder
  have hf : f ∈ M := internal_pairs m (m.product hi (cells_mem m hi)) (@code)
    (v := ![one]) (by intro i; fin_cases i; exact unit_mem m)
  obtain ⟨a,h,rfl⟩ := Ordinal.mem_toZFSet_iff.mp lt
  refine ⟨a,h,f,hf,fun {_ _ _} e d => (pair_filterPairs.mp e).2.trans
    (pair_filterPairs.mp d).2.symm,?_⟩
  rintro x ⟨z,b⟩
  obtain ⟨i,u,rfl,_⟩ := in_block.mp b
  exact ⟨_,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨u,pos_iff.mpr u⟩,rfl⟩⟩

theorem bit_admissible (m : ModelsZF M) :
    bit X i ∈ M ∧ Columns.Admissible omegaZ one (bit X i).rank.toZFSet := by
  by_cases h : i ∈ X
  · rw [bit,ite_eq_left h,one_rank]
    exact ⟨unit_mem m,.inr ⟨one_eq.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
      Ordinal.one_lt_omega0,one_eq.symm⟩⟩
  rw [bit,ite_eq_right h,rank_empty]
  exact ⟨m.empty,.inl (by simp [one])⟩

theorem binary (a : Columns.Admissible omegaZ one z.rank.toZFSet) : z = ∅ ∨ z = one := by
  have b : z.rank ≤ 1 := by
    rw [one_eq] at a
    rcases a with l|⟨_,e⟩
    · exact (Ordinal.toZFSet_mem_toZFSet_iff.mp l).le
    exact (Ordinal.toZFSet_injective e).le
  have empty (x : Z) (h : x ∈ z) : x = ∅ := by
    ext t
    simp only [notMem_empty,iff_false]
    intro k
    have l : x.rank < Order.succ 0 := by simpa using (rank_lt_of_mem h).trans_le b
    exact (not_lt_of_ge (show (0 : Ord) ≤ t.rank from bot_le)) ((rank_lt_of_mem k).trans_le (Order.le_of_lt_succ l))
  by_cases c : ∃ x, x ∈ z
  · obtain ⟨x,h⟩ := c
    right
    ext y
    rw [one,mem_singleton]
    exact ⟨empty _,fun e => (e.trans (empty _ h).symm).symm ▸ h⟩
  left
  ext y
  simp only [notMem_empty,iff_false]
  exact fun h => c ⟨y,h⟩

theorem block_condition (r : Columns.Ready M κ δ) (a : I ∈ κ.toZFSet) (b : X ∈ M) :
    block I X ∈ Q M κ δ := by
  have h : one ∈ δ.toZFSet := one_eq.symm ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
    (Ordinal.one_lt_omega0.trans (r.infinite.trans r.below))
  refine r.mem.mpr ⟨block_mem r.model (r.model.trans _ r.row a) b,block_uv,
    block_small r.model r.row a,?_⟩
  intro z k
  obtain ⟨i,l,rfl⟩ := block_form k
  obtain ⟨u,v⟩ := bit_admissible (X := X) (i := i) r.model
  exact ⟨i,(isOrdinal_toZFSet κ).mem_trans l a,one,h,_,u,rfl,v⟩

#print axioms block_condition
end
end UniversalDet.MitchellChoice.Cut
