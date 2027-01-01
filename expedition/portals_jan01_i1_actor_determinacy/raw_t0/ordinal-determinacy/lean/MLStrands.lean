import MLSync
import MLVerdicts

/-! The same sequence of subsets works for every test table.
    A surjection onto the square suffices. Read only the first index
    of each pair. All graphs used for bounding lie in the indicated model. -/
namespace UniversalDet.MitchellChoice
noncomputable section
open ZFSet Forcing Iteration TA Search.Code Limit.Packing
variable {M W K I X Y E F U D H A B r i j k L R g h : Z} {κ : Ord}

def Grid (K F : Z) := Approx.Surjects K (prod K K) F

theorem grid (m : ModelsZF M) (hk : κ.toZFSet ∈ M) (big : Ordinal.omega0 ≤ κ) :
    ∃ F ∈ M, Grid κ.toZFSet F := by
  obtain ⟨f,hf,u,c⟩ := square m hk big
  have e := Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le big)
  exact Columns.total m hk (m.product hk hk) ⟨_,pair_mem_prod.mpr ⟨e,e⟩⟩ hf u c

def fstMap (K F : Z) := filterPairs (prod K K) fun i r =>
  ∃ y ∈ K, ∃ p ∈ prod K K, p = pair r y ∧ pair i p ∈ F

theorem fstMap_mem (m : ModelsZF M) (hk : K ∈ M) (hf : F ∈ M) :
    fstMap K F ∈ M := by
  have t : Definable (α := Fin 3) (fun _ v i r => ∃ y ∈ v 0, ∃ p ∈ v 1,
      p = pair r y ∧ pair i p ∈ v 2) := by
    intro α f i r
    firstOrder
  exact internal_pairs m (m.product hk hk) (@t) (v := ![K,prod K K,F])
    (by intro i; fin_cases i; exact hk; exact m.product hk hk; exact hf)

theorem at_grid (q : Grid K F) (p : pair i (pair r j) ∈ F) : pair i r ∈ fstMap K F := by
  obtain ⟨a,b⟩ := pair_mem_prod.mp (q.1.1 p)
  obtain ⟨x,y⟩ := pair_mem_prod.mp b
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,x⟩,_,y,_,b,rfl,p⟩

theorem fstMap_fn (q : Grid K F) : IsFunc K K (fstMap K F) := by
  refine ⟨by unfold fstMap filterPairs; exact sep_subset,?_⟩
  intro i hi
  obtain ⟨p,hp,z⟩ := (isFunc_iff.mp q.1).2.2 i hi
  obtain ⟨r,_,j,_,rfl⟩ := mem_prod.mp hp
  refine ⟨r,at_grid q z,?_⟩
  intro s a
  obtain ⟨_,_,_,_,_,rfl,b⟩ := pair_filterPairs.mp a
  exact (pair_inj.mp ((q.1.2 _ hi).unique b z)).1

def sndMap (K I F : Z) := filterPairs (prod I K) fun i j =>
  ∃ r ∈ K, ∃ p ∈ prod K K, p = pair r j ∧ pair i p ∈ F

theorem sndMap_mem (m : ModelsZF M) (hk : K ∈ M) (hi : I ∈ M) (hf : F ∈ M) :
    sndMap K I F ∈ M := by
  have t : Definable (α := Fin 3) (fun _ v i j => ∃ r ∈ v 0, ∃ p ∈ v 1,
      p = pair r j ∧ pair i p ∈ v 2) := by
    intro α f i j
    firstOrder
  exact internal_pairs m (m.product hi hk) (@t) (v := ![K,prod K K,F])
    (by intro i; fin_cases i; exact hk; exact m.product hk hk; exact hf)

theorem sndMap_fn (q : Grid K F) (t : I ⊆ K) : IsFunc I K (sndMap K I F) := by
  refine ⟨by unfold sndMap filterPairs; exact sep_subset,?_⟩
  intro i hi
  obtain ⟨p,hp,z⟩ := (isFunc_iff.mp q.1).2.2 i (t hi)
  obtain ⟨r,a,j,b,rfl⟩ := mem_prod.mp hp
  refine ⟨j,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,b⟩,_,a,_,hp,rfl,z⟩,?_⟩
  intro s c
  obtain ⟨_,_,_,_,_,rfl,d⟩ := pair_filterPairs.mp c
  exact (pair_inj.mp ((q.1.2 _ (t hi)).unique d z)).2

theorem bounded_positions (m : ModelsZF W) (hk : κ.toZFSet ∈ W)
    (reg : RegularBound W κ) (hf : F ∈ W) (q : Grid κ.toZFSet F) (hb : I ∈ κ.toZFSet) :
    ∃ b ∈ κ.toZFSet, ∀ j ∈ κ.toZFSet, b ∈ j → ∀ i r, pair i (pair r j) ∈ F → I ⊆ i := by
  obtain ⟨τ,lt,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hb
  have o := isOrdinal_toZFSet κ
  obtain ⟨β,v,b⟩ := reg τ lt _ (sndMap_mem m hk (m.trans _ hk hb) hf)
    (sndMap_fn q (o.isTransitive _ hb))
  refine ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr v,?_⟩
  intro j hj l i r p
  obtain ⟨a,t⟩ := pair_mem_prod.mp (q.1.1 p)
  rcases (o.mem a).mem_or_subset (o.mem hb) with e|e
  · have u := b _ e j (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,hj⟩,
      _,(pair_mem_prod.mp t).1,_,t,rfl,p⟩)
    exact (mem_irrefl _ (u l)).elim
  exact e

def First (F r j i : Z) := pair i (pair r j) ∈ F ∧ ∀ k ∈ i, pair k (pair r j) ∉ F

theorem first_position (q : Grid K F) (hr : r ∈ K) (hj : j ∈ K) :
    ∃ i ∈ K, First F r j i := by
  obtain ⟨i,k,c⟩ := q.2 _ (pair_mem_prod.mpr ⟨hr,hj⟩)
  obtain ⟨u,a,b⟩ := ZFSet.mem_wf.has_min {v : Z | pair v (pair r j) ∈ F} ⟨i,c⟩
  exact ⟨_,(pair_mem_prod.mp (q.1.1 a)).1,a,fun _ e d => b _ d e⟩

def line (K F X r : Z) := K.sep fun j => ∃ i ∈ X, First F r j i

theorem line_iff (o : K.IsOrdinal) (q : Grid K F) (hj : j ∈ K)
    (p : First F r j i) : j ∈ line K F X r ↔ i ∈ X := by
  rw [line,mem_sep,and_iff_right hj]
  constructor
  · rintro ⟨k,hk,z⟩
    have hi := (pair_mem_prod.mp (q.1.1 p.1)).1
    have v := (pair_mem_prod.mp (q.1.1 z.1)).1
    rcases (o.mem hi).mem_trichotomous (o.mem v) with a|a|a
    · exact (z.2 _ a p.1).elim
    · exact a.symm ▸ hk
    exact (p.2 _ a z.1).elim
  exact fun e => ⟨_,e,p⟩

def lines (W K F X : Z) := filterPairs (prod K (powers W K)) fun r A =>
  ∀ j ∈ K, j ∈ A ↔ ∃ i ∈ X, First F r j i

theorem line_at (p : pair r A ∈ lines W K F X) : A = line K F X r := by
  obtain ⟨u,v⟩ := pair_filterPairs.mp p
  have sub := (mem_powers.mp (pair_mem_prod.mp u).2).2
  ext j
  rw [line,mem_sep]
  exact ⟨fun k => ⟨sub k,(v j (sub k)).mp k⟩,fun k => (v j k.1).mpr k.2⟩

theorem first_code {α : Type} (a r j i : α) :
    Expressible (fun _ v => First (v a) (v r) (v j) (v i)) := by
  have p : Expressible (fun M (v : α → Z) => ∃ y ∈ M, y = pair (v r) (v j) ∧
      pair (v i) y ∈ v a ∧ ∀ k ∈ v i, pair k y ∉ v a) := by firstOrder
  obtain ⟨φ,h⟩ := p
  refine ⟨φ,fun M m S v hv => (h M m S v hv).trans ?_⟩
  constructor
  · rintro ⟨_,_,rfl,z⟩; exact z
  intro e
  exact ⟨_,snd_in m (m _ (hv _) e.1),rfl,e⟩

theorem lines_mem (m : ModelsZF W) (hk : K ∈ W) (hf : F ∈ W) (hx : X ∈ W) :
    lines W K F X ∈ W ∧ IsFunc K (powers W K) (lines W K F X) := by
  have t : Definable (α := Fin 3) (fun _ v r A =>
      ∀ j ∈ v 0, j ∈ A ↔ ∃ i ∈ v 1, First (v 2) r j i) := by
    intro α f r a
    apply Expressible.boundedAll
    apply Expressible.iff
    · apply Expressible.member
    apply Expressible.bounded
    apply first_code
  refine ⟨internal_pairs m (m.product hk (m.power _ hk)) (@t) (v := ![K,X,F])
    (by intro i; fin_cases i; exact hk; exact hx; exact hf),
    by unfold lines filterPairs; exact sep_subset,?_⟩
  intro r hr
  have d : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), First (v (some 1)) (v (some 2)) (v none) i) := by
    apply Expressible.bounded
    apply first_code
  have u : line K F X r ∈ W := d.sep m hk ![X,F,r]
    (by intro i; fin_cases i; exact hx; exact hf; exact m.trans _ hk hr)
  refine ⟨line K F X r,pair_filterPairs.mpr ⟨pair_mem_prod.mpr
    ⟨hr,mem_powers.mpr ⟨u,sep_subset⟩⟩,fun _ z => mem_sep.trans (and_iff_right z)⟩,
    fun _ p => line_at p⟩

def Tails (K U : Z) := ∀ x ∈ K, K.sep (fun i => x ∈ i) ∈ U

theorem sign_lines (m : ModelsZF W) (hk : κ.toZFSet ∈ W) (reg : RegularBound W κ)
    (hf : F ∈ W) (q : Grid κ.toZFSet F) (tail : Tails κ.toZFSet U)
    (test : ∀ r ∈ κ.toZFSet, ∃ b ∈ κ.toZFSet, ∀ i ∈ κ.toZFSet, b ⊆ i →
      pair i r ∈ fstMap κ.toZFSet F → (i ∈ X ↔ (i ∈ Y ↔ (r ∈ L ↔ r ∈ R)))) :
    Signed κ.toZFSet (lines W κ.toZFSet F X) (lines W κ.toZFSet F Y) U R L := by
  intro r hr
  obtain ⟨b,hb,v⟩ := test r hr
  obtain ⟨c,hc,u⟩ := bounded_positions m hk reg hf q hb
  refine ⟨_,tail c hc,?_⟩
  intro j hj A a B d
  obtain ⟨k,l⟩ := mem_sep.mp hj
  obtain ⟨i,hi,p⟩ := first_position q hr k
  rw [line_at a,line_at d,line_iff (isOrdinal_toZFSet _) q k p,line_iff (isOrdinal_toZFSet _) q k p]
  have e := v i hi (u _ k l _ _ p.1) (at_grid q p.1)
  tauto

#print axioms grid
#print axioms lines_mem
#print axioms sign_lines
end
end UniversalDet.MitchellChoice
