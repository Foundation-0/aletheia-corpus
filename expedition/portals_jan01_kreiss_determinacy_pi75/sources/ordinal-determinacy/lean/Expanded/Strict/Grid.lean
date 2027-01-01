import Expanded.Strict.Blocks

/-! A genuine internal bijection of the square and its inverse.
The first-occurrence tests then read exactly the stated coordinates. -/
namespace UniversalDet.Expanded.Indexing
noncomputable section
open ZFSet Forcing Iteration Search.Code TA Boundary MitchellChoice
variable {W I F G d i j b h X A : Z} {κ : Ord}

def Coordinates (I F d : Z) :=
  Grid I F ∧ Bounds.Injects I (prod I I) F ∧
    Onto (prod I I) I d ∧ Bounds.Injects (prod I I) I d ∧
    ∀ x i, pair x i ∈ d ↔ pair i x ∈ F

/-- Restrict a surjective grid to its first occurrences. These
positions still form a set of full size, witnessed by a single row. -/
theorem thin (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal) (ne : I.Nonempty)
    (hf : F ∈ W) (g : Grid I F) :
    ∃ G ∈ W, Grid I G ∧ Bounds.Injects I (prod I I) G := by
  let S := I.sep fun i => ∀ k ∈ i, pair k (ev F i) ∉ F
  have hs : S ∈ W := Rel.sep m hi (by model)
  have sub : S ⊆ I := sep_subset
  have member {r j i} (u : i ∈ I) (t : MitchellChoice.First F r j i) : i ∈ S := by
    have e := (g.1.2 _ u).unique (entry g.1 u) t.1
    exact mem_sep.mpr ⟨u,by rw [e]; exact t.2⟩
  obtain ⟨r,a⟩ := ne
  obtain ⟨J,hj,q,z⟩ := Blocks.slots m hi o hf g a
  obtain ⟨B,hb,onto,inj⟩ := Blocks.room m hi hs sub g hj z
    (fun _ k => member (value q k) (z _ k))
  let G := graphOn I (fun i => ev F (ev B i))
  have fn : IsFunc I (prod I I) G :=
    graph_fn fun _ k => value g.1 (sub (value onto.1 k))
  refine ⟨G,graph_mem m hi (by model),⟨fn,?_⟩,(isFunc_iff.mp fn).2.2,?_⟩
  · intro y y'
    obtain ⟨i,u,j,v,rfl⟩ := mem_prod.mp y'
    obtain ⟨k,l,f⟩ := first_position g u v
    obtain ⟨x,t,w⟩ := onto.2 _ (member l f)
    exact ⟨_,t,pair_graphOn.mpr ⟨t,by
      rw [(onto.1.2 _ t).unique (entry onto.1 t) w]
      exact (g.1.2 _ l).unique f.1 (entry g.1 l)⟩⟩
  intro i a j b x _ p q
  have u := value onto.1 a
  have v := value onto.1 b
  have e : ev F (ev B i) = ev F (ev B j) :=
    (pair_graphOn.mp p).2.symm.trans (pair_graphOn.mp q).2
  have eq : ev B i = ev B j := by
    rcases (o.mem (sub u)).mem_trichotomous (o.mem (sub v)) with t|t|t
    · exact ((mem_sep.mp v).2 _ t (e ▸ entry g.1 (sub u))).elim
    · exact t
    exact ((mem_sep.mp u).2 _ t (e.symm ▸ entry g.1 (sub v))).elim
  exact inj.2 _ a _ b _ u (entry onto.1 a) (eq.symm ▸ entry onto.1 b)

/-- This bijection can be chosen in the prefix before the residual
forcing or any choice of branch. -/
theorem bijection (m : ModelsZF W) (hi : κ.toZFSet ∈ W) (big : Ordinal.omega0 ≤ κ) :
    ∃ F ∈ W, ∃ d ∈ W, Coordinates κ.toZFSet F d := by
  let I := κ.toZFSet
  have ne : I.Nonempty := ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le big)⟩
  obtain ⟨G,hg,g⟩ := grid m hi big
  obtain ⟨F,hf,t,inj⟩ := thin m hi (isOrdinal_toZFSet _) ne hg g
  let d := filterPairs (prod (prod I I) I) fun x i => pair i x ∈ F
  have code : Definable (α := Fin 1) (fun _ v x i => pair i x ∈ v 0) := by
    intro β f x i
    firstOrder
  have hd : d ∈ W := internal_pairs m (m.product (m.product hi hi) hi) (@code)
    (v := ![F]) (by intro i; fin_cases i; exact hf)
  have eq (x i) : pair x i ∈ d ↔ pair i x ∈ F := by
    unfold d
    rw [pair_filterPairs]
    exact and_iff_right_of_imp fun u => pair_mem_prod.mpr (pair_mem_prod.mp (t.1.1 u)).symm
  have fn : IsFunc (prod I I) I d := by
    refine ⟨sep_subset,?_⟩
    intro x hx
    obtain ⟨i,a,p⟩ := t.2 x hx
    refine ⟨i,(eq x i).mpr p,?_⟩
    intro j b
    have q := (eq x _).mp b
    exact inj.2 _ (pair_mem_prod.mp (t.1.1 q)).1 _ a _ hx q p
  refine ⟨_,hf,d,hd,t,inj,⟨fn,?_⟩,⟨(isFunc_iff.mp fn).2.2,?_⟩,eq⟩
  · intro i a
    exact ⟨_,value t.1 a,(eq _ _).mpr (entry t.1 a)⟩
  intro x _ y _ i a p q
  exact (t.1.2 _ a).unique ((eq _ _).mp p) ((eq _ _).mp q)

theorem Coordinates.first (z : Coordinates I F d) (o : I.IsOrdinal)
    (a : i ∈ I) (b : j ∈ I) : MitchellChoice.First F i j (ev d (pair i j)) := by
  have p := pair_mem_prod.mpr ⟨a,b⟩
  have l := value z.2.2.1.1 p
  have k := (z.2.2.2.2 _ _).mp (entry z.2.2.1.1 p)
  refine ⟨k,fun x u f => ?_⟩
  have e := z.2.1.2 x (o.isTransitive _ l u) _ l _ p f k
  exact mem_irrefl _ (e ▸ u)

/-- Tests in the original packet, using the bijective grid, coincide
with reading the bit at d(i,j). -/
theorem Coordinates.tests (z : Coordinates I F d) (o : I.IsOrdinal)
    (a : i ∈ I) (b : j ∈ I) (p : pair i A ∈ lines W I F X) :
    j ∈ A ↔ ev d (pair i j) ∈ X := by
  rw [line_at p]
  exact line_iff o z.1 b (z.first o a b)

/-- The exceptional arguments in row i before height h. -/
def exceptions (I d i h : Z) := I.sep fun j => ev d (pair i j) ∈ h

/-- In W the exceptional arguments inject into the ordinal h below I.
This cardinal estimate itself does not require regularity. -/
theorem Coordinates.small (z : Coordinates I F d) (m : ModelsZF W)
    (hi : I ∈ W) (hd : d ∈ W) (a : i ∈ I) (e : h ∈ I) :
    exceptions I d i h ∈ W ∧ ∃ G ∈ W,
      IsFunc (exceptions I d i h) h G ∧ Bounds.Injects (exceptions I d i h) h G := by
  have ai := m.trans _ hi a
  have eh := m.trans _ hi e
  have t : exceptions I d i h ∈ W := Rel.sep m hi (by model)
  let G := graphOn (exceptions I d i h) fun j => ev d (pair i j)
  have fn : IsFunc (exceptions I d i h) h G := graph_fn fun _ u => (mem_sep.mp u).2
  refine ⟨t,G,graph_mem m t (by model),fn,(isFunc_iff.mp fn).2.2,?_⟩
  intro j u k v x _ p q
  have w := pair_mem_prod.mpr ⟨a,(mem_sep.mp u).1⟩
  have y := pair_mem_prod.mpr ⟨a,(mem_sep.mp v).1⟩
  have b : ev d (pair i j) = ev d (pair i k) :=
    (pair_graphOn.mp p).2.symm.trans (pair_graphOn.mp q).2
  exact (pair_inj.mp (z.2.2.2.1.2 _ w _ y _ (value z.2.2.1.1 w)
    (entry z.2.2.1.1 w) (b.symm ▸ entry z.2.2.1.1 y))).2

/-- Under regularity in W, a single tail of all rows avoids the
height h. No uniform bound on the decision heights is required. -/
theorem Coordinates.tail (z : Coordinates κ.toZFSet F d) (m : ModelsZF W)
    (hi : κ.toZFSet ∈ W) (reg : RegularBound W κ) (hf : F ∈ W)
    (e : h ∈ κ.toZFSet) :
    ∃ b ∈ κ.toZFSet, ∀ j ∈ κ.toZFSet, b ∈ j → ∀ i ∈ κ.toZFSet, h ⊆ ev d (pair i j) := by
  obtain ⟨b,hb,t⟩ := bounded_positions m hi reg hf z.1 e
  exact ⟨_,hb,fun j a q i u => t j a q _ _ (z.first (isOrdinal_toZFSet _) u a).1⟩

end
end UniversalDet.Expanded.Indexing
