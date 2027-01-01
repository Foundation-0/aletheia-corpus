import MLConclusion
import Boundary.Events

/-! Split an infinite ordinal into two equipotent blocks using the
internal grid. A section witnessing all patterns then produces an
internal injection for every prescription on the first block. -/
namespace UniversalDet.Expanded.Blocks
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary MitchellChoice Classical
variable {W I X R L F A B : Z} {κ : Ord}

/-- One actual bijection coded in W, including totality and surjectivity. -/
def SameSize (W I X : Z) := ∃ f ∈ W, Onto I X f ∧ Bounds.Injects I X f

def Split (W I L R : Z) :=
  L ∈ W ∧ R ∈ W ∧ L ∪ R = I ∧ L ∩ R = ∅ ∧ SameSize W I L ∧ SameSize W I R

/-- Schröder–Bernstein for an injection from I into a subset X.
The least closed subset used in the proof is formed in W. -/
theorem absorb (m : ModelsZF W) (hi : I ∈ W) (hx : X ∈ W) (sub : X ⊆ I)
    (hf : F ∈ W) (fn : IsFunc I X F) (inj : Bounds.Injects I X F) : SameSize W I X := by
  let C := I.sep fun i => ∀ Y ∈ powers W I,
    (∀ k ∈ I, k ∉ X → k ∈ Y) → (∀ k ∈ Y, ev F k ∈ Y) → i ∈ Y
  have hp : powers W I ∈ W := m.power _ hi
  have hc : C ∈ W := Rel.sep m hi (by model)
  have ci : C ⊆ I := sep_subset
  have init (i) (k : i ∈ I) (a : i ∉ X) : i ∈ C :=
    mem_sep.mpr ⟨k,fun _ _ h _ => h _ k a⟩
  have closed (i) (k : i ∈ C) : ev F i ∈ C :=
    mem_sep.mpr ⟨sub (value fn (ci k)),fun Y y a b => b _ ((mem_sep.mp k).2 _ y a b)⟩
  let D := (I \ X) ∪ im C (ev F)
  have hd : D ∈ W := m.un (m.difference hi hx) (im_mem m hc (by model))
  have dc : D ⊆ C := by
    intro i k
    rcases mem_union.mp k with a|a
    · exact init i (mem_sdiff.mp a).1 (mem_sdiff.mp a).2
    obtain ⟨y,b,rfl⟩ := im_iff.mp a
    exact closed _ b
  have cd : C ⊆ D := by
    intro i k
    exact (mem_sep.mp k).2 D (mem_powers.mpr ⟨hd,fun _ l => ci (dc l)⟩)
      (fun _ a b => mem_union.mpr (.inl (mem_sdiff.mpr ⟨a,b⟩)))
      (fun _ b => mem_union.mpr (.inr (im_iff.mpr ⟨_,dc b,rfl⟩)))
  let f := fun i => if i ∈ C then ev F i else i
  have maps (i) (h : i ∈ I) : f i ∈ X := by
    unfold f
    split
    · exact value fn h
    · rename_i no
      exact of_not_not (fun a => no (init _ h a))
  have image (i) : f i ∈ C ↔ i ∈ C := by
    unfold f
    split
    · exact iff_of_true (closed _ (by assumption)) (by assumption)
    · rfl
  have onto : Onto I X (graphOn I f) := by
    refine ⟨graph_fn maps,?_⟩
    intro x k
    by_cases a : x ∈ C
    · have b := (mem_union.mp (cd a)).resolve_left (fun h => (mem_sdiff.mp h).2 k)
      obtain ⟨i,e,rfl⟩ := im_iff.mp b
      exact ⟨_,ci e,pair_graphOn.mpr ⟨ci e,by simp [f,e]⟩⟩
    exact ⟨_,sub k,pair_graphOn.mpr ⟨sub k,by simp [f,a]⟩⟩
  refine ⟨_,graph_mem m hi (by unfold f; model),onto,(isFunc_iff.mp onto.1).2.2,?_⟩
  intro i a j b x y p q
  have eq : f i = f j := (pair_graphOn.mp p).2.symm.trans (pair_graphOn.mp q).2
  have e : i ∈ C ↔ j ∈ C := by rw [← image i,eq,image j]
  by_cases u : i ∈ C
  · have v := e.mp u
    simp only [f,u,v,ite_true] at eq
    exact inj.2 i a j b _ (value fn a) (entry fn a) (eq.symm ▸ entry fn b)
  simpa only [f,u,mt e.mpr u,ite_false] using eq

/-- Select the least position representing each cell on a fixed row. -/
theorem slots (m : ModelsZF W) (hi : I ∈ W) (o : I.IsOrdinal) (hf : F ∈ W)
    (g : Grid I F) {r : Z} (hr : r ∈ I) :
    ∃ G ∈ W, IsFunc I I G ∧ ∀ j ∈ I, First F r j (ev G j) := by
  let G := filterPairs (prod I I) fun j i => First F r j i
  have t : Forcing.Definable (α := Fin 2) (fun _ v j i => First (v 0) (v 1) j i) := by
    intro α f j i
    apply first_code
  have hG : G ∈ W := internal_pairs m (m.product hi hi) (@t) (v := ![F,r])
    (by intro i; fin_cases i; exact hf; exact m.trans _ hi hr)
  have fn : IsFunc I I G := by
    refine ⟨by unfold G filterPairs; exact sep_subset,?_⟩
    intro j hj
    obtain ⟨i,k,p⟩ := first_position g hr hj
    refine ⟨i,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hj,k⟩,p⟩,?_⟩
    intro l a
    obtain ⟨b,q⟩ := pair_filterPairs.mp a
    rcases (o.mem (pair_mem_prod.mp b).2).mem_trichotomous (o.mem k) with z|z|z
    · exact (p.2 l z q.1).elim
    · exact z
    · exact (q.2 i z p.1).elim
  exact ⟨_,hG,fn,fun _ j => (pair_filterPairs.mp (entry fn j)).2⟩

theorem room (m : ModelsZF W) (hi : I ∈ W) (hx : X ∈ W) (sub : X ⊆ I)
    (g : Grid I F) {G r : Z} (hg : G ∈ W) (a : ∀ j ∈ I, First F r j (ev G j))
    (maps : ∀ j ∈ I, ev G j ∈ X) : SameSize W I X := by
  have f := graph_fn maps
  apply absorb m hi hx sub (graph_mem m hi (by model)) f
  refine ⟨(isFunc_iff.mp f).2.2,?_⟩
  intro i u j v x _ p q
  have eq : ev G i = ev G j := (pair_graphOn.mp p).2.symm.trans (pair_graphOn.mp q).2
  have t := (a _ v).1
  rw [← eq] at t
  exact (pair_inj.mp ((g.1.2 _ (sub (maps i u))).unique (a _ u).1 t)).2

/-- One partition for all families, chosen using only the ordinal. -/
theorem partition (m : ModelsZF W) (hi : κ.toZFSet ∈ W) (big : Ordinal.omega0 ≤ κ) :
    ∃ L R, Split W κ.toZFSet L R := by
  let I := κ.toZFSet
  have o := isOrdinal_toZFSet κ
  have pos (i : ℕ) : natZ i ∈ I :=
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 i).trans_le big)
  obtain ⟨F,hf,g⟩ := grid m hi big
  obtain ⟨G,hg,fn,a⟩ := slots m hi o hf g (pos 0)
  obtain ⟨H,hh,qn,b⟩ := slots m hi o hf g (pos 1)
  let L := im I (ev G)
  let R := I \ L
  have hl : L ∈ W := im_mem m hi (by model)
  have hr : R ∈ W := m.difference hi hl
  have sub : L ⊆ I := by
    intro i u
    obtain ⟨j,v,rfl⟩ := im_iff.mp u
    exact value fn v
  refine ⟨L,R,hl,hr,?_,?_,room m hi hl sub g hg a (fun _ h => im_iff.mpr ⟨_,h,rfl⟩),
    room m hi hr (fun _ h => (mem_sdiff.mp h).1) g hh b ?_⟩
  · ext i
    rw [mem_union,mem_sdiff]
    exact ⟨fun h => h.elim (fun k => sub k) And.left,fun h => or_iff_not_imp_left.mpr (fun k => ⟨h,k⟩)⟩
  · ext i
    rw [mem_inter,mem_sdiff]
    exact iff_of_false (fun k => k.2.2 k.1) (notMem_empty _)
  intro j hj
  refine mem_sdiff.mpr ⟨value qn hj,?_⟩
  intro e
  obtain ⟨i,u,t⟩ := im_iff.mp e
  have p := (a _ u).1
  rw [t] at p
  have ne : natZ 0 ≠ natZ 1 := fun h => Nat.zero_ne_one (natZ_inj.mp h)
  exact ne (pair_inj.mp ((g.1.2 _ (value qn hj)).unique p (b _ hj).1)).1

/-- The verdict on L is fixed, while independent answers on R
are indexed by subsets of the full ordinal through a bijection f. -/
def Vary (W I L A B f : Z) :=
  ∀ X ∈ powers W L, ∃ g ∈ W, IsFunc (powers W I) B g ∧ Bounds.Injects (powers W I) B g ∧
    ∀ Y U, pair Y U ∈ g → Verdict L A U X ∧
      ∀ j ∈ I, j ∈ Y ↔ ∃ E ∈ U, pair (ev f j) E ∈ A

def Prescribed (W I L A B : Z) :=
  ∀ X ∈ powers W L, ∃ g ∈ W, IsFunc (powers W I) B g ∧ Bounds.Injects (powers W I) B g ∧
    ∀ Y U, pair Y U ∈ g → Verdict L A U X

theorem vary (m : ModelsZF W) (s : Split W I L R) (p : Patterns W I A B)
    {f : Z} (hf : f ∈ W) (onto : Onto I R f) (inj : Bounds.Injects I R f) :
    Vary W I L A B f := by
  obtain ⟨hl,hr,eq,dis,_⟩ := s
  have hi : I ∈ W := eq ▸ m.un hl hr
  have li : L ⊆ I := fun _ k => eq ▸ mem_union.mpr (.inl k)
  have ri : R ⊆ I := fun _ k => eq ▸ mem_union.mpr (.inr k)
  have avoid {i : Z} (l : i ∈ L) (r : i ∈ R) : False :=
    notMem_empty i (dis ▸ mem_inter.mpr ⟨l,r⟩)
  obtain ⟨_,b,hb,fn,_,v⟩ := p
  intro X x
  obtain ⟨hx,sub⟩ := mem_powers.mp x
  let mix := fun (Y : Z) => I.sep fun i => i ∈ X ∨ ∃ j ∈ Y, pair j i ∈ f
  have tm : Fn W mix := by unfold mix; model
  have inside (Y) (y : Y ∈ powers W I) : mix Y ∈ powers W I :=
    mem_powers.mpr ⟨tm.val (mem_powers.mp y).1,sep_subset⟩
  let pick := fun Y => ev b (mix Y)
  let g := graphOn (powers W I) pick
  have hp : powers W I ∈ W := m.power _ hi
  have hg : g ∈ W := graph_mem m hp (by unfold pick mix; model)
  have gn : IsFunc (powers W I) B g := graph_fn fun _ y => value fn (inside _ y)
  have answers (Y U) (q : pair Y U ∈ g) : Verdict L A U X ∧
      ∀ j ∈ I, j ∈ Y ↔ ∃ E ∈ U, pair (ev f j) E ∈ A := by
    obtain ⟨y,rfl⟩ := pair_graphOn.mp q
    have verdict := v _ _ (entry fn (inside _ y))
    constructor
    · intro i l
      refine Iff.trans ?_ (verdict i (li l))
      unfold mix
      rw [mem_sep,and_iff_right (li l)]
      exact ⟨Or.inl,fun z => z.resolve_right fun ⟨_,_,t⟩ =>
        avoid l (pair_mem_prod.mp (onto.1.1 t)).2⟩
    intro j k
    have r := value onto.1 k
    refine Iff.trans ?_ (verdict _ (ri r))
    unfold mix
    rw [mem_sep,and_iff_right (ri r)]
    constructor
    · exact fun h => .inr ⟨_,h,entry onto.1 k⟩
    intro h
    obtain ⟨i,l,t⟩ := h.resolve_left (fun h => avoid (sub h) r)
    exact inj.2 i ((mem_powers.mp y).2 l) j k _ r t (entry onto.1 k) ▸ l
  refine ⟨g,hg,gn,⟨(isFunc_iff.mp gn).2.2,?_⟩,answers⟩
  intro Y y Z₀ z U _ a b
  ext i
  by_cases k : i ∈ I
  · exact ((answers _ _ a).2 _ k).trans ((answers _ _ b).2 _ k).symm
  exact iff_of_false (fun t => k ((mem_powers.mp y).2 t)) (fun t => k ((mem_powers.mp z).2 t))

/-- For every first-block assignment there is an injection in W
from the full internal power set to the witnesses with those answers. -/
theorem many (m : ModelsZF W) (s : Split W I L R) (p : Patterns W I A B) :
    Prescribed W I L A B := by
  obtain ⟨f,hf,onto,inj⟩ := s.2.2.2.2.2
  intro X x
  obtain ⟨g,hg,fn,j,v⟩ := vary m s p hf onto inj X x
  exact ⟨g,hg,fn,j,fun Y U h => (v Y U h).1⟩

theorem simultaneous (m : ModelsZF W) (hi : κ.toZFSet ∈ W) (big : Ordinal.omega0 ≤ κ) :
    ∃ L R, Split W κ.toZFSet L R ∧
      ∀ A B, Patterns W κ.toZFSet A B → Prescribed W κ.toZFSet L A B := by
  obtain ⟨L,R,s⟩ := partition m hi big
  exact ⟨L,R,s,fun _ _ p => many m s p⟩

end
end UniversalDet.Expanded.Blocks
