import UniversalDet.CompanionCount

/-! A code for a continuous graph records only its output letters
decided on a finite input cylinder. The graph is exactly recoverable
from the code in any world with the same plays. -/
namespace UniversalDet.Companion
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration
variable {D W X Y F C : Z}

def ForcesEntry (U V F p e : Z) :=
  ∀ x ∈ U, ∀ y ∈ V, pair x y ∈ F → (∀ b ∈ p, b ∈ x) → e ∈ y

def decidedTable (W X Y F : Z) :=
  pairSep (ForcesEntry (sequences W X) (sequences W Y) F) (Positions W X) (prod omegaZ Y)

theorem decided_in (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) (hf : F ∈ W) :
    decidedTable W X Y F ∈ W := by
  let v := ![sequences W X,sequences W Y,F,Positions W X,prod omegaZ Y]
  let P := fun (_ : Z) (r : Option (Fin 5) → Z) =>
    ∃ p ∈ r (some 3), ∃ e ∈ r (some 4), r none = pair p e ∧
      ForcesEntry (r (some 0)) (r (some 1)) (r (some 2)) p e
  have code : Expressible P := by unfold P ForcesEntry;firstOrder
  have eq : decidedTable W X Y F =
      (prod (Positions W X) (prod omegaZ Y)).sep fun z => P W (bindVar z v) := by
    ext z
    rw [decidedTable,mem_pairSep,mem_sep]
    constructor
    · rintro ⟨p,hp,e,he,rfl,k⟩
      exact ⟨pair_mem_prod.mpr ⟨hp,he⟩,p,hp,e,he,rfl,k⟩
    exact fun k => k.2
  rw [eq]
  exact code.sep m (m.product (positions_in m hx) (m.product m.omega_mem hy)) v (by
    intro i
    fin_cases i
    · exact sequences_in m hx
    · exact sequences_in m hy
    · exact hf
    · exact positions_in m hx
    · exact m.product m.omega_mem hy)

def Decoded (P C x y : Z) := ∀ e ∈ y, ∃ p ∈ P, (∀ b ∈ p, b ∈ x) ∧ pair p e ∈ C

def restore (W X Y C : Z) :=
  pairSep (Decoded (Positions W X) C) (sequences W X) (sequences W Y)

theorem restore_in (m : ModelsZF W) (hx : X ∈ W) (hy : Y ∈ W) (hc : C ∈ W) :
    restore W X Y C ∈ W := by
  let v := ![sequences W X,sequences W Y,Positions W X,C]
  let P := fun (_ : Z) (r : Option (Fin 4) → Z) =>
    ∃ x ∈ r (some 0), ∃ y ∈ r (some 1), r none = pair x y ∧
      Decoded (r (some 2)) (r (some 3)) x y
  have code : Expressible P := by unfold P Decoded;firstOrder
  have eq : restore W X Y C =
      (prod (sequences W X) (sequences W Y)).sep fun z => P W (bindVar z v) := by
    ext z
    rw [restore,mem_pairSep,mem_sep]
    constructor
    · rintro ⟨x,hx',y,hy',rfl,k⟩
      exact ⟨pair_mem_prod.mpr ⟨hx',hy'⟩,x,hx',y,hy',rfl,k⟩
    exact fun k => k.2
  rw [eq]
  exact code.sep m (m.product (sequences_in m hx) (sequences_in m hy)) v (by
    intro i
    fin_cases i
    · exact sequences_in m hx
    · exact sequences_in m hy
    · exact positions_in m hx
    · exact hc)

theorem restored_graph (m : ModelsZF W) (hx : X ∈ W) (fn : MapsIn W X Y F)
    (c : ContinuousOnPlays X Y F) : restore W X Y (decidedTable W X Y F) = F := by
  ext z
  constructor
  · intro h
    obtain ⟨u,hu,v,hv,rfl,k⟩ := mem_pairSep.mp h
    obtain ⟨t,e,_⟩ := fn.2.2 u hu
    have ht := (pair_mem_prod.mp (fn.2.1 e)).2
    have sub : v ⊆ t := by
      intro a ha
      obtain ⟨_,_,p,b⟩ := k _ ha
      exact (pair_mem_sep.mp b).2.2 u hu t ht e p
    rw [from_subset (mem_sep.mp hv).2 (mem_sep.mp ht).2 sub]
    exact e
  intro h
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_prod.mp (fn.2.1 h)
  obtain ⟨x,_,rfl⟩ := as_play hu
  obtain ⟨y,_,rfl⟩ := as_play hv
  refine pair_mem_sep.mpr ⟨hu,hv,?_⟩
  intro e he
  obtain ⟨i,rfl⟩ := mem_range.mp he
  obtain ⟨n,dep⟩ := c x y h i
  have p := position m hx (prefixAt x n)
  refine ⟨_,p,?_,pair_mem_sep.mpr ⟨p,(play_isFunc y).1 he,?_⟩⟩
  · intro b hb
    obtain ⟨j,_,rfl⟩ := (Match.history_mem _ _ _).mp hb
    exact (at_nat x j).mpr rfl
  intro s hs t ht k sub
  obtain ⟨x',_,rfl⟩ := as_play hs
  obtain ⟨y',_,rfl⟩ := as_play ht
  have e : y i = y' i := by
    apply dep x' y' k
    intro j hj
    exact Subtype.ext ((at_nat x' j).mp (sub _
      ((Match.history_mem _ _ _).mpr ⟨_,hj,rfl⟩))).symm
  exact (at_nat y' i).mpr (congrArg Subtype.val e.symm)

theorem play_spaces (sub : D ⊆ W) (old : OldPlays D W) (hx : X ∈ D) :
    sequences W X = sequences D X := by
  ext p
  constructor
  · intro h
    obtain ⟨x,e,rfl⟩ := as_play h
    exact all_sequences _ (old X hx x e)
  intro h
  obtain ⟨x,e,rfl⟩ := as_play h
  exact all_sequences _ (sub e)

end
end UniversalDet.Companion
