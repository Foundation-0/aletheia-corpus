import Foundations.TowerImage

/-! A ground set of all representatives taking values in a fixed set B.
It is a set even though supports can approach the height of the tower. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
variable {f : Rep M κ}

def Rep.Into (f : Rep M κ) (B : Z) := IsFunc (CountableIn M f.X) B f.F

def roster (M : Z) (κ : Ord) (B : Z) :=
  filterPairs (prod (rankIn M κ) ((prod (Samples M κ) B).powerset ∩ M)) fun X F =>
    ∃ V ∈ M, ClubCode.Space M omegaZ X V ∧ IsFunc V B F

theorem roster_mem (m : ModelsZF M) (sk : SupercompactIn M κ) (hb : B ∈ M) :
    roster M κ B ∈ M := by
  have h := m.rank_mem sk.2.1.1
  have hv : InModel M ![omegaZ,B] := by intro i; fin_cases i; exact m.omega_mem; exact hb
  let j := fun i : Fin 2 => some (some (some i))
  apply table_mem m (m.product h (m.power _ (m.product (countable_in m h) hb))) _ hv _
    (fun W v => ∃ V ∈ W, ClubCode.Space W (v (j 0)) (v (some none)) V ∧ IsFunc V (v (j 1)) (v none))
  · apply Expressible.bound
    apply Expressible.conj (ClubCode.space_code _ _ _)
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

theorem Rep.Into.mem (m : ModelsZF M) (sk : SupercompactIn M κ) (h : f.Into B) :
    f.code ∈ roster M κ B := by
  have l : f.F ⊆ prod (Samples M κ) B := by
    intro p hp
    obtain ⟨a,ha,x,hx,rfl⟩ := mem_prod.mp (h.1 hp)
    exact pair_mem_prod.mpr ⟨count_mono ha (inside m sk f.small),hx⟩
  exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨f.small,mem_inter.mpr
    ⟨mem_powerset.mpr l,f.member⟩⟩,_,countable_in m (low f.small),ClubCode.space M f.X,h⟩

theorem roster_rep (m : ModelsZF M) (hp : p ∈ roster M κ B) :
    ∃ f : Rep M κ, f.code = p ∧ f.Into B := by
  have h : p ∈ prod (rankIn M κ) ((prod (Samples M κ) B).powerset ∩ M) := by
    unfold roster filterPairs at hp
    exact (mem_sep.mp hp).1
  obtain ⟨X,hx,F,hf,rfl⟩ := mem_prod.mp h
  obtain ⟨V,hv,e,k⟩ := (pair_filterPairs.mp hp).2
  obtain rfl := ClubCode.unique m hv e
  exact ⟨⟨X,F,hx,(mem_inter.mp hf).2,isFunc_unique k,
    fun _ h => let ⟨x,l,_⟩ := k.2 _ h; ⟨x,l⟩⟩,rfl,k⟩

theorem Rep.Into.get (h : f.Into B) (m : ModelsZF M) (ha : a ∈ CountableIn M X) :
    f.get a ∈ B := (pair_mem_prod.mp (h.1 (f.entry m ha))).2

theorem Rep.constant_into (m : ModelsZF M) (sk : SupercompactIn M κ)
    (hx : x ∈ M) (k : x ∈ B) : (Rep.constant m sk hx).Into B := by
  refine ⟨?_,?_⟩
  · intro p hp
    obtain ⟨a,ha,y,hy,rfl⟩ := mem_prod.mp hp
    obtain rfl := mem_singleton.mp hy
    exact pair_mem_prod.mpr ⟨ha,k⟩
  intro a ha
  exact ⟨_,pair_mem_prod.mpr ⟨ha,mem_singleton.mpr rfl⟩,fun _ h => mem_singleton.mp (pair_mem_prod.mp h).2⟩

theorem Rep.bounded (m : ModelsZF M) (f : Rep M κ) (hb : B ∈ M)
    (ne : B.Nonempty) : ∃ h : Rep M κ, h.Into B ∧
      ∀ a ∈ Samples M κ, f.get a ∈ B → h.get a = f.get a := by
  obtain ⟨b,k⟩ := ne
  let V := CountableIn M f.X
  have v := countable_in m (low f.small)
  let G := UniversalDet.Columns.filled V B f.F b
  have hg : G ∈ M := by
    have c : Expressible (fun _ (r : Option (Fin 4) → Z) =>
      ∃ i ∈ r (some 0), ∃ x ∈ r (some 1), r none = pair i x ∧
        (pair i x ∈ r (some 2) ∨ (x = r (some 3) ∧ ¬ ∃ y ∈ r (some 1), pair i y ∈ r (some 2)))) := by
      firstOrder
    exact c.sep m (m.product v hb) ![V,B,f.F,b] (by
      intro i; fin_cases i; exact v; exact hb; exact f.member; exact m.trans _ hb k)
  have u : UniqueValues G := UniversalDet.Columns.filled_unique f.unique
  have t (a) (ha : a ∈ V) : ∃ x, pair a x ∈ G := by
    by_cases e : ∃ x ∈ B, pair a x ∈ f.F
    · obtain ⟨x,hx,r⟩ := e
      exact ⟨_,UniversalDet.Columns.filled_mem.mpr ⟨ha,hx,.inl r⟩⟩
    exact ⟨_,UniversalDet.Columns.filled_mem.mpr ⟨ha,k,.inr ⟨rfl,e⟩⟩⟩
  let h : Rep M κ := ⟨f.X,G,f.small,hg,u,t⟩
  refine ⟨h,⟨by change G ⊆ prod V B; exact sep_subset,?_⟩,?_⟩
  · intro a ha
    obtain ⟨x,r⟩ := t _ ha
    exact ⟨x,r,fun _ z => u z r⟩
  intro a ha e
  exact h.from_graph (UniversalDet.Columns.filled_mem.mpr
    ⟨trace_count m ha (low f.small),e,.inl (f.entry m ha)⟩)

end
end UniversalDet.Foundations.Tower
