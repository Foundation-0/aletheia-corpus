import UniversalDet.MatchPlay

namespace UniversalDet
noncomputable section
open ZFSet Descriptive
variable {W X Y U : Z}

def nodeZ (l : List (Letter X × Letter U)) : Z :=
  pair (posZ (l.map Prod.fst)) (posZ (l.map Prod.snd))

def treeZ (T : tree (Letter X × Letter U)) : Z :=
  ZFSet.range fun l : {l : List (Letter X × Letter U) // l ∈ T} => nodeZ l.val

theorem nodeZ_inj : Function.Injective (nodeZ (X := X) (U := U)) := by
  intro l r e
  obtain ⟨h,k⟩ := pair_inj.mp e
  have b := List.zip_of_prod (posZ_injective h) (posZ_injective k)
  exact b.trans (List.zip_of_prod (xs := r) rfl rfl).symm

theorem mem_treeZ (T : tree (Letter X × Letter U)) (l : List (Letter X × Letter U)) :
    nodeZ l ∈ treeZ T ↔ l ∈ T := by
  rw [treeZ,mem_range]
  constructor
  · rintro ⟨⟨t,h⟩,eq⟩
    exact (nodeZ_inj eq) ▸ h
  · exact fun h => ⟨⟨l,h⟩,rfl⟩

theorem treeZ_injective : Function.Injective (treeZ (X := X) (U := U)) := by
  intro T R h
  ext l
  rw [← mem_treeZ, ← mem_treeZ, h]

def pushNode (f : Letter X → Letter Y) (l : List (Letter X × Letter U)) :=
  l.map (fun a => (f a.1, a.2))

theorem nodeZ_push (f : Letter X → Letter Y) (l : List (Letter X × Letter U)) :
    nodeZ (pushNode f l) =
    pair (posZ ((l.map Prod.fst).map f)) (posZ (l.map Prod.snd)) := by
  simp [nodeZ,pushNode,Function.comp_def]

theorem nodeZ_zip {l : List (Letter X)} {r : List (Letter U)} (h : l.length = r.length) :
    nodeZ (l.zip r) = pair (posZ l) (posZ r) := by
  rw [nodeZ,List.map_fst_zip h.le,List.map_snd_zip h.ge]

theorem letterZ_at (f : Letter X → Letter Y) (x : Letter X) (y : Z) :
    pair x.val y ∈ letterZ f ↔ (f x).val = y := by
  rw [letterZ,mem_range]
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨h1,h2⟩ := pair_inj.mp h
    have e : a = x := Subtype.ext h1
    exact e ▸ h2
  · exact fun h => ⟨x,pair_inj.mpr ⟨rfl,h⟩⟩

/-- A finite position and its letterwise image, entirely in the language
of membership. The common length is part of the relation. -/
def PushRel (X Y F n s t : Z) :=
  IsFunc n X s ∧ IsFunc n Y t ∧
    ∀ i ∈ n, ∀ x ∈ X, pair i x ∈ s → ∃ y ∈ Y, pair x y ∈ F ∧ pair i y ∈ t

theorem push_graph (f : Letter X → Letter Y) (l : List (Letter X)) :
    PushRel X Y (letterZ f) (natZ l.length) (posZ l) (posZ (l.map f)) := by
  refine ⟨posZ_isFunc l,?_,?_⟩
  · simpa only [List.length_map] using posZ_isFunc (l.map f)
  · intro i hi x _ e
    obtain ⟨k,hk,rfl⟩ := natZ_cases hi
    obtain ⟨_,rfl⟩ := (posZ_iff _ _ _).mp e
    exact ⟨_,(f l[k]).property,(letterZ_at f l[k] _).mpr rfl,
      (posZ_iff _ _ _).mpr ⟨by simpa using hk, by simp⟩⟩

theorem push_graph_unique (f : Letter X → Letter Y) (l : List (Letter X)) {t : Z}
    (h : PushRel X Y (letterZ f) (natZ l.length) (posZ l) t) :
    posZ (l.map f) = t := by
  apply Match.agree (push_graph f l).2.1 h.2.1 (isFunc_iff.mp h.2.1).2.1 _ (fun _ ht => ht)
  intro p hp
  obtain ⟨k,hk,rfl⟩ := (posZ_mem_iff _ _).mp hp
  have hl : k < l.length := by simpa using hk
  obtain ⟨y,_,he,ht⟩ := h.2.2 _ (natZ_lt.mpr hl) _ l[k].property (posZ_at l k hl)
  rw [List.getElem_map, (letterZ_at f l[k] y).mp he]
  exact ht
end
end UniversalDet
