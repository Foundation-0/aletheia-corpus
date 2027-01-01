import Standard.Equivalence

namespace UniversalDet.Standard
noncomputable section
open ZFSet Limit Order
variable {Ω : Cardinal.{0}} {κ η ζ : Ord} {j : Z → Z} {S : Z → Prop} {X Y : Z}

def CriticalAt (j : Z → Z) (κ : Ord) :=
  (∀ α < κ, j α.toZFSet = α.toZFSet) ∧ j κ.toZFSet ≠ κ.toZFSet

def ForPredicate (Ω : Cardinal.{0}) (A : Z) (k : Cardinal.{0}) :=
  k < Ω ∧ ∀ η : Ord, k.ord < η → η < Ω.ord → ∃ ζ : Ord, η < ζ ∧ ζ < Ω.ord ∧
    ∃ j : Z → Z, graphOn (vonNeumann η) j ∈ vonNeumann Ω.ord ∧
      Embeds (actual (vonNeumann η) (· ∈ A)) (actual (vonNeumann ζ) (· ∈ A)) j ∧
      CriticalAt j k.ord ∧ η < up j k.ord

theorem moved_iff (e : Elementary S X Y j) (x : X.IsTransitive) (y : Y.IsTransitive)
    (h : κ.toZFSet ∈ X) (l : κ < η) :
    MovesPast j κ η ↔ CriticalAt j κ ∧ η < up j κ := by
  have eq : (up j κ).toZFSet = j κ.toZFSet :=
    (Iteration.maps_ordinal e x y h (isOrdinal_toZFSet _)).toZFSet_rank_eq
  have u : η.toZFSet ∈ j κ.toZFSet ↔ η < up j κ := by
    rw [← Ordinal.toZFSet_mem_toZFSet_iff,eq]
  constructor
  · rintro ⟨f,t⟩
    exact ⟨⟨f,fun q => l.asymm (Ordinal.toZFSet_mem_toZFSet_iff.mp (q ▸ t :
      η.toZFSet ∈ κ.toZFSet))⟩,u.mp t⟩
  exact fun t => ⟨t.1.1,u.mpr t.2⟩

theorem graph_below (hΩ : Ω.IsInaccessible) (hη : η < Ω.ord) (hζ : ζ < Ω.ord)
    (e : Elementary S (vonNeumann η) (vonNeumann ζ) j) :
    graphOn (vonNeumann η) j ∈ vonNeumann Ω.ord := by
  have d := mem_vonNeumann.mpr ((rank_vonNeumann η).trans_lt hη)
  have t := mem_vonNeumann.mpr ((rank_vonNeumann ζ).trans_lt hζ)
  have m := base_zf hΩ
  exact base_range hΩ d _ (fun x => m.ordered (m.trans _ d x.property)
    (m.trans _ t (e.maps x.property)))

theorem predicate_iff (hΩ : Ω.IsInaccessible) {A : Z} {k : Cardinal.{0}} :
    ForPredicate Ω A k ↔ PredicateExtendible Ω.ord (· ∈ A) k.ord := by
  constructor
  · rintro ⟨h,get⟩
    refine ⟨Cardinal.ord_lt_ord.mpr h,by rw [Cardinal.card_ord],?_⟩
    intro η l r
    obtain ⟨ζ,_,top,j,_,e,crit⟩ := get η l r
    have p := actual_embedding.mp e
    exact ⟨ζ,top,j,p,(moved_iff p (isTransitive_vonNeumann _) (isTransitive_vonNeumann _)
      (ord_mem l) l).mpr crit⟩
  rintro ⟨h,_,get⟩
  refine ⟨Cardinal.ord_lt_ord.mp h,?_⟩
  intro η l r
  obtain ⟨ζ,top,j,e,m⟩ := get η l r
  have c := (moved_iff e (isTransitive_vonNeumann _) (isTransitive_vonNeumann _)
    (ord_mem l) l).mp m
  exact ⟨ζ,c.2.trans (mem_vonNeumann.mp (e.maps (ord_mem l))),top,j,
    graph_below hΩ r top e,actual_embedding.mpr e,c⟩

theorem local_predicate (S : Z → Prop) (h : η < Ω.ord) :
    actual (vonNeumann η) (· ∈ (vonNeumann Ω.ord).sep S) = actual (vonNeumann η) S := by
  unfold actual
  congr 1
  ext x
  simp only [mem_sep,mem_vonNeumann]
  exact ⟨fun t => ⟨t.1,t.2.2⟩,fun t => ⟨t.1,t.1.trans h,t.2⟩⟩

theorem proposition7 (hΩ : Ω.IsInaccessible) :
    StructureVopenka Ω ↔ ∀ A : Z, A ⊆ vonNeumann Ω.ord → ∃ k, ForPredicate Ω A k := by
  rw [structure_iff]
  constructor
  · intro v A _
    obtain ⟨i,l,c,p⟩ := v.2 (· ∈ A)
    refine ⟨i.card,(predicate_iff hΩ).mpr ?_⟩
    rw [c]
    exact ⟨l,c,p⟩
  intro f
  refine ⟨hΩ,fun S => ?_⟩
  obtain ⟨k,t⟩ := f _ (sep_subset (x := vonNeumann Ω.ord) (p := S))
  obtain ⟨h,c,g⟩ := (predicate_iff hΩ).mp t
  refine ⟨_,h,c,?_⟩
  intro η l r
  obtain ⟨ζ,w,j,e,m⟩ := g η l r
  have b := actual_embedding.mpr e
  rw [local_predicate S r,local_predicate S w] at b
  exact ⟨ζ,w,j,actual_embedding.mp b,m⟩

end
end UniversalDet.Standard
