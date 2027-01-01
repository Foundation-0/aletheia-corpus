import UniversalDet.OmegaDefinition

/-!
# Internal simultaneous selections

The witnesses for a family of traces have to form a single sequence
in W before one can intersect their clubs diagonally.
-/
namespace UniversalDet.Omega
noncomputable section
open ZFSet Search.Code.Foundation
variable {W I J R F G : Z} {κ : Ord}

theorem select (m : ModelsZFC W) (hi : I ∈ W) (hj : J ∈ W) (hr : R ∈ W)
    (h : ∀ x ∈ I, ∃ y ∈ J, pair x y ∈ R) :
    ∃ f ∈ W, IsFunc I J f ∧ f ⊆ R := by
  obtain ⟨s⟩ := Search.Code.selection_exists m.1 m.2 hj
  let f := filterPairs (prod I J) (Chooses W J R s.graph)
  have hf : f ∈ W := by
    let k := fun j : Fin 3 => some (some (some j))
    have c : Expressible (fun M (v : Option (Option (Option (Fin 3))) → Z) =>
        Chooses M (v (k 0)) (v (k 1)) (v (k 2)) (v (some none)) (v none)) := by
      unfold Chooses
      firstOrder
    obtain ⟨p,hp⟩ := c
    have u := m.1.product hi hj
    have hv : InModel W ![J,R,s.graph] := by
      intro i; fin_cases i; exact hj; exact hr; exact s.member
    apply m.1.filter u _ _ hv p
    intro x hx y hy z hz
    exact hp W m.1.trans (fun _ => False) (bindVar y (bindVar x (bindVar z ![J,R,s.graph])))
      (((hv.cons (m.1.trans _ u hz)).cons hx).cons hy)
  have atPoint (x : Z) (hx : x ∈ I) :
      ∃ y ∈ J, pair x y ∈ R ∧ ∀ z, pair x z ∈ f ↔ z = y := by
    obtain ⟨a,ha,hit⟩ := h x hx
    have u := m.1.trans _ hi hx
    obtain ⟨y,hy,g,d⟩ := s.picks _ (targets_in m.1 hj hr u) sep_subset
      ⟨a,mem_sep.mpr ⟨ha,hit⟩⟩
    refine ⟨y,(mem_sep.mp hy).1,(mem_sep.mp hy).2,?_⟩
    intro z
    rw [show f = filterPairs (prod I J) (Chooses W J R s.graph) from rfl,
      pair_filterPairs,chooses_iff m.1 hj hr u]
    exact ⟨fun p => d _ p.2,by rintro rfl; exact ⟨pair_mem_prod.mpr ⟨hx,(mem_sep.mp hy).1⟩,g⟩⟩
  have sub : f ⊆ prod I J := by unfold f filterPairs; exact sep_subset
  refine ⟨f,hf,⟨sub,?_⟩,?_⟩
  · intro x hx
    obtain ⟨y,_,_,e⟩ := atPoint x hx
    exact ⟨y,(e _).mpr rfl,fun z hz => (e z).mp hz⟩
  · intro t ht
    obtain ⟨x,hx,y,_,rfl⟩ := mem_prod.mp (sub ht)
    obtain ⟨z,_,hz,e⟩ := atPoint x hx
    exact ((e _).mp ht).symm ▸ hz

/-- An internal indexed family of clubs. -/
structure Clubs (W : Z) (κ : Ord) (I G : Z) : Prop where
  index : I ∈ W
  mem : G ∈ W
  fn : IsFunc I (subsets W κ) G
  club : ∀ i ∈ I, ∀ C, pair i C ∈ G → Club W κ C

/-- An internal indexed family of trace-positive sets, i.e. sets
containing the cofinality-ω points of an internal club. -/
structure Family (W : Z) (κ : Ord) (I F : Z) : Prop where
  index : I ∈ W
  mem : F ∈ W
  fn : IsFunc I (subsets W κ) F
  trace : ∀ i ∈ I, ∀ S, pair i S ∈ F → Trace W κ S

theorem Family.refine (f : Family W κ I F) (m : ModelsZFC W) (b : Big W κ) :
    ∃ G, Clubs W κ I G ∧ ∀ i ∈ I, ∀ C, pair i C ∈ G → ∀ S, pair i S ∈ F →
      ∀ α < κ, α.toZFSet ∈ C → CofOmega W α → α.toZFSet ∈ S := by
  let J := subsets W κ
  have hj := b.subsets_mem m.1
  let R := filterPairs (prod I J) fun i C => ∃ S ∈ J, pair i S ∈ F ∧ Good W omegaZ κ.toZFSet S C
  have hR : R ∈ W := by
    let k := fun j : Fin 4 => some (some (some j))
    have c : Expressible (fun M (v : Option (Option (Option (Fin 4))) → Z) =>
        ∃ S ∈ v (k 0), pair (v (some none)) S ∈ v (k 1) ∧ Good M (v (k 2)) (v (k 3)) S (v none)) := by
      apply Expressible.bounded
      apply Expressible.conj (Expressible.link _ _ _)
      apply good_code
    obtain ⟨p,hp⟩ := c
    have u := m.1.product f.index hj
    let v := ![J,F,omegaZ,κ.toZFSet]
    have hv : InModel W v := by
      intro i; fin_cases i; exact hj; exact f.mem; exact m.1.omega_mem; exact b.card.1
    apply m.1.filter u _ _ hv p
    intro x hx y hy z hz
    exact hp W m.1.trans (fun _ => False) (bindVar y (bindVar x (bindVar z v)))
      (((hv.cons (m.1.trans _ u hz)).cons hx).cons hy)
  have total : ∀ i ∈ I, ∃ C ∈ J, pair i C ∈ R := by
    intro i hi
    obtain ⟨S,e,_⟩ := f.fn.2 i hi
    obtain ⟨C,c,k⟩ := f.trace i hi S e
    have hc := mem_subsets.mpr ⟨c.sub,c.mem⟩
    exact ⟨C,hc,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hi,hc⟩,S,
      (pair_mem_prod.mp (f.fn.1 e)).2,e,(good_iff c.mem).mpr ⟨c,k⟩⟩⟩
  obtain ⟨g,hg,fn,sub⟩ := select m f.index hj hR total
  refine ⟨g,⟨f.index,hg,fn,?_⟩,?_⟩
  · intro i _ C e
    obtain ⟨p,_,_,_,k⟩ := pair_filterPairs.mp (sub e)
    exact ((good_iff (mem_subsets.mp (pair_mem_prod.mp p).2).2).mp k).1
  · intro i hi C e S s
    obtain ⟨p,T,_,t,k⟩ := pair_filterPairs.mp (sub e)
    obtain rfl := (f.fn.2 i hi).unique s t
    exact ((good_iff (mem_subsets.mp (pair_mem_prod.mp p).2).2).mp k).2

end
end UniversalDet.Omega
