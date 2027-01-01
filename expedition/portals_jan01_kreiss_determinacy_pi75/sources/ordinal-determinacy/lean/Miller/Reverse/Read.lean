import Miller.Reverse.Atoms

/-! Uniformly evaluate the single witness name at all the atomic
generics. A bounded graph of partial valuations provides the separating
formula in the ground. No choice of a family of names is needed. -/
namespace UniversalDet.Miller.Reverse
noncomputable section
open ZFSet Forcing Iteration TA Search.Code MitchellChoice
variable {M A G g x y p q t : Z}

variable {R : Z}

def reads (M R A t x y : Z) :=
  ∃ g ∈ M, x ∈ g ∧ A ∈ g ∧ (∀ z ∈ g, z = x ∨ z = A) ∧
    ∃ f ∈ M, pair t y ∈ f ∧ PartialVal R R g f

theorem valued (tr : R.IsTransitive) :
    PartialVal R R g (graphOn R (val g)) := by
  intro u hu v _ k
  obtain rfl := (pair_graphOn.mp k).2
  constructor
  · intro a ha p hp l
    exact ⟨_,mem_val.mpr ⟨a,p,hp,l,rfl⟩,pair_graphOn.mpr ⟨ha,rfl⟩⟩
  intro y hy
  obtain ⟨a,ha,p,hp,l,rfl⟩ := (mem_val_ground tr hu).mp hy
  exact ⟨a,ha,p,hp,l,pair_graphOn.mpr ⟨ha,rfl⟩⟩

theorem readings (m : ModelsZF M) (ha : A ∈ M) (ht : t ∈ M) :
    graphOn A (fun x => val ({x,A} : Z) t) ∈ M := by
  let R := rankIn M ({t} : Z).rank
  have hr : R ∈ M := m.rank_mem (m.rankOrdinal (m.sing ht))
  have tr : R.IsTransitive := rankIn_trans m.trans _
  have rt : t ∈ R := rankIn_iff.mpr ⟨ht,rank_lt_of_mem (mem_singleton.mpr rfl)⟩
  have maps {g : Z} (hg : g ∈ M) (u : Z) (hu : u ∈ R) : val g u ∈ R := by
    obtain ⟨a,k⟩ := rankIn_iff.mp hu
    exact rankIn_iff.mpr ⟨val_mem m hg a,(val_rank g u).trans_lt k⟩
  have code : Definable (α := Fin 3) (fun W v x y => reads W (v 0) (v 1) (v 2) x y) := by
    intro _ _ _ _
    unfold reads PartialVal
    firstOrder
  have hf : filterPairs (prod A R) (reads M R A t) ∈ M :=
    internal_pairs m (m.product ha hr) (@code) (v := ![R,A,t])
      (by intro i; fin_cases i; exact hr; exact ha; exact ht)
  have eq : graphOn A (fun x => val ({x,A} : Z) t) =
      filterPairs (prod A R) (reads M R A t) := by
    ext z
    constructor
    · intro k
      obtain ⟨x,hx,rfl⟩ := mem_graphOn.mp k
      have hg := m.pair _ (m.trans _ ha hx) _ ha
      have h := maps hg
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,h _ rt⟩,_,hg,
        mem_pair.mpr (.inl rfl),mem_pair.mpr (.inr rfl),fun _ l => mem_pair.mp l,
        _,valuation_graph m tr tr hr hr hg h,pair_graphOn.mpr ⟨rt,rfl⟩,valued tr⟩
    intro l
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (mem_sep.mp l).1
    obtain ⟨g,_,a,b,d,f,_,k,v⟩ := (pair_filterPairs.mp l).2
    have e : g = ({x,A} : Z) := by
      ext z
      rw [mem_pair]
      exact ⟨d _,by rintro (rfl|rfl); exact a; exact b⟩
    subst g
    exact pair_graphOn.mpr ⟨hx,v.correct tr tr rt hy k⟩
  exact eq.symm ▸ hf

end
end UniversalDet.Miller.Reverse
