import Foundations.TowerRead

/-! The countable stationary tower realizes the precise frozen interface
once generic membership is well founded. The uniform graph name works
for every ground set, even without the rank bound in that interface. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

theorem map_name (m : ModelsZFC M) (sk : SupercompactIn M κ) (hy : Y ∈ M) :
    ∃ n ∈ M, ∀ g, ∀ w : Founded M κ g, val g n = graphOn Y w.map := by
  obtain ⟨B,hb,t,l,_⟩ := m.1.bound hy hy
  have b := base m.1 sk.2.1.1
  have tp := top m.1 sk
  have im := b.point tp.1
  have d := countable_in m.1 (m.1.rank_mem sk.2.1.1)
  let v : Fin 3 → Z := ![check unitCondition (Samples M κ),filterName (space M κ),
    check unitCondition (roster M κ B)]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact check_mem m.1 im d
    · exact filterName_mem m.1 b.order.conditions
    · exact check_mem m.1 im (roster_mem m.1 sk hb)
  obtain ⟨n,hn,k⟩ := uniform_range b (check_mem m.1 im hy) mapping_code hv
  refine ⟨_,hn,?_⟩
  intro g w
  obtain ⟨p,hp⟩ := w.gen.nonempty
  have it := w.gen.upward _ hp _ tp.1 (tp.2 _ (w.gen.cond _ hp))
  have e := val_check it Y
  have a (x) (hx : x ∈ val g (check unitCondition Y)) (z : Z) :
      Mapping (extension M g) (val g ∘ v) x z ↔ z = pair x (w.map x) := by
    change Describe _ (val g (check unitCondition (Samples M κ))) (val g (filterName (space M κ)))
      (val g (check unitCondition (roster M κ B))) _ _ ↔ _
    have sub : g ⊆ space M κ := fun _ h => w.gen.cond _ h
    rw [val_check it,val_check it,val_filterName sub]
    exact w.describe hb t (t _ l (e ▸ hx)) _
  have h := k g w.gen (fun x hx y _ z _ r s =>
    ((a _ hx _).mp r).trans ((a _ hx _).mp s).symm)
  ext z
  rw [h,mem_graphOn]
  constructor
  · rintro ⟨_,x,hx,r⟩
    exact ⟨_,e ▸ hx,(a _ hx _).mp r⟩
  rintro ⟨x,hx,rfl⟩
  have sub := b.ground w.gen
  have xm := m.1.trans _ hy hx
  have q : x ∈ val g (check unitCondition Y) := e.symm ▸ hx
  exact ⟨(b.zf w.gen).ordered (sub xm) (w.internal (w.elem.maps xm)),_,q,(a _ q _).mpr rfl⟩

def Precipitous (M : Z) (κ : Ord) :=
  ∀ g, Generic M (space M κ) (order M κ) g →
    WellFounded (Belongs g : Rep M κ → Rep M κ → Prop)

abbrev Generics (M : Z) (κ : Ord) := {g : Z // Generic M (space M κ) (order M κ) g}

def ordinary (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (sk : SupercompactIn M κ)
    (h : Precipitous M κ) : OrdinaryTower M κ :=
  let w : ∀ g : Generics M κ, Founded M κ g.val :=
    fun g => ⟨⟨m,sk,g.property⟩,h _ g.property⟩
  { P := space M κ
    R := order M κ
    t := unitCondition
    base := base m.1 sk.2.1.1
    top := top m.1 sk
    Index := Generics M κ
    images := fun g => (w g).image
    filters := Subtype.val
    gen := fun g => g.property
    all := fun g gen => ⟨⟨g,gen⟩,rfl⟩
    target := fun g => (w g).internal
    name := fun _ hy _ => by
      obtain ⟨n,hn,r⟩ := map_name m sk hy
      exact ⟨_,hn,fun g => r _ (w g)⟩
    domain := fun _ hx k g => (w g).domain (rankIn_iff.mpr ⟨hx,k⟩)
    criterion := fun _ hx k _ ha d r => by
      have l := rankIn_iff.mpr ⟨hx,k⟩
      apply (criterion m cnt sk l ha d).mp
      intro g gen
      exact ((w ⟨g,gen⟩).test l ha d).mp (r ⟨g,gen⟩) }

theorem provided (m : ModelsZFC M) (cnt : (M : Set Z).Countable) (sk : SupercompactIn M κ)
    (h : Precipitous M κ) : ∃ s : OrdinaryTower M κ,
      s.P = space M κ ∧ s.R = order M κ ∧ s.t = unitCondition :=
  ⟨ordinary m cnt sk h,rfl,rfl,rfl⟩

theorem Founded.realized (w : Founded M κ g) :
    ∃ j : Image M, j.target = w.target ∧ j.map = w.map := ⟨w.image,rfl,rfl⟩

end
end UniversalDet.Foundations.Tower
