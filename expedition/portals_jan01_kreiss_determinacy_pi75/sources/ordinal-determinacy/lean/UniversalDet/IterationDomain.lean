import UniversalDet.IterationGround

/-!
The domain estimate inside a transitive prefix. Bounded ordinal covers of
the domains are selected using choice below the current row bound (available
from the earlier DC assertion). The length function is itself in the
prefix. External regularity of the row bound is never used.
-/

namespace UniversalDet.Iteration
open ZFSet
noncomputable section

variable {W V A B C R S X K U M : Z} {κ α β : Ord}

def Covers (B A F : Z) : Prop :=
  ∀ x ∈ A, ∃ i ∈ B, pair i x ∈ F

/-- Internal smallness by a partial enumeration. -/
def SmallDomain (W : Z) (κ : Ord) (D : Set Z) : Prop :=
  ∃ α < κ, ∃ f ∈ W, UniqueValues f ∧ ∀ x ∈ D, ∃ i ∈ α.toZFSet, pair i x ∈ f

/-- Selection for relations with ordinal domain below κ. -/
def SmallChoice (W : Z) (κ : Ord) : Prop :=
  ∀ α < κ, ∀ B ∈ W, ∀ R ∈ W, R ⊆ prod α.toZFSet B →
    (∀ i ∈ α.toZFSet, ∃ t, pair i t ∈ R) →
    ∃ F ∈ W, IsFunc α.toZFSet B F ∧ F ⊆ R

/-- There is no cofinal internal function on a shorter ordinal. -/
def RegularBound (W : Z) (κ : Ord) : Prop :=
  ∀ α < κ, ∀ F ∈ W, IsFunc α.toZFSet κ.toZFSet F →
    ∃ β < κ, ∀ i ∈ α.toZFSet, ∀ t, pair i t ∈ F → t ⊆ β.toZFSet

/-- The ordinary product bound for two wellordered sets below κ. -/
def Packs (W : Z) (κ : Ord) : Prop :=
  ∀ α < κ, ∀ β < κ, SmallDomain W κ (prod α.toZFSet β.toZFSet : Set Z)

/-- Code of all possible bounded enumerations from which to choose. -/
def options (W A K M R : Z) :=
  filterPairs (prod A (prod K M)) fun i t =>
    ∃ X ∈ W, pair i X ∈ R ∧ ∃ b ∈ W, ∃ f ∈ W, t = pair b f ∧ UniqueValues f ∧ Covers b X f

theorem options_subset : options W A K M R ⊆ prod A (prod K M) :=
  by
    unfold options filterPairs
    exact ZFSet.sep_subset

def coverFormula {ι : Type} (b x f : ι) : Form ι :=
  .all (.imp (.mem none (some x)) (.under (some b) (.link none (some none) (some (some f)))))

theorem sat_cover {ι : Type} (tr : W.IsTransitive) (v : ι → Z) (b x f : ι)
    (hb : v b ∈ W) (hx : v x ∈ W) (hf : v f ∈ W) :
    Holds W (coverFormula b x f) v ↔ Covers (v b) (v x) (v f) := by
  have link (z : Z) :
      Holds W (.under (some b) (.link none (some none) (some (some f)))) (bindVar z v) ↔
      ∃ i ∈ v b, pair i z ∈ v f := by
    unfold Holds
    rw [Form.sat_under tr _ (bindVar z v) (some b) _ hb]
    apply exists_congr
    intro i
    apply and_congr_right
    intro _
    exact Form.sat_link tr _ (bindVar i (bindVar z v)) none (some none) (some (some f)) hf
  simp only [coverFormula,Holds,Form.sat_all,Form.sat_imp,Form.sat,bindVar]
  exact ⟨fun h z hz => (link z).mp (h z (tr _ hx hz) hz),
    fun h z _ hz => (link z).mpr (h z hz)⟩

theorem options_mem (m : ModelsZF W) (ha : A ∈ W) (hk : K ∈ W) (hm : M ∈ W)
    (hr : R ∈ W) : options W A K M R ∈ W := by
  let v : Fin 1 → Z := fun _ => R
  apply m.filter (m.product ha (m.product hk hm)) _ v (fun _ => hr)
    (.ex (.conj (.link (some (some none)) none (some (some (some (some 0)))))
      (.ex (.ex (.conj (.ordered (some none) none (some (some (some none))))
        (.conj (.uniqueValues none) (coverFormula (some none) (some (some none)) none)))))))
  intro i _ t ht z _
  simp only [Holds,Form.sat]
  apply exists_congr
  intro x
  apply and_congr_right
  intro hx
  let a := bindVar x (bindVar t (bindVar i (bindVar z v)))
  apply and_congr (Form.sat_link m.trans _ a (some (some none)) none
    (some (some (some (some 0)))) hr)
  apply exists_congr
  intro b
  apply and_congr_right
  intro hb
  apply exists_congr
  intro f
  apply and_congr_right
  intro hf
  let u := bindVar f (bindVar b a)
  exact and_congr (Form.sat_ordered m.trans _ u (some none) none (some (some (some none))) ht)
    (and_congr (Form.sat_unique m.trans _ u none hf)
      (sat_cover m.trans u (some none) (some (some none)) none hb hx hf))

theorem isFunc_unique (f : IsFunc A B R) : UniqueValues R :=
  fun {_ _ _} h h' => (f.2 _ (pair_mem_prod.mp (f.1 h)).1).unique h h'

theorem first_function (f : IsFunc A (prod K M) C) :
    IsFunc A K (compose A (prod K M) K C (firstGraph K M)) := by
  constructor
  · intro e he
    obtain ⟨x,hx,y,hy,rfl,_⟩ := mem_pairSep.mp he
    exact pair_mem_prod.mpr ⟨hx,hy⟩
  intro x hx
  obtain ⟨z,hz,hu⟩ := f.2 x hx
  have hzm := (pair_mem_prod.mp (f.1 hz)).2
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp hzm
  refine ⟨a,pair_mem_compose.mpr ⟨hx,ha,_,hzm,hz,pair_mem_sep.mpr ⟨hzm,ha,b,hb,rfl⟩⟩,?_⟩
  intro y hy
  obtain ⟨_,_,t,_,ht,hf⟩ := pair_mem_compose.mp hy
  obtain ⟨v,_,he⟩ := (pair_mem_sep.mp hf).2.2
  exact (pair_inj.mp (he.symm.trans (hu t ht))).1

/-- Flatten the selected partial enumerations on a common rectangle. -/
def flattened (W A B U C : Z) :=
  filterPairs (prod (prod A B) U) fun t x =>
    ∃ i ∈ W, ∃ j ∈ W, t = pair i j ∧
      ∃ r ∈ W, pair i r ∈ C ∧ ∃ a ∈ W, ∃ f ∈ W, r = pair a f ∧ pair j x ∈ f

theorem flattened_mem (m : ModelsZF W) (ha : A ∈ W) (hb : B ∈ W)
    (hu : U ∈ W) (hc : C ∈ W) : flattened W A B U C ∈ W := by
  let v : Fin 1 → Z := fun _ => C
  apply m.filter (m.product (m.product ha hb) hu) _ v (fun _ => hc)
    (.ex (.ex (.conj (.ordered (some none) none (some (some (some none))))
      (.ex (.conj (.link (some (some none)) none (some (some (some (some (some (some 0)))))))
        (.ex (.ex (.conj (.ordered (some none) none (some (some none)))
          (.link (some (some (some none))) (some (some (some (some (some none))))) none)))))))))
  intro t ht x _ z _
  simp only [Holds,Form.sat]
  apply exists_congr
  intro i
  apply and_congr_right
  intro _
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  let a := bindVar j (bindVar i (bindVar x (bindVar t (bindVar z v))))
  apply and_congr (Form.sat_ordered m.trans _ a (some none) none (some (some (some none))) ht)
  apply exists_congr
  intro r
  apply and_congr_right
  intro hr
  apply and_congr (Form.sat_link m.trans _ (bindVar r a) (some (some none)) none
    (some (some (some (some (some (some 0)))))) hc)
  apply exists_congr
  intro y
  apply and_congr_right
  intro _
  apply exists_congr
  intro f
  apply and_congr_right
  intro hf
  let b := bindVar f (bindVar y (bindVar r a))
  exact and_congr (Form.sat_ordered m.trans _ b (some none) none (some (some none)) hr)
    (Form.sat_link m.trans _ b (some (some (some none))) (some (some (some (some (some none))))) none hf)

theorem flat_unique (hC : UniqueValues C)
    (h : ∀ i a f, pair i (pair a f) ∈ C → UniqueValues f) :
    UniqueValues (flattened W A B U C) := by
  intro t x y hx hy
  obtain ⟨_,i,_,j,_,he,r,_,hir,a,_,f,_,hr,hx'⟩ := pair_filterPairs.mp hx
  obtain ⟨_,i',_,j',_,he',r',_,hir',a',_,f',_,hr',hy'⟩ := pair_filterPairs.mp hy
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (he.symm.trans he')
  have hf := (pair_inj.mp (hr.symm.trans ((hC hir hir').trans hr'))).2
  exact h i a f (hr ▸ hir) hx' (hf.symm ▸ hy')

/-- Covering a rectangle suffices to enumerate a partial image. -/
theorem partial_image_small (m : ModelsZF W) (hκ : κ.toZFSet ∈ W)
    (hA : A ∈ W) (hU : U ∈ W) (hR : R ∈ W) (hu : UniqueValues R)
    (small : SmallDomain W κ A) {D : Set Z}
    (cover : ∀ x ∈ D, x ∈ U ∧ ∃ a ∈ A, pair a x ∈ R) : SmallDomain W κ D := by
  obtain ⟨a,ha,f,hf,huf,hcf⟩ := small
  have ham := m.trans _ hκ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
  refine ⟨a,ha,_,m.compose_mem ham hA hU hf hR,?_,?_⟩
  · intro i x y hx hy
    obtain ⟨_,_,p,_,hip,hpx⟩ := pair_mem_compose.mp hx
    obtain ⟨_,_,q,_,hiq,hqy⟩ := pair_mem_compose.mp hy
    exact hu hpx ((huf hip hiq).symm ▸ hqy)
  · intro x hx
    obtain ⟨hxu,p,hp,hpx⟩ := cover x hx
    obtain ⟨i,hi,hip⟩ := hcf p hp
    exact ⟨i,hi,pair_mem_compose.mpr ⟨hi,hxu,p,hp,hip,hpx⟩⟩

/-- A chosen entry carries both its length and a partial enumeration. -/
theorem option_data (sub : C ⊆ options W A K M R) {i a f : Z}
    (he : pair i (pair a f) ∈ C) :
    ∃ X ∈ W, pair i X ∈ R ∧ UniqueValues f ∧ Covers a X f := by
  obtain ⟨_,x,hx,hir,b,_,g,_,e,hg,hc⟩ := pair_filterPairs.mp (sub he)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  exact ⟨x,hx,hir,hg,hc⟩

theorem options_total (m : ModelsZF W) (hκ : κ.toZFSet ∈ W)
    (hV : V ∈ W) (hR : R ∈ W) (hf : IsFunc A V R)
    (hs : ∀ i X, pair i X ∈ R → SmallDomain W κ X) :
    ∀ i ∈ A, ∃ t, pair i t ∈ options W A κ.toZFSet
      ((prod κ.toZFSet (⋃₀ V)).powerset ∩ W) R := by
  intro i hi
  obtain ⟨X,hx,_⟩ := hf.2 i hi
  have hxv := (pair_mem_prod.mp (hf.1 hx)).2
  have hxm := snd_in m.trans (m.trans _ hR hx)
  obtain ⟨a,ha,f,hm,hu,hcov⟩ := hs i X hx
  let F := f ∩ prod κ.toZFSet (⋃₀ V)
  have hfm : F ∈ W := m.intersection hm (m.product hκ (m.union _ hV))
  have hfM : F ∈ (prod κ.toZFSet (⋃₀ V)).powerset ∩ W :=
    mem_inter.mpr ⟨mem_powerset.mpr (fun _ he => (mem_inter.mp he).2),hfm⟩
  have hak := Ordinal.toZFSet_mem_toZFSet_iff.mpr ha
  refine ⟨pair a.toZFSet F,pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨hi,pair_mem_prod.mpr ⟨hak,hfM⟩⟩,X,hxm,hx,
      a.toZFSet,m.trans _ hκ hak,F,hfm,rfl,?_,?_⟩⟩
  · intro j x y h h'
    exact hu (mem_inter.mp h).1 (mem_inter.mp h').1
  · intro x h
    obtain ⟨j,hj,hjx⟩ := hcov x h
    exact ⟨j,hj,mem_inter.mpr ⟨hjx,pair_mem_prod.mpr
      ⟨(isOrdinal_toZFSet κ).mem_trans hj hak,mem_sUnion_of_mem h hxv⟩⟩⟩

/-- If the domains are enumerated by an internal function on an ordinal
below κ, the union has an internal partial enumeration on one ordinal
below κ. Every choice and every graph used by regularity lies in W. -/
theorem small_union (m : ModelsZF W) (hκ : κ.toZFSet ∈ W)
    (choice : SmallChoice W κ) (reg : RegularBound W κ) (pack : Packs W κ)
    (ha : α < κ) (hV : V ∈ W) (hR : R ∈ W) (hf : IsFunc α.toZFSet V R)
    (hs : ∀ i X, pair i X ∈ R → SmallDomain W κ X) {D : Set Z}
    (cover : ∀ x ∈ D, ∃ i X, pair i X ∈ R ∧ x ∈ X) : SmallDomain W κ D := by
  let M := (prod κ.toZFSet (⋃₀ V)).powerset ∩ W
  have haW := m.trans _ hκ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
  have hU := m.union _ hV
  have hM : M ∈ W := m.power _ (m.product hκ hU)
  obtain ⟨c,hc,cf,sub⟩ := choice α ha _ (m.product hκ hM) _
    (options_mem m haW hκ hM hR) options_subset (options_total m hκ hV hR hf hs)
  obtain ⟨β,hβ,ub⟩ := reg α ha _
    (m.compose_mem haW (m.product hκ hM) hκ hc (m.firstGraph_mem hκ hM))
    (first_function cf)
  have hβW := m.trans _ hκ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)
  have uv : ∀ i a f, pair i (pair a f) ∈ c → UniqueValues f := by
    intro i a f he
    obtain ⟨_,_,_,hu,_⟩ := option_data sub he
    exact hu
  apply partial_image_small m hκ (m.product haW hβW) hU
    (flattened_mem m haW hβW hU hc) (flat_unique (isFunc_unique cf) uv) (pack α ha β hβ)
  intro x hx
  obtain ⟨i,Y,hi,hxY⟩ := cover x hx
  obtain ⟨hia,hyv⟩ := pair_mem_prod.mp (hf.1 hi)
  have hxu := mem_sUnion_of_mem hxY hyv
  obtain ⟨t,ht,_⟩ := cf.2 i hia
  have htm := (pair_mem_prod.mp (cf.1 ht)).2
  obtain ⟨a,hak,f,hfm,rfl⟩ := mem_prod.mp htm
  obtain ⟨Z',_,hi',_,hcov⟩ := option_data sub ht
  obtain rfl := isFunc_unique hf hi hi'
  obtain ⟨j,hja,hjx⟩ := hcov x hxY
  have hab := ub i hia a (pair_mem_compose.mpr
    ⟨hia,hak,_,htm,ht,pair_mem_sep.mpr ⟨htm,hak,f,hfm,rfl⟩⟩)
  have hts := pair_mem_prod.mpr ⟨hia,hab hja⟩
  exact ⟨hxu,pair i j,hts,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hts,hxu⟩,
    i,m.trans _ haW hia,j,m.trans _ hβW (hab hja),rfl,_,snd_in m.trans (m.trans _ hc ht),
    ht,a,m.trans _ hκ hak,f,m.trans _ hM hfm,rfl,hjx⟩⟩

end
end UniversalDet.Iteration
