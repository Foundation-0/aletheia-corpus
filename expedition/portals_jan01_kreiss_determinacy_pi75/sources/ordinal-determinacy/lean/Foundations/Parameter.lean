import Foundations.Lookup

/-! The parameter observation in Berkeley Lemma 2.6, before any
identification of arbitrary inner ordinal sets with canonical sets.
The parameter itself has a filter-independent image. -/
namespace UniversalDet.Foundations.Berkeley
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Names Join
variable {M x T : Z} {δ η : Ord} {s : OrdinaryTower M δ}

theorem define_from (m : ModelsZFC M) (high : Companion.Abundant M)
    (large : LargeSections M) (hd : η.toZFSet ∈ M) (hx : x ∈ (N M).carrier)
    (ht : T ∈ (N M).carrier) {U : Z} (hu : U ∈ (N M).carrier)
    (split : Split (N M).carrier T η.toZFSet U)
    (e : Eval (N M).carrier (sets M η.toZFSet) (traceFilter M η.toZFSet) U x) :
    Defined (N M) x T formula := by
  have j := union_zf m high large
  have d := ordinals m.1 hd (isOrdinal_toZFSet _)
  have f := filter_mem m high large hd
  have c := sets_mem m.1 hd
  refine ⟨hx,ht,fun z hz => ?_⟩
  rw [formula_spec j _ ht hz]
  constructor
  · intro k
    exact ⟨_,d,_,f,(recover_filter m high large hd f).mpr rfl,_,hu,split,
      _,c,(recover_letters m high large hd c).mpr rfl,_,hx,e,k⟩
  rintro ⟨a,_,F,hf,t,u,_,r,C,hc,l,y,_,g,k⟩
  obtain ⟨rfl,rfl⟩ := split.unique j ht r
  obtain rfl := (recover_filter m high large hd hf).mp t
  obtain rfl := (recover_letters m high large hd hc).mp l
  rwa [e.unique j g]

theorem fixed_parameter (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (high : Companion.Abundant M) (large : LargeSections M)
    (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a)
    (fixed : ∀ S, OrdSet M S → GHCode.Canonical M S → Fixed s S)
    (hx : x ∈ (N M).carrier) :
    ∃ T, OrdSet (N M).carrier T ∧ Fixed s T ∧ Defined (N M) x T formula := by
  obtain ⟨η,hd,k⟩ := (component_mem m.1).mp hx
  obtain ⟨U,hu,e⟩ := section_names m unb high large ord fixed hd k
  have j := union_zf m high large
  have b : Basic (N M).carrier s := fun a h => ord a (sub M h)
  have p : Pairs (N M).carrier s := Names.pairs m j (sub M) (fun _ => ordinals m.1) unb b
  have o := isOrdinal_toZFSet η
  have d : Good (N M).carrier s η.toZFSet :=
    ⟨⟨ordinals m.1 hd o,fun _ l => o.mem l⟩,ord _ hd o⟩
  obtain ⟨T,t,w⟩ := p d hu
  exact ⟨T,t.1,t.2,define_from m high large hd hx t.1.1 hu.1.1 w e⟩

theorem parameter_at (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (supply : Cross.Supply M)
    (sc : SupercompactIn M δ) (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a) (hx : x ∈ (N M).carrier) :
    ∃ T, OrdSet (N M).carrier T ∧ Fixed s T ∧ Defined (N M) x T formula :=
  fixed_parameter m unb (abundant m.1 unb supply) (large_sections m cnt unb supply sc s r ord)
    ord (fun _ k => (Cross.canonical_iff m cnt unb supply sc s r k).mp) hx

theorem surjection_at (m : ModelsZFC M) (cnt : (M : Set Z).Countable)
    (unb : UnboundedSupercompacts M) (supply : Cross.Supply M)
    (sc : SupercompactIn M δ) (s : OrdinaryTower M δ) (r : RepresentsAll s)
    (ord : ∀ a ∈ M, a.IsOrdinal → Fixed s a) :
    ∀ X ∈ (N M).carrier, ZFSet.Nonempty X → ∃ Y ∈ (N M).carrier,
      Alphabet (N M).carrier Y ∧ ∃ f ∈ (N M).carrier, Onto Y X f :=
  surjection m unb (abundant m.1 unb supply) (large_sections m cnt unb supply sc s r ord)
    ord (fun _ k => (Cross.canonical_iff m cnt unb supply sc s r k).mp)

end
end UniversalDet.Foundations.Berkeley
