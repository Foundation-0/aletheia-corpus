import TransportGraph

/-! The ambient interpretation here is literally all of ZFSet.{0}.
No construction of a set inside a smaller transitive model uses these
ambient choice functions. -/
namespace VerificationMaster
noncomputable section
open ZFSet UniversalDet SieveTransport
abbrev World : Sieve.Region Z := fun _ => True
variable {X Y x y f : Z}

theorem standard : Sieve.Standard World :=
  ⟨fun _ _ _ _ => trivial,InvImage.wf Subtype.val ZFSet.mem_wf,
    fun _ _ _ _ => ZFSet.ext⟩

def graph (X : Z) (g : X → Z) : Z :=
  ZFSet.range (fun x : X => pair x.val (g x))

theorem entry {g : X → Z} :
    Sieve.atGraph (graph X g) x y ↔ ∃ h : x ∈ X, g ⟨x,h⟩ = y := by
  rw [at_iff,graph,mem_range]
  constructor
  · rintro ⟨⟨z,h⟩,p⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    exact ⟨h,rfl⟩
  rintro ⟨h,rfl⟩
  exact ⟨⟨_,h⟩,rfl⟩

theorem isGraph (X : Z) (g : X → Z) : Sieve.graph World (graph X g) (Sieve.inside X) := by
  refine ⟨trivial,?_,?_⟩
  · intro p hp
    obtain ⟨i,rfl⟩ := mem_range.mp hp
    exact ⟨_,_,i.property,pair_iff.mpr rfl⟩
  intro i hi
  refine ⟨g ⟨i,hi⟩,entry.mpr ⟨hi,rfl⟩,?_⟩
  intro z hz
  exact (entry.mp hz).choose_spec.symm

theorem zf : Sieve.ZF World where
  transitive := standard.1
  ext := standard.2.2
  zero := ⟨∅,trivial,fun _ => notMem_empty _⟩
  pairSet x y _ _ := ⟨{x,y},trivial,fun _ => mem_pair⟩
  unionSet x _ := ⟨⋃₀ x,trivial,fun _ => mem_sUnion⟩
  powerset x _ := ⟨x.powerset,trivial,fun _ =>
    mem_powerset.trans ⟨fun h => ⟨trivial,h⟩,And.right⟩⟩
  infinity := by
    refine ⟨omegaZ,trivial,⟨natZ 0,natZ_in_omega 0,(num_iff (n := 0)).mpr rfl⟩,?_⟩
    intro x hx
    obtain ⟨n,rfl⟩ := omegaZ_cases hx
    exact ⟨_,natZ_in_omega (n+1),fun _ => by rw [natZ_step,mem_insert_iff]⟩
  foundation x _ h := by
    obtain ⟨y,k,p⟩ := ZFSet.mem_wf.has_min (x : Set Z) h
    exact ⟨y,k,p⟩
  sep p a _ X _ := ⟨X.sep (fun x => Sieve.pureSat World p (x::a)),trivial,fun _ => mem_sep⟩
  repl p a _ X _ e := by
    let g := fun x : X => (e x.val x.property).choose
    refine ⟨ZFSet.range g,trivial,?_⟩
    intro y
    rw [mem_range]
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨trivial,_,x.property,(e _ x.property).choose_spec.1.2⟩
    rintro ⟨w,x,k,t⟩
    exact ⟨⟨x,k⟩,((e _ k).choose_spec.2 _ ⟨w,t⟩).symm⟩

theorem zfc : Sieve.ZFC World := by
  refine ⟨zf,?_⟩
  intro a _ h
  let g := fun x : a => (h x.val x.property).choose
  refine ⟨_,isGraph a g,?_⟩
  intro x y k
  obtain ⟨l,rfl⟩ := entry.mp k
  exact (h _ l).choose_spec

theorem injection {g : X → Y} (h : Function.Injective g) :
    Sieve.maps World (graph X (fun x => (g x).val)) X Y ∧
    Sieve.inj (graph X (fun x => (g x).val)) := by
  refine ⟨⟨isGraph _ _,?_⟩,?_⟩
  · intro x y p
    obtain ⟨i,rfl⟩ := entry.mp p
    exact (g ⟨x,i⟩).property
  intro i j y a b
  obtain ⟨k,u⟩ := entry.mp a
  obtain ⟨l,v⟩ := entry.mp b
  exact congrArg Subtype.val (h (Subtype.ext (u.trans v.symm)))

def read (h : Sieve.maps World f X Y) (x : X) : Y :=
  ⟨(h.1.2.2 _ x.property).choose,h.2 _ _ (h.1.2.2 _ x.property).choose_spec.1⟩

theorem reads (h : Sieve.maps World f X Y) (x : X) :
    Sieve.atGraph f x.val (read h x).val :=
  (h.1.2.2 _ x.property).choose_spec.1

theorem inj (h : Sieve.maps World f X Y) (u : Sieve.inj f) :
    Function.Injective (read h) := by
  intro a b e
  have p := reads h a
  rw [e] at p
  exact Subtype.ext (u _ _ _ p (reads h b))

theorem embeds : Sieve.embeds World X Y ↔ X.card ≤ Y.card := by
  rw [←Cardinal.lift_le.{1},←cardinalMk_coe_sort,←cardinalMk_coe_sort]
  constructor
  · rintro ⟨f,h,u⟩
    exact ⟨⟨_,inj h u⟩⟩
  rintro ⟨e⟩
  exact ⟨_,injection e.injective⟩

theorem sizes : Sieve.equalSize World X Y ↔ X.card = Y.card := by
  rw [←Cardinal.lift_inj.{0,1},←cardinalMk_coe_sort,←cardinalMk_coe_sort,Cardinal.eq]
  constructor
  · rintro ⟨f,h,u,s⟩
    refine ⟨Equiv.ofBijective (read h) ⟨inj h u,?_⟩⟩
    intro y
    obtain ⟨i,k⟩ := s _ y.property
    have a := (pair_mem_prod.mp ((maps_iff.mp h).2.1 (at_iff.mp k))).1
    exact ⟨⟨_,a⟩,Subtype.ext ((h.1.2.2 _ a).choose_spec.2 _ k).symm⟩
  rintro ⟨e⟩
  obtain ⟨h,k⟩ := injection e.injective
  refine ⟨_,h,k,?_⟩
  intro y hy
  obtain ⟨i,t⟩ := e.surjective ⟨y,hy⟩
  exact ⟨i.val,entry.mpr ⟨i.property,congrArg Subtype.val t⟩⟩

end
end VerificationMaster
