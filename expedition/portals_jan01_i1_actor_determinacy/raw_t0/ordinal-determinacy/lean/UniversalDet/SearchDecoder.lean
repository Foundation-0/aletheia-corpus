import UniversalDet.SearchOrder
import UniversalDet.SearchAssembly

/-! Produce both the ordinal support coding for the comparison and the
ordinal witness alphabet for the trees from Choice in the ground. -/
namespace UniversalDet.Search.Code
noncomputable section
variable {M X Ω : Z}
local notation "P₂" => ZFSet.pair

theorem ordinal_code (m : ModelsZF M) (ac : ChoiceIn M) (hx : X ∈ M) :
    Nonempty (OrdCode M X) := by
  classical
  obtain ⟨D,hd,o,e,he⟩ := Listing.wellorder m ac hx
  let g : Z → Z := fun z => if h : z ∈ X then (e.symm ⟨z,h⟩).val else ∅
  have val (x : Z) (h : x ∈ X) : g x = (e.symm ⟨x,h⟩).val := by simp [g,h]
  refine ⟨D,o,hd,g,?_,fun a ha => by rw [val _ ha]; exact (e.symm ⟨a,ha⟩).property,?_⟩
  · let P := fun z => ∃ a ∈ X, ∃ b ∈ D, z = P₂ a b ∧ P₂ b a ∈ letterZ e
    have eq : graphOn X g = (ZFSet.prod X D).sep P := by
      ext z
      constructor
      · intro h
        obtain ⟨a,rfl⟩ := ZFSet.mem_range.mp h
        rw [val _ a.property]
        have hb := (e.symm a).property
        exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨a.property,hb⟩,_,a.property,
          _,hb,rfl,(letterZ_at e _ _).mpr (congrArg Subtype.val (e.apply_symm_apply a))⟩
      · intro h
        obtain ⟨a,ha,b,hb,rfl,k⟩ := (ZFSet.mem_sep.mp h).2
        have r : e ⟨b,hb⟩ = ⟨a,ha⟩ := Subtype.ext ((letterZ_at _ _ _).mp k)
        rw [pair_graphOn,val _ ha,← r,Equiv.symm_apply_apply]
        exact ⟨ha,rfl⟩
    have ep : Expressible (fun _ (v : Option (Fin 3) → Z) =>
        ∃ a ∈ v (some 0), ∃ b ∈ v (some 1), v none = P₂ a b ∧ P₂ b a ∈ v (some 2)) := by
      firstOrder
    rw [eq]
    exact ep.sep m (m.product hx hd) ![X,D,letterZ e]
      (by intro i; fin_cases i; exact hx; exact hd; exact he)
  · intro a ha b hb h
    rw [val _ ha,val _ hb] at h
    exact congrArg Subtype.val (e.symm.injective (Subtype.ext h))

def cube (X : Z) := ZFSet.prod X (ZFSet.prod X X)

def pack (x : Letter (El X)) : El (cube X) :=
  ⟨P₂ x.1.val (P₂ x.2.1.val x.2.2.val),ZFSet.pair_mem_prod.mpr
    ⟨x.1.property,ZFSet.pair_mem_prod.mpr ⟨x.2.1.property,x.2.2.property⟩⟩⟩

theorem pack_bijective : Function.Bijective (pack (X := X)) := by
  constructor
  · intro a b e
    obtain ⟨h,k⟩ := ZFSet.pair_inj.mp (congrArg Subtype.val e)
    obtain ⟨l,r⟩ := ZFSet.pair_inj.mp k
    exact Prod.ext (Subtype.ext h) (Prod.ext (Subtype.ext l) (Subtype.ext r))
  · rintro ⟨z,hz⟩
    obtain ⟨x,hx,b,hb,rfl⟩ := ZFSet.mem_prod.mp hz
    obtain ⟨y,hy,w,hw,rfl⟩ := ZFSet.mem_prod.mp hb
    exact ⟨(⟨x,hx⟩,⟨y,hy⟩,⟨w,hw⟩),rfl⟩

def axis (i : Fin 3) (t : Letter (El X)) :=
  if i = 0 then t.1 else if i = 1 then t.2.1 else t.2.2

def AxisTest (i : Fin 3) (M : Z) (v : Option (Fin 3) → Z) :=
  ∃ b ∈ v (some 0), ∃ x ∈ v (some 1), ∃ y ∈ v (some 1), ∃ z ∈ v (some 1),
    ∃ u ∈ M, ∃ w ∈ M, u = P₂ y z ∧ w = P₂ x u ∧ P₂ b w ∈ v (some 2) ∧
      v none = P₂ b (Foundation.spot i x y z)

theorem axis_expressible (i : Fin 3) : Expressible (AxisTest i) := by
  fin_cases i <;> firstOrder

theorem decoder (m : ModelsZF M) (ac : ChoiceIn M) (hx : X ∈ M) :
    ∃ D, ∃ f : Decoder D X, InternalDecoder M f := by
  obtain ⟨D,hd,o,e,he⟩ := Listing.wellorder m ac (m.product hx (m.product hx hx))
  let E : Letter (El X) ≃ El (cube X) := Equiv.ofBijective pack pack_bijective
  let f : Decoder D X := e.trans E.symm
  have app (b : El D) : e b = pack (f b) := (E.apply_symm_apply (e b)).symm
  let v := ![D,X,letterZ e]
  have hv : InModel M v := by intro i; fin_cases i; exact hd; exact hx; exact he
  have graph (i : Fin 3) : letterZ (fun b => axis i (f b)) ∈ M := by
    have val (t : Letter (El X)) :
        (axis i t).val = Foundation.spot i t.1.val t.2.1.val t.2.2.val := by
      fin_cases i <;> rfl
    have eq : letterZ (fun b => axis i (f b)) =
        (ZFSet.prod D X).sep (fun z => AxisTest i M (bindVar z v)) := by
      ext endpoint
      rw [ZFSet.mem_sep]
      constructor
      · intro h
        obtain ⟨b,rfl⟩ := ZFSet.mem_range.mp h
        let t := f b
        have h1 := m.trans _ hx t.1.property
        have h23 := m.ordered (m.trans _ hx t.2.1.property) (m.trans _ hx t.2.2.property)
        exact ⟨ZFSet.pair_mem_prod.mpr ⟨b.property,(axis i t).property⟩,
          _,b.property,_,t.1.property,_,t.2.1.property,_,t.2.2.property,
          _,h23,_,m.ordered h1 h23,rfl,rfl,(letterZ_at e b _).mpr (congrArg Subtype.val (app b)),
          congrArg (P₂ b.val) (val t)⟩
      · rintro ⟨_,b,hb,x,hx',y,hy,z,hz,_,_,_,_,rfl,rfl,h,k⟩
        let t : Letter (El X) := (⟨x,hx'⟩,⟨y,hy⟩,⟨z,hz⟩)
        let a : El D := ⟨b,hb⟩
        have q : e a = pack t := Subtype.ext ((letterZ_at e a _).mp h)
        have ft : f a = t := pack_bijective.injective ((app a).symm.trans q)
        change endpoint = P₂ b (Foundation.spot i x y z) at k
        rw [k]
        exact (letterZ_at _ a _).mpr (by rw [ft]; exact val t)
    rw [eq]
    exact (axis_expressible i).sep m (m.product hd hx) v hv
  exact ⟨D,f,hd,o,graph 0,graph 1,graph 2⟩

end
end UniversalDet.Search.Code
