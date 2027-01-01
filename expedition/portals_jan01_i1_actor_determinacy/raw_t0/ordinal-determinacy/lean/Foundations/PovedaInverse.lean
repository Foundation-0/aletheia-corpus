import Foundations.PovedaGeneric

/-! Recover the entire transitive domain and the graph of the map
from its pointwise image. The ambient ZF model need only contain the
image set. The collapse is computed there by well-founded labelling. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Foundation

def children (S : Z) := filterPairs (prod S S) fun x y => y ∈ x

theorem children_mem (m : ModelsZF W) (h : S ∈ W) : children S ∈ W := by
  apply table_mem m (m.product h h) ![] (fun i => i.elim0) _
    (fun _ v => v none ∈ v (some none))
  · firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

variable (v : Image M)

theorem inverse_label (m : ModelsZF M) (hu : U ∈ M) (t : U.IsTransitive)
    (d : ModelsZF W) (h : imageSupport v.map U ∈ W) (hx : x ∈ U) :
    x ∈ W ∧ Label W (imageSupport v.map U) (children (imageSupport v.map U)) (v.map x) x := by
  let S := imageSupport v.map U
  let R := children S
  have r := children_mem d h
  have a (z) (hz : z ∈ U) : v.map z ∈ S := mem_range.mpr ⟨⟨_,hz⟩,rfl⟩
  induction x using ZFSet.mem_wf.induction with
  | h x ih =>
    have u := a x hx
    have i := m.trans _ hu hx
    have k : v.map x ∈ Foundation.Good W S R := by
      apply good_of_children d h r u
      intro y hy q
      obtain ⟨⟨z,hz⟩,rfl⟩ := mem_range.mp hy
      have l := (v.elem.mem (m.trans _ hu hz) i).mpr (pair_filterPairs.mp q).2
      obtain ⟨b,e⟩ := ih _ l hz
      exact good_iff.mpr ⟨a _ hz,_,b,e⟩
    obtain ⟨_,y,hy,l⟩ := good_iff.mp k
    have eq : y = x := by
      ext z
      constructor
      · intro hz
        obtain ⟨p,hp,q,b⟩ := l.prev u hy hz
        obtain ⟨⟨w,hw⟩,rfl⟩ := mem_range.mp hp
        have j := (v.elem.mem (m.trans _ hu hw) i).mpr (pair_filterPairs.mp q).2
        obtain ⟨f,g⟩ := ih _ j hw
        rwa [Label.unique d (a _ hw) (d.trans _ hy hz) f b g]
      intro hz
      have b := t _ hx hz
      obtain ⟨f,g⟩ := ih _ hz b
      have p := a _ b
      have q : pair (v.map x) (v.map z) ∈ R := pair_filterPairs.mpr
        ⟨pair_mem_prod.mpr ⟨u,p⟩,(v.elem.mem (m.trans _ hu b) i).mp hz⟩
      obtain ⟨w,hw,c⟩ := l.next u hy p q
      rwa [Label.unique d p f (d.trans _ hy hw) g c]
    subst y
    exact ⟨hy,l⟩

theorem inverse (m : ModelsZF M) (hu : U ∈ M) (t : U.IsTransitive)
    (d : ModelsZF W) (h : imageSupport v.map U ∈ W) :
    U ∈ W ∧ graphOn U v.map ∈ W := by
  let S := imageSupport v.map U
  let R := children S
  have r := children_mem d h
  have l := fun x (hx : x ∈ U) => inverse_label v m hu t d h hx
  have u : U ∈ W := by
    obtain ⟨A,ha,k⟩ := allLabels d h r
    have eq : U = A := by
      ext x
      rw [k]
      constructor
      · intro hx
        obtain ⟨a,b⟩ := l _ hx
        have q : v.map x ∈ S := mem_range.mpr ⟨⟨_,hx⟩,rfl⟩
        exact ⟨a,_,good_iff.mpr ⟨q,_,a,b⟩,b⟩
      rintro ⟨a,y,b,c⟩
      have p := (good_iff.mp b).1
      obtain ⟨i,rfl⟩ := mem_range.mp p
      obtain ⟨w,e⟩ := l _ i.property
      exact (Label.unique d (good_iff.mp b).1 a w c e).symm ▸ i.property
    rwa [eq]
  let G := filterPairs (prod U S) fun x y => Label W S R y x
  have g : G ∈ W := by
    let j := fun i : Fin 2 => some (some (some i))
    have k : InModel W ![S,R] := by intro i; fin_cases i; exact h; exact r
    apply table_mem d (d.product u h) _ k _
      (fun V z => Label V (z (j 0)) (z (j 1)) (z none) (z (some none)))
    · unfold Foundation.Label Foundation.Labels
      firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  have eq : graphOn U v.map = G := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,a,rfl⟩ := mem_graphOn.mp hz
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,mem_range.mpr ⟨⟨_,a⟩,rfl⟩⟩,(l _ a).2⟩
    intro hz
    unfold G filterPairs at hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (mem_sep.mp hz).1
    have c := (pair_filterPairs.mp hz).2
    obtain ⟨i,rfl⟩ := mem_range.mp hy
    obtain ⟨w,e⟩ := l _ i.property
    have k : v.map i.val ∈ S := mem_range.mpr ⟨i,rfl⟩
    exact pair_graphOn.mpr ⟨hx,congrArg v.map (Label.unique d k w (l _ hx).1 e c)⟩
  exact ⟨u,eq.symm ▸ g⟩

end
end UniversalDet.Foundations.Poveda
