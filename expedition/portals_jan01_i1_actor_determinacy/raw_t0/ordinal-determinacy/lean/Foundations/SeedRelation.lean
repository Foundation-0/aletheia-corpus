import Foundations.TwoCharts

/-! The relation on the two small supports recording which ordinal
value belongs to which subset value. -/
namespace UniversalDet.Foundations.Extender
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Berkeley Measure Preserve
variable {M D V J C I B F R Y X G : Z} {κ δ η θ ζ : Ord} {i : Z → Z}
open Successor
variable {s : OrdinaryTower V κ} {H : s.Index → Z} {A L : Z} {α β : Type}
variable {K P Q T S X' a : Z}
open GHCode
variable {w E z : Z} {ι : Type}
variable {U x y : Z}

def Incidence (D F G A : Z) :=
  ∀ a ∈ D, ∀ b ∈ D, pair a b ∈ A ↔ ∃ x ∈ D, ∃ y ∈ D, pair a x ∈ F ∧ pair b y ∈ G ∧ y ∈ x

theorem incidence_code (f g a : ι) : Expressible
    (fun D v => Incidence D (v f) (v g) (v a)) := by
  unfold Incidence
  firstOrder

theorem incidence_exists (d : ModelsZF D) (sc : SupercompactIn D κ)
    (hf : F ∈ D) (hg : G ∈ D) (hi : I ∈ rankIn D κ) (hu : U ∈ rankIn D κ)
    (f : IsFunc (CountableIn D I) C F) (g : IsFunc (CountableIn D U) Y G) :
    ∃ A ∈ rankIn D κ, Incidence D F G A := by
  let K := rankIn D κ
  let Z' := prod (CountableIn D I) (CountableIn D U)
  let A := filterPairs Z' fun a b =>
    ∃ x ∈ D, ∃ y ∈ D, pair a x ∈ F ∧ pair b y ∈ G ∧ y ∈ x
  have k := Magidor.cut d sc
  have hz : Z' ∈ K := by
    unfold Z'
    rw [Cross.same k hi,Cross.same k hu]
    exact k.product (countable_in k hi) (countable_in k hu)
  have ha : A ∈ D := by
    let t := fun i : Fin 2 => some (some (some i))
    have code : Expressible (fun W (v : Option (Option (Option (Fin 2))) → Z) =>
      ∃ x ∈ W, ∃ y ∈ W, pair (v (some none)) x ∈ v (t 0) ∧ pair (v none) y ∈ v (t 1) ∧ y ∈ x) := by
      firstOrder
    have hv : InModel D ![F,G] := by intro i; fin_cases i; exact hf; exact hg
    obtain ⟨p,hp⟩ := code
    apply d.filter (low hz) _ _ hv p
    intro a l b m w u
    exact hp _ d.trans _ (bindVar b (bindVar a (bindVar w ![F,G])))
      (((hv.cons (d.trans _ (low hz) u)).cons l).cons m)
  refine ⟨_,Agreement.closed _ hz _ ha (show A ⊆ Z' from sep_subset),?_⟩
  intro a _ b _
  unfold A
  rw [pair_filterPairs]
  refine ⟨And.right,fun u => ⟨?_,u⟩⟩
  obtain ⟨_,_,_,_,t,r,_⟩ := u
  exact pair_mem_prod.mpr ⟨(pair_mem_prod.mp (f.1 t)).1,(pair_mem_prod.mp (g.1 r)).1⟩

theorem Incidence.up (d : ModelsZF D) (sub : D ⊆ V)
    (hf : F ∈ D) (hg : G ∈ D) (ha : A ∈ D) (r : Incidence D F G A) :
    Incidence V F G A := by
  intro a _ b _
  constructor
  · intro p
    have t := d.trans _ ha p
    obtain ⟨x,hx,y,hy,g⟩ := (r _ (fst_in d.trans t) _ (snd_in d.trans t)).mp p
    exact ⟨_,sub hx,_,sub hy,g⟩
  · rintro ⟨x,_,y,_,l,k,w⟩
    have f := d.trans _ hf l
    have g := d.trans _ hg k
    exact (r _ (fst_in d.trans f) _ (fst_in d.trans g)).mpr
      ⟨_,snd_in d.trans f,_,snd_in d.trans g,l,k,w⟩

theorem Incidence.test (v : ModelsZF V) (j : Image V) (hf : F ∈ V) (hg : G ∈ V)
    (ha : A ∈ V) (f : UniqueValues F) (g : UniqueValues G)
    (l : pair a x ∈ j.map F) {b : Z} (k : pair b y ∈ j.map G)
    (r : Incidence V F G A) : pair a b ∈ j.map A ↔ y ∈ x := by
  have p := ((incidence_code (0 : Fin 3) 1 2).transfer j.elem v.trans j.trans ![F,G,A]
    (by intro i; fin_cases i; exact hf; exact hg; exact ha)).mp r
  have u := j.trans _ (j.elem.maps hf) l
  have w := j.trans _ (j.elem.maps hg) k
  refine (p _ (fst_in j.trans u) _ (fst_in j.trans w)).trans ?_
  constructor
  · rintro ⟨_,_,_,_,l',k',h⟩
    obtain rfl := j.elem.unique v.trans j.trans hf f l l'
    obtain rfl := j.elem.unique v.trans j.trans hg g k k'
    exact h
  exact fun z => ⟨_,snd_in j.trans u,_,snd_in j.trans w,l,k,z⟩

end
end UniversalDet.Foundations.Extender
