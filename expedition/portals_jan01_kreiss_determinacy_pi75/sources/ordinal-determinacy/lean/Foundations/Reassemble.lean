import Foundations.Product

/-! Reconstruction of a single generic and equality of the literal
universes of values. No isomorphism of transitive worlds is assumed. -/
namespace UniversalDet.Foundations
noncomputable section
open ZFSet Search.Code Search.Code.Collapse Forcing Iteration
variable {M A B Q G g h D p q r : Z}

def merge (Q g h : Z) := Q.sep fun r =>
  ∃ p ∈ g, ∃ q ∈ h, ∀ z ∈ r, z ∈ p ∨ z ∈ q

theorem merge_mem (m : ModelsZF M) (hm : Q ∈ M) (hg : g ∈ M) (hh : h ∈ M) :
    merge Q g h ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ p ∈ v (some 0), ∃ q ∈ v (some 1), ∀ z ∈ v none, z ∈ p ∨ z ∈ q) := by firstOrder
  exact c.sep m hm ![g,h] (by intro i; fin_cases i; exact hg; exact hh)

theorem merged : r ∈ merge Q g h ↔ r ∈ Q ∧ ∃ p ∈ g, ∃ q ∈ h, r ⊆ p ∪ q := by
  rw [merge,mem_sep]
  exact and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
    exists_congr fun _ => and_congr_right fun _ =>
      ⟨fun f _ k => mem_union.mpr (f _ k),fun f _ k => mem_union.mp (f k)⟩

theorem merge_swap (Q g h : Z) : merge Q g h = merge Q h g := by
  ext r
  rw [merged,merged]
  constructor <;> rintro ⟨hQ,p,hp,q,hq,u⟩ <;> exact ⟨hQ,q,hq,p,hp,by rwa [union_swap]⟩

def sections (B g D : Z) := B.sep fun q =>
  ∃ p ∈ g, ∃ r ∈ D, ∀ z ∈ r, z ∈ p ∨ z ∈ q

theorem sections_mem (m : ModelsZF M) (hb : B ∈ M) (hg : g ∈ M) (hd : D ∈ M) :
    sections B g D ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ p ∈ v (some 0), ∃ r ∈ v (some 1), ∀ z ∈ r, z ∈ p ∨ z ∈ v none) := by firstOrder
  exact c.sep m hb ![g,D] (by intro i; fin_cases i; exact hg; exact hd)

namespace Split
variable (s : Split Q A B)
include s

theorem meet_section (m : ModelsZF M) (ha : A ∈ M) (hb : B ∈ M) (f : RevGen M A g)
    (hd : D ∈ M) (dense : Dense (fun p => p ∈ Q) (relates (reverse Q)) D)
    (hq : q ∈ B) : ∃ v ∈ sections B g D, q ⊆ v := by
  let E := A.sep fun p => ∃ v ∈ B, (∀ z ∈ q, z ∈ v) ∧
    ∃ r ∈ D, ∀ z ∈ r, z ∈ p ∨ z ∈ v
  have he : E ∈ M := by
    have c : Expressible (fun _ (w : Option (Fin 3) → Z) =>
      ∃ v ∈ w (some 0), (∀ z ∈ w (some 1), z ∈ v) ∧
        ∃ r ∈ w (some 2), ∀ z ∈ r, z ∈ w none ∨ z ∈ v) := by firstOrder
    exact c.sep m ha ![B,q,D] (by intro i; fin_cases i; exact hb; exact m.trans _ hb hq; exact hd)
  have hits : ∃ p ∈ g, p ∈ E := by
    apply revMeet m ha f he sep_subset
    intro p hp
    have pa := f.cond _ hp
    obtain ⟨r,hr,l⟩ := dense.2.1 _ (s.join _ pa _ hq)
    obtain ⟨u,hu,v,hv,rfl⟩ := s.parts _ (dense.1 _ hr)
    have sub := (reverse_mem.mp l).2.2
    have pu : p ⊆ u := s.project hu hv pa (fun _ h => sub (mem_union.mpr (.inl h)))
    have qv : q ⊆ v := s.swap.project hv hu hq (by
      rw [union_swap]; exact fun _ h => sub (mem_union.mpr (.inr h)))
    exact ⟨u,mem_sep.mpr ⟨hu,v,hv,fun _ k => qv k,_,hr,fun _ k => mem_union.mp k⟩,pu⟩
  obtain ⟨p,hp,h⟩ := hits
  obtain ⟨v,hv,l,r,hr,j⟩ := (mem_sep.mp h).2
  exact ⟨v,mem_sep.mpr ⟨hv,p,hp,r,hr,j⟩,fun _ k => l _ k⟩

theorem combine (m : ModelsZF M) (ha : A ∈ M) (hb : B ∈ M) (f : RevGen M A g)
    (k : RevGen (extension M g) B h) : RevGen M Q (merge Q g h) := by
  have a := revBase m ha
  have sub := a.ground f
  have hit {u v : Z} (hu : u ∈ g) (hv : v ∈ h) : u ∪ v ∈ merge Q g h :=
    merged.mpr ⟨s.join _ (f.cond _ hu) _ (k.cond _ hv),u,hu,v,hv,fun _ z => z⟩
  obtain ⟨u,hu⟩ := f.nonempty
  obtain ⟨v,hv⟩ := k.nonempty
  refine ⟨⟨_,hit hu hv⟩,fun _ x => sep_subset x,?_,?_,?_⟩
  · intro r hr t ht l
    obtain ⟨_,p,hp,q,hq,i⟩ := merged.mp hr
    exact merged.mpr ⟨ht,p,hp,q,hq,fun _ z => i ((reverse_mem.mp l).2.2 z)⟩
  · intro r hr t ht
    obtain ⟨rq,p,hp,q,hq,i⟩ := merged.mp hr
    obtain ⟨tq,p',hp',q',hq',j⟩ := merged.mp ht
    obtain ⟨x,hx,xp,xp'⟩ := together f hp hp'
    obtain ⟨y,hy,yq,yq'⟩ := together k hq hq'
    have z := hit hx hy
    exact ⟨_,z,reverse_mem.mpr ⟨sep_subset z,rq,fun _ e => mem_union.mpr
      ((mem_union.mp (i e)).imp (fun a => xp a) (fun b => yq b))⟩,
      reverse_mem.mpr ⟨sep_subset z,tq,fun _ e => mem_union.mpr
        ((mem_union.mp (j e)).imp (fun a => xp' a) (fun b => yq' b))⟩⟩
  intro D hd dense
  have he := sections_mem (a.zf f) (sub hb) (a.generic_mem f) (sub hd)
  obtain ⟨q,hq,e⟩ := revMeet (a.zf f) (sub hb) k he sep_subset
    (fun _ w => s.meet_section m ha hb f hd dense (k.cond _ w))
  obtain ⟨p,hp,r,hr,i⟩ := (mem_sep.mp e).2
  exact ⟨r,mem_sep.mpr ⟨dense.1 _ hr,p,hp,q,hq,i⟩,hr⟩

theorem recover {V : Z} (f : RevGen M A g) (k : RevGen V B h) :
    merge Q g h ∩ A = g := by
  ext p
  rw [mem_inter,merged]
  constructor
  · rintro ⟨⟨_,x,hx,y,hy,i⟩,hp⟩
    exact up f hx hp (s.project (f.cond _ hx) (k.cond _ hy) hp i)
  intro hp
  obtain ⟨q,hq⟩ := k.nonempty
  have pa := f.cond _ hp
  exact ⟨⟨s.left pa,p,hp,q,hq,fun _ w => mem_union.mpr (.inl w)⟩,pa⟩

theorem rejoin (gen : RevGen M Q G) : merge Q (G ∩ A) (G ∩ B) = G := by
  ext r
  rw [merged]
  constructor
  · rintro ⟨hr,p,hp,q,hq,i⟩
    obtain ⟨t,ht,l,k⟩ := together gen (mem_inter.mp hp).1 (mem_inter.mp hq).1
    exact up gen ht hr (fun _ w => (mem_union.mp (i w)).elim (fun a => l a) (fun b => k b))
  intro hr
  obtain ⟨p,hp,q,hq,rfl⟩ := s.decompose gen hr
  exact ⟨gen.cond _ hr,p,hp,q,hq,fun _ h => h⟩

theorem merge_world (m : ModelsZF M) (hm : Q ∈ M) (ha : A ∈ M) (hb : B ∈ M)
    (f : RevGen M A g) (k : RevGen (extension M g) B h) :
    extension M (merge Q g h) = extension (extension M g) h := by
  have a := revBase m ha
  have b := revBase (a.zf f) (a.ground f hb)
  have c := revBase m hm
  have j := s.combine m ha hb f k
  have v := c.zf j
  have w := b.zf k
  have hG := c.generic_mem j
  have hg := v.intersection hG (c.ground j ha)
  have hh := v.intersection hG (c.ground j hb)
  rw [s.recover f k] at hg
  rw [merge_swap,s.swap.recover k f,merge_swap] at hh
  have right := extension_inside v (extension_inside v (c.ground j) hg) hh
  have sub : M ⊆ extension (extension M g) h := fun _ t => b.ground k (a.ground f t)
  have left := extension_inside w sub
    (merge_mem w (sub hm) (b.ground k (a.generic_mem f)) (b.generic_mem k))
  exact ZFSet.ext fun _ => ⟨fun z => left z,fun z => right z⟩

theorem factor (m : ModelsZF M) (hm : Q ∈ M) (ha : A ∈ M) (hb : B ∈ M)
    (gen : RevGen M Q G) :
    extension M G = extension (extension M (G ∩ A)) (G ∩ B) := by
  have e := s.merge_world m hm ha hb (s.first m hm gen) (s.second m hm ha hb gen)
  rwa [s.rejoin gen] at e

end Split
end
end UniversalDet.Foundations
