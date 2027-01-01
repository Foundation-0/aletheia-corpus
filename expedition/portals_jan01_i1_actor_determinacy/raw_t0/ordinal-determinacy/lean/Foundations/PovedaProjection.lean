import Foundations.PovedaMarked

/-! An exact lifting form of Poveda's projection lemma. Choose the
larger site after the smaller one and mark it with a countable set.
A stable hull over a lift in the auxiliary club preserves the trace. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

def Lifts (K U P Q : Z) :=
  ∀ a ∈ P, ∃ b ∈ Q, Restricts U a b ∧
    ∀ c ∈ Q, EndExtends K b c → ∃ d ∈ P, EndExtends K a d ∧ Restricts U d c

theorem Lifts.maps (h : Lifts K U P Q) (ha : a ∈ P) : a ∩ U ∈ Q := by
  obtain ⟨_,k,r,_⟩ := h a ha
  rwa [trace.unique r]

theorem Lifts.lift (h : Lifts K U P Q) (ha : a ∈ P) (hc : c ∈ Q)
    (e : EndExtends K (a ∩ U) c) : ∃ d ∈ P, EndExtends K a d ∧ d ∩ U = c := by
  obtain ⟨b,_,r,k⟩ := h a ha
  rw [trace.unique r] at e
  obtain ⟨d,l,t,u⟩ := k c hc e
  exact ⟨_,l,t,trace.unique u⟩

theorem projection (m : ModelsZFC M) (unb : UnboundedSupercompacts M)
    (sk : SupercompactIn M κ) (small : Site M κ U Q)
    (large : Levels M V) (uv : U ⊆ V) :
    ∃ P, Site M κ V P ∧ Lifts (rankIn M κ) U P Q := by
  obtain ⟨δ,l,sc⟩ := unb _ (m.1.rankOrdinal large.member)
  let K := rankIn M δ
  have vk : V ∈ K := rankIn_iff.mpr ⟨large.member,l⟩
  have sub : V ⊆ K := inside m.1 sc vk
  have uk : U ∈ K := Cross.subset_in vk small.levels.member uv
  have u : U ⊆ K := fun _ r => sub (uv r)
  obtain ⟨W,s,vw⟩ := stage_exists m unb (m.1.rank_mem sc.2.1.1)
    (Magidor.cut m.1 sc) large.member
  obtain ⟨J,hj,e,q⟩ := small.levels.fragments
  have jw := count_mono hj (show U ⊆ W from fun _ k => s.sub (u k))
  have z := ((s.prepare.and s (restricts s)).and s (s.contains jw)).and s
    ((s.maintain (s.sub uk) small.club).and s (s.maintain vw (samples_club m large)))
  obtain ⟨C,t,r⟩ := z
  obtain ⟨P,c,k,y,j⟩ := mark s unb vw large t.toClosedUnbounded
  refine ⟨P,⟨large,fun _ h => uv (small.sub h),c,fun _ h => (mem_sep.mp (k h)).2⟩,?_⟩
  intro a ha
  obtain ⟨b,hb,rfl⟩ := y _ ha
  obtain ⟨⟨⟨p,h⟩,o⟩,g,_⟩ := r _ hb
  refine ⟨_,g,by rw [← trace_trace (a := b) uv]; exact trace,?_⟩
  intro d hd w
  have hd' := small.club.domain hd
  have basic := small.basic _ hd
  have pair : prod d d ⊆ d := by
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hz
    exact basic.2.1 _ hx _ hy
  let B := hull M K W b d
  have v : b ⊆ B := by
    intro x hx
    obtain ⟨f,hf,a,l⟩ := p.2.1 _ hx
    exact mem_sep.mpr ⟨(countable_parts (t.domain hb)).2 hx,_,hf,a,_,basic.1,l _ s.small.empty⟩
  have z := t.stays _ hb _ (count_mono hd' u) pair v
  have eq : B ∩ U = d :=
    basic.trace s u hd' (t.domain hb) p (fun _ l => w.1 _ l) h o e q
  have i : b ∩ V ⊆ B ∩ V := fun _ l =>
    mem_inter.mpr ⟨v (mem_inter.mp l).1,(mem_inter.mp l).2⟩
  refine ⟨_,j _ ha _ (r _ z).2.2 i,⟨fun _ l => i l,?_⟩,?_⟩
  · intro X hx xk x hx' v
    have xu := small.sub (inside m.1 sk xk v)
    have xd : x ∈ d := eq ▸ mem_inter.mpr ⟨(mem_inter.mp hx').1,xu⟩
    have f := w.2 _ (mem_inter.mpr ⟨(mem_inter.mp hx).1,small.sub xk⟩) xk _ xd v
    exact mem_inter.mpr ⟨(mem_inter.mp f).1,uv xu⟩
  change Restricts U (B ∩ V) d
  rw [← eq,← trace_trace (a := B) uv]
  exact trace

end
end UniversalDet.Foundations.Poveda
