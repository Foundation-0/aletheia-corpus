import Foundations.TowerMany

/-! Repeated capture. The new sample belongs to the very same club
of starting positions, so any further request can be met. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

theorem EndExtends.trans (h : EndExtends K a b) (k : EndExtends K b c) :
    EndExtends K a c := by
  refine ⟨fun _ t => k.1 _ (h.1 _ t),?_⟩
  intro X hx l x t u
  exact h.2 _ hx l _ (k.2 _ (h.1 _ hx) l _ t u) u

theorem EndExtends.agree (h : EndExtends K a b) (hx : X ∈ a) (l : X ∈ K) :
    b ∩ X = a ∩ X := by
  ext z
  simp only [mem_inter]
  exact ⟨fun k => ⟨h.2 _ hx l _ k.1 k.2,k.2⟩,fun k => ⟨h.1 _ k.1,k.2⟩⟩

theorem captures_iff (m : ModelsZF M) (hp : pair X A ∈ space M κ) :
    Captures M a (pair X A) ↔ pair X A ∈ a ∧ a ∩ X ∈ A := by
  obtain ⟨hx,p⟩ := positive_of_pair m hp
  constructor
  · rintro ⟨r,_,_,_,_,e,b,hb,l⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact ⟨r,by rwa [trace.unique l]⟩
  exact fun ⟨r,k⟩ => ⟨r,_,low hx,_,p.member,rfl,_,k,trace⟩

theorem captures_transfer (m : ModelsZF M) (sk : SupercompactIn M κ) (hp : p ∈ space M κ)
    (e : a ∩ rankIn M κ = b ∩ rankIn M κ) : Captures M a p ↔ Captures M b p := by
  have pk := (mem_sep.mp hp).1
  obtain ⟨X,hx,A,rfl,_⟩ := unpack m hp
  have l := inside m sk hx
  have eq := congrArg (fun x => x ∩ X) e
  simp only [trace_trace l] at eq
  rw [captures_iff m hp,captures_iff m hp,eq]
  have r : pair X A ∈ a ∩ rankIn M κ ↔ pair X A ∈ b ∩ rankIn M κ := by rw [e]
  simp only [mem_inter,pk,and_true] at r
  rw [r]

theorem repeat_capture {P : Z → Prop} (s : Stage M (rankIn M κ) W)
    (sk : SupercompactIn M κ) (unb : UnboundedSupercompacts M)
    (hl : L ∈ CountableIn M I) (d : ∀ D ∈ L, D ⊆ space M κ ∧ DenseSet M κ D) :
    Sustains M (rankIn M κ) W P →
    ∃ C, ClosedUnbounded M W C ∧ ∀ a ∈ C, P a ∧ Supports (rankIn M κ) a ∧
      ∀ D ∈ L, Good M (rankIn M κ) D C a := by
  intro extra
  let K := rankIn M κ
  let U := ambient M K
  have m := s.model
  have u := s.old s.level
  have k := s.old s.cut
  have sub := lower m.1 k s.small.trans
  obtain ⟨T,t,v⟩ := ready_club m k s.small u sub
  obtain ⟨B,hb,q⟩ := many m sk unb u sub hl (fun _ r => (d _ r).2) t
  obtain ⟨C,c,l⟩ := ((s.prepare.and s s.supports).and s (s.maintain s.level hb)).and s extra
  refine ⟨_,c.toClosedUnbounded,?_⟩
  intro a ha
  obtain ⟨⟨⟨f,g⟩,z⟩,pa⟩ := l _ ha
  refine ⟨pa,g,?_⟩
  intro D hd
  obtain ⟨b,h,e,p,hp,r⟩ := q _ z _ hd
  have j := trace_count m.1 (t.domain h) k
  have y := v _ h
  obtain ⟨i,x⟩ := exact_hull s (c.domain ha) f y
    (fun _ ax xu => e.1 _ (mem_inter.mpr ⟨ax,xu⟩))
  have w := c.stays _ ha _ j y.2.1 i
  refine ⟨_,w,⟨fun _ a => i a,?_⟩,_,hp,(captures_transfer m.1 sk ((d _ hd).1 hp) x).mpr r⟩
  intro X hx xk t' ht tx
  have tk := s.small.trans _ xk tx
  have tb := (mem_inter.mp (x ▸ mem_inter.mpr ⟨ht,tk⟩ : t' ∈ b ∩ K)).1
  exact (mem_inter.mp (e.2 _ (mem_inter.mpr ⟨hx,sub xk⟩) xk _ tb tx)).1

end
end UniversalDet.Foundations.Tower
