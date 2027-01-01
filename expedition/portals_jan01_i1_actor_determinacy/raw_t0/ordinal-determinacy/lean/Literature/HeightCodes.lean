import Literature.Height
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Heights
variable {h l n p q r u v c d e T : Z}


theorem top (p : Presents D x a F) (t : b ∈ a) : Node D x (ev F b) :=
  p.have t t (.inr rfl)

theorem descend (p : Presents D x a F) (o : a.IsOrdinal) (t : b ∈ a) (e : c ∈ b) :
    Child D x (ev F b) (ev F c) := by
  have q := o.mem_trans e t
  exact ⟨top p q, fun h => mem_irrefl b (by rwa [p.1.2 _ q _ t h] at e), p.have q t (.inl e)⟩

theorem lower_bound (p : Presents D x a F) (o : a.IsOrdinal) (l : z.IsOrdinal)
    {f : Z → Z} (r : Ranks D x z f) : a ⊆ z := by
  have h (b) (t : b ∈ a) : b ⊆ f (ev F b) := by
    induction b using ZFSet.mem_wf.induction with
    | h b ih =>
      intro c e
      have q := o.mem_trans e t
      have g := r _ (p.1.1 _ t) (top p t)
      exact (o.mem q).mem_of_subset_of_mem (l.mem g.1) (ih _ e q)
        (g.2 _ (p.1.1 _ q) (descend p o t e))
  exact fun _ t => (o.mem t).mem_of_subset_of_mem l (h _ t) (r _ (p.1.1 _ t) (top p t)).1

theorem exact_code (m : ModelsZF D) (k : OmegaOne D K) (t : a ∈ K)
    (p : Codes D x a) : height D K x = a := by
  obtain ⟨o,F,hf,p⟩ := p
  let f := fun i => ⋃₀ (a.sep fun j => ev F j = i)
  have old := m.trans _ k.old t
  have r (b) (s : b ∈ a) : f (ev F b) = b := by
    apply singleton_union s
    exact fun _ g => ⟨p.1.2 _ g _ s,fun h => congrArg _ h⟩
  have q : height D K x ⊆ a := by
    refine below m k.ord t (f := f) (by unfold f; model) ?_
    intro i l g
    obtain ⟨b,s,_,_,rfl,_⟩ := (p.2 _ l _ l).mp g
    rw [r b s]
    refine ⟨s,?_⟩
    intro u e v
    obtain ⟨c,w,d,b',rfl,y,z⟩ := (p.2 _ e _ l).mp v.2.2
    obtain rfl := p.1.2 _ b' _ s y
    rw [r c w]
    exact z.resolve_right fun j => v.2.1 (congrArg _ j)
  obtain ⟨G,_,u⟩ := bound k.ord ((height_ord k.ord).mem_of_subset_of_mem k.ord q t)
  exact ZFSet.ext fun _ => ⟨fun b => q b,fun b => lower_bound p o (height_ord k.ord) u b⟩

theorem onto (m : ModelsZF D) (k : OmegaOne D K) :
    K ⊆ im (Cantor D) (height D K) := by
  intro i t
  obtain ⟨_,h,p⟩ := has_code m (k.ord.mem t) (k.small _ t)
  exact im_iff.mpr ⟨_,h,exact_code m k t p⟩

end Heights
end
end UniversalDet.Literature
