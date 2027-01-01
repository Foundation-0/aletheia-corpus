import SupportBase.Evaluation

namespace VerificationMaster.Support
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Foundations Foundations.Construct Literature Literature.Reduction
variable {W D H X I K L F U A B C i j x y z f g : Z} {α β : Ord}
set_option maxHeartbeats 1300000

namespace Names
open OrdinalDefinition
variable {R : Z → Prop} {a b c d n : Z} {N : ℕ}
variable {t u v w p q r s e h k l M G : Z} {ι : Type}

theorem Row.widen (p : Row D G e x) (s : G ⊆ F) : Row D F e x := by
  rcases p with k|⟨t,a,i,b,j,c,k,d,l,u,v,f,h,g,w,y,r,z,q,q₁,q₂,q₃,q₄,q₅⟩
  · exact .inl k
  exact .inr ⟨t,a,i,b,j,c,k,d,l,u,v,f,h,g,w,y,r,z,q,s q₁,s q₂,s q₃,s q₄,q₅⟩

theorem Safe.union (g : Safe D G) (f : Safe D F) : Safe D (G ∪ F) := by
  intro i hi x hx h
  rcases mem_union.mp h with h|h
  · exact (g i hi x hx h).widen fun _ z => mem_union.mpr (.inl z)
  exact (f i hi x hx h).widen fun _ z => mem_union.mpr (.inr z)

theorem Safe.extend (g : Safe D G) (m : ModelsZF D) (h : G ∈ D) (he : e ∈ D) (hx : x ∈ D)
    (r : Row D G e x) : Eval D e x := by
  refine ⟨_,m.adjoin (m.ordered he hx) h,?_,mem_insert _ _⟩
  intro i hi z hz t
  rcases mem_insert_iff.mp t with b|b
  · obtain ⟨rfl,rfl⟩ := pair_inj.mp b
    exact r.widen fun _ y => mem_insert_of_mem _ y
  exact (g _ hi _ hz b).widen fun _ y => mem_insert_of_mem _ y

def Enc (D H x : Z) := ∃ e ∈ H, Eval D e x

theorem Enc.mem (p : Enc D H x) (m : ModelsZF D) : x ∈ D :=
  let ⟨_,_,_,hg,_,v⟩ := p
  snd_in m.trans (m.trans _ hg v)

theorem Enc.input (m : ModelsZF D) (h : ModelsZF H) (s : H ⊆ D) (hx : x ∈ H) :
    Enc D H x := by
  have z := h.ordered (natZ_mem h 0) hx
  exact ⟨_,z,Safe.extend (fun _ _ _ _ v => (notMem_empty _ v).elim) m m.empty (s z) (s hx)
    (.inl ⟨_,natZ_mem m 0,Join.numeral_iff.mpr rfl,rfl⟩)⟩

theorem connect (m : ModelsZF D) (h : ModelsZF H) (s : H ⊆ D)
    (pa : Enc D H a) (pb : Enc D H b) (pc : Enc D H c) (pd : Enc D H d)
    (hx : x ∈ D) (r : rules D a b c d x) : Enc D H x := by
  obtain ⟨t,ht,u⟩ := active_any h r
  have ha := pa.mem m
  have hb := pb.mem m
  have hc := pc.mem m
  have hd := pd.mem m
  obtain ⟨i,hi,M,hm,g₁,q₁⟩ := pa
  obtain ⟨j,hj,N,hn,g₂,q₂⟩ := pb
  obtain ⟨k,hk,O,ho,g₃,q₃⟩ := pc
  obtain ⟨l,hl,P,hp,g₄,q₄⟩ := pd
  have p := h.ordered ht ht
  have q := h.ordered hi hj
  have z := h.ordered hk hl
  have v := h.ordered q z
  have e := h.ordered p v
  refine ⟨_,e,((g₁.union g₂).union (g₃.union g₄)).extend m
    (m.un (m.un hm hn) (m.un ho hp)) (s e) hx (.inr
    ⟨_,s ht,_,s hi,_,s hj,_,s hk,_,s hl,
      ⟨_,s p,_,s q,_,s z,_,s v,rfl,rfl,rfl,rfl,rfl⟩,
      _,ha,_,hb,_,hc,_,hd,?_,?_,?_,?_,u⟩)⟩
  all_goals simp only [mem_union]; first | exact .inl (.inl q₁) | exact .inl (.inr q₂) | exact .inr (.inl q₃) | exact .inr (.inr q₄)

structure Base (D H : Z) : Prop where
  m : ModelsZF D
  h : ModelsZF H
  sub : H ⊆ D
  ord : ∀ x ∈ D, x.IsOrdinal → x ∈ H

theorem Base.transfer (z : Base D H) (p : Generated D x) : Enc D H x := by
  have m := z.m
  have hx := p.mem m
  obtain ⟨G,_,good,i,hi,mem⟩ := p
  induction i using ZFSet.inductionOn generalizing x with
  | _ i ih =>
    have low (y) (hy : y ∈ D) (k : OrdinalDefinition.below G i y) : Enc D H y := by
      obtain ⟨j,hj,t⟩ := k
      exact ih j hj hy (m.trans _ hi hj) t
    rcases good _ hi _ hx mem with o|⟨a,ha,b,hb,c,hc,d,hd,u,v,w,p,r⟩
    · exact .input m z.h z.sub (z.ord _ hx (Listing.ordinal_iff.mp o))
    exact connect m z.h z.sub (low a ha u) (low b hb v) (low c hc w) (low d hd p) hx r

end Names
end
end VerificationMaster.Support
