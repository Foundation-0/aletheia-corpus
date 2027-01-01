import Goldberg.Certified

namespace VerificationMaster.Goldberg
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
open Literature Classical
variable {W D K L I J X Y A B C F G H R S T P Q U V Z' a b c d e x y z u v w i j k p q r s t : Z}
set_option maxHeartbeats 1100000

open SuslinSelect Literature.Game
variable {p₀ q₀ : Z → Prop} {p₂ q₂ : Z → Z → Prop} {f g : Z → Z}
variable {A₀ B₀ : Z → Prop}
variable {h k : Z → Z}
variable {M N O : Z}
variable {r' s' t' u' : Z → Z}

def board (D L : Z) := prod (Cantor D) (sequences D L)

def MovesOn (D L : Z) (p : Z → Prop) (B : Z) :=
  B ∈ powers D (board D L) ∧
  ∀ a ∈ B, ∀ z ∈ Cantor D, ∃ b ∈ B, ∃ q ∈ Cantor D,
    p (tape D (left a) z (left b) q) ∧ flags D q (right a) (right b)

def CanPlay (D L : Z) (p : Z → Prop) (x : Z) :=
  ∃ B, MovesOn D L p B ∧ ∃ a ∈ B, left a = x

def pulled (D L B : Z) := (sequences D L).sep fun a => erase D a ∈ B

theorem pulled_old (d : Bound D L) (b : B ∈ D) : pulled D L B ∈ D := by
  have m := d.zf
  have v := erase_fn m
  apply Rel.sep m (sequences_in m d.label)
  generalize erase D = r at v ⊢
  repeat' first | apply v.use | modelStep

theorem pulled_onto (d : Bound D L) (v : B ⊆ board D L) (a' : a ∈ B) :
    ∃ x ∈ pulled D L B, erase D x = a := by
  obtain ⟨x,t,s,j,rfl⟩ := mem_prod.mp (v a')
  obtain ⟨_,c⟩ := d.empty
  obtain ⟨y,r,w,l,_⟩ := pack_edge d t j (empty_real d.zf) c
  have e : erase D y = pair x s := by rw [erase,w,l]
  exact ⟨_,mem_sep.mpr ⟨r,by rwa [e]⟩,e⟩

theorem erase_mem (d : Bound D L) (h : x ∈ sequences D L) : erase D x ∈ board D L :=
  pair_mem_prod.mpr ⟨(front_scan d).2.1 _ h,d.one (d.two h)⟩

theorem pulls (d : Bound D L)
    (e : ∀ x ∈ Cantor D, p₀ x ↔ ∃ t ∈ sequences D L, SuslinSelect.At T x ∅ t)
    (h : MovesOn D L p₀ B) : Postfixed D (stamped D L T) (pulled D L B) := by
  have m := d.zf
  intro x i z j
  obtain ⟨a,b⟩ := mem_sep.mp i
  obtain ⟨v,l,q,r,k,g⟩ := h.2 _ b _ j
  obtain ⟨y,c,s,t,rfl⟩ := mem_prod.mp ((mem_powers.mp h.1).2 l)
  simp only [erase,left_pair,right_pair] at k g
  obtain ⟨u,w,f⟩ := (e _ (tape_real m ((front_scan d).2.1 _ a) j c r)).mp k
  obtain ⟨y',h',b',t',r',u'⟩ := pack_edge d c t r w
  refine ⟨_,mem_sep.mpr ⟨h',?_⟩,(stamped_iff a j h').mpr ?_⟩
  · rw [erase,b',t']; exact l
  rw [checkedEdge,b',t',r',u']
  exact ⟨g,f⟩

end
end VerificationMaster.Goldberg
