import Foundations.CopyLine

/-! Continuous descent is impossible on a countable system. Induct
on actual set membership of the current copy. This does not require
the sequence of copies to have been constructed in a given model. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
open Limit.Packing
variable {W' L' P' : ℕ → Z} {f : ℕ → Z → Z} {m' : ℕ}

namespace Line
variable (d : Line M W' L')
include d

theorem advance (m : ModelsZFC M) (b : History M W' L' P' f n) :
    ∃ X ∈ P' n, ∃ ρ, Replica M (W' (n+1)) X ρ ∧ Agrees (L' n) (f n) ρ := by
  rcases d.step n with p|⟨i,l,I,k,_,t,j,g,h,a,y,v⟩
  · exact lift_padding m.1 (d.model n).1 (b.maps _ le_rfl) (d.model _) p
  obtain ⟨s,e⟩ := d.compatible b l h.lo k
  obtain ⟨_,o,_,r,c,u⟩ := h.next m (d.inside i) t g (b.maps _ l) (b.maps _ le_rfl)
    s e a (d.model _) y v (d.small _)
  exact ⟨_,o,_,r,c.symm,fun _ i => (u _ i).symm⟩

theorem extend (b : History M W' L' P' f n) (x : X ∈ P' n)
    (r : Replica M (W' (n+1)) X ρ) (a : Agrees (L' n) (f n) ρ) :
    History M W' L' (Function.update P' (n+1) X) (Function.update f (n+1) ρ) (n+1) := by
  constructor
  · intro i l
    rcases l.eq_or_lt with rfl|t
    · simpa using r
    rw [Function.update_of_ne t.ne,Function.update_of_ne t.ne]
    exact b.maps _ (Nat.le_of_lt_succ t)
  · intro i k l p
    rw [Function.update_of_ne (l.trans_le p).ne]
    rcases p.eq_or_lt with rfl|t
    · rw [Function.update_self]
      rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|v
      · exact x
      exact (b.maps i v.le).model.1.trans _ (b.lower _ _ v le_rfl) x
    rw [Function.update_of_ne t.ne]
    exact b.lower _ _ l (Nat.le_of_lt_succ t)
  intro i k l p
  rw [Function.update_of_ne (l.trans_le p).ne]
  rcases p.eq_or_lt with rfl|t
  · rw [Function.update_self]
    rcases (Nat.le_of_lt_succ l).eq_or_lt with rfl|v
    · exact a
    have u := b.agree _ _ v le_rfl
    have w := d.rises _ _ v
    exact ⟨u.1.trans (a.2 _ w),fun _ i =>
      (u.2 _ i).trans (a.2 _ ((d.rich n).level.trans _ w i))⟩
  rw [Function.update_of_ne t.ne]
  exact b.agree _ _ l (Nat.le_of_lt_succ t)

theorem impossible (m : ModelsZFC M) (r : Replica M (W' 0) P σ) : False := by
  have t (X : Z) (n : ℕ) (P' : ℕ → Z) (f : ℕ → Z → Z)
      (b : History M W' L' P' f n) (e : P' n = X) : False := by
    induction X using ZFSet.inductionOn generalizing n P' f with
    | _ x ih =>
      obtain ⟨Y,h,ρ,u,a⟩ := d.advance m b
      exact ih Y (e ▸ h) _ _ _ (d.extend b h u a) (Function.update_self _ _ _)
  apply t P 0 (fun _ => P) (fun _ => σ) _ rfl
  exact ⟨fun i l => by obtain rfl := Nat.eq_zero_of_le_zero l; exact r,
    fun _ _ a b => by omega,fun _ _ a b => by omega⟩

end Line
end
end UniversalDet.Foundations.Copy
