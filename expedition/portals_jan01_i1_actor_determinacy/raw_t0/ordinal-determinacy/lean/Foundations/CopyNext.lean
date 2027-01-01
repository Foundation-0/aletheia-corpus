import Foundations.CopyRebuild

/-! One descending step. The embedding of the next small initial
segment lands in a transitive ZFC model belonging to the preceding
host. It agrees with the previous map on the whole support. -/
namespace UniversalDet.Foundations.Copy
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
open Limit.Packing

structure Replica (M Q P : Z) (σ : Z → Z) : Prop where
  target : P ∈ M
  model : ModelsZFC P
  closed : Lift.Closed M P
  graph : graphOn Q σ ∈ M
  elem : Elementary (fun _ => False) Q P σ

theorem Shift.next (h : Shift Q R D I J j) (m : ModelsZFC M)
    (x : Q ∈ M) (t : D ∈ M) (g : graphOn Q j ∈ M)
    (u : Replica M Q P σ) (v : Replica M R S τ)
    (p : ambient P (τ I) = ambient S (τ I)) (e : ∀ A ∈ ambient Q I, σ A = τ A)
    (a : A ∈ D) (z : ModelsZFC A) (y : Lift.Closed D A) (b : J ∈ A)
    (l : Lists M omegaZ A) :
    ∃ X ∈ S, ∃ ρ, Replica M A X ρ ∧ ρ J = τ J ∧ ∀ i ∈ J, ρ i = τ i := by
  have w : Compatible Q R P S I σ τ := ⟨u.elem,v.elem,p,e⟩
  obtain ⟨Y,q,d,c,s,π,i,f,eq,k⟩ := h.rebuild w m u.model v.model x t g u.target v.target
    u.graph v.graph u.closed v.closed
  have r := (rich v.elem h.host.1 v.model.1.trans h.hi).mp h.cod
  have j' := v.elem.maps h.hi
  have jt := (f.mem h.bound a).mp b
  rw [eq] at jt
  have cj : Lift.Closed Y (τ J) := by
    intro F o p
    have g : seqZ F ⊆ τ J := by
      intro a u
      obtain ⟨n,rfl⟩ := mem_range.mp u
      exact r.level.2.2 _ (r.level.trans _ r.level.1 (natZ_in_omega n)) _ (p n)
    exact r.closed _ (mem_inter.mp (s (small_mem o g))).2 p
  have am := m.1.trans _ t a
  have sub : A ⊆ D := fun _ o => h.target.1.trans _ a o
  obtain ⟨X,x,b',z',y',_,ρ,g',e',p'⟩ := Hull.shrink m.1 d v.model q c am ⟨_,b⟩ l
    (f.maps a) (up_inner f h.target.1.trans d.1.trans a z)
    ((closed f h.target.1 d.1.trans a).mp y) jt j' r.level cj s
    (m.1.restrictGraph i am sub) (restriction f h.target.1.trans d.1.trans a)
  refine ⟨_,x,_,⟨b',z',y',g',e'⟩,(p' _ b (.inr eq)).trans eq,?_⟩
  intro i u
  have o := (f.mem (h.target.1.trans _ h.bound u) h.bound).mp u
  rw [eq] at o
  exact (p' _ (z.1.trans _ b u) (.inl o)).trans (k _ u)

end
end UniversalDet.Foundations.Copy
