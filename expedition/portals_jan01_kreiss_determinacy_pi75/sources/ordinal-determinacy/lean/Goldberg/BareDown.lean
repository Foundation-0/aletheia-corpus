import Goldberg.BookDown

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
variable {E : Z → Z → Z → Prop} {φ : Form (Fin 2)} {dd : Dictionary}
open Foundations Construct
variable {α β : Type} {d' : α → Z} {T' : Z}

def depthAt : ℕ → Z → Z → Prop
  | 0, a, x => x = a
  | n+1, a, x => ∃ y ∈ a, depthAt n y x

theorem depth_step {n : ℕ} (h : depthAt n a x) (k : y ∈ x) : depthAt (n+1) a y := by
  induction n generalizing a with
  | zero =>
    change x = a at h
    subst x
    exact ⟨_,k,rfl⟩
  | succ n ih =>
    obtain ⟨_,j,t⟩ := h
    exact ⟨_,j,ih t⟩

theorem depth_code (n : ℕ) (i j : α) :
    Expressible (fun _ v => depthAt n (v i) (v j)) := by
  induction n generalizing α with
  | zero => exact Expressible.eq j i
  | succ n ih =>
    rw [show depthAt (n+1) = fun a x => ∃ y ∈ a, depthAt n y x from rfl]
    apply Expressible.bounded
    exact ih none (some j)

theorem depth_in {n : ℕ} (h : depthAt n a x) (r : M.IsTransitive) (t : a ∈ M) : x ∈ M := by
  induction n generalizing a with
  | zero => exact (show x = a from h).symm ▸ t
  | succ n ih =>
    obtain ⟨_,i,j⟩ := h
    exact ih j (r _ t i)

theorem Bare.depth (b : Bare M I H) (r : M.IsTransitive) (i : I ∈ M)
    (k : H ∈ M) (t : x ∈ M) : ∃ n, depthAt n I x ∨ depthAt n H x := by
  let A := M.sep fun y => ∃ n, depthAt n I y ∨ depthAt n H y
  have u : A.IsTransitive := by
    intro a h y z
    obtain ⟨e,n,l⟩ := mem_sep.mp h
    exact mem_sep.mpr ⟨r _ e z,n+1,l.imp (depth_step · z) (depth_step · z)⟩
  have v : I ∈ A := mem_sep.mpr ⟨i,0,.inl rfl⟩
  have w : H ∈ A := mem_sep.mpr ⟨k,0,.inr rfl⟩
  exact (mem_sep.mp (b A u v w t)).2

theorem Passage.bare_down (ps : Passage M N f) (i : I ∈ M) (h : H ∈ M)
    (b : Bare N (f I) (f H)) : Bare M I H := by
  intro A r j k x t
  obtain ⟨n,l⟩ := b.depth ps.target (ps.elem.maps i) (ps.elem.maps h) (ps.elem.maps t)
  have q {a} (e : a ∈ M) : depthAt n (f a) (f x) → depthAt n a x :=
    (ps.transfer (d' := ![a,x]) (depth_code n 0 1)
      (by intro s; fin_cases s; exact e; exact t)).mpr
  exact l.elim (fun v => depth_in (q i v) r j) (fun v => depth_in (q h v) r k)

end
end VerificationMaster.Goldberg
