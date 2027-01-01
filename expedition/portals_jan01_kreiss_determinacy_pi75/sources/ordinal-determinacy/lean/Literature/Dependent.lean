import Literature.Choices
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace ComparisonStep
open Propagation
variable {S T E R' U' V' : Z}


theorem dependent (w : ModelsZFC W) (lr : IsLR W D) (idx : Pullback.Indexed D) : DC D := by
  intro S s R r t a
  have m := lr.1.1
  have sub := lr.1.2.1
  have n := w.1
  have val' := m.trans _ s a.property
  obtain ⟨A,k,B,b,p⟩ := real_options m idx s r t
  have v := sub k
  have z := sub b
  have d := im_mem n (sub s) (f := ev A) (by model)
  have all (Y) (h : Y ∈ im S (ev A)) : Y.Nonempty := by
    obtain ⟨_,x,rfl⟩ := im_iff.mp h
    exact (p _ x).1
  obtain ⟨F,f,u,l⟩ := w.2 _ d all
  let move := fun x => ev F (ev A x)
  have q (x) (h : x ∈ S) : move x ∈ ev A x :=
    l _ (im_iff.mpr ⟨_,h,rfl⟩) _ (entry u (im_iff.mpr ⟨_,h,rfl⟩))
  have rig (x) (h : x ∈ S) := (p _ h).2 _ (q _ h)
  have q' : Fn W move := by unfold move; model
  have right' : Fn W right := by unfold right; model
  obtain ⟨g,⟨j,hj,y⟩,init,step⟩ := recurse n (sub val')
    (g := fun _ x => ev B (pair x (move x))) (by model)
  have valid (i : ℕ) : g i ∈ S := by
    induction i with
    | zero => rw [init]; exact a.property
    | succ i ih => rw [step]; exact (rig _ ih).2.1
  let G := graphOn omegaZ fun i => move (j i)
  have old : G ∈ W := graph_mem n n.omega_mem (by model)
  have fn : IsFunc omegaZ (Cantor D) G := by
    apply graph_fn
    intro i hi
    obtain ⟨i,rfl⟩ := omegaZ_cases hi
    rw [y]
    exact (rig _ (valid i)).1
  have graph := Reduction.list_real w lr.1
    (image_fn m (cantor_mem m) (f := fun x => x) (by model) (fun _ e => e) (fun _ e => ⟨_,e,rfl⟩))
    old fn
  have left' : Fn D left := by unfold left; model
  have rgt : Fn D right := by unfold right; model
  obtain ⟨h,ch,start,next⟩ := recurse m val'
    (g := fun i x => ev B (pair x (ev G i))) (by model)
  have eq : g = h := by
    funext i
    induction i with
    | zero => rw [init,start]
    | succ i ih =>
      rw [step,next]
      unfold G
      rw [ev_graph (natZ_in_omega i),y,ih]
  refine ⟨fun i => ⟨_,valid i⟩,paths m g (eq.symm ▸ ch),Subtype.ext init,?_⟩
  intro i
  change pair (g i) (g (i+1)) ∈ R
  rw [step]
  exact (rig _ (valid i)).2.2

end ComparisonStep

end
end UniversalDet.Literature
