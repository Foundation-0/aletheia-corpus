import Literature.SeedOrder
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Fusion
open Pullback
variable {S T E R' U' V' O : Z}
open Pullback.CutTree
namespace Narrow


theorem bound_exists (m : ModelsZF D) (dc : DC D) (i : I ∈ D) (f : F ∈ D) :
    ∃ X, Bound D I X ∧ F ∈ X := by
  have c := cantor_mem m
  have a := m.power _ i
  have p := (Prepare.both m dc (Prepare.bound m i)
      (Prepare.both m dc (Prepare.bound m m.omega_mem)
      (Prepare.both m dc (Prepare.bound m c)
      (Prepare.both m dc (Prepare.bound m a)
      (Prepare.both m dc (Prepare.bound m (countable_in m a))
      (Prepare.both m dc (Prepare.bound m (m.power _ (m.product m.omega_mem a)))
      (Prepare.both m dc (Prepare.bound m (maps_old m m.omega_mem c))
      (Prepare.both m dc (Prepare.bound m (m.power _ a))
      (Prepare.both m dc (Prepare.bound m (m.power _ (m.product c c)))
      (Prepare.both m dc (Prepare.bound m (m.power _ (m.product c i)))
      (Prepare.bound m f)))))))))))
  obtain ⟨X,x,t,_,K,k,w⟩ := Prepare.realize m i p
  obtain ⟨H,h,z,u⟩ := Language.countable_elementary m dc x (empty_small m) k
  obtain ⟨d,r,b,j,l,q,v,y,e,a',s⟩ := w _ h z (u.hull t).closed
  exact ⟨_,⟨x,t,d,r,b,j,l,q,v,y,e,a'⟩,s⟩

theorem data_early (m : ModelsZF D) (dc : DC D) (i : I ∈ D)
    (g : G ∈ D) (f : F ∈ D) (idx : Index (measures D I) G F)
    (b : Bound D I X) (a : F ∈ X) : Prepare D (fun _ H => Data D I G F X H) := by
  have c := cantor_mem m
  have l := measures_internal m i
  have p := (Prepare.both m dc (Prepare.named m b.old)
      (Prepare.both m dc (Prepare.named m (m.power _ (m.product c b.old)))
      (Prepare.both m dc (Prepare.named m (maps_old m c b.old))
      (Prepare.both m dc (Prepare.named m (countable_in m (m.power _ i)))
      (Prepare.both m dc (Prepare.named m f)
      (Prepare.both m dc (Prepare.named m g)
      (Prepare.both m dc (Prepare.named m (m.power _ (m.product i l)))
      (Prepare.both m dc (Prepare.named m (maps_old m i g))
      (Prepare.named m (maps_old m c g))))))))))
  apply p.refine_of
  rintro _ _ _ _ _ _ ⟨x,e,r,z,k,u,w,v,y⟩
  exact ⟨⟨⟨b.trans,x,e,r⟩,b,z⟩,idx,k,a,u,w,v,y⟩

end Narrow

end Fusion

end
end UniversalDet.Literature
