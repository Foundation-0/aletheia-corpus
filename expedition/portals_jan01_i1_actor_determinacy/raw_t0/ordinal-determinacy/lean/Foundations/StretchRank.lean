import Foundations.StretchAbsolute

/-! Reflecting a prescribed parameter yields an embedding from
the power set of a smaller rank into the power set of the given one. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}

theorem power (m : ModelsZF (rankIn M η)) (i : I ∈ rankIn M η) :
    ambient M I ∈ rankIn M η := by
  unfold ambient
  rw [← Simulation.power_eq i]
  exact m.power _ i

theorem maps_up (t : ModelsZF (rankIn M η)) (v : ModelsZF (rankIn M ζ))
    (le : η ≤ ζ) (i : I ∈ rankIn M η) (k : K ∈ rankIn M η)
    (h : Maps (rankIn M η) omegaZ I A K B) :
    Maps (rankIn M ζ) omegaZ I A K B := by
  obtain ⟨r,s,u,_,hx,_,hy,G,hg,x,y,c,f,d,e⟩ := h
  have inc := Magidor.rise (M := M) le
  have a := ((Poveda.power_iff t hx).mp x).trans (Simulation.power_eq i)
  have b := ((Poveda.power_iff t hy).mp y).trans (Simulation.power_eq k)
  exact ⟨r,s,u,_,inc hx,_,inc hy,_,inc hg,(Poveda.power_iff v (inc hx)).mpr
    (a.trans (Simulation.power_eq (inc i)).symm),(Poveda.power_iff v (inc hy)).mpr
    (b.trans (Simulation.power_eq (inc k)).symm),c,f,d,
    (test_iff v (inc hg) (inc hx) (inc hy)).mpr ((test_iff t hg hx hy).mp e)⟩

theorem maps_down (t : ModelsZF (rankIn M η))
    (i : I ∈ rankIn M η) (k : K ∈ rankIn M η) (g : G ∈ rankIn M η)
    (l : I ∈ K) (s : A ⊆ I) (r : B ⊆ K)
    (c : ∀ x ∈ I, pair x x ∈ G) (f : pair I K ∈ G) (d : pair A B ∈ G)
    (e : Simulation.Test M omegaZ G (ambient M I) (ambient M K)) :
    Maps (rankIn M η) omegaZ I A K B := by
  have hx := power t i
  have hy := power t k
  exact ⟨l,fun _ q => s q,fun _ q => r q,_,hx,_,hy,_,g,(Poveda.power_iff t hx).mpr
    (Simulation.power_eq i).symm,(Poveda.power_iff t hy).mpr (Simulation.power_eq k).symm,c,f,d,
    (test_iff t g hx hy).mpr e⟩

structure View (M : Z) (δ α η ζ : Ord) (j : Z → Z) : Prop where
  model : ModelsZF M
  src : ModelsZF (rankIn M η)
  dst : ModelsZF (rankIn M ζ)
  small : η < δ
  high : δ < ζ
  low : α < η
  graph : graphOn (rankIn M η) j ∈ M
  elem : Elementary (fun _ => False) (rankIn M η) (rankIn M ζ) j
  fixed : ∀ x ∈ rankIn M α, j x = x
  image : j (rankIn M α) = rankIn M δ
  omega : j omegaZ = omegaZ
  nat : ∀ x ∈ omegaZ, j x = x
  member : rankIn M α ∈ rankIn M η

theorem view (m : ModelsZF M) (unb : UnboundedSupercompacts M) (sc : SupercompactIn M δ)
    (lt : β < δ) (b : B ∈ M) :
    ∃ α > β, ∃ η ζ j, View M δ α η ζ j ∧ ∃ A ∈ rankIn M η, j A = B := by
  obtain ⟨η,ed,α,ae,l,ζ,dz,_,v,w,j,g,e,h,r,z,hz,o⟩ :=
    ranks m sc unb (max_lt lt sc.1) b
  have fix := fixes v w e ae h
  have t := Preserve.ranked (m.trans _ sc.2.1.1
    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (ae.trans ed))) ae
  have i := v.rank_mem t
  have q := map_rankIn e v w.trans t
  rw [r,Ordinal.rank_toZFSet,Preserve.nested ae.le,Preserve.nested dz.le] at q
  rw [Preserve.nested ae.le] at i
  have om : omegaZ.rank < α := (Ordinal.rank_toZFSet _).trans_lt (max_lt_iff.mp l).2
  exact ⟨_,(max_lt_iff.mp l).1,_,_,_,⟨m,v,w,ed,dz,ae,g,e,
    fun _ k => fix _ (Preserve.low k) (rankIn_iff.mp k).2,q,fix _ m.omega_mem om,
    fun _ k => fix _ (m.trans _ m.omega_mem k) ((rank_lt_of_mem k).trans om),i⟩,_,hz,o⟩

end
end UniversalDet.Foundations.Stretch
