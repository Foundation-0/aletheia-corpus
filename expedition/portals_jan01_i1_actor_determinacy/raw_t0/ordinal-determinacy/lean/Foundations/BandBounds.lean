import Foundations.BandIndex

/-! Collect witnesses to all power-set maps with parameters from
one prescribed set. Every sufficiently high ZF rank then computes
these maps correctly on those parameters. -/
namespace UniversalDet.Foundations.Band
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}

def Cert : Block.Predicate (Fin 1) (Fin 4) := fun M v u G =>
  ∃ X ∈ M, ∃ Y ∈ M,
    Poveda.PowerStep M (u 0) X ∧ Poveda.PowerStep M (u 2) Y ∧
    (∀ x ∈ u 0, pair x x ∈ G) ∧ pair (u 0) (u 2) ∈ G ∧ pair (u 1) (u 3) ∈ G ∧
    Simulation.Test M (v 0) G X Y

theorem cert_code : Block.Described Cert := by
  intro β f g y
  unfold Cert Poveda.PowerStep
  iterate 2 apply Expressible.bound
  iterate 5 apply Expressible.conj (by firstOrder)
  exact Simulation.test_code _ _ _ _

def Bounds (M E C : Z) := Block.Collects Cert M (fun _ => omegaZ) E C

theorem bounds (m : ModelsZF M) (e : E ∈ M) : ∃ C ∈ M, Bounds M E C :=
  Block.collection m e cert_code (fun _ => m.omega_mem)

theorem absolute (m : ModelsZF M) (d : ModelsZF (rankIn M η))
    (h : Bounds M E C) (e : E ∈ rankIn M η) (c : C ∈ rankIn M η)
    (i : I ∈ E) (a : A ∈ E) (k : K ∈ E) (b : B ∈ E) :
    Stretch.Maps M omegaZ I A K B ↔ Stretch.Maps (rankIn M η) omegaZ I A K B := by
  have l := d.trans _ e i
  have r := d.trans _ e k
  constructor
  · rintro ⟨v,s,t,_,x,_,y,_,g,u⟩
    obtain ⟨_,w,_,x',_,y',p,q,f,z,o,n⟩ := h ![I,A,K,B]
      (by intro j; fin_cases j; exact i; exact a; exact k; exact b) ⟨_,g,_,x,_,y,u⟩
    have g' : Simulation.Test M omegaZ _ _ _ := n
    rw [(Poveda.power_iff m x').mp p,(Poveda.power_iff m y').mp q] at g'
    exact maps_down d l r (d.trans _ c w) v (fun _ h => s _ h) (fun _ h => t _ h) f z o g'
  rintro ⟨u,s,t,_,x,_,y,_,g,p,q,f,z,o,n⟩
  have l' := ((Poveda.power_iff d x).mp p).trans (Simulation.power_eq l)
  have r' := ((Poveda.power_iff d y).mp q).trans (Simulation.power_eq r)
  exact ⟨u,s,t,_,Preserve.low x,_,Preserve.low y,_,Preserve.low g,
    (Poveda.power_iff m (Preserve.low x)).mpr l',(Poveda.power_iff m (Preserve.low y)).mpr r',
    f,z,o,(test_iff d g x y).mp n⟩

end
end UniversalDet.Foundations.Band
