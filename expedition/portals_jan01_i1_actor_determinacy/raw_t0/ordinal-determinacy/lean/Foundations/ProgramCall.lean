import Foundations.ProgramDemand

/-! Two fixed internal tables return a target and its shift graph
for every supported request. Neither output depends on future play. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}

def request : Batch (Fin 5) 1 :=
  fun W v r => Witness W (v 0) (v 1) (v 2) (v 3) (v 4) (r 0)

theorem request_code : Block.Code request := fun f g =>
  witness_code (f 0) (f 1) (f 2) (f 3) (f 4) (g 0)

structure Result (M P Q R I A J B D S : Z) : Prop where
  world : World M P D
  action : ∃ k, S = graphOn Q k ∧ Band.Move M Q R D I J k ∧ k A = B

def Runs (M P : Z) (q k i a j b d g : Op M P) :=
  ∀ x ∈ P, ∀ R, Demand M P (q x) R (k x) (i x) (a x) (j x) (b x) →
    Result M P (q x) R (i x) (a x) (j x) (b x) (d x) (g x)

theorem call (d : Base M P) (q k i a j b : Op M P) :
    ∃ y g, Runs M P q k i a j b y g := by
  obtain ⟨r,h⟩ := ask d k ![d.lit d.inner.1.omega_mem,i,a,j,b] request_code
  obtain ⟨u,f⟩ := batch d ![d.lit d.inner.1.omega_mem,q,i,j,r 0] checks_code
  refine ⟨u 0,u 1,?_⟩
  intro x t R l
  have m := l.deep.model.1
  obtain ⟨F,s,w⟩ := witness m l.action
  obtain ⟨v,z⟩ := h x t m.trans (by
    intro n; fin_cases n; exact m.omega_mem; exact l.small; exact l.left
    exact l.target; exact l.right) ⟨fun _ => F,fun _ => s,w⟩
  obtain ⟨D,o,G,p,c⟩ := l.compute (v 0) z
  have y := f _ t ⟨![D,G],by intro n; fin_cases n; exact o; exact p,c⟩
  obtain ⟨e,g⟩ := l.valid (v 0) z ((u 0).maps _ t) y
  exact ⟨e,g⟩

end
end UniversalDet.Foundations.Program
