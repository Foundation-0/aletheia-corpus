import Foundations.ProgramCall
import Foundations.Controller

/-! Totalize outputs away from reachable states and package two internal
tables as a strategy. An internal play leaves an internal path of states. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}

theorem Base.mix (d : Base M P) (l r : Op M P) :
    graphOn P (l.run ∘ r.run) ∈ M := by
  have e : graphOn P (l.run ∘ r.run) = Iteration.compose P P P
      (graphOn P r.run) (graphOn P l.run) := by
    ext z
    constructor
    · intro i
      obtain ⟨x,k,rfl⟩ := mem_graphOn.mp i
      have y := r.maps _ k
      exact Iteration.pair_mem_compose.mpr ⟨k,l.maps _ y,_,y,
        pair_graphOn.mpr ⟨k,rfl⟩,pair_graphOn.mpr ⟨y,rfl⟩⟩
    intro i
    obtain ⟨x,k,t,_,rfl,w,_,u,v⟩ := mem_pairSep.mp i
    obtain rfl := (pair_graphOn.mp u).2
    exact pair_graphOn.mpr ⟨k,(pair_graphOn.mp v).2⟩
  rw [e]
  exact d.outer.1.compose_mem d.domain d.domain d.domain r.graph l.graph

def Base.after (d : Base M P) (l r : Op M P) : Op M P where
  run := l.run ∘ r.run
  maps := fun _ k => l.maps _ (r.maps _ k)
  graph := d.mix l r

def protect : Copy.One (Fin 2) :=
  fun _ v y => y ∈ v 0 ∧ (v 1 ∈ v 0 → y = v 1)

theorem protect_code : Copy.Coded protect := by intro β f z; unfold protect; firstOrder

theorem output (d : Base M P) (h : X ∈ P) (e : Letter X) (o : Op M P) :
    ∃ f : Letter P → Letter X, letterZ f ∈ M ∧
      ∀ r, o r.val ∈ X → (f r).val = o r.val := by
  obtain ⟨g,t⟩ := single d ![d.lit h,o] protect_code
  have u (r : Letter P) : g r.val ∈ X ∧ (o r.val ∈ X → g r.val = o r.val) := by
    apply t _ r.property
    by_cases i : o r.val ∈ X
    · exact ⟨_,o.maps _ r.property,i,fun _ => rfl⟩
    exact ⟨_,d.inner.1.trans _ h e.property,e.property,fun k => (i k).elim⟩
  let f : Letter P → Letter X := fun r => ⟨_,(u r).1⟩
  refine ⟨f,?_,fun r => (u r).2⟩
  have s : letterZ f = graphOn P g.run := by
    ext z
    constructor
    · intro i
      obtain ⟨r,rfl⟩ := mem_range.mp i
      exact pair_graphOn.mpr ⟨r.property,rfl⟩
    intro i
    obtain ⟨r,k,rfl⟩ := mem_graphOn.mp i
    exact mem_range.mpr ⟨⟨r,k⟩,rfl⟩
  rw [s]
  exact g.graph

theorem machine (d : Base M P) (h : X ∈ P) (e : Letter X) (i : a ∈ P)
    (o b : Op M P) :
    ∃ s : Strategy (Letter X), strategyZ s ∈ M ∧ ∀ x, playZ x ∈ M → Follows .second s x →
      ∃ r : Play (Letter P), playZ r ∈ M ∧ (r 0).val = a ∧
        (∀ n, (r (n+1)).val = b (pair (r n).val (x n).val)) ∧
        ∀ n, turn n = .second → o (r n).val ∈ X → (x n).val = o (r n).val := by
  obtain ⟨f,t,z⟩ := output d h e o
  let step : Letter P → Letter X → Letter P :=
    fun r y => ⟨_,b.maps _ (d.inner.1.ordered r.property (d.inner.1.trans _ h y.property))⟩
  have tab : Machine.Table (graphOn P b.run) step := by
    intro r y w
    rw [pair_graphOn]
    exact ⟨fun k => k.2.symm,fun k =>
      ⟨d.inner.1.ordered r.property (d.inner.1.trans _ h y.property),k.symm⟩⟩
  have m := d.outer.1
  have k := m.trans _ d.domain h
  let r : Letter P := ⟨a,i⟩
  refine ⟨_,Machine.strategy_mem r step m k d.domain b.graph tab t,?_⟩
  intro x u v
  refine ⟨_,Machine.path_mem r step m k d.domain b.graph tab u,rfl,fun _ => rfl,?_⟩
  intro n j y
  exact (congrArg Subtype.val ((Machine.follows r step).mp v n j)).trans (z _ y)

end
end UniversalDet.Foundations.Program
