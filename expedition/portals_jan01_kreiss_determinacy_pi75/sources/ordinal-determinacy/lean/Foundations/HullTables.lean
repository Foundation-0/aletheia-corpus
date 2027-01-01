import Foundations.HullRoom

/-! Closure under six operations supplies all first-order truth
tables. The parameter space is independent of the formula. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open OrdinalDefinition

def space (M X : Z) := omegaZ ∪ (X ∪ (Simulation.Space M X ∪ ambient M (Simulation.Space M X)))

theorem space_mem (m : ModelsZF M) (x : X ∈ M) : space M X ∈ M := by
  have p := m.power _ (m.product m.omega_mem x)
  exact m.un m.omega_mem (m.un x (m.un p (m.power _ p)))

theorem old (m : ModelsZF M) (x : X ∈ M) (k : a ∈ space M X) : a ∈ M :=
  m.trans _ (space_mem m x) k

theorem letter (i : a ∈ X) : a ∈ space M X := mem_union.mpr (.inr (mem_union.mpr (.inl i)))

theorem pos {n : ℕ} (h : p ∈ M) (u : IsFunc (natZ n) X p) : p ∈ space M X :=
  mem_union.mpr (.inr (mem_union.mpr (.inr (mem_union.mpr (.inl (Simulation.space h u))))))

theorem table (m : ModelsZF M) {n : ℕ} {P' : Z → Prop} (h : A ∈ M)
    (u : Table M (natZ n) X A P') : A ∈ space M X := by
  refine mem_union.mpr (.inr (mem_union.mpr (.inr (mem_union.mpr (.inr (small_mem h ?_))))))
  intro p k
  have t := m.trans _ h k
  exact Simulation.space t (((u _ t).mp k).1)

def Makes (M X H : Z) (F : Operation) :=
  ∀ i ∈ H, ∀ B ∈ H, ∀ C ∈ H, (∃ A ∈ space M X, F M i X B C A) → ∃ A ∈ H, F M i X B C A

theorem makes {O' : Operation} (m : ModelsZFC M) (x : X ∈ M) (c : Code O') :
    Require M (room (space M X)) (fun H => Makes M X (H ∩ space M X) O') := by
  let T : Four (Fin 1) := fun M v i b d a => O' M i (v 0) b d a
  have k : Coded T := fun r i b d a => c i (r 0) b d a
  exact ternary m (space_mem m.1 x) k (v' := ![X]) (by intro n; fin_cases n; exact x)

structure Tables (M X H : Z) : Prop where
  eq : Makes M X H eqOp
  mem : Makes M X H memOp
  tag : Makes M X H Construct.tag
  neg : Makes M X H negOp
  conj : Makes M X H bothOp
  ex : Makes M X H someOp

theorem tables (m : ModelsZFC M) (x : X ∈ M) :
    Require M (room (space M X)) (fun H => Tables M X (H ∩ space M X)) := by
  have c : Code Construct.tag := by intro α i a b t z; unfold Construct.tag Table; firstOrder
  apply ((makes m x code_eq).and m ((makes m x code_mem).and m ((makes m x c).and m
    ((makes m x code_neg).and m ((makes m x code_both).and m (makes m x code_some)))))).mono
  exact fun _ _ h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,h.2.2.2.2.2⟩

end
end UniversalDet.Foundations.Hull
