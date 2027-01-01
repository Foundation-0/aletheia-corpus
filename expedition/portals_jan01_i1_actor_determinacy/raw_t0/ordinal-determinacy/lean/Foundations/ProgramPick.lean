import Foundations.BandDescent
import Foundations.Controller

/-! Total instructions on a set P. The instruction tables live in
M. A query may quantify over P and take an arbitrary finite number
of inputs computed from the current state. -/
namespace UniversalDet.Foundations.Program
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
variable {σ τ π ρ φ ψ : Z → Z} {n : ℕ}
variable {α' β' : Type}

structure Base (M P : Z) : Prop where
  outer : ModelsZFC M
  domain : P ∈ M
  inner : ModelsZFC P
  closed : Lift.Closed M P

structure Op (M P : Z) where
  run : Z → Z
  maps : ∀ z ∈ P, run z ∈ P
  graph : graphOn P run ∈ M

instance : CoeFun (Op M P) (fun _ => Z → Z) := ⟨Op.run⟩

def inputs (v : α' → Op M P) (z : Z) := fun i => v i z

theorem inside (v : α' → Op M P) (h : z ∈ P) : InModel P (inputs v z) :=
  fun i => (v i).maps _ h

def Query (p : Form (Option α')) (_M : Z) (v : Option α' → Z) (x y : Z) :=
  ∃ w, InModel (v none) w ∧ (∀ i, pair x (w i) ∈ v (some i)) ∧ Holds (v none) p (bindVar y w)

theorem query_code [Fintype α'] (p : Form (Option α')) :
    Forcing.Definable (Query p) := by
  intro β v x y
  unfold Query
  apply Block.exists_tuple (R := fun _ r w =>
    (∀ i, pair (r x) (w i) ∈ r (v (some i))) ∧ Holds (r (v none)) p (bindVar (r y) w))
  intro γ f g
  apply Expressible.conj
  · apply finite_all
    intro i
    firstOrder
  let h : Option α' → γ := fun i => Option.elim i (f y) g
  have c : Expressible (fun _ r => Holds (r (f (v none))) p (r ∘ h)) :=
    ⟨Limit.relativize (f (v none)) h p,fun _ t S r k =>
      Limit.sat_relativize_pred S (fun _ a => t _ (k _) a) p _ h r rfl⟩
  apply Block.change c
  intro W r
  rw [show r ∘ h = bindVar (r (f y)) (r ∘ g) by funext i; cases i <;> rfl]
  rfl

def args (v : α' → Op M P) := bindVar P (fun i => graphOn P (v i).run)

theorem args_mem (b' : Base M P) (v : α' → Op M P) : InModel M (args v) :=
  InModel.cons (fun i => (v i).graph) b'.domain

theorem query (p : Form (Option α')) (v : α' → Op M P) (t : x ∈ P) :
    Query p M (args v) x y ↔ Holds P p (bindVar y (inputs v x)) := by
  constructor
  · rintro ⟨w,_,g,h⟩
    rwa [show w = inputs v x from funext fun i => (pair_graphOn.mp (g i)).2] at h
  exact fun h => ⟨_,inside v t,fun _ => pair_graphOn.mpr ⟨t,rfl⟩,h⟩

def Solve (p : Form (Option α')) : Forcing.Binary (Option α') :=
  fun M v x y => (∃ z ∈ v none, Query p M v x z) → Query p M v x y

theorem solve_code [Fintype α'] (p : Form (Option α')) : Definable (Solve p) := by
  intro β v x y
  unfold Solve
  apply Expressible.impl
  · apply Expressible.bounded
    exact query_code p (some ∘ v) (some x) none
  exact query_code p v x y

theorem single [Fintype α'] (b' : Base M P) (v : α' → Op M P)
    {R : Copy.One α'} (c : Copy.Coded R) :
    ∃ f : Op M P, ∀ x ∈ P, (∃ y ∈ P, R P (inputs v x) y) → R P (inputs v x) (f x) := by
  obtain ⟨p,e⟩ := c some none
  have m := b'.outer
  have i := b'.domain
  have g := relation_mem m.1 (solve_code p) (args_mem b' v) i i
  obtain ⟨F,t,u,l⟩ := Omega.select m i i g (by
    intro x a
    by_cases d : ∃ z ∈ P, Query p M (args v) x z
    · obtain ⟨_,k,h⟩ := d
      exact ⟨_,k,relation_iff.mpr ⟨a,k,fun _ => h⟩⟩
    exact ⟨_,a,relation_iff.mpr ⟨a,a,fun w => (d w).elim⟩⟩)
  have y (x) : ∃ z, x ∈ P → pair x z ∈ F := by
    by_cases a : x ∈ P
    · obtain ⟨_,h,_⟩ := u.2 _ a
      exact ⟨_,fun _ => h⟩
    exact ⟨∅,fun w => (a w).elim⟩
  choose k h using y
  have r (x) (a : x ∈ P) := (pair_mem_prod.mp (u.1 (h _ a))).2
  have eq : graphOn P k = F := by
    ext z
    constructor
    · intro a
      obtain ⟨_,k,rfl⟩ := mem_graphOn.mp a
      exact h _ k
    intro a
    obtain ⟨_,k,_,_,rfl⟩ := mem_prod.mp (u.1 a)
    exact pair_graphOn.mpr ⟨k,isFunc_unique u a (h _ k)⟩
  refine ⟨⟨k,r,eq.symm ▸ t⟩,?_⟩
  intro x a q
  obtain ⟨y,b,w⟩ := q
  have z := (relation_iff.mp (l (h _ a))).2.2
  have res := z ⟨_,b,(query p v a).mpr ((e P b'.inner.1.trans (fun _ => False) _
    ((inside v a).cons b)).mpr w)⟩
  exact (e P b'.inner.1.trans (fun _ => False) _
    ((inside v a).cons (r _ a))).mp ((query p v a).mp res)

end
end UniversalDet.Foundations.Program
