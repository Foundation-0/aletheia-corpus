import Continuum.OldPower
namespace CanonicalContinuum.Geology
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Definition
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q W N L U F H D E S J : Z}
variable {α β κ ι δ : UniversalDet.Ord} {T : Z → Prop}

/-- Actual generic presentations, with transitive ZFC sets on both sides. -/
def Ground (M V : Z) :=
  ModelsZFC M ∧ ∃ P R G, Base M P R ∧ Generic M P R G ∧ V = extension M G

theorem Ground.sub (h : Ground M V) : M ⊆ V := by
  obtain ⟨_,_,_,_,b,g,rfl⟩ := h
  exact b.ground g

theorem Ground.zfc (h : Ground M V) : ModelsZFC V := by
  obtain ⟨m,_,_,_,b,g,rfl⟩ := h
  exact b.zfc g m.2

theorem Ground.ordinal (h : Ground M V) (v : α.toZFSet ∈ V) : α.toZFSet ∈ M := by
  obtain ⟨_,_,_,_,b,_,rfl⟩ := h
  exact Successor.old_ordinal b v

/-- It suffices for a transitive ZF class to contain one ordinal subset. -/
def GeneratesFrom (M V : Z) (β : UniversalDet.Ord) :=
  β.toZFSet ∈ M ∧ ∃ x ∈ space V β.toZFSet, ∀ N, ModelsZF N → M ⊆ N → x ∈ N → V ⊆ N

theorem GeneratesFrom.increase (h : GeneratesFrom M V α) (b : β.toZFSet ∈ M)
    (l : α ≤ β) : GeneratesFrom M V β := by
  obtain ⟨_,x,a,k⟩ := h
  obtain ⟨s,v⟩ := in_space.mp a
  exact ⟨b,x,in_space.mpr ⟨fun _ i => Ordinal.toZFSet_subset_toZFSet_iff.mpr l (s i),v⟩,k⟩

theorem filter_code (b : Base M P R) (g : Generic M P R G)
    (a : α.toZFSet ∈ M) (e : F ∈ M) (v : Approx.Surjects α.toZFSet P F) :
    GeneratesFrom M (extension M G) α := by
  let X := α.toZFSet.sep fun i => ∃ p ∈ G, pair i p ∈ F
  have d : Expressible (fun _ (w : Option (Fin 2) → Z) =>
    ∃ p ∈ w (some 0), pair (w none) p ∈ w (some 1)) := by firstOrder
  have k : X ∈ extension M G := d.sep (b.zf g) (b.ground g a) ![G,F]
    (by intro i; fin_cases i; exact b.generic_mem g; exact b.ground g e)
  refine ⟨a,X,in_space.mpr ⟨sep_subset,k⟩,?_⟩
  intro N n s u
  apply evaluations_subset (eval_extension M G) n s
  have w : G = P.sep (fun p => ∃ i ∈ X, pair i p ∈ F) := by
    ext p
    rw [mem_sep]
    constructor
    · intro i
      have t := g.cond _ i
      obtain ⟨j,h,l⟩ := v.2 _ t
      exact ⟨t,j,mem_sep.mpr ⟨h,p,i,l⟩,l⟩
    rintro ⟨_,i,h,l⟩
    obtain ⟨_,p',t,z⟩ := mem_sep.mp h
    exact isFunc_unique v.1 z l ▸ t
  have c : Expressible (fun _ (w : Option (Fin 2) → Z) =>
    ∃ i ∈ w (some 0), pair i (w none) ∈ w (some 1)) := by firstOrder
  rw [w]
  exact c.sep n (s b.order.conditions) ![X,F] (by intro i; fin_cases i; exact u; exact s e)

theorem Ground.code (h : Ground M V) : ∃ α, GeneratesFrom M V α := by
  obtain ⟨m,P,R,G,b,g,rfl⟩ := h
  obtain ⟨p,hp⟩ := g.nonempty
  have u := b.order.conditions
  have w : P.Nonempty := ⟨p,g.cond _ hp⟩
  obtain ⟨α,l⟩ := Collapse.size_exists m u w
  obtain ⟨F,e,v,_⟩ := l.bijection m u w
  exact ⟨α,filter_code b g l.mem e v⟩

theorem common_code (a : Ground M A) (b : Ground M B) :
    ∃ β, Ordinal.omega0 ≤ β ∧ GeneratesFrom M A β ∧ GeneratesFrom M B β := by
  obtain ⟨α,s⟩ := a.code
  obtain ⟨δ,t⟩ := b.code
  let β := max Ordinal.omega0 (max α δ)
  have m {μ ν : UniversalDet.Ord} (x : μ.toZFSet ∈ M) (y : ν.toZFSet ∈ M) :
      (max μ ν).toZFSet ∈ M := by
    rcases le_total μ ν with i|i
    · rwa [max_eq_right i]
    rwa [max_eq_left i]
  have k : β.toZFSet ∈ M := m a.1.1.omega_mem (m s.1 t.1)
  exact ⟨β,le_max_left _ _,s.increase k (le_trans (le_max_left _ _) (le_max_right _ _)),
    t.increase k (le_trans (le_max_right _ _) (le_max_right _ _))⟩
end
end CanonicalContinuum.Geology
