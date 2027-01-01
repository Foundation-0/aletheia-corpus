import Continuum.AssignmentGraph
namespace CanonicalContinuum.Validation
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

open UniversalDet.Foundations CanonicalContinuum.Gap
variable {ι τ σ : Type} {f₁ f₂ : Z → Z}

variable {u : Z → ι → Z}

theorem finite_bound [Fintype ι] (v : ModelsZF V) (a' : ι → Z) (h : InModel V a') :
    ∃ B ∈ V, ∀ i, a' i ⊆ B := by
  classical
  suffices ∀ s : Finset ι, ∃ B ∈ V, ∀ i ∈ s, a' i ⊆ B by
    obtain ⟨B,b',w⟩ := this Finset.univ
    exact ⟨B,b',fun i => w i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨_,v.empty,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨B,b',w⟩ := ih
    refine ⟨_,v.un (h i) b',?_⟩
    intro j j' x p
    rcases Finset.mem_insert.mp j' with rfl|r
    · exact mem_union.mpr (.inl p)
    exact mem_union.mpr (.inr (w _ r p))

def Graphs (M A : Z) (u : Z → ι → Z) := ∀ i, graphOn A (fun x => u x i) ∈ M

theorem graph_bound [Fintype ι] (v : ModelsZF V) (s' : M ⊆ V) (g : Graphs M A u) :
    ∃ B ∈ V, ∀ x ∈ A, InModel B (u x) := by
  obtain ⟨B,b',w⟩ := finite_bound v
    (fun i => ⋃₀ (⋃₀ (graphOn A (fun x => u x i))))
    (fun i => v.union _ (v.union _ (s' (g i))))
  exact ⟨B,b',fun x i' i => w i (column (pair_graphOn.mpr ⟨i',rfl⟩))⟩

theorem Graphs.value (t' : M.IsTransitive) (g : Graphs M A u)
    (i' : x ∈ A) (i : ι) : u x i ∈ M :=
  snd_in t' (t' _ (g i) (pair_graphOn.mpr ⟨i',rfl⟩))

def extend (u : Z → ι → Z) (t : Z) := bindVar (second t) (u (first t))

theorem Graphs.extend_graph (g : Graphs M A u) (m : Basic M) (a' : A ∈ M) (b' : B ∈ M) :
    Graphs M (prod A B) (extend u) := by
  rintro (_|i)
  · exact m.latter a' b'
  exact m.carry_graph (f₁ := fun x => u x i) a' b' (g i)

theorem replace_test {p : Z → Prop} (a' : A.sep p ∈ M) {q : Z → Prop}
    (h : ∀ x ∈ A, p x ↔ q x) : A.sep q ∈ M := by
  have eq : A.sep p = A.sep q := by
    ext x
    rw [mem_sep,mem_sep]
    exact and_congr_right (h x)
  exact eq ▸ a'

theorem satisfaction [inst : Fintype ι] (m : Basic M) (v : ModelsZF V) (s' : M ⊆ V)
    (c : Collects M V) (φ : Form ι) (a' : A ∈ M) (g : Graphs M A u) :
    A.sep (fun x => Holds M φ (u x)) ∈ M := by
  revert inst
  induction φ generalizing A with
  | eq i j =>
    intro inst
    apply replace_test (m.ops.1 _ a' _ (g i) _ (g j))
    intro x i'
    exact ⟨fun ⟨_,_,p,q⟩ => (pair_graphOn.mp p).2.symm.trans (pair_graphOn.mp q).2,
      fun p => ⟨_,g.value m.trans i' i,pair_graphOn.mpr ⟨i',rfl⟩,pair_graphOn.mpr ⟨i',p⟩⟩⟩
  | mem i j =>
    intro inst
    apply replace_test (m.ops.2.1 _ a' _ (g i) _ (g j))
    intro x i'
    constructor
    · rintro ⟨y,_,z,_,p,q,l⟩
      change u x i ∈ u x j
      rwa [← (pair_graphOn.mp p).2,← (pair_graphOn.mp q).2]
    exact fun p => ⟨_,g.value m.trans i' i,_,g.value m.trans i' j,
      pair_graphOn.mpr ⟨i',rfl⟩,pair_graphOn.mpr ⟨i',rfl⟩,p⟩
  | pred i =>
    intro inst
    have eq : A.sep (fun x => Holds M (.pred i) (u x)) = ∅ := ZFSet.ext fun _ =>
      ⟨fun k => False.elim (mem_sep.mp k).2,fun k => (notMem_empty _ k).elim⟩
    exact eq.symm ▸ m.empty
  | neg ψ ih =>
    intro inst
    apply replace_test (m.ops.2.2.1 _ a' _ (ih a' g (inst := inst)) _ a')
    intro x i'
    exact not_congr (mem_sep.trans (and_iff_right i'))
  | conj ψ χ ih jh =>
    intro inst
    apply replace_test (m.ops.2.2.2.1 _ a' _ (ih a' g (inst := inst)) _ (jh a' g (inst := inst)))
    intro x i'
    exact and_congr (mem_sep.trans (and_iff_right i')) (mem_sep.trans (and_iff_right i'))
  | @ex α ψ ih =>
    intro inst
    obtain ⟨X,h,b⟩ := graph_bound v s' g
    obtain ⟨B,b',k'⟩ := c ψ X h
    have f := ih (m.product a' b') (g.extend_graph m a' b')
    apply replace_test (m.ops.2.2.2.2.1 _ a' _ b' _ f)
    intro x i'
    have eq (y) : extend u (pair x y) = bindVar y (u x) := by
      rw [extend,first_pair,second_pair]
    constructor
    · rintro ⟨y,j',r⟩
      exact ⟨y,m.trans _ b' j',eq y ▸ (mem_sep.mp r).2⟩
    intro r
    obtain ⟨y,j',w⟩ := k' _ (b _ i') r
    exact ⟨y,j',mem_sep.mpr ⟨pair_mem_prod.mpr ⟨i',j'⟩,(eq y).symm ▸ w⟩⟩
end
end CanonicalContinuum.Validation
