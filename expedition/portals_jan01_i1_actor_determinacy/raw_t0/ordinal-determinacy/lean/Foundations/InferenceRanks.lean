import Foundations.InferenceEdges
import Foundations.TowerCoordinates

/-! A set of rules has a least closed set in a transitive ZF model.
Keep the internal system of ordinal ranks for later use outside it. -/
namespace UniversalDet.Foundations.Inference
noncomputable section
open ZFSet Search.Code Search.Code.Listing Arena
variable {M X Y P R F S a b c x y z : Z}
open Tower

def Derivations (M X R F : Z) :=
  Ranks M (board X (ambient M X)) (step X (ambient M X) R) (choiceNodes X) ∅ F

def facts (M X R : Z) := X.sep fun x =>
  pair X x ∈ region M (board X (ambient M X)) (step X (ambient M X) R) (choiceNodes X) ∅

theorem separate (hx : X ∈ M) : X ≠ ambient M X := by
  have i : X ∈ ambient M X := mem_inter.mpr ⟨mem_powerset.mpr (fun _ h => h),hx⟩
  intro k
  rw [← k] at i
  exact mem_irrefl _ i

theorem facts_mem (m : ModelsZF M) (hx : X ∈ M) (hr : R ∈ M) : facts M X R ∈ M := by
  have p := m.power _ hx
  have h := region_mem m (board_mem m hx p) (step_mem m hx p hr) (nodes_mem m hx) m.empty
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    pair (v (some 0)) (v none) ∈ v (some 1)) := by firstOrder
  exact e.sep m hx ![X,_] (by intro i; fin_cases i; exact hx; exact h)

theorem exists_ranks (m : ModelsZF M) (hx : X ∈ M) (hr : R ∈ M) : ∃ F ∈ M, Derivations M X R F :=
  graph m (board_mem m hx (m.power _ hx)) (step_mem m hx (m.power _ hx) hr)
    (nodes_mem m hx) m.empty

theorem closed (m : ModelsZF M) (hx : X ∈ M) (hf : F ∈ M) (f : Derivations M X R F)
    (i : x ∈ X) (u : Y ∈ ambient M X) (r : pair x Y ∈ R) (l : Y ⊆ facts M X R) :
    x ∈ facts M X R := by
  have hb := board_mem m hx (m.power _ hx)
  have k := separate hx
  unfold Derivations at f
  have h := f.add m hb hf (right X u) (.inr ⟨fun a => (other k a).elim,by
    intro _ z _ g
    obtain ⟨_,j,rfl⟩ := required k g
    exact f.bounded m (mem_sep.mp (l j)).2⟩)
  exact mem_sep.mpr ⟨i,f.add m hb hf (left _ i) (.inr
    ⟨fun _ => ⟨_,right _ u,choose i u r,f.bounded m h⟩,fun a => (a (owns i)).elim⟩)⟩

theorem bounded (m : ModelsZF M) (f : Derivations M X R F) (i : x ∈ facts M X R) :
    Lower F.rank.toZFSet F (pair X x) := by
  unfold Derivations at f
  exact f.bounded m (mem_sep.mp i).2

theorem below (m : ModelsZF M) (hx : X ∈ M) (f : Derivations M X R F) (i : x ∈ X)
    (k : pair (pair X x) a ∈ F) :
    a.IsOrdinal ∧ ∃ Y ∈ ambient M X, pair x Y ∈ R ∧ ∀ y ∈ Y, Lower a F (pair X y) := by
  unfold Derivations at f
  have u := f.valid m
  have p := separate hx
  have d := (f _ _).mp k
  obtain ⟨o,q⟩ := u _ (left _ i) _ d.2.1 k
  have ord := ordinal_iff.mp o
  obtain ⟨_,_,h,b,l,r⟩ := (q.resolve_left (notMem_empty _)).1 (owns i)
  obtain ⟨Y,j,t,rfl⟩ := chosen p h
  have s := mem_powerset.mp (mem_inter.mp j).1
  have z := (u _ (right _ j) _ (m.trans _ d.2.1 l) r).2.resolve_left (notMem_empty _)
  refine ⟨ord,_,j,t,?_⟩
  intro y g
  obtain ⟨_,hb,e⟩ := z.2 (other p) _ (left _ (s g)) (require R j s g)
  exact ⟨_,ord.isTransitive _ l hb,e⟩

end
end UniversalDet.Foundations.Inference
