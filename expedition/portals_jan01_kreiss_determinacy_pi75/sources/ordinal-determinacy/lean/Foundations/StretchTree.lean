import Foundations.StretchRun
import Foundations.Histories

/-! The labelled edges are simultaneous one-letter extensions of the
visible and the witness histories. Include a root even for an empty tree. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
variable {P w u v p q t s r E H O N : Z}
open Descriptive Companion

def Child (M w X Y t x s : Z) :=
  ∃ p ∈ M, ∃ q ∈ M, ∃ r ∈ M, ∃ h ∈ M, t = pair p q ∧ s = pair r h ∧
    Arena.Extend M w X p x r ∧ ∃ y ∈ Y, Arena.Extend M w Y q y h

def children (M X Y T : Z) := (prod T (prod X T)).sep fun z =>
  ∃ t ∈ T, ∃ x ∈ X, ∃ s ∈ T, ∃ p ∈ M, z = pair t p ∧ p = pair x s ∧ Child M omegaZ X Y t x s

theorem children_mem (m : ModelsZF M) (x : X ∈ M) (y : Y ∈ M) (t : T ∈ M) :
    children M X Y T ∈ M := by
  have c : Expressible (fun D (v : Option (Fin 4) → Z) =>
    ∃ t ∈ v (some 0), ∃ x ∈ v (some 1), ∃ s ∈ v (some 0), ∃ p ∈ D,
      v none = pair t p ∧ p = pair x s ∧ Child D (v (some 3)) (v (some 1)) (v (some 2)) t x s) := by
    unfold Child Arena.Extend Succ
    firstOrder
  exact c.sep m (m.product t (m.product x t)) ![T,X,Y,omegaZ]
    (by intro i; fin_cases i; exact t; exact x; exact y; exact m.omega_mem)

theorem edge_iff (m : ModelsZF M) (x' : X ∈ M) (t' : T ∈ M)
    (i : t ∈ T) (a : x ∈ X) (j : s ∈ T) :
    Edge M (children M X Y T) t x s ↔ Child M omegaZ X Y t x s := by
  have u := m.ordered (m.trans _ x' a) (m.trans _ t' j)
  constructor
  · rintro ⟨_,_,rfl,d⟩
    obtain ⟨_,_,_,_,_,_,_,_,p,q,h⟩ := (mem_sep.mp d).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp q
    exact h
  exact fun h => ⟨_,u,rfl,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨i,pair_mem_prod.mpr ⟨a,j⟩⟩,
    _,i,_,a,_,j,_,u,rfl,rfl,h⟩⟩

def nodes (D : tree (Letter X × Letter Y)) := insert (nodeZ ([] : List (Letter X × Letter Y))) (treeZ D)
def root := pair (∅ : Z) (∅ : Z)

theorem emptyNode : nodeZ ([] : List (Letter X × Letter Y)) = root := by
  simp [nodeZ,root,posZ]
  ext x
  simp [listZ,mem_range]

variable {D' : tree (Letter X × Letter Y)}

theorem nodes_mem (m : ModelsZF M) (t : treeZ D' ∈ M) : nodes D' ∈ M := by
  unfold nodes; rw [emptyNode]
  exact m.adjoin (m.ordered m.empty m.empty) t

theorem root_in (D : tree (Letter X × Letter Y)) : root ∈ nodes D := by
  unfold nodes; rw [emptyNode]; exact mem_insert _ _

theorem child_iff (m : ModelsZF M) (x' : X ∈ M) (y' : Y ∈ M)
    (l : List (Letter X × Letter Y)) (a : Letter X) :
    Child M omegaZ X Y (nodeZ l) a.val s ↔
      ∃ b : Letter Y, s = nodeZ (l ++ [(a,b)]) := by
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,e,rfl,g,b,h,k⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    refine ⟨⟨b,h⟩,?_⟩
    rw [← (Arena.extend_iff m _ a).mp g,← (Arena.extend_iff m _ ⟨b,h⟩).mp k]
    simp [nodeZ]
  rintro ⟨b,rfl⟩
  refine ⟨_,posZ_internal m x' (l.map Prod.fst),_,posZ_internal m y' (l.map Prod.snd),
    _,posZ_internal m x' (l.map Prod.fst ++ [a]),_,posZ_internal m y' (l.map Prod.snd ++ [b]),
    rfl,by simp [nodeZ],(Arena.extend_iff m _ a).mpr rfl,_,b.property,(Arena.extend_iff m _ b).mpr rfl⟩

end
end UniversalDet.Foundations.Stretch
