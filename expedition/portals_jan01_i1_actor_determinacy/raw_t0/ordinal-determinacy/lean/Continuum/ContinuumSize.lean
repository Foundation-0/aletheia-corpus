import Continuum.CardinalSize
namespace CanonicalContinuum.Collapse
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Collapse UniversalDet.Limit.Packing
open CanonicalContinuum.Definition CanonicalContinuum.Matrix
noncomputable section
variable {B M V P R G D I X Y H L F W A S T K p q r x y z i j a b : Z}
variable {ι δ α κ : UniversalDet.Ord}
local notation "L₁" => ι.toZFSet
local notation "D₁" => δ.toZFSet

local notation "P₀" => conditions B L₁ D₁
local notation "R₀" => reverse P₀


def reals (B : Z) := space B omegaZ

def CH (B : Z) :=
  ∃ ι, Next B Ordinal.omega0 ι ∧
    ∃ F ∈ B, Approx.Surjects ι.toZFSet (reals B) F ∧ One ι.toZFSet F

theorem reals_mem (m : ModelsZF B) : reals B ∈ B := m.power _ m.omega_mem

theorem reals_nonempty (m : ModelsZF B) : (reals B).Nonempty :=
  ⟨_,Coding.empty_space m _⟩

theorem uncountable (m : ModelsZF B) : ¬ Lists B omegaZ (reals B) := by
  rintro ⟨F,f,u,r⟩
  let X := omegaZ.sep fun i => ∃ y ∈ reals B, pair i y ∈ F ∧ i ∉ y
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
    ∃ y ∈ v (some 0), pair (v none) y ∈ v (some 1) ∧ v none ∉ y) := by firstOrder
  have h : X ∈ B := e.sep m m.omega_mem ![reals B,F] (by
    intro i; fin_cases i; exact reals_mem m; exact f)
  have k : X ∈ reals B := in_space.mpr ⟨sep_subset,h⟩
  obtain ⟨i,a,b⟩ := r _ k
  have j : i ∉ X := by
    intro t
    obtain ⟨_,y,_,p,w⟩ := mem_sep.mp t
    exact w (u b p ▸ t)
  exact j (mem_sep.mpr ⟨a,X,k,b,j⟩)

theorem size_pos (m : ModelsZF B) (d : Size B (reals B) δ) : Ordinal.omega0 < δ := by
  by_contra! k
  exact uncountable m (d.cover.adjust (Ordinal.toZFSet_subset_toZFSet_iff.mpr k) (fun _ i => i))

theorem ch_of_list (m : ModelsZFC B) (n : Next B Ordinal.omega0 ι)
    (v : Lists B L₁ (reals B)) : CH B := by
  have a : Size B (reals B) ι := ⟨n.mem,v,fun β h p =>
    uncountable m.1 ((n.small _ h).chain p m.1 m.1.omega_mem (low m.1 n.mem h) (reals_mem m.1))⟩
  exact ⟨_,n,a.bijection m (reals_mem m.1) (reals_nonempty m.1)⟩

theorem old_first (m : ModelsZF B) (s : Shared B V) (n : Next B Ordinal.omega0 ι) : Next V Ordinal.omega0 ι := by
  have h := s.ground n.mem
  refine ⟨h,?_,?_⟩
  · rintro ⟨F,k,u,r⟩
    have ne : (ι.toZFSet).Nonempty := by
      by_contra v
      exact n.large ⟨∅,m.empty,fun _ _ _ w => (notMem_empty _ w).elim,fun _ w => (v ⟨_,w⟩).elim⟩
    obtain ⟨f,b,a⟩ := Columns.total s.model.1 s.model.1.omega_mem h ne k u r
    obtain ⟨x,e⟩ := isFunc_iff_play.mp a.1
    subst f
    exact n.large ⟨_,s.plays _ n.mem x b,isFunc_unique a.1,a.2⟩
  intro β t
  obtain ⟨_,h,u,r⟩ := n.small _ t
  exact ⟨_,s.ground h,u,r⟩

theorem list_forward (s : Shared B V) (m : ModelsZF B)
    (p : Lists B I (reals B)) : Lists V I (reals V) := by
  have e : reals V = reals B := reals_eq m s.model.1 s.ground s.plays
  rw [e]
  obtain ⟨_,a,b,c⟩ := p
  exact ⟨_,s.ground a,b,c⟩

theorem ch_forward (s : Shared B V) (m : ModelsZF B) (h : CH B) : CH V := by
  obtain ⟨ι,n,_,k,a,_⟩ := h
  exact ch_of_list s.model (old_first m s n)
    (list_forward s m ⟨_,k,isFunc_unique a.1,a.2⟩)

end
end CanonicalContinuum.Collapse
