import Foundations.Ranking
import UniversalDet.CompanionRestrict
import UniversalDet.SearchChain

/-! Choice of moves from internal relations and a joint policy for
the two disjoint winning regions. -/
namespace UniversalDet.Foundations.Arena
noncomputable section
open ZFSet Search.Code Search.Code.Foundation Companion
variable {M X P B R T O F x : Z}

theorem select_strategy (m : ModelsZFC M) (hx : X ∈ M) (hp : P ∈ M)
    (total : ∀ l : List (Letter X), ∃ a : Letter X, pair (posZ l) a.val ∈ P) :
    ∃ s : Strategy (Letter X), strategyZ s ∈ M ∧ ∀ l, pair (posZ l) (s l).val ∈ P := by
  obtain ⟨c⟩ := selection_exists m.1 m.2 hx
  have pick (l : List (Letter X)) : ∃ a : Letter X, pair (posZ l) a.val ∈ P ∧
      ∀ y, Chooses M X P c.graph (posZ l) y ↔ a.val = y := by
    obtain ⟨a,h⟩ := total l
    have hs := posZ_internal m.1 hx l
    obtain ⟨y,hy,g,u⟩ := c.picks _ (targets_in m.1 hx hp hs) sep_subset
      ⟨a.val,mem_sep.mpr ⟨a.property,h⟩⟩
    exact ⟨⟨y,sep_subset hy⟩,(mem_sep.mp hy).2,fun z =>
      (chooses_iff m.1 hx hp hs _ _).trans ⟨fun k => (u _ k).symm,fun k => k ▸ g⟩⟩
  let s : Strategy (Letter X) := fun l => (pick l).choose
  refine ⟨s,?_,fun l => (pick l).choose_spec.1⟩
  let Q := fun (D : Z) (v : Option (Fin 4) → Z) =>
    ∃ p ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair p y ∧
      Chooses D (v (some 1)) (v (some 2)) (v (some 3)) p y
  have code : Expressible Q := by unfold Q Chooses; firstOrder
  let v := ![Positions M X,X,P,c.graph]
  have eq : strategyZ s = (prod (Positions M X) X).sep fun z => Q M (bindVar z v) := by
    ext z
    rw [mem_sep]
    constructor
    · intro hz
      obtain ⟨l,rfl⟩ := mem_range.mp hz
      have hh := position m.1 hx l
      exact ⟨pair_mem_prod.mpr ⟨hh,(s l).property⟩,_,hh,_,(s l).property,rfl,
        ((pick l).choose_spec.2 _).mpr rfl⟩
    · rintro ⟨_,p,h,y,_,rfl,t⟩
      obtain ⟨l,rfl⟩ := as_list (X := X) (W := M) h
      exact (strategyZ_at s l y).mpr (((pick l).choose_spec.2 y).mp t)
  rw [eq]
  have hw := positions_in m.1 hx
  exact code.sep m.1 (m.1.product hw hx) v (by
    intro i; fin_cases i; exact hw; exact hx; exact hp; exact c.member)

def Policy (M O T H F x y : Z) :=
  (x ∈ O → x ∉ T → ∀ a ∈ M, pair x a ∈ F → Lower a F y) ∧
  (x ∉ O → x ∉ H → y ∉ H)

theorem Ranks.policy (f : Ranks M B R O T F) (m : ModelsZF M) (hb : B ∈ M) (hf : F ∈ M)
    (hx : x ∈ B) (move : ∃ y ∈ B, pair x y ∈ R) :
    ∃ y ∈ B, pair x y ∈ R ∧ Policy M O T (region M B R O T) F x y := by
  obtain ⟨z,hz,r⟩ := move
  by_cases own : x ∈ O
  · by_cases target : x ∈ T
    · exact ⟨z,hz,r,fun _ h => (h target).elim,fun h => (h own).elim⟩
    by_cases w : x ∈ region M B R O T
    · obtain ⟨a,⟨ha,k⟩,_⟩ := minimum m w
      have edge := (f x a).mpr ⟨hx,ha,k⟩
      obtain ⟨y,hy,h,l⟩ := ((f.valid m x hx a ha edge).2.resolve_left target).1 own
      exact ⟨y,hy,h,fun _ _ _ _ t => (f.unique m edge t) ▸ l,fun h => (h own).elim⟩
    · exact ⟨z,hz,r,fun _ _ _ _ t => (w (f.ranked t)).elim,fun h => (h own).elim⟩
  · by_cases w : x ∈ region M B R O T
    · exact ⟨z,hz,r,fun h => (own h).elim,fun _ h => (h w).elim⟩
    obtain ⟨y,hy,e,no⟩ := (f.outside m hb hf hx w).2.2 own
    exact ⟨y,hy,e,fun h => (own h).elim,fun _ _ => no⟩

end
end UniversalDet.Foundations.Arena
