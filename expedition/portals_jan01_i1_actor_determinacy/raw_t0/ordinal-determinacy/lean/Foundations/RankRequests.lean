import Foundations.RankListing
import Foundations.CollapsePlay

/-! Requests indexed by large enough ranks. Their ground parameter is
a set of pairs (rank, symbol), independent of any new infinite play. -/
namespace UniversalDet.Foundations.Machine
noncomputable section
open ZFSet Schedule Search.Code Companion
variable {M B U L R D : Z} {δ : Ord}

theorem as_letters {I F : Z} (h : Onto I U F) :
    ∃ f : Letter I → Letter U, letterZ f = F ∧ Function.Surjective f := by
  have pick (i : Letter I) : ∃ y : Letter U, pair i.val y.val ∈ F := by
    obtain ⟨y,k,_⟩ := h.1.2 _ i.property
    exact ⟨⟨y,(pair_mem_prod.mp (h.1.1 k)).2⟩,k⟩
  let f := fun i => (pick i).choose
  have atPoint (i : Letter I) : pair i.val (f i).val ∈ F := (pick i).choose_spec
  refine ⟨f,?_,?_⟩
  · ext z
    constructor
    · intro k
      obtain ⟨i,rfl⟩ := mem_range.mp k
      exact atPoint i
    intro k
    obtain ⟨x,hx,y,_,rfl⟩ := mem_prod.mp (h.1.1 k)
    exact (letterZ_at f ⟨x,hx⟩ y).mpr (Iteration.isFunc_unique h.1 (atPoint ⟨x,hx⟩) k)
  intro y
  obtain ⟨x,hx,k⟩ := h.2 _ y.property
  exact ⟨⟨x,hx⟩,Subtype.ext (Iteration.isFunc_unique h.1 (atPoint ⟨x,hx⟩) k)⟩

def above (M U R : Z) := (prod (Positions M U) U).sep fun z =>
  ∃ p ∈ M, ∃ y ∈ U, z = pair p y ∧ ∃ D ∈ M, pair D y ∈ R ∧
    ∀ i ∈ omegaZ, ∀ x ∈ U, pair i x ∈ p → x ∈ D

theorem above_mem (m : ModelsZF M) (hu : U ∈ M) (hr : R ∈ M) : above M U R ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 3) → Z) =>
      ∃ p ∈ W, ∃ y ∈ v (some 0), v none = pair p y ∧
        ∃ D ∈ W, pair D y ∈ v (some 1) ∧
        ∀ i ∈ v (some 2), ∀ x ∈ v (some 0), pair i x ∈ p → x ∈ D) := by firstOrder
  exact c.sep m (m.product (positions_in m hu) hu) ![U,R,omegaZ] (by
    intro i; fin_cases i; exact hu; exact hr; exact m.omega_mem)

theorem above_iff (m : ModelsZF M) (hu : U ∈ M) (l : List (Letter U)) (a : Letter U) :
    pair (posZ l) a.val ∈ above M U R ↔
      ∃ D ∈ M, pair D a.val ∈ R ∧ ∀ x ∈ l, x.val ∈ D := by
  constructor
  · intro h
    obtain ⟨p,_,y,_,e,A,k,g,low⟩ := (mem_sep.mp h).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    refine ⟨_,k,g,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hx
    exact low _ (natZ_in_omega _) _ l[i].property (posZ_at _ i hi)
  rintro ⟨A,h,g,k⟩
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨position m hu l,a.property⟩,
    _,posZ_internal m hu l,_,a.property,rfl,A,h,g,?_⟩
  intro i hi x _ t
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  obtain ⟨hn,rfl⟩ := (posZ_iff _ _ _).mp t
  exact k _ (List.getElem_mem hn)

def Cofinal (M U R : Z) (δ : Ord) :=
  ∀ α < δ, ∃ D ∈ M, ∃ a : Letter U, pair D a.val ∈ R ∧ rankIn M α ⊆ D

theorem responds (m : ModelsZF M) (hu : U ∈ M) (sub : U ⊆ rankIn M δ)
    (lim : Order.IsSuccLimit δ) (c : Cofinal M U R δ) : Responds U (above M U R) := by
  intro l
  have low : ∃ α < δ, ∀ x ∈ l, x.val ∈ rankIn M α := by
    induction l with
    | nil => exact ⟨0,lim.bot_lt,by simp⟩
    | cons a l ih =>
      obtain ⟨α,h,k⟩ := ih
      obtain ⟨ha,lt⟩ := rankIn_iff.mp (sub a.property)
      refine ⟨_,max_lt h (lim.succ_lt lt),?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|e
      · exact rankIn_iff.mpr ⟨ha,lt_of_lt_of_le (Order.lt_succ _) (le_max_right _ _)⟩
      exact rankIn_iff.mpr ⟨(rankIn_iff.mp (k _ e)).1,
        lt_of_lt_of_le (rankIn_iff.mp (k _ e)).2 (le_max_left _ _)⟩
  obtain ⟨α,lt,k⟩ := low
  obtain ⟨A,h,a,g,b⟩ := c α lt
  exact ⟨a,(above_iff m hu l a).mpr ⟨_,h,g,fun x e => b (k x e)⟩⟩

end
end UniversalDet.Foundations.Machine
