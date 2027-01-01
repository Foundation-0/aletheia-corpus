import Foundations.StretchRules

/-! Obtain stable labels on all nodes of a tree simultaneously.
They come with a single ordinal bound on all their derivations. -/
namespace UniversalDet.Foundations.Stretch
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower
variable {M I J K L U V W D X Y A B C F G R S T a b x y z : Z}
variable {α β κ δ η ζ : Ord} {j : Z → Z} {ι : Type}
variable {P w u v p q t s r E H O N : Z}

abbrev derived (M K T E : Z) := Inference.facts M (prod T K) (rules M K T E)
abbrev upper (M K T E t : Z) := row K (derived M K T E) t

def Names (M w K T E t P z : Z) :=
  ∃ s ∈ T, ∃ x ∈ K, ∃ u ∈ K, z = pair x u ∧ Edge M E t x s ∧
    ∃ U ∈ M, IsRow K P s U ∧ Codes M w K u U

def lowerLabel (M K T E t : Z) :=
  K.sep (Names M omegaZ K T E t (derived M K T E))

theorem names_code (w k t e i p a : ι) :
    Expressible (fun M v => Names M (v w) (v k) (v t) (v e) (v i) (v p) (v a)) := by
  unfold Names
  iterate 3 apply Expressible.bounded
  apply Expressible.conj (by firstOrder)
  apply Expressible.conj (by unfold Edge; firstOrder)
  apply Expressible.bound
  apply Expressible.conj (by unfold IsRow; firstOrder)
  apply codes_code

structure System (M K T E F : Z) : Prop where
  model : ModelsZF M
  large : K ∈ M
  cut : ModelsZF K
  tree : T ∈ M
  edges : E ∈ M
  rank : F ∈ M
  deriv : Inference.Derivations M (prod T K) (rules M K T E) F

theorem system (m : ModelsZF M) (k : K ∈ M) (d : ModelsZF K) (t : T ∈ M) (e : E ∈ M) :
    ∃ F, System M K T E F := by
  obtain ⟨_,h,f⟩ := Inference.exists_ranks m (m.product t k) (rules_mem m k t e)
  exact ⟨_,m,k,d,t,e,h,f⟩

namespace System
variable (d : System M K T E F)
include d

theorem facts : derived M K T E ∈ M :=
  Inference.facts_mem d.model (d.model.product d.tree d.large)
    (rules_mem d.model d.large d.tree d.edges)

theorem up (i : t ∈ T) : upper M K T E t ∈ M :=
  row_mem d.model d.large d.facts (d.model.trans _ d.tree i)

theorem down (i : t ∈ T) : lowerLabel M K T E t ∈ M := by
  let f := fun i : Fin 6 => some i
  exact (names_code (ι := Option (Fin 6)) (f 0) (f 1) (f 2) (f 3) (f 4) (f 5) none).sep
    d.model d.large ![omegaZ,K,T,E,t,derived M K T E] (by
      intro n; fin_cases n; exact d.model.omega_mem; exact d.large; exact d.tree; exact d.edges
      exact d.model.trans _ d.tree i; exact d.facts)

theorem stable (i : t ∈ T) (h : Codes M omegaZ K v (lowerLabel M K T E t)) :
    v ∈ upper M K T E t := by
  have x := d.model.product d.tree d.large
  have g : derived M K T E ∈ ambient M (prod T K) :=
    small_mem d.facts (show derived M K T E ⊆ prod T K from sep_subset)
  have k : v ∈ K := by
    obtain ⟨_,u,_,r,rfl,_⟩ := h
    exact d.cut.ordered u r
  refine mem_sep.mpr ⟨k,Inference.closed d.model x d.rank d.deriv (pair_mem_prod.mpr ⟨i,k⟩)
    g (rules_iff.mpr ⟨i,k,g,_,d.down i,h,?_⟩) (fun _ r => r)⟩
  intro s j y l r
  exact ⟨_,d.up j,row_iff.mpr rfl,fun _ a b => mem_sep.mpr
    ⟨d.cut.ordered l a,_,j,_,l,_,a,rfl,r,_,d.up j,row_iff.mpr rfl,b⟩⟩

theorem start (h : v ∈ upper M K T E t) :
    Arena.Lower F.rank.toZFSet F (pair (prod T K) (pair t v)) :=
  Inference.bounded d.model d.deriv (mem_sep.mp h).2

end System

theorem decode (h : pair x u ∈ lowerLabel M K T E t) :
    ∃ s ∈ T, Edge M E t x s ∧ Codes M omegaZ K u (upper M K T E s) := by
  obtain ⟨_,s,i,_,_,_,_,e,r,_,_,p,c⟩ := mem_sep.mp h
  obtain ⟨rfl,rfl⟩ := pair_inj.mp e
  obtain rfl := row_iff.mp p
  exact ⟨_,i,r,c⟩

end
end UniversalDet.Foundations.Stretch
