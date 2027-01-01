import UniversalDet.SeedSelect

/-! Lifting the pointwise run, without asserting that the target's
short lists of new letters are old. -/
namespace UniversalDet.Seed
open ZFSet Iteration
noncomputable section
variable {M W I X R F : Z} {j : Z → Z} {γ : Ord}

structure Reflection (M W : Z) (j : Z → Z) (γ : Ord) : Prop where
  source : ModelsZF M
  target : ModelsZF W
  sub : M ⊆ W
  elem : Elementary (fun _ => False) M W j
  level : γ.toZFSet ∈ M
  fixed : ∀ a ≤ γ, j a.toZFSet = a.toZFSet
  graph : ∀ X ∈ M, graphOn X j ∈ W
  cover : ∀ X ∈ M, Covered W X
  short : ∀ a < γ, ∀ X ∈ M, ∀ F ∈ W, IsFunc a.toZFSet X F → F ∈ M

namespace Reflection
variable (e : Reflection M W j γ)
include e

theorem acts (hx : X ∈ M) : IsFunc X (j X) (graphOn X j) := by
  constructor
  · intro t ht
    obtain ⟨x,h,rfl⟩ := mem_graphOn.mp ht
    exact pair_mem_prod.mpr ⟨h,(e.elem.mem (e.source.trans _ hx h) hx).mp h⟩
  · exact fun x h => ⟨_,pair_graphOn.mpr ⟨h,rfl⟩,fun y he => (pair_graphOn.mp he).2⟩

theorem push_initial (hx : X ∈ M) (hf : F ∈ W) (func : IsFunc γ.toZFSet X F)
    (hi : I ∈ γ.toZFSet) :
    IsFunc I (j X) (j (takeBelow I F)) ∧ j (takeBelow I F) ⊆
      compose γ.toZFSet X (j X) F (graphOn X j) := by
  obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
  have tr := (isOrdinal_toZFSet γ).isTransitive
  have hI := e.source.trans _ e.level hi
  have k := take_function func (tr _ hi)
  have old := e.short α hα X hx _ (take_mem e.target (e.sub hI) hf) k
  have hmap : IsFunc (j α.toZFSet) (j X) (j (takeBelow α.toZFSet F)) :=
    ((Expressible.mapping 0 1 2).transfer e.elem e.source.trans e.target.trans
      ![α.toZFSet,X,takeBelow α.toZFSet F] (by intro i; fin_cases i; exact hI; exact hx; exact old)).mp k
  rw [e.fixed α hα.le] at hmap
  refine ⟨hmap,?_⟩
  intro t ht
  obtain ⟨i,hii,y,_,rfl⟩ := mem_prod.mp (hmap.1 ht)
  obtain ⟨x,hix,_⟩ := k.2 _ hii
  have im := e.elem.entry e.source.trans e.target.trans old hix
  obtain ⟨β,hβ,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hii
  rw [e.fixed β (hβ.trans hα).le] at im
  obtain rfl := isFunc_unique hmap ht im
  have h := (pair_mem_prod.mp (k.1 hix)).2
  exact pair_mem_compose.mpr ⟨tr _ hi hii,(e.elem.mem (e.source.trans _ hx h) hx).mp h,
    x,h,(take_pair.mp hix).1,pair_graphOn.mpr ⟨h,rfl⟩⟩

theorem push (hx : X ∈ M) (hr : R ∈ M) (hf : F ∈ W) (run : Run W γ.toZFSet X R F) :
    ∃ T ∈ W, Run W (j γ.toZFSet) (j X) (j R) T := by
  rw [e.fixed _ le_rfl]
  have h := e.target.compose_mem (e.sub e.level) (e.sub hx) (e.elem.maps hx) hf (e.graph X hx)
  refine ⟨_,h,compose_function run.1 (e.acts hx),?_⟩
  intro i hi y _ he
  obtain ⟨_,_,x,_,p,q⟩ := pair_mem_compose.mp he
  obtain rfl := (pair_graphOn.mp q).2
  have hix := run.read (isOrdinal_toZFSet γ).isTransitive hi p
  have hm := fst_in e.source.trans (e.source.trans _ hr hix)
  obtain ⟨k,s⟩ := e.push_initial hx hf run.1 hi
  exact ⟨_,e.elem.maps hm,k,fun _ hz => s hz,e.elem.entry e.source.trans e.target.trans hr hix⟩

theorem dc : HistoryDC M γ := by
  intro X hx R hr h
  have tot : Total W γ.toZFSet X R := by
    intro i hi f hf func
    obtain ⟨α,hα,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hi
    exact h _ hi f (e.short _ hα _ hx _ hf func) func
  obtain ⟨F,hf,run⟩ := solve e.target (isOrdinal_toZFSet γ) (e.sub e.level) (e.sub hx)
    (e.sub hr) (e.cover X hx) tot
  have code : Expressible (fun V (v : Fin 3 → Z) => ∃ t ∈ V, Run V (v 0) (v 1) (v 2) t) := by
    apply Expressible.bound
    apply run_code
  have ex : ∃ T ∈ M, Run M γ.toZFSet X R T :=
    (code.transfer e.elem e.source.trans e.target.trans ![γ.toZFSet,X,R]
      (by intro i; fin_cases i; exact e.level; exact hx; exact hr)).mpr (e.push hx hr hf run)
  obtain ⟨T,ht,r⟩ := ex
  exact ⟨T,ht,r.1,fun _ hi _ k => r.read (isOrdinal_toZFSet γ).isTransitive hi k⟩

end Reflection
end
end UniversalDet.Seed
