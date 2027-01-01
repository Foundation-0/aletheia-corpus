import UniversalDet.SeedNames
import UniversalDet.SeedCritical

/-! Sufficient local hypotheses for lifting a full-history run.
No elementary substructure or wellordering is assumed in the source.
In particular the large ground need only contain the graphs on sets,
never the full embedding. -/
namespace UniversalDet.Seed
open ZFSet Iteration Forcing
noncomputable section
variable {M N V W g h X : Z} {j l : Z → Z} {γ δ : Ord}

theorem lift_graph (m : ModelsZF M) (w : ModelsZF W)
    (mn : M ⊆ N) (nw : N ⊆ W) (vw : V ⊆ W) (hg : g ∈ W) (hh : h ∈ W)
    (e : Elementary (fun _ => False) M N j) (code : ∀ A ∈ M, graphOn A j ∈ N)
    (ev : Evaluates M V g) (a : Elementary (fun _ => False) V W l)
    (com : ∀ t ∈ M, l (val g t) = val h (j t)) (hx : X ∈ V) :
    graphOn X l ∈ W := by
  obtain ⟨A,ha,space⟩ := name_space m ev hx
  have ha' := nw (mn ha)
  have hb := nw (e.maps ha)
  let R := graphOn A j
  let F := graphOn A (val g)
  let G := graphOn (j A) (val h)
  have hr : R ∈ W := nw (code _ ha)
  have hf : F ∈ W := val_graph w ha' hg
  have hg' : G ∈ W := val_graph w hb hh
  let rel := fun x y : Z => ∃ t ∈ A, ∃ u ∈ j A,
    pair t u ∈ R ∧ pair t x ∈ F ∧ pair u y ∈ G
  have eq : graphOn X l = filterPairs (prod X (l X)) rel := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hX,rfl⟩ := mem_graphOn.mp hz
      obtain ⟨t,ht,rfl⟩ := space x hX
      have hu := (e.mem (m.trans _ ha ht) ha).mp ht
      have hV := (ev _).mpr ⟨t,m.trans _ ha ht,rfl⟩
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hX,(a.mem hV hx).mp hX⟩,t,ht,_,hu,
        pair_graphOn.mpr ⟨ht,rfl⟩,pair_graphOn.mpr ⟨ht,rfl⟩,
        pair_graphOn.mpr ⟨hu,com t (m.trans _ ha ht)⟩⟩
    · intro hz
      obtain ⟨p,x,y,rfl,t,ht,u,_,htu,htx,huy⟩ := mem_sep.mp hz
      change pair t u ∈ graphOn A j at htu
      change pair t x ∈ graphOn A (val g) at htx
      change pair u y ∈ graphOn (j A) (val h) at huy
      rw [(pair_graphOn.mp htu).2] at huy
      exact pair_graphOn.mpr ⟨(pair_mem_prod.mp p).1,by
        rw [(pair_graphOn.mp htx).2,(pair_graphOn.mp huy).2,com _ (m.trans _ ha ht)]⟩
  rw [eq]
  let v := ![A,j A,R,F,G]
  have hv : InModel W v := by
    intro i; fin_cases i; exact ha'; exact hb; exact hr; exact hf; exact hg'
  let k := fun i : Fin 5 => some (some (some i))
  have formula : Expressible (fun _ (r : Option (Option (Option (Fin 5))) → Z) =>
      ∃ t ∈ r (k 0), ∃ u ∈ r (k 1), pair t u ∈ r (k 2) ∧
        pair t (r (some none)) ∈ r (k 3) ∧ pair u (r none) ∈ r (k 4)) := by firstOrder
  obtain ⟨φ,hφ⟩ := formula
  have bound := w.product (vw hx) (a.maps hx)
  apply w.filter bound _ v hv φ
  intro x hX y hy z hz
  exact hφ W w.trans _ (bindVar y (bindVar x (bindVar z v)))
    (((hv.cons (w.trans _ bound hz)).cons hX).cons hy)

structure Access (M N V W g h : Z) (γ : Ord) : Prop where
  ground : ModelsZF M
  larger : ModelsZF N
  first : PrefixExtension M g V
  second : PrefixExtension N h W
  nested : M ⊆ N
  localSets : ∀ A ∈ M, ∀ x ∈ N, x ⊆ A → x ∈ M
  small : ∀ A ∈ M, Covered W A
  old : ∀ α < γ, ∀ f ∈ W, IsFunc α.toZFSet N f → f ∈ N
  low : γ.toZFSet ∈ M
  generic : g ∈ W

namespace Access
variable (d : Access M N V W g h γ)
include d

theorem sub : V ⊆ W :=
  evaluations_subset d.first.evaluates d.second.model
    (fun _ k => d.second.ground (d.nested k)) d.generic

theorem cover (hx : X ∈ V) : Covered W X := by
  obtain ⟨A,ha,space⟩ := name_space d.ground d.first.evaluates hx
  exact covered_val d.second.model (d.second.ground (d.nested ha)) (d.sub hx) d.generic
    (d.small A ha) space

theorem short {α : Ord} (lt : α < γ) (hx : X ∈ V) {F : Z}
    (hf : F ∈ W) (funF : IsFunc α.toZFSet X F) : F ∈ V := by
  obtain ⟨A,ha,space⟩ := name_space d.ground d.first.evaluates hx
  have hi := d.ground.trans _ d.low (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have ha' := d.second.ground (d.nested ha)
  obtain ⟨f,k,func,eq⟩ := select_names d.second.model (d.sub (d.first.ground hi))
    (d.sub hx) ha' hf d.generic funF (d.small _ ha) space
  have old : f ∈ N := by
    apply d.old _ lt _ k
    refine ⟨?_,func.2⟩
    intro t ht
    obtain ⟨a,h,b,hb,rfl⟩ := mem_prod.mp (func.1 ht)
    exact pair_mem_prod.mpr ⟨h,d.nested (d.ground.trans _ ha hb)⟩
  have hfm := d.localSets _ (d.ground.product hi ha) _ old func.1
  rw [eq]
  exact d.first.model.compose_mem (d.first.ground hi) (d.first.ground ha) hx
    (d.first.ground hfm) (val_graph d.first.model (d.first.ground ha) d.first.generic)

theorem reflect (e : Elementary (fun _ => False) M N j) (code : ∀ A ∈ M, graphOn A j ∈ N)
    (a : Elementary (fun _ => False) V W l) (fixed : ∀ i ≤ γ, l i.toZFSet = i.toZFSet)
    (com : ∀ t ∈ M, l (val g t) = val h (j t)) : HistoryDC V γ := by
  apply Reflection.dc (W := W) (j := l)
  exact ⟨d.first.model,d.second.model,d.sub,a,d.first.ground d.low,fixed,
    fun _ hx => lift_graph d.ground d.second.model d.nested d.second.ground d.sub
      d.generic d.second.generic e code d.first.evaluates a com hx,
    fun _ hx => d.cover hx,fun _ lt _ hx _ hf k => d.short lt hx hf k⟩

end Access
end
end UniversalDet.Seed
