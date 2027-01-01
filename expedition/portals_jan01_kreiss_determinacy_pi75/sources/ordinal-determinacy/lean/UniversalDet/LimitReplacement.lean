import UniversalDet.LimitNames

/-!
# Replacement in the bounded rank of the prefix world

Use a small ground set of names covering the domain. Rank bounds are
found by applying regularity to a first-order test about this set, the
valuation graph and the functional relation in the bounded rank.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Forcing Iteration
variable {D V G W X Y : Z} {κ : Ord} {n : ℕ}

theorem relation_mem (m : ModelsZF V) (hw : W ∈ V) (hx : X ∈ V)
    (p : Form (Option (Option (Fin n)))) (v : Fin n → Z) (hv : InModel V v) :
    filterPairs (prod X W) (fun x y => Holds W p (bindVar y (bindVar x v))) ∈ V := by
  let w : Fin (n+1) → Z := Fin.cases W v
  let r : Option (Option (Option (Fin (n+1)))) := some (some (some 0))
  let f : Option (Option (Fin n)) → Option (Option (Option (Fin (n+1)))) :=
    Option.map (Option.map (some ∘ Fin.succ))
  apply m.filter (m.product hx hw) _ w (in_front hw hv) (relativize r f p)
  intro x _ y _ z _
  have e := sat_relativize (m.trans _ hw) p r f (bindVar y (bindVar x (bindVar z w))) rfl
  have eq : bindVar y (bindVar x (bindVar z w)) ∘ f = bindVar y (bindVar x v) := by
    funext i
    rcases i with _ | (_ | j) <;> rfl
  rwa [eq] at e

def Reached (V : Z) (v : Env (Fin 3)) (t i : Z) : Prop :=
  ∃ x ∈ v 0, pair t x ∈ v 1 ∧ ∃ B ∈ V, Hierarchy.Value V i B ∧ ∃ y ∈ B, pair x y ∈ v 2

theorem reached_code : Forcing.Definable Reached := by
  intro α f t i
  unfold Reached
  apply Expressible.bounded
  apply Expressible.conj
  · apply Expressible.link
  apply Expressible.bound
  apply Expressible.conj
  · apply Hierarchy.code_value
  · firstOrder

namespace BoundedExtension
variable (e : BoundedExtension D V G κ)
include e

theorem cut : rankIn V κ ∈ V := e.model.rank_mem (e.ground e.high)

theorem rank_bound (subs : LocalSubsets D G κ) (hx : X ∈ rankIn V κ)
    (hy : Y ∈ V) {H : Z} (hh : H ∈ V) (unique : UniqueValues H)
    (covers : ∀ y ∈ Y, y ∈ rankIn V κ ∧ ∃ x ∈ X, pair x y ∈ H) :
    Y ∈ rankIn V κ := by
  obtain ⟨xv,xr⟩ := rankIn_iff.mp hx
  obtain ⟨i,hi,hit⟩ := e.sizes subs xr
  let A := graphOn (rankIn D κ) (val G)
  let v := ![X,A,H]
  have hv : InModel V v := by
    intro j
    fin_cases j
    · exact xv
    · exact e.graph
    · exact hh
  obtain ⟨b,hb,upper⟩ := e.bound reached_code hv (e.rank hi)
  apply rankIn_iff.mpr
  refine ⟨hy,lt_of_le_of_lt (rank_le_iff.mpr ?_) hb⟩
  intro y h
  obtain ⟨hyr,x,hx',hxy⟩ := covers y h
  obtain ⟨t,ht,rfl⟩ := hit x (rankIn_iff.mpr ⟨e.model.trans _ xv hx',rank_lt_of_mem hx'⟩)
  have ht' := rankIn_trans e.base.trans κ _ (e.rank hi) ht
  obtain ⟨yv,yr⟩ := rankIn_iff.mp hyr
  have ys := e.limit.succ_lt yr
  obtain ⟨hr,r⟩ := Hierarchy.built e.model (e.ground (e.ordinal ys))
  obtain ⟨j,hj,z,_,hz,B,hB,s,u,hu,he⟩ := upper t ht
    ⟨_,ys,_,hx',pair_graphOn.mpr ⟨ht',rfl⟩,_,hr,r,y,
      rankIn_iff.mpr ⟨yv,Order.lt_succ _⟩,hxy⟩
  obtain rfl := Hierarchy.value_eq e.model.trans hB s
  have hz' : z = val G t := (pair_graphOn.mp hz).2
  subst z
  have eq : y = u := unique hxy he
  rw [eq]
  exact (rankIn_iff.mp hu).2.trans hj

theorem replaces (subs : LocalSubsets D G κ) : Replaces (rankIn V κ) := by
  intro k p v hv X hx uniq
  let W := rankIn V κ
  let T (x y : Z) := Holds W p (bindVar y (bindVar x v))
  let Y := W.sep (fun y => ∃ x ∈ X, T x y)
  let H := filterPairs (prod X W) T
  have hv' : InModel V v := fun i => (rankIn_iff.mp (hv i)).1
  have hX := (rankIn_iff.mp hx).1
  have hy : Y ∈ V := image_rank e.model e.cut hX p v hv'
  have hh : H ∈ V := relation_mem e.model e.cut hX p v hv'
  have u : UniqueValues H := by
    intro x y z a b
    obtain ⟨a,t⟩ := pair_filterPairs.mp a
    obtain ⟨b,t'⟩ := pair_filterPairs.mp b
    obtain ⟨xa,ya⟩ := pair_mem_prod.mp a
    exact (uniq _ xa).unique ⟨ya,t⟩ ⟨(pair_mem_prod.mp b).2,t'⟩
  refine ⟨Y,e.rank_bound subs hx hy hh u ?_,fun _ => mem_sep⟩
  intro y h
  obtain ⟨yw,x,xh,hxy⟩ := mem_sep.mp h
  exact ⟨yw,x,xh,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨xh,yw⟩,hxy⟩⟩

end BoundedExtension
end
end UniversalDet.Limit
