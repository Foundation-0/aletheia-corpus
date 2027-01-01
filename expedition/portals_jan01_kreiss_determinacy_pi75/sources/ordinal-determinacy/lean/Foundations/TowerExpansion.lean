import Foundations.TowerClosedList

/-! Extend a sample by evaluating every sampled function on the new
small coordinates. Closure under the list of pointwise lifts makes
each original operation available after this extension. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}

def hull (M K W a c : Z) := W.sep fun y =>
  ∃ f ∈ a, f ∈ book M K W ∧ ∃ x ∈ c, pair x y ∈ f

theorem hull_mem (m : ModelsZF M) (hk : K ∈ M) (hw : W ∈ M) (ha : a ∈ M) (hc : c ∈ M) :
    hull M K W a c ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ f ∈ v (some 0), f ∈ v (some 1) ∧ ∃ x ∈ v (some 2), pair x (v none) ∈ f) := by firstOrder
  exact e.sep m hw ![a,book M K W,c] (by
    intro i; fin_cases i; exact ha; exact book_mem m hk hw; exact hc)

theorem hull_count (m : ModelsZFC M) (hk : K ∈ M) (hw : W ∈ M) (s : K ⊆ W)
    (ha : a ∈ CountableIn M W) (hc : c ∈ CountableIn M K) :
    hull M K W a c ∈ CountableIn M W := by
  have am := (countable_parts ha).1
  have cm := (countable_parts hc).1
  have both := count_binary m ha (count_mono hc s)
  have z := lists_square m.1 (countable_parts both).1 (lists_of_count m.1 both)
  let J := book M K W
  let I := prod (a ∪ c) (a ∪ c)
  let H := filterPairs (prod I W) fun p y =>
    ∃ f ∈ J, ∃ x ∈ c, p = pair f x ∧ pair x y ∈ f
  have hi := m.1.product (m.1.un am cm) (m.1.un am cm)
  have hh : H ∈ M := by
    have v : InModel M ![J,c] := by intro j; fin_cases j; exact book_mem m.1 hk hw; exact cm
    let i := fun j : Fin 2 => some (some (some j))
    apply table_mem m.1 (m.1.product hi hw) _ v _
      (fun _ r => ∃ f ∈ r (i 0), ∃ x ∈ r (i 1), r (some none) = pair f x ∧ pair x (r none) ∈ f)
    · firstOrder
    exact fun _ _ _ _ _ _ => Iff.rfl
  have u : UniqueValues H := by
    intro p x y l r
    obtain ⟨_,f,hf,i,_,rfl,t⟩ := pair_filterPairs.mp l
    obtain ⟨_,_,_,_,_,e,q⟩ := pair_filterPairs.mp r
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact isFunc_unique (book_iff.mp hf).2 t q
  have e := hull_mem m.1 hk hw am cm
  apply count_of_lists m.1 e (by unfold hull; exact sep_subset)
  apply z.chain _ m.1 m.1.omega_mem hi e
  refine ⟨_,hh,u,?_⟩
  intro y hy
  obtain ⟨l,f,fa,hf,x,hx,t⟩ := mem_sep.mp hy
  have p : pair f x ∈ I := pair_mem_prod.mpr
    ⟨mem_union.mpr (.inl fa),mem_union.mpr (.inr hx)⟩
  exact ⟨_,p,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨p,l⟩,_,hf,_,hx,rfl,t⟩⟩

theorem closes_hull (j : book M K W ⊆ W) (t : Iterate K W (book M K W) R)
    (l : Closes R W a) (k : prod c c ⊆ c) : Closes R W (hull M K W a c) := by
  intro F hf x hx y hy z hz e
  obtain ⟨xm,f,fa,fj,u,hu,p⟩ := mem_sep.mp hx
  obtain ⟨ym,g,ga,gj,v,hv,q⟩ := mem_sep.mp hy
  obtain ⟨H,hH,r⟩ := t F hf
  obtain ⟨h,hj,w,d⟩ := r _ fj _ gj
  have a' := l _ hH _ fa _ ga _ (j hj) w
  have u' := (pair_mem_prod.mp ((book_iff.mp fj).2.1 p)).1
  have v' := (pair_mem_prod.mp ((book_iff.mp gj).2.1 q)).1
  exact mem_sep.mpr ⟨hz,_,a',hj,_,k (pair_mem_prod.mpr ⟨hu,hv⟩),
    d _ u' _ v' _ xm _ ym _ hz p q e⟩

end
end UniversalDet.Foundations.Tower
