import UniversalDet.FinalModel

/-!
# A single order for a set of forcing notions

Take the lottery sum of all internal preorders on A. Its top is
the empty set. The chosen tag records the whole ground relation.
-/
namespace UniversalDet.Bound.Lottery
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {M A R S p q u v : Z}

def valid (A R : Z) : Prop :=
  (∀ i ∈ A, pair i i ∈ R) ∧
    ∀ i ∈ A, ∀ j ∈ A, ∀ k ∈ A, pair i j ∈ R → pair j k ∈ R → pair i k ∈ R

def orders (M A : Z) := ((prod A A).powerset ∩ M).sep (valid A)
def sum (M A : Z) := insert (∅ : Z) (prod (orders M A) A)
def le (M A p q : Z) : Prop :=
  q = ∅ ∨ ∃ R ∈ orders M A, ∃ i ∈ A, ∃ j ∈ A, p = pair R i ∧ q = pair R j ∧ pair i j ∈ R

def relation (M A : Z) := filterPairs (prod (sum M A) (sum M A)) (le M A)

theorem orders_mem (m : ModelsZF M) (ha : A ∈ M) : orders M A ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 1) → Z) => valid (v (some 0)) (v none)) := by
    unfold valid; firstOrder
  exact c.sep m (m.power _ (m.product ha ha)) (fun _ => A) (fun _ => ha)

theorem mem_orders (ha : A ∈ M) : R ∈ orders M A ↔ GroundOrder M A R := by
  rw [orders,mem_sep,mem_inter,mem_powerset]
  constructor
  · rintro ⟨⟨d,r⟩,f,t⟩
    exact ⟨ha,r,d,f,fun _ _ _ k l => t _ (pair_mem_prod.mp (d k)).1 _
      (pair_mem_prod.mp (d k)).2 _ (pair_mem_prod.mp (d l)).2 k l⟩
  intro h
  exact ⟨⟨h.domain,h.order⟩,h.refl,fun _ _ _ _ _ _ => h.trans _ _ _⟩

theorem sum_mem (m : ModelsZF M) (ha : A ∈ M) : sum M A ∈ M :=
  m.adjoin m.empty (m.product (orders_mem m ha) ha)

theorem rel_mem (m : ModelsZF M) (ha : A ∈ M) : relation M A ∈ M := by
  let k := fun i : Fin 3 => some (some (some i))
  have c : Expressible (fun _ (v : Option (Option (Option (Fin 3))) → Z) =>
    v none = v (k 0) ∨ ∃ R ∈ v (k 1), ∃ i ∈ v (k 2), ∃ j ∈ v (k 2),
      v (some none) = pair R i ∧ v none = pair R j ∧ pair i j ∈ R) := by firstOrder
  obtain ⟨p,e⟩ := c
  have hv : InModel M ![(∅ : Z),orders M A,A] := by
    intro i; fin_cases i; exact m.empty; exact orders_mem m ha; exact ha
  have hp := m.product (sum_mem m ha) (sum_mem m ha)
  apply m.filter hp _ _ hv p
  intro x hx y hy z hz
  exact e M m.trans (fun _ => False) _ (((hv.cons (m.trans _ hp hz)).cons hx).cons hy)

theorem tag (h : R ∈ orders M A) (k : p ∈ A) : pair R p ∈ sum M A :=
  mem_insert_of_mem _ (pair_mem_prod.mpr ⟨h,k⟩)

theorem nonempty (R p : Z) : pair R p ≠ ∅ := by
  have h : ({R} : Z) ∈ pair R p := mem_pair.mpr (.inl rfl)
  exact fun e => notMem_empty _ (e ▸ h)

theorem step : relates (relation M A) p q ↔ p ∈ sum M A ∧ q ∈ sum M A ∧ le M A p q := by
  rw [relates,relation,pair_filterPairs,pair_mem_prod,and_assoc]

theorem branch (h : R ∈ orders M A) (a : p ∈ A) (b : q ∈ A) (e : relates R p q) :
    relates (relation M A) (pair R p) (pair R q) :=
  step.mpr ⟨tag h a,tag h b,.inr ⟨_,h,_,a,_,b,rfl,rfl,e⟩⟩

theorem below (e : relates (relation M A) u (pair R q)) :
    ∃ p ∈ A, u = pair R p ∧ relates R p q := by
  obtain ⟨_,_,k⟩ := step.mp e
  obtain ⟨_,_,p,hp,_,_,a,b,t⟩ := k.resolve_left (nonempty _ _)
  obtain ⟨rfl,rfl⟩ := pair_inj.mp b
  exact ⟨p,hp,a,t⟩

theorem above (e : relates (relation M A) (pair R p) u) :
    u = ∅ ∨ ∃ q ∈ A, u = pair R q ∧ relates R p q := by
  rcases (step.mp e).2.2 with k|⟨_,_,_,_,q,hq,a,b,t⟩
  · exact .inl k
  obtain ⟨rfl,rfl⟩ := pair_inj.mp a
  exact .inr ⟨q,hq,b,t⟩

theorem top (M A : Z) : IsTop (sum M A) (relation M A) ∅ :=
  ⟨mem_insert _ _,fun _ h => step.mpr ⟨h,mem_insert _ _,.inl rfl⟩⟩

theorem order (m : ModelsZF M) (ha : A ∈ M) :
    GroundOrder M (sum M A) (relation M A) := by
  refine ⟨sum_mem m ha,rel_mem m ha,by unfold relation filterPairs; exact sep_subset,?_,?_⟩
  · intro x hx
    rcases mem_insert_iff.mp hx with rfl|h
    · exact (top M A).2 _ (top M A).1
    obtain ⟨R,hr,i,hi,rfl⟩ := mem_prod.mp h
    exact branch hr hi hi (((mem_orders ha).mp hr).refl _ hi)
  intro x y z u v
  obtain ⟨_,hz,k⟩ := step.mp v
  rcases k with rfl|⟨R,hr,i,hi,j,hj,rfl,rfl,t⟩
  · exact (top M A).2 _ (step.mp u).1
  obtain ⟨p,hp,rfl,e⟩ := below u
  exact branch hr hp hj (((mem_orders ha).mp hr).trans _ _ _ e t)

end
end UniversalDet.Bound.Lottery
