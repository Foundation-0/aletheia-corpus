import UniversalDet.ResponseArity
import UniversalDet.OmegaWalk

/-!
# A club of ordinals closed under all finite responses

The club itself is a set of the model. Its closure works at all
nonzero limit points, independently of cofinality. Unboundedness uses
an increasing internal ω-sequence and regularity inside W.
-/
namespace UniversalDet.Response
noncomputable section
open ZFSet Companion
variable {W K T I Y : Z} {κ α β : Ord} {σ : Strategy (Letter κ.toZFSet)}

def Bound (W w K T I Y : Z) :=
  ∀ n ∈ w, Arity W I K T n Y

def step (W K T : Z) :=
  filterPairs (prod K K) fun I Y => I ∈ Y ∧ Bound W omegaZ K T I Y

def closed (W K T : Z) := K.sep fun I => Bound W omegaZ K T I I

theorem step_mem (m : ModelsZF W) (hk : K ∈ W) (ht : T ∈ W) : step W K T ∈ W := by
  let k := fun j : Fin 3 => some (some (some j))
  have c : Expressible (fun M (v : Option (Option (Option (Fin 3))) → Z) =>
      v (some none) ∈ v none ∧ Bound M (v (k 0)) (v (k 1)) (v (k 2)) (v (some none)) (v none)) := by
    unfold Bound Arity; firstOrder
  obtain ⟨φ,e⟩ := c
  have hv : InModel W ![omegaZ,K,T] := by intro j; fin_cases j; exact m.omega_mem; exact hk; exact ht
  have h := m.product hk hk
  apply m.filter h _ _ hv φ
  intro _ a _ d _ f
  exact e _ m.trans _ _ (((hv.cons (m.trans _ h f)).cons a).cons d)

theorem closed_mem (m : ModelsZF W) (hk : K ∈ W) (ht : T ∈ W) : closed W K T ∈ W := by
  have c : Expressible (fun M (v : Option (Fin 3) → Z) =>
      Bound M (v (some 0)) (v (some 1)) (v (some 2)) (v none) (v none)) := by
    unfold Bound Arity; firstOrder
  exact c.sep m hk ![omegaZ,K,T] (by intro j; fin_cases j; exact m.omega_mem; exact hk; exact ht)

theorem bound_iff (m : ModelsZF W) (hk : κ.toZFSet ∈ W) (sub : I ⊆ κ.toZFSet) :
    Bound W omegaZ κ.toZFSet (strategyZ σ) I Y ↔
      ∀ l : List (Letter κ.toZFSet), (∀ a ∈ l, a.val ∈ I) → (σ l).val ∈ Y := by
  constructor
  · intro h l a
    apply h _ (natZ_in_omega l.length) _ (posZ_internal m hk l) _ _
      (σ l).property ((strategyZ_at σ l _).mpr rfl)
    refine ⟨?_,(posZ_isFunc l).2⟩
    intro z hz
    obtain ⟨i,hi,rfl⟩ := (posZ_mem_iff _ _).mp hz
    exact pair_mem_prod.mpr ⟨natZ_lt.mpr hi,a _ (List.getElem_mem hi)⟩
  · intro h n hn g _ fn x _ e
    obtain ⟨i,rfl⟩ := omegaZ_cases hn
    obtain ⟨l,_,rfl⟩ := posZ_onto fn
    rw [← same_pos sub l] at e
    rw [← (strategyZ_at _ _ _).mp e]
    apply h
    intro a ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ha
    exact y.property

theorem total (m : ModelsZF W) (b : Omega.Big W κ) (hs : strategyZ σ ∈ W) :
    ∀ x ∈ κ.toZFSet, ∃ y ∈ κ.toZFSet, pair x y ∈ step W κ.toZFSet (strategyZ σ) := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
  obtain ⟨δ,hδ,f⟩ := all_arities m b hi hs
  have lt := max_lt ((b.limit m).succ_lt hi) hδ
  have hy := Ordinal.toZFSet_mem_toZFSet_iff.mpr lt
  refine ⟨_,hy,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨hx,hy⟩,
    Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Order.lt_succ _).trans_le (le_max_left _ _)),?_⟩⟩
  intro n hn g hg fn y h link
  exact Limit.Packing.sub (le_max_right _ _) (f _ hn _ hg fn _ h link)

theorem finite_bound (lim : Order.IsSuccLimit α) (l : List (Letter K))
    (h : ∀ a ∈ l, a.val ∈ α.toZFSet) :
    ∃ β < α, ∀ a ∈ l, a.val ∈ β.toZFSet := by
  induction l with
  | nil =>
    obtain ⟨⟨x,hx,_⟩,_⟩ := (Limit.noLast_iff α).mpr lim
    obtain ⟨i,hi,_⟩ := Ordinal.mem_toZFSet_iff.mp hx
    exact ⟨i,hi,by simp⟩
  | cons x l ih =>
    obtain ⟨i,hi,t⟩ := Ordinal.mem_toZFSet_iff.mp (h x (List.mem_cons_self ..))
    obtain ⟨β,hβ,e⟩ := ih (fun _ a => h _ (List.mem_cons_of_mem _ a))
    refine ⟨_,max_lt (lim.succ_lt hi) hβ,?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl|p
    · rw [← t]
      exact Ordinal.toZFSet_mem_toZFSet_iff.mpr
        ((Order.lt_succ _).trans_le (le_max_left _ _))
    · exact Limit.Packing.sub (le_max_right _ _) (e a p)

/-- A single closure-point argument handles both the ω-walk and
ordinary limit points of the response club. -/
theorem point (m : ModelsZF W) (b : Omega.Big W κ) (ha : α < κ)
    (lim : Order.IsSuccLimit α)
    (cof : ∀ β < α, ∃ I ∈ α.toZFSet, ∃ Y ∈ α.toZFSet, β.toZFSet ∈ I ∧
      Bound W omegaZ κ.toZFSet (strategyZ σ) I Y) :
    α.toZFSet ∈ closed W κ.toZFSet (strategyZ σ) := by
  refine mem_sep.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr ha,
    (bound_iff m b.card.1 (Limit.Packing.sub ha.le)).mpr ?_⟩
  intro l hl
  obtain ⟨β,hβ,t⟩ := finite_bound lim l hl
  obtain ⟨I,hi,Y,hy,e,f⟩ := cof β hβ
  have o := isOrdinal_toZFSet α
  have sub : I ⊆ κ.toZFSet := fun _ a => Limit.Packing.sub ha.le (o.isTransitive _ hi a)
  exact o.isTransitive _ hy ((bound_iff m b.card.1 sub).mp f l
    (fun x hx => (o.mem hi).isTransitive _ e (t x hx)))

theorem club (m : ModelsZFC W) (card : CardinalIn W κ) (big : Ordinal.omega0 < κ)
    (reg : Iteration.RegularBound W κ) (σ : Strategy (Letter κ.toZFSet)) (hs : strategyZ σ ∈ W) :
    ∃ C, Omega.Club W κ C ∧ ∀ α < κ, α.toZFSet ∈ C →
      ∀ l : List (Letter κ.toZFSet), (∀ x ∈ l, x.val ∈ α.toZFSet) → (σ l).val ∈ α.toZFSet := by
  have b : Omega.Big W κ := ⟨card,big,reg⟩
  refine ⟨_,⟨closed_mem m.1 card.1 hs,sep_subset,?_,?_⟩,?_⟩
  · intro β hβ
    obtain ⟨α,ha,lt,k,f⟩ := Omega.walk m b (step_mem m.1 card.1 hs) (total m.1 b hs)
      (fun _ _ _ _ t => (pair_filterPairs.mp t).2.1) hβ
    refine ⟨α,ha,lt,point m.1 b ha k.1 ?_⟩
    intro i hi
    obtain ⟨y,a,z,d,e,h⟩ := f _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr hi)
    exact ⟨y,a,z,d,e,(pair_filterPairs.mp h).2.2⟩
  · intro α ha lim c
    apply point m.1 b ha lim
    intro i hi
    obtain ⟨j,hj,lt,h⟩ := c i hi
    have y := Ordinal.toZFSet_mem_toZFSet_iff.mpr hj
    exact ⟨_,y,_,y,Ordinal.toZFSet_mem_toZFSet_iff.mpr lt,(mem_sep.mp h).2⟩
  · intro α ha h
    exact (bound_iff m.1 card.1 (Limit.Packing.sub ha.le)).mp (mem_sep.mp h).2

end
end UniversalDet.Response
