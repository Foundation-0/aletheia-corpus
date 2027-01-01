import Foundations.TowerChain

/-! A club of countable sets admitting least closed supersets projects
to a club on every smaller alphabet. The least hulls lift an *internal*
chain of traces to an internal increasing chain of witnesses. -/
namespace UniversalDet.Foundations.Tower
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}

def Least (H a b : Z) :=
  b ∈ H ∧ (∀ x ∈ a, x ∈ b) ∧ ∀ c ∈ H, (∀ x ∈ a, x ∈ c) → ∀ x ∈ b, x ∈ c

theorem Least.mono (u : Least H a x) (v : Least H b y) (k : a ⊆ b) : x ⊆ y :=
  fun _ h => u.2.2 _ v.1 (fun _ r => v.2.1 _ (k r)) _ h

theorem Least.unique (u : Least H a x) (v : Least H a y) : x = y := by
  ext z
  exact ⟨fun h => u.mono v (fun _ w => w) h,fun h => v.mono u (fun _ w => w) h⟩

theorem least_old (m : ModelsZF M) (hv : V ∈ M) (hh : H ∈ M)
    (f g : ℕ → Z) (hf : seqZ f ∈ M) (h : ∀ n, f n ∈ V)
    (k : ∀ n, Least H (f n) (g n)) : seqZ g ∈ M := by
  let T := filterPairs (prod omegaZ H) fun i y => ∃ a ∈ V, pair i a ∈ seqZ f ∧ Least H a y
  have e : seqZ g = T := by
    ext p
    constructor
    · intro hp
      obtain ⟨n,rfl⟩ := mem_range.mp hp
      exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega n,(k n).1⟩,
        _,h n,(seqZ_apply _ _ _).mpr rfl,k n⟩
    intro hp
    obtain ⟨i,hi,y,_,rfl⟩ := mem_prod.mp (mem_sep.mp hp).1
    obtain ⟨n,rfl⟩ := omegaZ_cases hi
    obtain ⟨a,_,p,q⟩ := (pair_filterPairs.mp hp).2
    obtain rfl := (seqZ_apply _ _ _).mp p
    exact (seqZ_apply _ _ _).mpr ((k n).unique q)
  rw [e]
  let i := fun j : Fin 3 => some (some (some j))
  have p : InModel M ![V,seqZ f,H] := by intro j; fin_cases j; exact hv; exact hf; exact hh
  apply table_mem m (m.product m.omega_mem hh) _ p _
    (fun _ v => ∃ a ∈ v (i 0), pair (v (some none)) a ∈ v (i 1) ∧ Least (v (i 2)) a (v none))
  · unfold Least
    firstOrder
  exact fun _ _ _ _ _ _ => Iff.rfl

structure Hulls (M U H : Z) : Prop extends ClosedUnbounded M U H where
  least : ∀ a ∈ CountableIn M U, ∃ b, Least H a b

def traces (M X H : Z) :=
  (CountableIn M X).sep fun a => ∃ b ∈ H, Restricts X b a

theorem traces_mem (m : ModelsZF M) (hx : X ∈ M) (hh : H ∈ M) :
    traces M X H ∈ M := by
  have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ b ∈ v (some 0), Restricts (v (some 1)) b (v none)) := by
    unfold Restricts
    firstOrder
  exact code.sep m (countable_in m hx) ![H,X] (by intro i; fin_cases i; exact hh; exact hx)

theorem count_mono (h : a ∈ CountableIn M X) (s : X ⊆ U) : a ∈ CountableIn M U :=
  mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr (fun _ e => s ((countable_parts h).2 e)),
    (countable_parts h).1⟩,countTest h⟩

theorem chain_iff {f : ℕ → Z} :
    x ∈ ⋃₀ (ZFSet.range f) ↔ ∃ n, x ∈ f n := by
  constructor
  · intro h
    obtain ⟨a,ha,l⟩ := mem_sUnion.mp h
    obtain ⟨n,rfl⟩ := mem_range.mp ha
    exact ⟨_,l⟩
  exact fun ⟨n,k⟩ => mem_sUnion.mpr ⟨_,mem_range.mpr ⟨n,rfl⟩,k⟩

theorem Hulls.project (m : ModelsZFC M) (hx : X ∈ M) (s : X ⊆ U)
    (h : Hulls M U H) : ClosedUnbounded M X (traces M X H) := by
  refine ⟨traces_mem m.1 hx h.member,by unfold traces; exact sep_subset,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,t⟩ := h.cofinal _ (count_mono ha s)
    exact ⟨_,mem_sep.mpr ⟨trace_count m.1 (h.domain hb) hx,_,hb,trace⟩,
      fun _ e => mem_inter.mpr ⟨t e,(countable_parts ha).2 e⟩⟩
  intro f hf k inc
  have l (n) := (mem_sep.mp (k n)).1
  choose g hg using fun n => h.least _ (count_mono (l n) s)
  have u := least_old m.1 (countable_in m.1 hx) h.member f g hf l hg
  have w := h.closed g u (fun n => (hg n).1) (fun n => (hg n).mono (hg _) (inc n))
  refine mem_sep.mpr ⟨count_chain m hx f hf l,_,w,?_,?_⟩
  · intro x e
    obtain ⟨n,r⟩ := chain_iff.mp e
    exact ⟨(countable_parts (l n)).2 r,chain_iff.mpr ⟨n,(hg n).2.1 _ r⟩⟩
  intro x e z
  obtain ⟨n,r⟩ := chain_iff.mp e
  obtain ⟨b,hb,v⟩ := (mem_sep.mp (k n)).2
  exact chain_iff.mpr ⟨n,v.2 _ ((hg n).2.2 _ hb (fun _ t => (v.1 _ t).2) _ r) z⟩

end
end UniversalDet.Foundations.Tower
