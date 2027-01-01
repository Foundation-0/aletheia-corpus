import UniversalDet.LimitDown
import UniversalDet.LimitApprox
import UniversalDet.ComparisonHullCollapse
import UniversalDet.IterationRank

/-!
# High ambient elementary maps with named parameters

The ambient source M is transitive and countable. The eventual ground K
is a member of M. It is K, not the entire higher source, whose ZF axioms
will be transferred. The extra predicate expansions are optional.
-/
namespace UniversalDet.Limit
noncomputable section
open ZFSet Comparison.Hull Order

structure Map (M N : Z) (π : Z → Z) : Prop where
  left : M.IsTransitive
  right : N.IsTransitive
  count : (M : Set Z).Countable
  elem : Elementary (fun _ => False) M N π
  omega : omegaZ ∈ M
  fix : π omegaZ = omegaZ

def Named (M : Z) (π : Z → Z) (x : Z) : Prop := ∃ y ∈ M, π y = x

def Expanded (M N : Z) (π : Z → Z) (S : Z → Prop) : Prop :=
  ∀ (n : ℕ) (p : Form (Fin n)) (v : Fin n → Z), InModel M v →
    (p.sat M (S ∘ π) v ↔ p.sat N S (π ∘ v))

/-- Include all finite ordinals as well as ω before collapsing. -/
theorem map_in {N : Z} (hn : N.IsTransitive) (hw : omegaZ ∈ N)
    {a : Set Z} (ha : a ⊆ (N : Set Z)) (hc : a.Countable)
    (P : ℕ → Z → Prop) :
    ∃ (M : Z) (π : Z → Z), Map M N π ∧ (∀ x ∈ a, Named M π x) ∧
      ∀ i, Expanded M N π (P i) := by
  let b := insert omegaZ (a ∪ Set.range natZ)
  have hb : b ⊆ (N : Set Z) := by
    rintro x (rfl|h|⟨i,rfl⟩)
    · exact hw
    · exact ha h
    · exact hn _ hw (natZ_in_omega i)
  have bc : b.Countable := (hc.union (Set.countable_range _)).insert _
  let Q : ℕ → Z → Prop := fun i => Nat.casesOn (motive := fun _ => Z → Prop) i (fun _ => False) P
  obtain ⟨H,sub,inside,cnt,all⟩ := countable_many N Q hb bc
  have he := trace_extensional hn sub (all 0).1
  have hwH : omegaZ ∈ H := inside (Set.mem_insert _ _)
  have fixn (i : ℕ) : collapse H (natZ i) = natZ i := by
    apply fixed H (isOrdinal_toZFSet Ordinal.omega0).isTransitive _ _ (natZ_in_omega i)
    intro x hx
    obtain ⟨k,rfl⟩ := omegaZ_cases hx
    exact inside (Or.inr (Or.inr ⟨k,rfl⟩))
  have ew : collapse H omegaZ = omegaZ := by
    ext x
    rw [mem_collapse]
    constructor
    · rintro ⟨y,hy,_,rfl⟩
      obtain ⟨k,rfl⟩ := omegaZ_cases hy
      rwa [fixn]
    · intro hx
      obtain ⟨k,rfl⟩ := omegaZ_cases hx
      exact ⟨_,natZ_in_omega k,inside (Or.inr (Or.inr ⟨k,rfl⟩)),fixn k⟩
  have exp (i : ℕ) : Expanded (model H) N (uncollapse H) (Q i) := by
    intro n p v hv
    apply (uncollapse_sat (S := Q i) he p v hv).trans
    exact tv_sat sub (all i).1 p _ (fun k => (uncollapse_spec (hv k)).1)
  refine ⟨model H,uncollapse H,⟨transitive H,hn,model_countable cnt,⟨?_,exp 0⟩,
    mem_model.mpr ⟨_,hwH,ew⟩,?_⟩,?_,fun i => exp (i+1)⟩
  · exact fun _ hx => sub (uncollapse_spec hx).1
  · exact (congrArg (uncollapse H) ew.symm).trans (uncollapse_collapse he hwH)
  · intro x hx
    have hH : x ∈ H := inside (Or.inr (Or.inl hx))
    exact ⟨_,mem_model.mpr ⟨_,hH,rfl⟩,uncollapse_collapse he hH⟩

/-- Choose a sufficiently high ambient rank for all the named sets. -/
theorem high_map {a : Set Z} (hc : a.Countable) (P : ℕ → Z → Prop) :
    ∃ (M N : Z) (π : Z → Z), Map M N π ∧ (∀ x ∈ a, Named M π x) ∧
      ∀ i, Expanded M N π (P i) := by
  let b := insert omegaZ a
  have : Countable b := hc.insert _
  let η := ⨆ x : b, x.val.rank + 1
  have hi (x : Z) (hx : x ∈ b) : x ∈ vonNeumann η :=
    mem_vonNeumann.mpr (Ordinal.lt_iSup_add_one (fun x : b => x.val.rank) ⟨x,hx⟩)
  obtain ⟨M,π,e⟩ := map_in (a := a) (isTransitive_vonNeumann η) (hi _ (Or.inl rfl))
    (fun x hx => hi x (Or.inr hx)) hc P
  exact ⟨M,_,π,e⟩

namespace Map
variable {M N X Y A : Z} {π : Z → Z} (e : Map M N π)
include e

theorem inj (hx : X ∈ M) (hy : Y ∈ M) : π X = π Y → X = Y := by
  let v : Fin 2 → Z := ![X,Y]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  exact (e.elem.2 2 (.eq 0 1) v hv).mpr

theorem subset (hx : X ∈ M) (hy : Y ∈ M) : X ⊆ Y ↔ π X ⊆ π Y := by
  have p : Expressible (fun _ (v : Fin 2 → Z) => ∀ z ∈ v 0, z ∈ v 1) := by firstOrder
  let v : Fin 2 → Z := ![X,Y]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  have h := p.transfer e.elem e.left e.right v hv
  exact ⟨fun sub _ hy' => h.mp (fun _ hz => sub hz) _ hy',
    fun sub _ hy' => h.mpr (fun _ hz => sub hz) _ hy'⟩

theorem tr (hx : X ∈ M) (t : (π X).IsTransitive) : X.IsTransitive := by
  intro y hy z hz
  have hm := e.left _ hx hy
  exact (e.elem.mem (e.left _ hm hz) hx).mpr
    (t _ ((e.elem.mem hm hx).mp hy) ((e.elem.mem (e.left _ hm hz) hm).mp hz))

theorem zf (hx : X ∈ M) (t : ModelsZF (π X)) : ModelsZF X :=
  Down.model (Iteration.restriction e.elem e.left e.right hx) (e.tr hx t.trans) t
    ((e.elem.mem e.omega hx).mpr (e.fix.symm ▸ t.omega_mem))

theorem ordinal (hx : X ∈ M) : X.IsOrdinal ↔ (π X).IsOrdinal := by
  have p : Expressible (fun _ (v : Fin 1 → Z) =>
      ∀ u ∈ v 0, ∀ w ∈ u, w ∈ v 0 ∧ ∀ z ∈ w, z ∈ u) := by firstOrder
  rw [Iteration.ordinal_iff,Iteration.ordinal_iff]
  exact p.transfer e.elem e.left e.right (fun _ => X) (fun _ => hx)

theorem reads (hx : X ∈ M) (hy : Y ∈ M) :
    (∃ u ∈ M, pair X u ∈ Y) ↔ ∃ v ∈ N, pair (π X) v ∈ π Y := by
  have p : Expressible (fun W (r : Fin 2 → Z) => ∃ u ∈ W, pair (r 0) u ∈ r 1) := by
    firstOrder
  let v : Fin 2 → Z := ![X,Y]
  have hv : InModel M v := by
    intro i
    fin_cases i
    · exact hx
    · exact hy
  exact p.transfer e.elem e.left e.right v hv

theorem graph {f : Z → Z} (hg : Named M π (graphOn A f)) (hx : X ∈ M)
    (h : π X ∈ A) : Named M π (f (π X)) := by
  obtain ⟨G,hG,eq⟩ := hg
  have hpair : pair (π X) (f (π X)) ∈ π G := by
    rw [eq]
    exact pair_graphOn.mpr ⟨h,rfl⟩
  obtain ⟨u,hu,hp⟩ := (e.reads hx hG).mpr
    ⟨_,snd_in e.right (e.right _ (e.elem.maps hG) hpair),hpair⟩
  have hp' := e.elem.entry e.left e.right hG hp
  rw [eq] at hp'
  exact ⟨u,hu,(pair_graphOn.mp hp').2⟩

end Map
end
end UniversalDet.Limit
