import V3Invariant.Measure
namespace V3Invariant
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Search.Code.Small UniversalDet.Foundations
open UniversalDet.Foundations.Berkeley UniversalDet.Successor UniversalDet.Search.Code.Collapse
open CanonicalContinuum
noncomputable section
variable {M V X Y D A P R G H K W B C t p a x : Z} {κ δ η α β : UniversalDet.Ord}

open Foundation Descriptive
variable {T U Ω Θ α₀ : Z}

open CanonicalContinuum.Labels CanonicalContinuum.Definition
variable {ι τ : Type} {L S F Z₀ : Z} {φ : Form ι} {n : ℕ} {j : Z → Z}
open Boundary
variable {γ : UniversalDet.Ord} {Y₀ : Z}
variable {q u y z b i l : Z}

open Measure
variable {E R₀ F₀ : Z}
local notation "Λ" => κ.toZFSet
open TA
open CanonicalContinuum.Coding

theorem graph_function (f : Z → Z) (s : ∀ x ∈ X, f x ∈ Y) : IsFunc X Y (graphOn X f) := by
  constructor
  · intro z h
    obtain ⟨x,i,rfl⟩ := mem_graphOn.mp h
    exact pair_mem_prod.mpr ⟨i,s _ i⟩
  exact fun x i=>⟨_,pair_graphOn.mpr ⟨i,rfl⟩,fun _ h=>(pair_graphOn.mp h).2⟩

theorem strong (m : ModelsZFC M) (p : Cutoffs.Measurable M κ) : PowerBound M κ := by
  classical
  have m₁ := m.1
  obtain ⟨_,c,U,u⟩ := (Expanded.Normalize.measurable_iff m).mp p
  intro α h
  have k := c.1
  have a := Ordinal.toZFSet_mem_toZFSet_iff.mpr h
  have l := m.1.trans _ k a
  let Y := Matrix.space M α.toZFSet
  have y : Y ∈ M := m.1.power _ l
  have n : Y.Nonempty := ⟨∅,Matrix.in_space.mpr ⟨fun _ t=>(notMem_empty _ t).elim,m.1.empty⟩⟩
  obtain ⟨δ,d⟩ := CanonicalContinuum.Collapse.size_exists m y n
  obtain ⟨F,f,t,r⟩ := d.bijection m y n
  refine ⟨δ,?_,F,f,t⟩
  by_contra! w
  have g := Limit.Packing.sub w
  let col := fun i : Z=> (Λ).sep (fun x=>i ∈ ev F x)
  have b : Fn M col := by unfold col; model
  let row := fun i=> if col i ∈ U then col i else Λ \ col i
  have uh := u.internal
  have e : Fn M row := by
    unfold row
    apply Tm.branch
    · model
    · exact b
    model
  have j := graph_mem m.1 l e
  have v (i : Z) (s : i ∈ α.toZFSet) : row i ∈ U := by
    have z := m.1.trans _ l s
    unfold row
    split
    · assumption
    · exact (u.decides _ (mem_powers.mpr ⟨Rel.sep m.1 k (by model),sep_subset⟩)).resolve_left
        (by assumption)
  obtain ⟨S,q,i⟩ := u.complete_below m.1 (isOrdinal_toZFSet _) _ a _ j (graph_function _ v)
  obtain ⟨x,hx,s,_⟩ := u.toIsMeasure.somewhere q u.unit
  obtain ⟨z,hz,s',o⟩ := u.toIsMeasure.somewhere q (u.tails _ hx)
  have eq : ev F x = ev F z := by
    ext v
    by_cases l' : v ∈ α.toZFSet
    · have e := i v l' _ (pair_graphOn.mpr ⟨l',rfl⟩)
      have t₁ : x ∈ row v := e s
      have t₂ : z ∈ row v := e s'
      unfold row at t₁ t₂
      by_cases b : col v ∈ U
      · rw [ite_eq_left b] at t₁ t₂
        exact iff_of_true (mem_sep.mp t₁).2 (mem_sep.mp t₂).2
      rw [ite_eq_right b] at t₁ t₂
      exact iff_of_false (fun l=>(mem_sdiff.mp t₁).2 (mem_sep.mpr ⟨hx,l⟩))
        (fun l=>(mem_sdiff.mp t₂).2 (mem_sep.mpr ⟨hz,l⟩))
    exact iff_of_false (fun s=>l' ((Matrix.in_space.mp (value t.1 (g hx))).1 s))
      (fun s=>l' ((Matrix.in_space.mp (value t.1 (g hz))).1 s))
  have b := r x (g hx) z (g hz) _ (entry t.1 (g hx)) (by rw [eq]; exact entry t.1 (g hz))
  exact mem_irrefl _ (b ▸ (mem_sep.mp o).2)

theorem inaccessible (m : ModelsZFC M) (p : Cutoffs.Measurable M κ) :
    TA.Application.Inaccessible M κ := by
  have b : Omega.Big M κ := ⟨p.2.1,p.1,Expanded.Normalize.regular m p⟩
  exact ⟨b.uncountable,b.card,b.reg,fun _ h=>OwnMoves.short_level m b (strong m p) h⟩

theorem lists_rank (m : ModelsZFC M) (p : Cutoffs.Measurable M κ) :
    ∃ F ∈ M, Onto Λ (rankIn M κ) F := by
  have o := inaccessible m p
  have k := o.cardinal.1
  have u := m.1.rank_mem k
  have lim := o.cardinal.limit m.1 o.uncountable.le
  obtain ⟨R,r,g,h⟩ := OwnMoves.rank_table m.1 k
  have y : Limit.Packing.Lists M Λ (rankIn M κ) := by
    apply Magidor.list_union m o.cardinal o.uncountable.le u r g
    · intro i X e
      obtain ⟨α,l,rfl,rfl⟩ := (h _ _).mp e
      obtain ⟨β,a,F,f,t,d⟩ := o.ranks _ l
      exact ⟨_,a,_,f,isFunc_unique t,d⟩
    intro x e
    obtain ⟨i,w⟩ := rankIn_iff.mp e
    exact ⟨_,_,(h _ _).mpr ⟨_,lim.succ_lt w,rfl,rfl⟩,rankIn_iff.mpr ⟨i,Order.lt_succ _⟩⟩
  obtain ⟨_,f,v,q⟩ := y
  exact UniversalDet.Columns.total m.1 k u
    ⟨∅,rankIn_iff.mpr ⟨m.1.empty,by simpa using lim.pos⟩⟩ f v q

theorem Situation.measurable (d : Situation M) (w : Weak.Universal (J M)) (a : A ∈ J M)
    (h : OmegaOne M Λ) : Cutoffs.Measurable (Hod M A) κ :=
  V3Invariant.measurable d.inner.zf (dc d.m d.cnt d.u) w a (d.first.mp h)

end
end V3Invariant
