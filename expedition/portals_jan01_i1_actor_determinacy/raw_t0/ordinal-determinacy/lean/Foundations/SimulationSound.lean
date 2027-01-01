import Foundations.SimulationTruth

/-! Extract an internal graph and verify the original Lean definition
of elementarity, uniformly over every arity and formula. -/
namespace UniversalDet.Foundations.Simulation
noncomputable section
open ZFSet OrdinalDefinition
variable {W M X Y G : Z} {n : ℕ}

theorem realize (cx : Complete W X) (v : Fin n → Z) (hv : InModel X v) :
    ∃ p ∈ W, IsFunc (natZ n) X p ∧ Fits Fin.val v p := by
  induction n with
  | zero =>
    refine ⟨∅,cx.1,?_,fun i => i.elim0⟩
    rw [show natZ 0 = ∅ by simp [natZ]]
    exact ⟨fun _ k => (notMem_empty _ k).elim,fun _ k => (notMem_empty _ k).elim⟩
  | succ n ih =>
    obtain ⟨p,h,u,fit⟩ := ih (v ∘ Fin.castSucc) (fun i => hv _)
    have last := hv (Fin.last n)
    refine ⟨_,cx.2 n p h u _ last,extend u last,?_⟩
    intro i
    induction i using Fin.lastCases with
    | last => exact mem_insert _ _
    | cast i => exact mem_insert_of_mem _ (fit i)

theorem sound (m : ModelsZF M) (hx : X ∈ M) (hy : Y ∈ M) (hg : G ∈ M)
    (t : W.IsTransitive) (hw : omegaZ ∈ W)
    (cx : Complete W X) (cy : Complete W Y) (test : Test W omegaZ G X Y) :
    ∃ j : Z → Z, graphOn X j ∈ M ∧ Elementary (fun _ => False) X Y j ∧
      ∀ x ∈ X, ∀ y ∈ Y, pair x y ∈ G → j x = y := by
  classical
  obtain ⟨total,uniq,_,correct,act⟩ := test.1
  let j := fun x => if h : x ∈ X then Classical.choose (total x h) else ∅
  have spec (x) (h : x ∈ X) : j x ∈ Y ∧ pair x (j x) ∈ G := by
    simp only [j, h, ↓reduceDIte]
    exact Classical.choose_spec (total x h)
  have read (x) (h : x ∈ X) (y) (k : y ∈ Y) (entry : pair x y ∈ G) : j x = y :=
    uniq x h _ (spec x h).1 _ k (spec x h).2 entry
  have eq : graphOn X j = (prod X Y).sep (· ∈ G) := by
    ext z
    rw [mem_graphOn,mem_sep]
    constructor
    · rintro ⟨x,h,rfl⟩
      exact ⟨pair_mem_prod.mpr ⟨h,(spec x h).1⟩,(spec x h).2⟩
    rintro ⟨u,d⟩
    obtain ⟨x,h,y,k,rfl⟩ := mem_prod.mp u
    exact ⟨_,h,by rw [read x h y k d]⟩
  refine ⟨j,?_,⟨fun x h => (spec x h).1,?_⟩,read⟩
  · rw [eq]
    exact (Expressible.member (α := Option (Fin 1)) none (some 0)).sep m
      (m.product hx hy) (fun _ => G) (fun _ => hg)
  intro n φ v hv
  obtain ⟨p,hp,u,fit⟩ := realize cx v hv
  obtain ⟨q,hq,k,a,d⟩ := act _ (natZ_in_omega n) p hp u
  have fit' : Fits Fin.val (j ∘ v) q := fun i =>
    d _ (natZ_lt.mpr i.isLt) _ (hv i) _ (spec _ (hv i)).1 (fit i) (spec _ (hv i)).2
  obtain ⟨B,hb,b,l,o,r,s⟩ := paired t hw cx cy test φ Fin.val n
  exact (r.2 p hp u v fit).symm.trans ((correct p hp q hq B hb b l k o).trans
    (s.2 q hq a _ fit'))

end
end UniversalDet.Foundations.Simulation
