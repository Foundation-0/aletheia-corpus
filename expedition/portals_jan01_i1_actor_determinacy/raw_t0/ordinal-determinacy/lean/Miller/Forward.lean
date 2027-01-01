import Miller.Dense
import Miller.Mix.Result
import Miller.Chain.Result

/-! The choice functions and mixed name live in the ground. Countability
is used here only to apply the semantic forcing theorem. -/
namespace UniversalDet.Miller
noncomputable section
open ZFSet Forcing Iteration Search.Code
variable {M P R p q : Z} {α : Type} {n : ℕ}

theorem countable_forward (m : ModelsZFC M) (count : (M : Set Z).Countable) :
    Maximum M := by
  intro P R b p hp n φ v hv h
  let S := P.sep (setCode.forces M (args P R) (.ex φ) v)
  have sub : S ⊆ P := fun _ hs => (mem_sep.mp hs).1
  obtain ⟨A,ha,u,anti,pre⟩ := Chain.select m b hp (b.strong_mem (.ex φ) v hv) sub (by
    intro q _ l
    obtain ⟨s,hs,k,j⟩ := decided b φ v h l
    exact ⟨s,mem_sep.mpr ⟨hs,j⟩,k⟩)
  obtain ⟨T,hT,F,hF,fn,w⟩ := Foundations.Tower.select_on m (decides_code φ)
    ((hv.cons b.order.order).cons b.order.conditions) ha
  have fn' : IsFunc A M F := by
    refine ⟨?_,fn.2⟩
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp (fn.1 hz)
    exact pair_mem_prod.mpr ⟨hx,m.1.trans _ hT hy⟩
  obtain ⟨t,ht,good⟩ := Mix.mix m.1 b hp ha (fun _ hx => sub (u hx)) anti pre hF fn'
  refine ⟨t,ht,(b.semantics count hp φ _ (hv.cons ht)).mpr ?_⟩
  intro g gen hpg
  obtain ⟨a,hA,hag,eq⟩ := good _ gen hpg
  obtain ⟨y,hy,_⟩ := fn.2 _ hA
  obtain ⟨z,hz,hφ⟩ := (mem_sep.mp (u hA)).2
  have f : forces M P R a φ (bindVar y v) := w _ _ hy ⟨z,hz,raw_regular b hφ⟩
  have e : val g ∘ bindVar t v = val g ∘ bindVar y v := by
    funext i
    cases i
    · exact eq _ hy
    rfl
  rw [e]
  exact b.sound gen hag φ _ (hv.cons (pair_mem_prod.mp (fn'.1 hy)).2) f

end
end UniversalDet.Miller
