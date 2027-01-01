import Continuum.Length
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Comparison.Hull
open CanonicalContinuum.Matrix CanonicalContinuum.Cone
noncomputable section
variable {M V B C A X Y K G P R I t x y z : Z}
variable {α β γ : Type} {T U : Z → Prop} {Q : Env α → Prop}
open CanonicalContinuum.Coding UniversalDet.Search.Code
variable {D J H : Z}

open CanonicalContinuum.Tag
variable {β₀ κ : UniversalDet.Ord}
theorem incidences_def (m : ModelsZF M) (d : Def M T D) (w : Def M T Y) :
    Def M T (incidences D Y) := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ x ∈ v (some 0), ∃ i ∈ v (some 1), v none = pair x i ∧ i ∈ x) := by firstOrder
  refine Def.by_members m (incidence_mem m d.1 w.1) e ![Y,D]
    (by intro i; fin_cases i; exact w; exact d) ?_
  intro z _
  apply pairs (X := Y) (Y := D) (by unfold incidences filterPairs; exact sep_subset)
  intro x h i k
  rw [incidences,pair_filterPairs,and_iff_right (pair_mem_prod.mpr ⟨h,k⟩)]

theorem nodes_def (m : ModelsZF M) (d : Def M T D) (w : Def M T Y) :
    Def M T (nodes D Y) := by
  have a : Def M T aTag := (Def.empty m).singleton m
  have b : Def M T eTag := a.singleton m
  exact ((a.product d m).union (b.product w m) m).union
    ((b.singleton m).product (incidences_def m d w) m) m

theorem labels_def (m : ModelsZF M) (d : Def M T D) (w : Def M T Y) :
    Def M T (labels D Y) := by
  have a : Def M T aTag := (Def.empty m).singleton m
  have b : Def M T eTag := a.singleton m
  let l := fun i : Fin 7 => some i
  have e : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      ∃ x ∈ v (l 0), ∃ y ∈ v (l 0), v none = pair x y ∧
        Raw (v (l 1)) (v (l 2)) (v (l 3)) (v (l 4)) (v (l 5)) (v (l 6)) x y) := by
    unfold Raw
    firstOrder
  refine Def.by_members m (labels_mem m d.1 w.1) e ![nodes D Y,D,Y,mTag,aTag,eTag,prod Y D]
    (by
      intro i; fin_cases i
      · exact nodes_def m d w
      · exact d
      · exact w
      · exact Def.empty m
      · exact a
      · exact b
      · exact w.product d m) ?_
  intro z _
  apply pairs (X := nodes D Y) (Y := nodes D Y) (by unfold labels filterPairs; exact sep_subset)
  intro x h y k
  exact labels_iff.trans ((and_iff_right ⟨h,k⟩).trans raw_iff.symm)

theorem tagged (m : ModelsZF B) (a : Def B T β₀.toZFSet) (h : Tag.length β₀ ∈ B) :
    Def B T (vertices B β₀) ∧ Def B T (relation B β₀) :=
  ⟨nodes_def m (length_def m a h) (a.power m),labels_def m (length_def m a h) (a.power m)⟩

end
end CanonicalContinuum.Definition
