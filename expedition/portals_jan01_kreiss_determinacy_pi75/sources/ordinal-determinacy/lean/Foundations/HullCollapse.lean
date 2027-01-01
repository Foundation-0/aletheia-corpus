import Foundations.HullAssign

/-! The ordinary collapse of a set of parameters, its value graph
and (in the extensional case) its inverse are internal sets. -/
namespace UniversalDet.Foundations.Hull
noncomputable section
open ZFSet Search.Code Search.Code.Small Iteration Order Preserve Tower Stretch Companion Successor Forcing
variable {M Q I J K L U V W D X Y A B C F G R S T E H N O P a b c x y z p q t s r w u v : Z}
variable {α β κ δ η ζ : Ord} {ι : Type}
variable {j k : Z → Z}
open Comparison.Hull

def down (H : Z) := filterPairs (prod H H) (fun x y => y ∈ x)

theorem down_mem (m : ModelsZF M) (h : H ∈ M) : down H ∈ M :=
  m.filter (m.product h h) _ (fun _ : Fin 1 => H) (fun _ => h)
    (.mem none (some none)) (fun _ _ _ _ _ _ => Iff.rfl)

theorem down_founded : Lift.Founded M H (down H) := by
  intro f _ e
  have u (n : ℕ) : (f (n+1)).val ∈ (f n).val := (pair_filterPairs.mp (e n)).2
  have k (x : Z) (n : ℕ) (a : (f n).val = x) : False := by
    induction x using ZFSet.inductionOn generalizing n with
    | _ x ih => exact ih _ (show (f (n+1)).val ∈ x by rw [← a]; exact u n) _ rfl
  exact k _ 0 rfl

theorem internal (m : ModelsZFC M) (h : H ∈ M) :
    model H ∈ M ∧ graphOn H (collapse H) ∈ M := by
  obtain ⟨D,f,k⟩ := Lift.collapse m h (down_mem m.1 h) down_founded
  have e (x) (i : x ∈ H) : f x = collapse H x := by
    induction x using ZFSet.inductionOn with
    | _ x ih =>
      ext z
      rw [k.members _ i,mem_collapse]
      constructor
      · rintro ⟨y,b,t,rfl⟩
        have a := (pair_filterPairs.mp t).2
        exact ⟨_,a,b,(ih _ a b).symm⟩
      rintro ⟨y,b,t,rfl⟩
      exact ⟨_,t,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,t⟩,b⟩,ih _ b t⟩
  have a : D = model H := by
    ext z
    rw [k.range,mem_model]
    exact exists_congr fun _ => and_congr_right fun i => by rw [e _ i]
  have b : graphOn H f = graphOn H (collapse H) := by
    ext z
    rw [mem_graphOn,mem_graphOn]
    exact exists_congr fun _ => and_congr_right fun i => by rw [e _ i]
  exact ⟨a ▸ k.target,b ▸ k.graph⟩

theorem inverse (m : ModelsZFC M) (h : H ∈ M) (t : TraceExtensional H) :
    graphOn (model H) (uncollapse H) ∈ M := by
  obtain ⟨d,g⟩ := internal m h
  let T : Forcing.Binary (Fin 1) := fun _ v x y => pair y x ∈ v 0
  have c : Forcing.Definable T := by intro β f x y; unfold T; firstOrder
  have a : graphOn (model H) (uncollapse H) = Tower.relation T M ![graphOn H (collapse H)] (model H) H := by
    ext z
    constructor
    · intro i
      obtain ⟨_,u,rfl⟩ := mem_graphOn.mp i
      obtain ⟨k,q⟩ := uncollapse_spec u
      exact relation_iff.mpr ⟨u,k,pair_graphOn.mpr ⟨k,q.symm⟩⟩
    intro i
    obtain ⟨x,u,y,k,rfl,l⟩ := (mem_sep.mp i).2
    exact pair_graphOn.mpr ⟨u,by rw [(pair_graphOn.mp l).2,uncollapse_collapse t k]⟩
  rw [a]
  exact relation_mem m.1 c (by intro n; fin_cases n; exact g) d h

theorem elementary (t : X.IsTransitive) (s : H ⊆ X) (h : Witnesses H X (fun _ => False)) :
    Elementary (fun _ => False) (model H) X (uncollapse H) := by
  refine ⟨fun _ i => s (uncollapse_spec i).1,?_⟩
  intro n p v hv
  apply (uncollapse_sat (S := fun _ => False) (trace_extensional t s h) p v hv).trans
  exact tv_sat s h p _ (fun i => (uncollapse_spec (hv i)).1)

end
end UniversalDet.Foundations.Hull
