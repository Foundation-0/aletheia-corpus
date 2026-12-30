module

public import AbcConjecture.Foundations.WittJets.LengthDimension.FiniteGradings

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.ModuleAction
open FiniteLengthSystem PP

variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι : Type} (G : Grd M ι)

theorem proj_proj_eq_proj_inter (s s' : Set ι) (v : M.toPP.W) : (G.pr s).1 ((G.pr s').1 v) = (G.pr (s ∩ s')).1 v :=
  LinearMap.congr_fun (congrArg Subtype.val (G.projection_mul_eq_inter s s')) v

theorem mem_sub {s : Set ι} {v : M.toPP.W} : (fun _ : Unit => v) ∈ (G.sub s).1 ↔ (G.pr s).1 v = v := by
  refine ⟨fun ⟨u, _, e⟩ => ?_, fun h => ⟨fun _ => v, trivial, funext fun _ => h⟩⟩
  have e : (G.pr s).1 (u ()) = v := congrFun e ()
  rw [← e, proj_proj_eq_proj_inter, Set.inter_self]

theorem proj_mem_sub (s : Set ι) (v : M.toPP.W) : (fun _ : Unit => (G.pr s).1 v) ∈ (G.sub s).1 :=
  ⟨fun _ => v, trivial, rfl⟩

theorem proj_empty₂ : G.pr ∅ = 0 := by simp [Grd.pr]

theorem mem_sub_of_kill {s : Set ι} {v : M.toPP.W} (h : ∀ i, i ∉ s → (G.π i).1 v = 0) :
    (fun _ : Unit => v) ∈ (G.sub s).1 := by
  have split : G.pr s + G.pr sᶜ = 1 := by rw [← G.projection_union disjoint_compl_right, Set.union_compl_self, G.projection_univ]
  have off : (G.pr sᶜ).1 v = 0 := by
    rw [Grd.pr, Finsupp.sum, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    split_ifs with hi
    exacts [h i hi, rfl]
  have sum : (G.pr s).1 v + (G.pr sᶜ).1 v = v := LinearMap.congr_fun (congrArg Subtype.val split) v
  rwa [off, add_zero, ← mem_sub] at sum

theorem apply_mem_sub {s s' : Set ι} {f : M.toPP.defEnd} (hf : ∀ i ∈ s, ∀ i', i' ∉ s' → G.π i' * f * G.π i = 0)
    {v : M.toPP.W} (hv : (fun _ : Unit => v) ∈ (G.sub s).1) : (fun _ : Unit => f.1 v) ∈ (G.sub s').1 := by
  refine G.mapEnd_sub_le (f := f) (fun i hi => ?_) ⟨_, hv, rfl⟩
  rintro _ ⟨_, ⟨u, -, rfl⟩, rfl⟩
  refine mem_sub_of_kill G (v := f.1 ((G.pr {i}).1 (u ()))) fun i' hi' => ?_
  rw [G.projection_singleton]
  exact LinearMap.congr_fun (congrArg Subtype.val (hf i hi i' hi')) (u ())

theorem sum_proj_fiber_eq_one {δ : Type} (φ : ι → δ) {D : Finset δ} (hD : ∀ i ∈ G.π.support, φ i ∈ D) :
    ∑ d ∈ D, G.pr {i | φ i = d} = 1 := by
  classical
  rw [← G.total]
  simp only [Grd.pr, Finsupp.sum, Set.mem_ofPred_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (φ i) (fun d _ hd => ite_eq_right hd.symm) fun h => absurd (hD i hi) h, ite_eq_left rfl]

theorem proj_eq_zero_of_notMem {s : Set ι} (h : ∀ i ∈ G.π.support, i ∉ s) : G.pr s = 0 :=
  Finset.sum_eq_zero fun i hi => ite_eq_right (h i hi)

end AbcFoundations.WittJets.AutomorphicFormDictionary.ModuleAction
