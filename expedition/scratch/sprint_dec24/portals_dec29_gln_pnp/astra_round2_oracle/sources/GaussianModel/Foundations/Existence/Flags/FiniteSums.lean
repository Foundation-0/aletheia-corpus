import GaussianModel.Foundations.Existence.Flags.Basic
import GaussianModel.Foundations.Sites.SortedChain

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
open Nullstellensatz (inf_le_times times_mono map_times)
variable {α β : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] [Lattice β] [BoundedOrder β] [RankLattice β]
  [CompleteSpace α] [CompleteSpace β] {I : Type*} {s : Finset I} {y z : I → Flag α} {a b c : I → ℝ} {P : α → Prop}

macro "by_terms " s:term : tactic => `(tactic| (
  simp only [fsum, fprod, ← Finset.sum_map_toList, ← Finset.prod_map_toList]
  induction Finset.toList $s <;> simp only [List.map_nil, List.map_cons, List.sum_nil, List.sum_cons, List.prod_nil, List.prod_cons, List.foldr_nil, List.foldr_cons]))

@[simp] theorem flagSum_empty (y : I → Flag α) : fsum ∅ y = 0 := by simp [fsum]
@[simp] theorem flagSum_singleton (y : I → Flag α) (i) : fsum {i} y = y i := by simp [fsum]
theorem flagSum_congr (h : ∀ i ∈ s, y i = z i) : fsum s y = fsum s z := congrArg List.sum (List.map_congr_left (by simpa))

theorem flagSum_induction {p : Flag α → Prop} (zero : p 0) (add : ∀ i ∈ s, ∀ w, p w → p (y i + w)) : p (fsum s y) :=
  List.foldrRecOn _ _ zero fun w k => List.forall_mem_map.2 fun i m => add i (by simpa using m) w k

theorem bdd_flagSum (h : ∀ i ∈ s, Bdd (y i)) : Bdd (fsum s y) := flagSum_induction .zero fun i m _ => (h i m).add

theorem in_flagSum (l : IsLat P) (c : IsClosed {X | P X}) (h : ∀ i ∈ s, (y i).In P) : (fsum s y).In P := flagSum_induction (p := (·.In P)) l.zero fun i m _ k => (h i m).add k l c

theorem lawSupportedIn_flagSum (h : ∀ i, (y i).LawSupportedIn (Icc (a i) (b i))) (s) : (fsum s y).LawSupportedIn (Icc (∑ i ∈ s, a i) (∑ i ∈ s, b i)) := by
  by_terms s; exacts [lawSupportedIn_const, lawSupportedIn_Icc_add (h _) ‹_›]

@[simp] theorem mean_flagSum (s) (y : I → Flag α) : (fsum s y).mean = ∑ i ∈ s, (y i).mean := by by_terms s <;> simp [*]

theorem flagSum_mono (h : ∀ i, y i ≤ z i) (s) : fsum s y ≤ fsum s z := by by_terms s; exacts [le_rfl, add_le_add (h _) ‹_›]

theorem sum_pair_le_pair_flagSum (w s) (y : I → Flag α) : ∑ i ∈ s, pair w (y i) ≤ pair w (fsum s y) := by
  by_terms s; exacts [by simp, le_trans (by gcongr) (le_pair_add_right ..)]

theorem dist_flagSum_le (s) (y z : I → Flag α) : dist (fsum s y) (fsum s z) ≤ ∑ i ∈ s, dist (y i) (z i) := by
  by_terms s; exacts [by simp, (dist_add_add ..).trans (by gcongr)]

theorem map_flagSum {f : Map α β} (h : f.IsEmb) (s) (y : I → Flag α) : (fsum s y).map f = fsum s fun i => (y i).map f := by by_terms s <;> simp [h.map_add, *]

theorem smul_flagSum {c : ℝ} (h : 0 ≤ c) (s) (y : I → Flag α) : c • fsum s y = fsum s fun i => c • y i := by by_terms s <;> simp [Flag.smul_add _ _ h, *]

theorem flagSum_shift (s) (y : I → Flag α) (c : I → ℝ) : (fsum s fun i => (y i).shift (c i)) = (fsum s y).shift (∑ i ∈ s, c i) := by
  by_terms s <;> simp [shift_add, add_shift, *]

theorem continuous_flagSum {T : Type*} [TopologicalSpace T] {y : T → I → Flag α} (h : ∀ i, Continuous (y · i)) (s) : Continuous fun t => fsum s (y t) := by
  by_terms s; exacts [continuous_const, (h _).add ‹_›]

theorem add_ind_apply (y : Flag α) (A : α) (t : ℝ) : (y + ind A) t = y t ⊔ y (t - 1) ⊓ A := by
  have := RankLattice.isModular (α := α)
  refine le_antisymm ?_ (sup_le (by simpa [ind_apply] using inf_le_add y (ind A) (add_zero t).ge) (by simpa [ind_apply, one_pos.not_ge] using inf_le_add y (ind A) (sub_add_cancel t 1).ge))
  refine ge_of_tendsto ((y.tendsto_lt t).sup_nhds (Tendsto.inf_nhds (f := fun s => y (s - 1)) (by simpa only [← shift_apply] using (y.shift 1).tendsto_lt t) tendsto_const_nhds))
    (eventually_nhdsWithin_of_forall fun s (l : s < t) => ?_)
  show _ ≤ y s ⊔ y (s - 1) ⊓ A
  rw [inf_comm, ← sup_inf_assoc_of_le _ (y.antitone (by simp))]
  refine le_inf ((add_le_sup _ _ (add_sub_cancel s t).le).trans (sup_le_sup_left ?_ _)) ((add_le_sup _ _ (add_sub_cancel (s - 1) t).le).trans (sup_le le_rfl ?_)) <;>
    rw [ind_apply] <;> split_ifs <;> first | (exfalso; linarith) | simp

omit [CompleteSpace α] in
@[simp] theorem flagProd_empty (y : I → Flag α) : fprod ∅ y = const 1 := by simp [fprod]

omit [CompleteSpace α] in
theorem flagProd_congr (h : ∀ i ∈ s, y i = z i) : fprod s y = fprod s z := congrArg (List.foldr _ _) (List.map_congr_left (by simpa))

theorem weight_foldr (h : ∀ i, IsWeight (y i)) (l : List I) : IsWeight ((l.map y).foldr times (const 1)) := by
  induction l; exacts [.const zero_le_one, (h _).times ‹_›]

theorem flagExp_flagSum (h : ∀ i, Bdd (y i)) (s) : flagExp (fsum s y) = fprod s fun i => flagExp (y i) := by
  have (l : List I) : Bdd (l.map y).sum := by induction l; exacts [.zero, (h _).add ‹_›]
  by_terms s; exacts [by simpa using flagExp_const (α := α) 0, by simp [(h _).flagExp_add (this _), *]]

theorem dist_times_le {y y' z : Flag α} (h : IsWeight y) (h' : IsWeight y') (k : IsWeight z) :
    dist (times y z) (times y' z) ≤ pair (y ⊔ y') z - pair (y ⊓ y') z := by
  have p := weight_inf h h'; have q := weight_sup h h'
  rw [← Nullstellensatz.mean_times p k, ← Nullstellensatz.mean_times q k]
  apply dist_le_of_between <;> apply times_mono <;> first | assumption | simp

variable (h : ∀ i, IsWeight (y i))
include h

theorem weight_flagProd (s) : IsWeight (fprod s y) := weight_foldr h _

theorem flagProd_singleton (i) : fprod {i} y = y i := by simp [fprod, Nullstellensatz.times_one (h i)]

theorem in_flagProd (l : IsLat P) (c : IsClosed {X | P X}) (k : ∀ i ∈ s, (y i).In P) : (fprod s y).In P :=
  (List.foldrRecOn (motive := fun w : Flag α => IsWeight w ∧ w.In P) (s.toList.map y) times ⟨.const zero_le_one, l.const 1⟩ fun _ x =>
    List.forall_mem_map.2 fun i m => ⟨(h i).times x.1, Nullstellensatz.times_in (h i) x.1 l c (k i (by simpa using m)) x.2⟩).2

theorem flagProd_mono (k : ∀ i, IsWeight (z i)) (l : ∀ i, y i ≤ z i) (s) : fprod s y ≤ fprod s z := by
  by_terms s; exacts [le_rfl, times_mono (h _) (weight_foldr h _) (k _) (weight_foldr k _) (l _) ‹_›]

theorem map_flagProd {f : Map α β} (e : f.IsEmb) (s) : (fprod s y).map f = fprod s fun i => (y i).map f := by
  by_terms s <;> simp [map_times (h _) (weight_foldr h _) e, *]

theorem flagProd_smul (p : ∀ i, 0 < c i) (s) : (fprod s fun i => c i • y i) = (∏ i ∈ s, c i) • fprod s y := by
  by_terms s; exacts [by simp, by rw [← smul_times_smul (h _) (weight_foldr h _) (p _) (List.prod_pos (by simp [p]))]; congr 1]

theorem inf_le_flagProd (p : ∀ i, 0 ≤ a i) (s : Finset I) : (s.inf fun i => y i (a i)) ≤ fprod s y (∏ i ∈ s, a i) := by
  suffices ∀ A, (∀ i ∈ s.toList, A ≤ y i (a i)) → A ≤ fprod s y (∏ i ∈ s, a i) from this _ fun i m => Finset.inf_le (by simpa using m)
  by_terms s; · simp [const_apply]
  rename_i i l ih; intro A k; rw [List.forall_mem_cons] at k
  exact (le_inf k.1 (ih A k.2)).trans (inf_le_times (h i) (weight_foldr h l) (p i) (List.prod_nonneg (by simp [p])) le_rfl)

omit h in
theorem lawSupportedIn_flagProd (h : ∀ i, (y i).LawSupportedIn (Icc (a i) (b i))) (p : ∀ i, 0 ≤ a i) (s) : (fprod s y).LawSupportedIn (Icc (∏ i ∈ s, a i) (∏ i ∈ s, b i)) := by
  by_terms s; exacts [lawSupportedIn_const, Nullstellensatz.lawSupportedIn_times (h _) ‹_› (p _) (List.prod_nonneg (by simp [p]))]

end GaussianFoundations.Existence.Flags
