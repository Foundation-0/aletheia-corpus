import Literature.NoRank
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Cuts
open Pullback.CutTree
variable {S T E R' U' V' O : Z}
variable {n : ℕ}


/-- Cut may depend on all earlier answers. Its output at each step
is represented by the set of ordinals on the indicated side. -/
def CutWins (D I : Z) :=
  ∃ f, Fn D f ∧ ∀ x ∈ Cantor D, ∃ a ∈ I,
    ∀ i ∈ omegaZ, i ∈ x ↔ a ∈ f (pair i (x ∩ i))

theorem losing (m : ModelsZF D) (ad : AD D) (i : I ∈ D) (o : I.IsOrdinal) : ¬ CutWins D I := by
  rintro ⟨f,h,w⟩
  let A := fun x => I.sep fun a => ∀ i ∈ omegaZ, i ∈ x ↔ a ∈ f (pair i (x ∩ i))
  let g := fun x => firstIn (A x)
  have u := m.omega_mem
  have af : Fn D A := by unfold A; model
  have gf : Fn D g := by unfold g firstIn; model
  have a (x) (j : x ∈ Cantor D) : g x ∈ A x := by
    obtain ⟨_,p,q⟩ := w _ j
    exact first m i o (af.val (mem_powers.mp j).1) sep_subset ⟨_,mem_sep.mpr ⟨p,q⟩⟩
  apply no_rank m ad i o gf (fun _ z => (mem_sep.mp (a _ z)).1)
  intro x b y c t
  have agree (n : Z) (s : n ∈ omegaZ) (e : x ∩ n = y ∩ n) : n ∈ x ↔ n ∈ y := by
    have v := (mem_sep.mp (a _ b)).2 n s
    change n ∈ x ↔ g x ∈ f (pair n (x ∩ n)) at v
    rw [t,e] at v
    exact v.trans ((mem_sep.mp (a _ c)).2 n s).symm
  by_contra bad
  have r : ∃ n ∈ omegaZ, ¬(n ∈ x ↔ n ∈ y) := by
    by_contra! k
    apply bad
    ext n
    by_cases j : n ∈ omegaZ
    · exact k _ j
    exact iff_of_false (fun v => j ((mem_powers.mp b).2 v)) (fun v => j ((mem_powers.mp c).2 v))
  obtain ⟨n,⟨j,e⟩,d⟩ := ZFSet.mem_wf.has_min {n | n ∈ omegaZ ∧ ¬(n ∈ x ↔ n ∈ y)} r
  apply e
  apply agree _ j
  ext z
  rw [mem_inter,mem_inter]
  apply and_congr_left
  intro h
  obtain ⟨n,rfl⟩ := omegaZ_cases j
  obtain ⟨k,_,rfl⟩ := natZ_cases h
  exact Classical.byContradiction fun s => d _ ⟨natZ_in_omega k,s⟩ h

end Cuts
end
end UniversalDet.Literature
