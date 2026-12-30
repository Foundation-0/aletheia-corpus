module

public import AbcConjecture.Foundations.Places.JoinDegree.Basic
import AbcConjecture.Foundations.Places.Degeneration.RayDefect
import AbcConjecture.Foundations.HadamardValuedLattices.GradedLimit.StairFunctions

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

section
variable [DecidableEq ρ] {v : Matrix ρ κ ℤ} (hm : M.mass = 1) (hv : HasUnits v)
include hm hv
theorem joinDegree_box_le (z : M.F) (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => z ⊞₂ y i) β ≤ jd v y β + Fintype.card ρ * z.mean := by
  rw [joinDegree_eq_mean hm hv, joinDegree_eq_mean hm hv, ← Degeneration.mean_powFiltration, add_comm, ← Fil.mean_box]
  exact Fil.mean_le_of_step_le (Degeneration.joinFil_box_le hv z y β)
theorem joinDegree_degeneration_le {M' : FiniteLengthSystem.{u} K} (d : FiniteLengthSystem.Degen M M') (y : κ → M.F) (β : κ → ℝ) :
    jd v (fun i => d.fil (y i)) β ≤ jd v y β :=
  integral_mono (integrable_joinDegreeIntegrand (d.mass.trans hm) hv _ β) (integrable_joinDegreeIntegrand hm hv y β)
    fun _ => sub_le_sub_right (Degeneration.length_colSpan_gr_le d _) _
theorem antitone_joinDegree_smul_box {z : M.F} (hz : z.mean = 0) (y : κ → M.F) (β : κ → ℝ) :
    Antitone fun ϱ : ℝ≥0 => jd v (fun i => ϱ • z ⊞₂ y i) β := by
  intro ϱ ϱ' h
  obtain ⟨η, rfl⟩ := exists_add_of_le h
  have split : ∀ i, (ϱ + η) • z ⊞₂ y i = η • z ⊞₂ (ϱ • z ⊞₂ y i) := fun i => by
    rw [box_comm, ← Fil.box_ray_assoc, box_comm, box_comm (y i)]
  simp only [split]
  simpa [Fil.mean_smul, hz] using joinDegree_box_le hm hv (η • z) (fun i => ϱ • z ⊞₂ y i) β
private theorem joinDegree_grFil_box_le {z : M.F} (hz : z.mean = 0) (C : M.FChain)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) (ϱ : ℝ≥0) :
    jd v (fun i => C.grFil (ϱ • z ⊞₂ y i)) β ≤ jd v (fun i => C.grFil (y i)) β := by
  have kept : ∀ x, ip (C.degen.fil z) (C.degen.fil x) = ip z x := fun x => C.rig hC (by
    rw [ip, dist_box_self, nrm_box_sq, coneInner_self]
    ring)
  have box : ∀ i, C.grFil (ϱ • z ⊞₂ y i) = C.degen.fil (ϱ • z) ⊞₂ C.grFil (y i) := fun i =>
    C.degen.fil_box (by rw [C.degen.fil_smul, coneInner_smul_left, coneInner_smul_left, kept])
  simp only [box]
  simpa [C.degen.mean_fil, Fil.mean_smul, hz] using
    joinDegree_box_le (C.degen.mass.trans hm) hv (C.degen.fil (ϱ • z)) (fun i => C.grFil (y i)) β
private theorem joinDegree_box_le_gr_of_within {z : M.F} (hz : z.mean = 0) (na : ∀ a, z.law {a} = 0) (C : M.FChain)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) {y : κ → M.F} {ξ : ℝ≥0} (hy : ∀ i, (y i).Within ξ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ϱ : ℝ≥0 in atTop, jd v (fun i => ϱ • z ⊞₂ y i) 0 ≤ jd v (fun i => C.grFil (y i)) 0 + ε := by
  choose g hg using fun j => show ∃ a, C.c j = ⊤ ∨ C.c j = ⊥ ∨ C.c j = z.step a by
    simpa only [exists_or, exists_const] using hC j
  filter_upwards [(Degeneration.tendsto_loss (κ := κ) (g := g) (ξ := ξ) C na).eventually_lt_const hε, eventually_ne_atTop 0]
    with ϱ small hϱ
  linarith [Degeneration.joinDegree_sub_gr_le_sum_spread C hg hy hϱ hm hv ξ.2, joinDegree_grFil_box_le hm hv hz C hC y 0 ϱ]
theorem joinDegree_box_le_gr {z : M.F} (hz : z.mean = 0) (na : ∀ a, z.law {a} = 0) (C : M.FChain)
    (hC : ∀ j, C.c j = ⊤ ∨ C.c j = ⊥ ∨ ∃ a, C.c j = z.step a) (y : κ → M.F) (β : κ → ℝ) :
    ∀ ε > 0, ∀ᶠ ϱ : ℝ≥0 in atTop,
      jd v (fun i => ϱ • z ⊞₂ y i) β ≤ jd v (fun i => C.grFil (y i)) β + ε := by
  intro ε hε
  let x : κ → M.F := fun i => (y i).addConst (β i)
  have clip : Tendsto (fun n : ℕ => ∑ i, dist (x i) ((x i).clip n)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => Fil.tendsto_dist_clip (x i)
  obtain ⟨n, hn⟩ := (clip.eventually_lt_const (show 0 < ε / 3 by positivity)).exists
  have hm' : C.gr.mass = 1 := C.degen.mass.trans hm
  have near_gr : jd v (fun i => C.grFil ((x i).clip n)) 0 - jd v (fun i => C.grFil (x i)) 0 ≤
      ∑ i, dist (x i) ((x i).clip n) := by
    refine (le_abs_self _).trans ((abs_joinDegree_sub_le hm' hv _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa [FiniteLengthSystem.FChain.degen_fil, dist_comm] using C.degen.fil_lip.dist_le_mul (x i) ((x i).clip n)
  filter_upwards [joinDegree_box_le_gr_of_within hm hv hz na C hC (fun i => Fil.within_clip_self (x i) n)
    (show 0 < ε / 3 by positivity)] with ϱ bounded
  have near : jd v (fun i => ϱ • z ⊞₂ x i) 0 - jd v (fun i => ϱ • z ⊞₂ (x i).clip n) 0 ≤
      ∑ i, dist (x i) ((x i).clip n) := by
    refine (le_abs_self _).trans ((abs_joinDegree_sub_le hm hv _ _ 0).trans (Finset.sum_le_sum fun i _ => ?_))
    simpa using dist_box (ϱ • z) (x i) (ϱ • z) ((x i).clip n)
  have raise : jd v (fun i => ϱ • z ⊞₂ y i) β = jd v (fun i => ϱ • z ⊞₂ x i) 0 := by
    simp only [joinDegree_addConst hm hv _ β, x, box_comm (ϱ • z), Fil.addConst_box]
  have raise_gr : jd v (fun i => C.grFil (y i)) β = jd v (fun i => C.grFil (x i)) 0 := joinDegree_addConst hm' hv _ β
  linarith
end

end AbcFoundations
