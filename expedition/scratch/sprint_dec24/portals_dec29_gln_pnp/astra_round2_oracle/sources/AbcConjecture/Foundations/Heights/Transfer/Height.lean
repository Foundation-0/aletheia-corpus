module

public import AbcConjecture.Foundations.Heights.Transfer.LimitCone
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Heights.DiagonalTruncation.Truncation

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone ClipDiagonal
namespace Setup
variable {R : Regime} (S : Setup R)
private theorem heights_nonempty (x : S.X) : {r | ∃ y, S.Rep y x.1 ∧ r = S.ht y}.Nonempty :=
  ⟨_, _, S.rep_rep x, rfl⟩
private theorem heights_nonneg (x : S.X) : ∀ r ∈ {r | ∃ y, S.Rep y x.1 ∧ r = S.ht y}, 0 ≤ r := by
  rintro _ ⟨y, h, rfl⟩
  exact (Adm.tendsto_ht h.1).2

theorem D_le_ht {x : S.X} {y} (h : S.Rep y x.1) : S.D x ≤ S.ht y :=
  csInf_le ⟨0, S.heights_nonneg x⟩ ⟨y, h, rfl⟩
theorem exists_least (x : S.X) : ∃ y, S.Rep y x.1 ∧ S.ht y = S.D x := by
  obtain ⟨y, rep, le⟩ := exists_rep_of_approx (S.rep_rep x) (c := S.D x) fun ε hε => by
    obtain ⟨_, ⟨y, rep, rfl⟩, lt⟩ := exists_lt_of_csInf_lt (S.heights_nonempty x) (lt_add_of_pos_right (S.D x) hε)
    exact ⟨x.1, x.2, y, rep, (dist_self _).trans_lt hε, lt⟩
  exact ⟨y, rep, le.antisymm (S.D_le_ht rep)⟩
theorem exists_standard {a : ℝ≥0} {x : S.X} (hx : x ∈ S.bdd a) :
    ∃ y, S.Rep y x.1 ∧ S.ht y = S.D x ∧ ∀ i, HarderNarasimhan.IsIntegerLabel (y i) ⌈(a : ℝ) * S.lam i⌉₊ := by
  obtain ⟨y, rep, least⟩ := S.exists_least x
  obtain ⟨y', rep', le, lab⟩ := exists_rep_clip rep (n := fun i => ⌈(a : ℝ) * S.lam i⌉₊)
    (TameOperations.ceil_isBigO_range (fun i => by positivity) ((TameOperations.lam_isBigO_range S).const_mul_left a) 0)
    fun ε hε => ⟨a, x.1, hx, (dist_self _).trans_lt hε, .of_forall fun _ => le_rfl⟩
  exact ⟨y', rep', (le.trans_eq least).antisymm (S.D_le_ht rep'), lab⟩
theorem D_nonneg (x : S.X) : 0 ≤ S.D x := le_csInf (S.heights_nonempty x) (S.heights_nonneg x)
private theorem D_smul_le (t : ℝ≥0) (x : S.X) : S.D (t • x) ≤ t * S.D x := by
  obtain ⟨y, rep, least⟩ := S.exists_least x
  obtain ⟨y', rep', le, -⟩ := rep.smul t
  exact (S.D_le_ht (x := t • x) rep').trans (least ▸ le)
theorem D_smul (t : ℝ≥0) (x : S.X) : S.D (t • x) = t * S.D x := by
  refine (S.D_smul_le t x).antisymm ?_
  obtain rfl | ht := eq_or_ne t 0
  · simpa only [NNReal.coe_zero, zero_mul] using S.D_nonneg _
  · have back := S.D_smul_le t⁻¹ (t • x)
    rw [inv_smul_smul₀ ht, NNReal.coe_inv] at back
    exact (le_inv_mul_iff₀ (NNReal.coe_pos.2 ht.bot_lt)).1 back
private theorem D_g_le (g : GroupSeq) (x : S.X) : S.D (g • x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.exists_least x
  exact (S.D_le_ht (x := g • x) (rep.mv g).1).trans_eq ((rep.mv g).2.trans least)
theorem D_g (g : GroupSeq) (x : S.X) : S.D (g • x) = S.D x :=
  (S.D_g_le g x).antisymm (by simpa only [inv_smul_smul] using S.D_g_le g⁻¹ (g • x))
theorem D_box (x z : S.X) : S.D (x ⊞ z) ≤ S.D x + S.D z := by
  obtain ⟨y, rep, least⟩ := S.exists_least x
  obtain ⟨y', rep', least'⟩ := S.exists_least z
  exact (S.D_le_ht (x := x ⊞ z) (rep.box rep').1).trans (least ▸ least' ▸ (rep.box rep').2)
theorem D_lowerSemicontinuous : LowerSemicontinuous S.D := by
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun c => isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨y, rep, le⟩ := exists_rep_of_approx (S.rep_rep x) (c := c) fun ε hε => by
    obtain ⟨z, hz, close⟩ := Metric.mem_closure_iff.1 hx ε hε
    obtain ⟨y, rep, least⟩ := S.exists_least z
    exact ⟨z.1, z.2, y, rep, close, (least.trans_le hz).trans_lt (lt_add_of_pos_right c hε)⟩
  exact (S.D_le_ht rep).trans le
theorem clip_D_le (a : ℝ≥0) (x : S.X) : S.D (S.clip a x) ≤ S.D x := by
  obtain ⟨y, rep, least⟩ := S.exists_least x
  obtain ⟨y', rep', le, -⟩ := rep.clip a
  exact (S.D_le_ht (x := S.clip a x) rep').trans (le.trans_eq least)
theorem clip_nrm_le (a : ℝ≥0) (x : S.X) : nrm (S.clip a x) ≤ nrm x := by
  have short := (lipschitz_ultralimitClip S a).dist_le_mul x.1 0
  rwa [ultralimitClip_eq_self rep_zero (.of_forall fun _ => TameOperations.clip_zero _), NNReal.coe_one, one_mul] at short
theorem tendsto_clip_atTop (x : S.X) : Tendsto (fun a => S.clip a x) atTop (𝓝 x) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', hx', close⟩ := Metric.mem_closure_iff.1 x.2.2 (ε / 2) (half_pos hε)
  obtain ⟨a, ha⟩ := Set.mem_iUnion.1 hx'
  filter_upwards [eventually_ge_atTop (a + 1)] with a' ha'
  have short := (lipschitz_ultralimitClip S a').dist_le_mul x.1 x'
  rw [ultralimitClip_eq_of_bounded ha ha', NNReal.coe_one, one_mul] at short
  change dist (S.ultralimitClip a' x.1) x.1 < ε
  linarith [dist_triangle_right (S.ultralimitClip a' x.1) x.1 x']
theorem dense_bdd : Dense (⋃ a, S.bdd a) := fun x =>
  mem_closure_of_tendsto (S.tendsto_clip_atTop x)
    (.of_forall fun a => Set.mem_iUnion.2 ⟨2 * a, S.ultralimitClip_mem_bounded_of_tame a x.1 x.2⟩)
end Setup

end AbcFoundations.Heights
