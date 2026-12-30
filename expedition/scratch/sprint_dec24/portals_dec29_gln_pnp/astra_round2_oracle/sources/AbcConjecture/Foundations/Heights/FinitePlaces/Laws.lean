module

public import AbcConjecture.Foundations.Heights.FinitePlaces.Ultralimit
import AbcConjecture.Foundations.Heights.TameOperations.Scale
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts

@[expose] public section

open Filter Topology Asymptotics
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights.FinitePlaces
open TameOperations

variable {R : Regime} {S : Setup R} {T : ℕ → Stage S.A}

private theorem tendsto_dist (p q : Pre S T) : Tendsto (fun i => dist (p.val i) (q.val i) / S.lam i)
    (R.U : Filter ℕ) (𝓝 (dist (MetricUltralimit₂.mk p) (MetricUltralimit₂.mk q))) :=
  (MetricUltralimit₂.tendsto_dist p q).congr fun i => abs_one_div_mul S i _

private theorem exists_pre (x : S.X) : ∃ y : BoundedFiltrationFamily S, S.Rep y.val x.1 ∧ x.1 = MetricUltralimit₂.mk y := by
  obtain ⟨adm, b, e⟩ := S.rep_rep x
  exact ⟨⟨_, b⟩, ⟨adm, b, e⟩, e⟩

private theorem exists_pre_mv (g : GroupSeq) (x : S.X) :
    ∃ y y' : BoundedFiltrationFamily S, x.1 = MetricUltralimit₂.mk y ∧ (g • x).1 = MetricUltralimit₂.mk y' ∧ ∀ i, y'.val i = g i • y.val i := by
  obtain ⟨y, rep, e⟩ := exists_pre x
  obtain ⟨-, b, e'⟩ := (rep.mv g).1
  exact ⟨y, ⟨_, b⟩, e, e', fun _ => rfl⟩

private theorem tendsto_inner_centered {x z : S.SetupConeUltralimit} {y y'} (h : S.Rep y x) (h' : S.Rep y' z) :
    Tendsto (fun i => HCone.ip (y i).ctr (y' i).ctr / (S.lam i : ℝ) ^ 2) (R.U : Filter ℕ) (𝓝 (HCone.ip x z)) := by
  have lim := (h.tendsto_inner_rep_div h').sub (h.1.mean.tendsto_div_nhds_zero.mul h'.1.mean.tendsto_div_nhds_zero)
  rw [zero_mul, sub_zero] at lim
  refine lim.congr fun i => ?_
  rw [Fil.inner_centered_centered (mass_one S.A), sub_div, div_mul_div_comm, ← sq]

variable (H : ∀ᶠ i in (R.U : Filter ℕ), (T i).Laws)
include H

private theorem nu_g (g : GroupSeq) (x : S.X) : nuL H (g • x).1 = g • nuL H x.1 := by
  obtain ⟨y, y', e, e', hy⟩ := exists_pre_mv g x
  rw [e, e', nuLimit_mk, nuLimit_mk, smul_mk]
  exact MetricUltralimit₂.mk_congr (H.mono fun i hi => (congrArg (T i).ν (hy i)).trans (hi.ν_g _ _))

private theorem nu_nrm (x : S.X) : dist (nuL H x.1) (nuL H 0) = HCone.nrm x.1 := by
  obtain ⟨y, rep, e⟩ := exists_pre x
  refine tendsto_nhds_unique ?_ rep.tendsto_nrm.2.1
  rw [e, nuLimit_mk, nuLimit_zero]
  exact (tendsto_dist _ _).congr' (H.mono fun i hi => congrArg (· / _) (hi.ν_nrm _))

private theorem busemannLimit_concave (x : S.SetupConeUltralimit) : Hadamard.GConcave (busemannLimit x : Lim S T → ℝ) := fun p q t ht => by
  obtain ⟨y, rfl⟩ := MetricUltralimit₂.mk_surjective x
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective p
  obtain ⟨q, rfl⟩ := MetricUltralimit₂.mk_surjective q
  obtain ⟨m, hm⟩ := MetricUltralimit₂.exists_geo p q ht
  rw [MetricUltralimit₂.geo_mk p q m ht hm]
  refine le_of_tendsto_of_tendsto (((tendsto_busemannLimit H y p).const_mul _).add ((tendsto_busemannLimit H y q).const_mul _))
    (tendsto_busemannLimit H y m) (H.mono fun i hi => ?_)
  simp only [← mul_div_assoc, ← add_div, hm]
  exact div_le_div_of_nonneg_right (hi.b_concave _ _ _ t ht) (sq_nonneg _)

private theorem busemannLimit_base (x : S.SetupConeUltralimit) : busemannLimit x (nuL H 0) = 0 := by
  obtain ⟨y, rfl⟩ := MetricUltralimit₂.mk_surjective x
  rw [nuLimit_zero]
  refine tendsto_nhds_unique (tendsto_busemannLimit H y _) (tendsto_const_nhds.congr' (H.mono fun i hi => ?_))
  simp only [Pre.base, hi.b_base, zero_div]

private theorem busemannLimit_smul (t : ℝ≥0) (x : S.SetupConeUltralimit) (p : Lim S T) : busemannLimit (t • x) p = t * busemannLimit x p := by
  obtain ⟨y, rfl⟩ := MetricUltralimit₂.mk_surjective x
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective p
  rw [MetricUltralimit₂.smul_mk]
  refine tendsto_nhds_unique (tendsto_busemannLimit H _ p) (((tendsto_busemannLimit H y p).const_mul _).congr' (H.mono fun i hi => ?_))
  simp only [MetricUltralimit₂.preSmul, hi.b_smul, mul_div_assoc]

private theorem busemann_smul_smul (g : GroupSeq) (x : S.X) (p : Lim S T) : busemannLimit (g • x).1 (g • p) = busemannLimit x.1 p := by
  obtain ⟨y, y', e, e', hy⟩ := exists_pre_mv g x
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective p
  rw [e, e', smul_mk]
  refine tendsto_nhds_unique (tendsto_busemannLimit H _ _) ((tendsto_busemannLimit H y p).congr' (H.mono fun i hi => ?_))
  simp only [Pre.mv, hy, hi.b_g]

private theorem lipschitz_busemannLimit_sub_sub_le (x z : S.SetupConeUltralimit) (p q : Lim S T) :
    (busemannLimit x p - busemannLimit z p) - (busemannLimit x q - busemannLimit z q) ≤ dist x z * dist p q := by
  obtain ⟨y, rfl⟩ := MetricUltralimit₂.mk_surjective x
  obtain ⟨y', rfl⟩ := MetricUltralimit₂.mk_surjective z
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective p
  obtain ⟨q, rfl⟩ := MetricUltralimit₂.mk_surjective q
  refine le_of_tendsto_of_tendsto (((tendsto_busemannLimit H y p).sub (tendsto_busemannLimit H y' p)).sub
    ((tendsto_busemannLimit H y q).sub (tendsto_busemannLimit H y' q))) ((MetricUltralimit₂.tendsto_dist y y').mul (tendsto_dist p q))
    (H.mono fun i hi => ?_)
  simp only [← sub_div, abs_one_div_mul, div_mul_div_comm, ← sq]
  exact div_le_div_of_nonneg_right (hi.b_lip _ _ _ _) (sq_nonneg _)

private theorem inner_le_busemannLimit (x z : S.X) : HCone.ip x.1 z.1 ≤ busemannLimit x.1 (nuL H z.1) := by
  obtain ⟨y, rep, e⟩ := exists_pre x
  obtain ⟨y', rep', e'⟩ := exists_pre z
  refine le_of_tendsto_of_tendsto (tendsto_inner_centered rep rep') (b := R.U) (g := fun i =>
    (T i).b (y.val i) ((T i).ν (y'.val i)) / (S.lam i : ℝ) ^ 2) ?_ (H.mono fun i hi => ?_)
  · rw [e, e', nuLimit_mk]
    exact tendsto_busemannLimit H y (preNu H y')
  · exact div_le_div_of_nonneg_right (hi.inner_le_busemann _ _) (sq_nonneg _)

private theorem dist_nu_sq (x : S.SetupConeUltralimit) (p : Lim S T) :
    dist p (nuL H x) ^ 2 ≤ dist p (nuL H 0) ^ 2 + HCone.nrm x ^ 2 - 2 * busemannLimit x p := by
  obtain ⟨y, rfl⟩ := MetricUltralimit₂.mk_surjective x
  obtain ⟨p, rfl⟩ := MetricUltralimit₂.mk_surjective p
  rw [nuLimit_mk, nuLimit_zero]
  refine le_of_tendsto_of_tendsto ((tendsto_dist p _).pow 2) ((((tendsto_dist p Pre.base).pow 2).add
    ((MetricUltralimit₂.tendsto_nrm y).pow 2)).sub ((tendsto_busemannLimit H y p).const_mul 2)) (H.mono fun i hi => ?_)
  simp only [abs_one_div_mul, div_pow, ← mul_div_assoc, ← add_div, ← sub_div]
  exact div_le_div_of_nonneg_right (hi.dist_ν_sq _ _) (sq_nonneg _)

theorem limPlace_laws : (limPlace H).Laws where
  ν_g := nu_g H
  ν_lip x y := ((exists_nu H).choose_spec.1.dist_le_mul x.1 y.1).trans_eq (one_mul _)
  ν_nrm := nu_nrm H
  b_concave x := busemannLimit_concave H x.1
  b_base x := busemannLimit_base H x.1
  b_smul t x := busemannLimit_smul H t x.1
  b_g := busemann_smul_smul H
  b_lip x y := lipschitz_busemannLimit_sub_sub_le H x.1 y.1
  inner_le_busemann := inner_le_busemannLimit H
  dist_ν_sq x := dist_nu_sq H x.1

end AbcFoundations.Heights.FinitePlaces
