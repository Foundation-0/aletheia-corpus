module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.FiltrationInterval.OneIndex
import AbcConjecture.Foundations.Heights.TameOperations.RoundingAndShifts
import AbcConjecture.Foundations.Heights.TameOperations.Scale

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace AbcFoundations.Heights.FiltrationInterval
open HCone Fil Setup
variable {R : Regime} {S : Setup R} {x x' z : S.X} {y y' : ℕ → S.A.M.F}

def Tails (S : Setup R) (y : ℕ → S.A.M.F) : Prop := ∀ ε > 0, ∃ c : ℝ≥0, ∀ᶠ i in (R.U : Filter ℕ),
  ∃ v : S.A.M.F, v.Within (c * S.lam i) ∧ dist (y i) v ≤ ε * S.lam i

theorem tails_of_rep (h : S.Rep y x.1) : Tails S y := fun ε hε => by
  obtain ⟨c, hc⟩ := h.lim_over.1 ε hε
  refine ⟨c, ?_⟩
  filter_upwards [hc, S.one_le_lam] with i hi h₁
  have ne : (S.lam i : ℝ≥0) ≠ 0 := NNReal.coe_ne_zero.1 (by rw [NNReal.coe_natCast]; linarith)
  refine ⟨(S.lam i : ℝ≥0) • (S.divByLambda y i).clip c, mul_comm (c : ℝ) _ ▸ (within_clip_self _ c).smul _, ?_⟩
  nth_rw 1 [← smul_inv_smul₀ ne (y i)]
  rw [HCone.dist_smul, mul_comm]
  exact mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg _)

theorem exists_class (h : S.Adm y) (ht : Tails S y) : ∃ x : S.X, S.Rep y x.1 := by
  obtain ⟨x, rep⟩ : ∃ x, S.Rep y x := by
    obtain ⟨c, hc⟩ := ht 1 one_pos
    refine Adm.exists_rep h ⟨1 + c, hc.mono fun i ⟨v, hv, near⟩ => ?_⟩
    have short := hv.nrm_le (by positivity) (TameOperations.mass_one S.A).le
    exact (dist_triangle (y i) v 0).trans ((add_le_add near short).trans_eq (add_mul _ _ _).symm)
  refine ⟨⟨x, rep.tame fun ε hε => ?_⟩, rep⟩
  obtain ⟨c, hc⟩ := ht (ε / 2) (half_pos hε)
  exact ⟨c, hc.mono fun i ⟨v, hv, near⟩ => (dist_clip_le hv _).trans (by linarith)⟩

theorem class_unique (h : S.Rep y x.1) (h' : S.Rep y x'.1) : x = x' := by
  obtain ⟨-, _, e⟩ := h
  obtain ⟨-, _, e'⟩ := h'
  exact Subtype.ext (e.trans e'.symm)

theorem tendsto_dist_centered_div_lam (h : S.Rep y x.1) (h' : S.Rep y' x'.1) (t : ℝ≥0) :
    Tendsto (fun i => dist (y i).ctr (t • (y' i).ctr) / S.lam i) (R.U : Filter ℕ) (𝓝 (dist x (t • x'))) := by
  obtain ⟨w, rep, -, near, -⟩ := h'.smul t
  have err := (h.tendsto_nrm.2.2.add (h'.tendsto_nrm.2.2.const_mul (t : ℝ))).add
    (TameOperations.tendsto_div_lam S (f := fun _ => 2) (c := 2) (.of_forall fun _ => by simp))
  simp only [mul_zero, add_zero] at err
  refine (h.tendsto_dist rep).congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i => ?_) err)
  rw [Real.dist_eq, ← sub_div, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ((dist_dist_dist_le _ _ _ _).trans ?_) (Nat.cast_nonneg _)
  linarith [dist_triangle (w i) (t • y' i) (t • (y' i).ctr), near i, HCone.dist_smul t (y' i) (y' i).ctr]

variable {a : ℕ → ℤ} {k : ℕ → ℕ} {c : ℝ≥0}

private theorem width_isBigO (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    (fun i => ((2 * k i + 1 : ℕ) : ℝ)) =O[(R.U : Filter ℕ)] fun i => R.J i ^ (1 / 10 : ℝ) := by
  refine IsBigO.trans (.of_bound c (hk.mono fun i hi => ?_)) (TameOperations.lam_isBigO_range S)
  rw [Real.norm_natCast, Real.norm_natCast]
  exact_mod_cast hi

private theorem height_of_le (h : S.Adm y) (fin : ∀ i, S.A.Fin' (y' i)) (le : ∀ i, S.d.D (y' i) ≤ S.d.D (y i)) :
    (fun i => S.d.D (y' i)) =O[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) ^ 2 * R.J i :=
  IsBigO.trans (.of_bound' (.of_forall fun i =>
    (Real.norm_of_nonneg (S.d.D_nonneg (fin i))).trans_le ((le i).trans (le_abs_self _)))) h.height

private theorem mean_centeredMid_isLittleO (y : ℕ → S.A.M.F) :
    (fun i => (centeredMid (a i) (k i) (y i)).mean) =o[(R.U : Filter ℕ)] fun i => (S.lam i : ℝ) :=
  TameOperations.isLittleO_lam S (TameOperations.tendsto_div_lam S (.of_forall fun _ => abs_mean_centeredMid_le_one _ _ _ (TameOperations.mass_one S.A)))

theorem exists_class_centeredMid (h : S.Adm y) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ xm : S.X, S.Rep (fun i => centeredMid (a i) (k i) (y i)) xm.1 := by
  obtain ⟨ρ, lab, -⟩ := h.range
  have fin := fun i => fin_centeredMid (a i) (k i) (h.fin i)
  refine exists_class ⟨fin, ⟨_, fun i => isIntegerLabel_centeredMid _ _ (TameOperations.mass_one S.A) (lab i), width_isBigO hk⟩,
    mean_centeredMid_isLittleO y, height_of_le h fin fun i => ?_⟩ fun ε hε => ⟨c, hk.mono fun i hi => ⟨_,
      (within_centeredMid _ (k i) _ (TameOperations.mass_one S.A)).mono hi, (dist_self _).trans_le (by positivity)⟩⟩
  linarith [D_shiftedRest_add_D_centeredMid (a i) (k i) (lab i), S.d.D_nonneg (fin_shiftedRest (a i) (k i) (h.fin i))]

theorem exists_class_shiftedRest (h : S.Rep y x.1) (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ xr : S.X, S.Rep (fun i => shiftedRest (a i) (k i) (y i)) xr.1 := by
  obtain ⟨ρ, lab, hρ⟩ := h.1.range
  have fin := fun i => fin_shiftedRest (a i) (k i) (h.1.fin i)
  refine exists_class ⟨fin, ⟨_, fun i => isIntegerLabel_shiftedRest _ _ (TameOperations.mass_one S.A) (lab i), ?_⟩, ?_,
    height_of_le h.1 fin fun i => ?_⟩ fun ε hε => ?_
  · simpa only [Nat.cast_add (ρ _)] using hρ.add (width_isBigO hk)
  · refine (h.1.mean.sub (mean_centeredMid_isLittleO (a := a) (k := k) y)).congr_left fun i => ?_
    rw [sub_eq_iff_eq_add, ← mean_box, shiftedRest_box_centeredMid]
  · linarith [D_shiftedRest_add_D_centeredMid (a i) (k i) (lab i), S.d.D_nonneg (fin_centeredMid (a i) (k i) (h.1.fin i))]
  · obtain ⟨c', hc'⟩ := tails_of_rep h ε hε
    refine ⟨c' + c, ?_⟩
    filter_upwards [hc', hk] with i ⟨v, hv, near⟩ hi
    obtain ⟨w, hw, near'⟩ := exists_near_shiftedRest (a i) (k i) (y i) (TameOperations.mass_one S.A) hv
    exact ⟨w, hw.mono (by push_cast; linarith), near'.trans near⟩

theorem exists_tight_window (h : S.Rep y x.1) (least : S.ht y = S.D x) (a : ℕ → ℤ)
    (hk : ∀ᶠ i in (R.U : Filter ℕ), 2 * (k i : ℝ) + 1 ≤ c * S.lam i) :
    ∃ xm : S.X, S.Rep (fun i => centeredMid (a i) (k i) (y i)) xm.1 ∧ ∀ z, S.data.Top (P₀ R) z → S.bν x z = S.D x →
      S.ht (fun i => centeredMid (a i) (k i) (y i)) ≤ S.bν xm z := by
  obtain ⟨xm, hm⟩ := exists_class_centeredMid (a := a) h.1 hk
  obtain ⟨xr, hr⟩ := exists_class_shiftedRest (a := a) h hk
  refine ⟨xm, hm, fun z top tight => ?_⟩
  have chain : ∀ᶠ i in (R.U : Filter ℕ), Comonotone (shiftedRest (a i) (k i) (y i)) (centeredMid (a i) (k i) (y i)) :=
    .of_forall fun i => comonotone_shiftedRest_centeredMid _ _ _
  have heights := hr.ht_box_comono hm chain
  have sum := (hr.box hm).1
  simp only [shiftedRest_box_centeredMid] at heights sum
  obtain rfl : x = xr ⊞ xm := class_unique h sum
  have rest : S.bν xr z ≤ S.D xr := top xr
  linarith [hr.bν_box_comono hm chain z, S.D_le_ht hr, show S.ht (fun i => y i) = S.ht y from rfl]

end AbcFoundations.Heights.FiltrationInterval
