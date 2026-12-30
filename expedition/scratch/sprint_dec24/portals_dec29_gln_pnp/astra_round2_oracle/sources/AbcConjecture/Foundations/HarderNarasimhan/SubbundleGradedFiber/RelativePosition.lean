module

public import AbcConjecture.Foundations.HarderNarasimhan.SubbundleGradedFiber.PoleOrderKey
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard PP PP.Sub
namespace HarderNarasimhan.GradedFiberBundle
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : Subbundle₂ M) (c : Cells M)

theorem par_degen (y : M.F) : Par c.z c.z' (c.degen.fil y) := (c.opp.keeps_iff _).1 fun _ => c.keeps_grSub _

theorem keeps_degen_box (y : M.F) : Fil.Keeps c.z c.z' (c.degen.fil y ⊞₂ c.z') :=
  (c.opp.keeps_iff _).2 (Par.box c.opp (par_degen c y) (par_self (swap c).opp).symm)

theorem intLab_degen {y : M.F} {S : ℕ} (hy : IsIntegerLabel y S) : IsIntegerLabel (c.degen.fil y) S :=
  ⟨fun a => congrArg (c.grSub Unit) (hy.1 a), (congrArg (c.grSub Unit) hy.2.1).trans (c.grSub_top _),
    (congrArg (c.grSub Unit) hy.2.2).trans (c.grSub_bot _)⟩

private theorem length_fibre_inf_le {U : M.Sub Unit} (hU : Fil.KeepsSub c.z c.z' U) :
    FiniteLengthSystem.lg (M := M) (fibre 𝔟 g c ⊓ U) ≤ FiniteLengthSystem.lg (M := M) (𝔟.subbundleGradedFiber g c ⊓ U) := by
  rw [← (swap c).length_grSub, gradedFiber_eq_grSub]
  refine FiniteLengthSystem.length_mono₂ (le_inf ((swap c).grSub_mono _ inf_le_left) ?_)
  exact ((swap c).grSub_mono _ inf_le_right).trans ((swap c).grSub_eq (keepsSub_swap.2 hU)).le

variable {n : ℕ} {N L : ℤ}
include hg

private theorem length_sections_step (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteLengthSystem.lg (sec 𝔟 (st c.z) g n N) - FiniteLengthSystem.lg (sec 𝔟 (st c.z) g n (N + 1)) = 𝔟.rk := by
  rw [← length_fibre_cells_eq_rank 𝔟 hg c, ← lead_sec 𝔟 hg h₀ h₁, length_lead (sections_le_window _ _), sec, inf_assoc,
    inf_eq_right.2 (window_succ_le (st_anti _) _ _), sec]

private theorem length_sections_steps (h₀ : (c.R : ℤ) ≤ N) (D : ℕ) (h₁ : N + D + c.R ≤ n) :
    FiniteLengthSystem.lg (sec 𝔟 (st c.z) g n N) - FiniteLengthSystem.lg (sec 𝔟 (st c.z) g n (N + D)) = D * 𝔟.rk := by
  induction D with
  | zero => simp
  | succ D ih =>
    have := length_sections_step hg 𝔟 c (n := n) (N := N + D) (by omega) (by omega)
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    linarith [ih (by omega)]

private theorem length_layer_le (y : M.F) (h₀ : (c.R : ℤ) ≤ N) (h₁ : N + c.R < n) :
    FiniteLengthSystem.lg (M := M) (sec 𝔟 (st y) g n L ⊓ win (st c.z) n N) -
        FiniteLengthSystem.lg (M := M) (sec 𝔟 (st y) g n L ⊓ win (st c.z) n (N + 1)) ≤
      FiniteLengthSystem.lg (M := M) (𝔟.subbundleGradedFiber g c ⊓ st (c.degen.fil y ⊞₂ c.z') (L - N)) := by
  have piece := length_lead (S := sec 𝔟 (st y) g n L ⊓ win (st c.z) n N) inf_le_right
  rw [inf_assoc, inf_eq_right.2 (window_succ_le (st_anti _) _ _)] at piece
  rw [← piece]
  refine (FiniteLengthSystem.length_mono₂ (le_inf ?_ ?_)).trans (length_fibre_inf_le 𝔟 c (keeps_degen_box c y _))
  · exact (lead_mono (inf_le_inf_right _ inf_le_left)).trans (lead_sec 𝔟 hg h₀ h₁).le
  · refine le_of_elements_subset₂ fun w hw => ?_
    obtain ⟨x, hx, rfl⟩ := (mem_lead inf_le_right).1 hw
    refine Submodule.sum_mem _ fun i _ => ?_
    have box := Fil.inf_le_box_step (c.degen.fil y) c.z' ((L - i : ℤ) : ℝ) ((-(N - i) : ℤ) : ℝ)
    rw [show ((L - i : ℤ) : ℝ) + ((-(N - i) : ℤ) : ℝ) = (L - N : ℤ) by push_cast; ring] at box
    exact elements_mono₃ box (mem_elements_inf₂.2 ⟨cellProj_mem_grSub (mem_jetWindow_iff.1 hx.1.2 i) (mem_jetWindow_iff.1 hx.2 i), cellProj_mem_step_neg c _ _⟩)

omit hg in
private theorem window_le_of_bounds {y y' : M.F} {S S' : ℕ} (hy : IsIntegerLabel y S) (hy' : IsIntegerLabel y' S') {N' : ℤ}
    (h : N' + S + S' ≤ N) : win (st y) n N ≤ win (st y') n N' := window_le_window fun i => by
  rcases lt_or_ge (S : ℤ) (N - i) with hi | hi
  · rw [st_eq_bot hy hi]; exact bot_le
  · rw [st_eq_top hy' (by omega)]; exact le_top

theorem con_sub_le_of_intLab {y : M.F} {S : ℕ} (hy : IsIntegerLabel y S) :
    𝔟.con g y - 𝔟.con g c.z ≤ ip (Fil.ind (𝔟.subbundleGradedFiber g c)) (c.degen.fil y ⊞₂ c.z') := by
  obtain ⟨D, hD⟩ : ∃ D, D = S + c.R := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = D + c.R + 1 := ⟨_, rfl⟩
  let F : ℕ → ℝ := fun i => FiniteLengthSystem.lg (M := M) (sec 𝔟 (st y) g (2 * L) L ⊓ win (st c.z) (2 * L) (L - D + i))
  have first : F 0 = FiniteLengthSystem.lg (sec 𝔟 (st y) g (2 * L) L) :=
    congrArg FiniteLengthSystem.lg (inf_eq_left.2 ((sections_le_window _ _).trans (window_le_of_bounds hy c.int (by omega))))
  have last : F (2 * D) = FiniteLengthSystem.lg (sec 𝔟 (st c.z) g (2 * L) (L + D)) := by
    simp only [F, show (L : ℤ) - D + (2 * D : ℕ) = L + D by omega, sec]
    rw [inf_assoc, inf_eq_right.2 (window_le_of_bounds c.int hy (by omega))]
  have layers : F 0 - F (2 * D) ≤ ∑ i ∈ Finset.range (2 * D),
      FiniteLengthSystem.lg (M := M) (𝔟.subbundleGradedFiber g c ⊓ (c.degen.fil y ⊞₂ c.z').step (D - i)) := by
    rw [← Finset.sum_range_sub']
    refine Finset.sum_le_sum fun i hi => ?_
    have := Finset.mem_range.1 hi
    rw [step_eq_st _ (m := L - (L - D + i)) (by push_cast; ring)]
    simp only [F, Nat.cast_succ, ← add_assoc]
    exact length_layer_le hg 𝔟 c y (by omega) (by omega)
  have steps := length_sections_steps hg 𝔟 c (n := 2 * L) (N := L) (by omega) D (by omega)
  have total := IsIntegerLabel.inner_indicator_add_eq_sum_length (hD ▸ (intLab_degen c hy).box c.int') (𝔟.subbundleGradedFiber g c)
  rw [length_gradedFiber hg] at total
  rw [𝔟.con_eq_conInt hg (hy.mono (R' := L) (by omega)), 𝔟.con_eq_conInt hg (c.int.mono (R' := L) (by omega)),
    Subbundle₂.conInt, Subbundle₂.conInt, lattice_eq_window, lattice_eq_window]
  simp only [sec] at first last steps
  linarith

open MeasureTheory Filter Topology

private theorem con_sub_le_dist (y y' : M.F) : 𝔟.con g y - 𝔟.con g y' ≤ √𝔟.rk * dist y y' := by
  have hr : 0 ≤ 𝔟.rk := length_fibre_cells_eq_rank 𝔟 hg ⟨0, 0, 0, box_zero 0, IsIntegerLabel.zero⟩ ▸ FiniteLengthSystem.length_nonneg₃ _
  refine le_of_tendsto ((𝔟.tendsto_con hg y).sub (𝔟.tendsto_con hg y')) ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have e : nrm (Fil.ind (𝔟.jet g q)) * dist (jetLabel y q) (jetLabel y' q) = √𝔟.rk * dist y y' * q := by
    refine (sq_eq_sq₀ (mul_nonneg (nrm_nonneg _) dist_nonneg) (by positivity)).1 ?_
    rw [mul_pow, mul_pow, mul_pow, Fil.nrm_ind_sq, FiniteLengthSystem.val_eq_length, 𝔟.length_jet hg, dist_jetLabel, Real.sq_sqrt hr]
    ring
  rw [← sub_div, sub_sub_sub_cancel_right, div_le_iff₀ (Nat.cast_pos.2 hq), ← e, coneInner_comm, coneInner_comm (jetLabel y' q)]
  exact product_sub_product_le _ _ _

private theorem continuous_con : Continuous (𝔟.con g) :=
  (LipschitzWith.of_le_add_mul' √𝔟.rk fun y y' => sub_le_iff_le_add'.1 (con_sub_le_dist hg 𝔟 y y')).continuous

private theorem integrable_con_round (x : M.F) :
    IntervalIntegrable (fun θ : ℝ => 𝔟.con g ((x.addConst θ).round 1 0 one_pos)) volume 0 1 :=
  Monotone.intervalIntegrable fun _ _ h => 𝔟.con_mono hg fun _ => x.anti (sub_le_sub_left h _)

omit hg in
private theorem isIntegerLabel_round_clip (y : M.F) (A : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsIntegerLabel (((y.clip A).addConst θ).round 1 0 one_pos) (A + 1) := by
  have step : ∀ m : ℤ, (((y.clip A).addConst θ).round 1 0 one_pos).step m = (y.clip A).step (m - θ) := by simp
  refine ⟨fun a => by simp, ?_, ?_⟩
  · rw [show -((A + 1 : ℕ) : ℝ) = (-(A + 1) : ℤ) by simp, step, Fil.step_clip_eq_ite, ite_eq_left]
    push_cast
    linarith [hθ.1]
  · rw [show ((A + 1 : ℕ) : ℝ) + 1 = (A + 2 : ℤ) by push_cast; ring, step, Fil.step_clip_eq_ite, ite_eq_right,
      ite_eq_right] <;> push_cast <;> linarith [hθ.2, (Nat.cast_nonneg A : (0 : ℝ) ≤ A)]

private theorem inner_degeneration_boxAdd (y : M.F) : ip (Fil.ind (𝔟.subbundleGradedFiber g c)) (c.degen.fil y ⊞₂ c.z') =
    (Subbundle₂.const (𝔟.subbundleGradedFiber g c)).con g (c.degen.fil y) + ip (Fil.ind (𝔟.subbundleGradedFiber g c)) c.z' := by
  rw [Subbundle₂.con_const hg]
  exact Par.inner_box_of_parallel (swap c).opp (par_degen c y).symm (Par.symm (keeps_gradedFiber 𝔟 g c))

private theorem contact_sub_le_inner_clip (y : M.F) (A : ℕ) :
    𝔟.con g (y.clip A) - 𝔟.con g c.z ≤ ip (Fil.ind (𝔟.subbundleGradedFiber g c)) (c.degen.fil (y.clip A) ⊞₂ c.z') := by
  have int := integrable_con_round hg (Subbundle₂.const (𝔟.subbundleGradedFiber g c)) (c.degen.fil (y.clip A))
  have mean := intervalIntegral.integral_mono_on zero_le_one (integrable_con_round hg 𝔟 (y.clip A))
    (int.add (intervalIntegrable_const (c := ip (Fil.ind (𝔟.subbundleGradedFiber g c)) c.z' + 𝔟.con g c.z))) fun θ hθ => by
      have := con_sub_le_of_intLab hg 𝔟 c (isIntegerLabel_round_clip y A hθ)
      rw [inner_degeneration_boxAdd hg, sub_le_iff_le_add, add_assoc] at this
      exact this
  rw [intervalIntegral.integral_add int intervalIntegrable_const, ← Subbundle₂.con_eq_integral hg,
    ← Subbundle₂.con_eq_integral hg, intervalIntegral.integral_const, sub_zero, one_smul] at mean
  rw [inner_degeneration_boxAdd hg]
  linarith

theorem contact_sub_le_inner_gradedFiber (y : M.F) :
    𝔟.con g y - 𝔟.con g c.z ≤ ip (Fil.ind (𝔟.subbundleGradedFiber g c)) (c.degen.fil y ⊞₂ c.z') := by
  have lim : Tendsto (fun A : ℕ => y.clip A) atTop (𝓝 y) :=
    tendsto_iff_dist_tendsto_zero.2 (by simpa only [dist_comm y] using Fil.tendsto_dist_clip y)
  have gr : Continuous c.degen.fil :=
    (Fil.mapVal_lip _ (c.degen.lengthGr Unit) (c.degen.gr_top Unit)).continuous
  have right : Continuous fun y => ip (Fil.ind (𝔟.subbundleGradedFiber g c)) (c.degen.fil y ⊞₂ c.z') :=
    continuous_coneInner.comp (continuous_const.prodMk (continuous_box.comp (gr.prodMk continuous_const)))
  exact le_of_tendsto_of_tendsto' ((((continuous_con hg 𝔟).tendsto y).comp lim).sub_const _)
    ((right.tendsto y).comp lim) (contact_sub_le_inner_clip hg 𝔟 c y)

end HarderNarasimhan.GradedFiberBundle
end AbcFoundations
