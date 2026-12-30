module

public import AbcConjecture.Foundations.JetTheory.GradedAlongPoint
import AbcConjecture.Foundations.JetTheory.UltraproductFactors.Tower
import AbcConjecture.Foundations.JetTheory.UltraproductFactors.UltraproductDegenerations

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} {Γ : Type} [Group Γ]

def Adm (V x : ℕ → M.F) : Prop :=
  ∀ ε > 0, ∃ A : ℝ, ∀ᶠ d in atTop, ∫ t, (max (|t| - A) 0) ^ 2 ∂diffLaw (x d) (V d) ≤ ε

structure GrTower (a : Act Γ M) (V : ℕ → M.F) where
  N : FiniteLengthSystem.{0} (Kb p)
  mass : N.mass = 1
  U : Ultrafilter ℕ
  hU : (U : Filter ℕ) ≤ atTop
  gr : FiniteLengthSystem.Degen M N
  low : (ℕ → M.F) → N.F
  low_dist : ∀ x y, Adm V x → Adm V y → dist (low x) (low y) = ulim U fun d => dRay (V d) (x d) (y d)
  gr_low : ∀ u, gr.fil u = low fun d => u ⊞₂ V d
  b : Act Γ N
  b_low : ∀ g x, Adm V x → b.fil g (low x) = low fun d => a.fil g (x d)
  b_gr : ∀ g (ι : Type) [Fintype ι] (S : M.Sub ι), (b.hom g).app ι (gr.gr ι S) = gr.gr ι ((a.hom g).app ι S)
  bot : ∀ (C : Finset (OnePoint (ZMod p))) (z : OnePoint (ZMod p) → M.F) s,
    (∀ᶠ d in atTop, ip (V d) (hR p C z s) ≤ ∑ v ∈ C, ip (V d) (z v)) →
    gr.fil (hR p C z s) = hR p C (fun v => gr.fil (z v)) s

private theorem Adm.ui {V x : ℕ → M.F} (hx : Adm V x) {N : ℕ → FiniteLengthSystem.{0} (Kb p)} {gr : ∀ d, FiniteLengthSystem.Degen M (N d)}
    {V' : ∀ d, (N d).F} (h : ∀ d, FiniteLengthSystem.IsGrAlong (gr d) (V d) (V' d)) {𝒰 : Ultrafilter ℕ}
    (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) : Fil.UniformlySquareIntegrable 𝒰 fun d => (gr d).fil (x d) ⊞₂ V' d := fun ε hε => by
  obtain ⟨A, hA⟩ := hx (ε ^ 2) (by positivity)
  exact ⟨A.toNNReal, h𝒰 <| hA.mono fun d hd =>
    (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ((UltraFactors.dist_clip_sq_le_integral_diffLaw (h d) (x d) A).trans hd)⟩

theorem exists_grTower (hM : M.mass = 1) (a : Act Γ M) (V : ℕ → M.F) (h : ∀ g, ∀ᶠ d in atTop, a.fil g (V d) = V d) :
    Nonempty (GrTower a V) := by
  let H : ℕ → Subgroup Γ := fun d => @MulAction.stabilizer Γ M.F _ (UltraFactors.toF a).mulAction (V d)
  choose N gr V' b along fix equi bot using fun d => exists_grAlong_bot (a.comp (H d).subtype) (V d) fun g => g.2
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨Ω, ⟨U⟩⟩ := FiniteLengthSystem.exists_ultra (hyperfilter ℕ) N M.mass fun d => (gr d).mass.le
  obtain ⟨B, π, hπ, hB⟩ := UltraFactors.exists_act_germ U H (fun g => h𝒰 (h g)) fun d => UltraFactors.toF (b d)
  have equi' : ∀ g, ∀ᶠ d in (hyperfilter ℕ : Filter ℕ), ∀ (ι : Type) [Fintype ι] (S : M.Sub ι),
      ((b d).hom (π g d)).app ι ((gr d).gr ι S) = (gr d).gr ι ((a.hom g).app ι S) :=
    fun g => (hπ g).mono fun d hd ι _ S =>
      (equi d (π g d) ι S).trans (congrArg (fun γ => (gr d).gr ι ((a.hom γ).app ι S)) hd)
  refine ⟨{
    N := Ω
    mass := (U.degen gr).mass.trans hM
    U := hyperfilter ℕ
    hU := h𝒰
    gr := U.degen gr
    low := fun x => U.lim fun d => (gr d).fil (x d) ⊞₂ V' d
    low_dist := fun x y hx hy => ?_
    gr_low := fun u => ?_
    b := UltraFactors.ofF B
    b_low := fun g x hx => ?_
    b_gr := fun g ι _ S => (hB g ι _).trans (U.cls_congr ((equi' g).mono fun d hd => hd ι S))
    bot := fun C z s hz => UltraFactors.bot_degen C z s U gr (h𝒰 (hz.mono fun d hd => bot d C z s hd)) }⟩
  · refine (ultralimit_eq_of_tendsto₂ ?_).symm
    simpa only [UltraFactors.dist_low (along _)] using (U.toRkLat Unit).tendsto_dist (hx.ui along h𝒰) (hy.ui along h𝒰)
  · simp only [UltraFactors.low_box (along _), U.degen_fil]
  · refine (U.act_lim (b := B) (fun d => (b d).lg (π g d)) (hB g Unit) (hx.ui along h𝒰)).trans ?_
    refine (U.toRkLat Unit).lim_congr ((equi' g).mono fun d hd => ?_)
    rw [FiniteLengthSystem.mapFiltration_box]
    exact congrArg₂ _ (Fil.ext (funext fun c => hd Unit _)) (fix d (π g d))

theorem adm_of_law {V x : ℕ → M.F} {y y' : M.F} (h : ∀ᶠ d in atTop, diffLaw (x d) (V d) = diffLaw y y') :
    Adm V x := fun ε hε => by
  obtain ⟨A, hA⟩ := ((UltraFactors.tendsto_tail (UltraFactors.memLp_diffLaw y y')).eventually_le_const hε).exists
  exact ⟨A, h.mono fun d hd => by rwa [hd]⟩
theorem adm_box (V : ℕ → M.F) (u : M.F) : Adm V fun d => u ⊞₂ V d :=
  adm_of_law (.of_forall fun d => UltraFactors.diffLaw_box (V d) u)
theorem Adm.congr {V x y : ℕ → M.F} (h : Adm V x) (e : ∀ᶠ d in atTop, x d = y d) : Adm V y := fun ε hε => by
  obtain ⟨A, hA⟩ := h ε hε
  exact ⟨A, (hA.and e).mono fun d hd => hd.2 ▸ hd.1⟩

private theorem adm_self (V : ℕ → M.F) : Adm V V := by simpa only [zero_box] using adm_box V 0

private theorem Adm.bdd {V x : ℕ → M.F} (h : Adm V x) : ∃ C, ∀ᶠ d in atTop, dist (x d) (V d) ≤ C := by
  obtain ⟨A, hA⟩ := h 1 one_pos
  refine ⟨√(2 * 1 + 2 * A ^ 2 * M.mass), hA.mono fun d hd => Real.le_sqrt_of_sq_le ?_⟩
  linarith [UltraFactors.dist_sq_le_tail (x d) (V d) A]

namespace GrTower
variable {a : Act Γ M} {V : ℕ → M.F} (T : GrTower a V)

private theorem tendsto_dist {x y : ℕ → M.F} (hx : Adm V x) (hy : Adm V y) :
    Tendsto (fun d => dRay (V d) (x d) (y d)) T.U (𝓝 (dist (T.low x) (T.low y))) := by
  obtain ⟨C, hC⟩ := hx.bdd
  obtain ⟨D, hD⟩ := hy.bdd
  rw [T.low_dist x y hx hy]
  refine tendsto_ultralimit_of_bounded (C := C + D) _ (T.hU ((hC.and hD).mono fun d hd => ?_))
  rw [abs_of_nonneg (dRay_nonneg _ _ _)]
  linarith [dRay_le (V d) (x d) (y d), dist_triangle_right (x d) (y d) (V d), hd.1, hd.2]

private theorem lim_eq {f : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 s)) (e : ∀ᶠ d in atTop, f d = r) : s = r :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (T.hU (e.mono fun _ hd => hd.symm)))

private theorem lim_le {f g : ℕ → ℝ} {r s : ℝ} (h : Tendsto f T.U (𝓝 r)) (h' : Tendsto g T.U (𝓝 s))
    (e : ∀ᶠ d in atTop, f d ≤ g d) : r ≤ s := le_of_tendsto_of_tendsto h h' (T.hU e)

theorem low_congr {x y : ℕ → M.F} (h : Adm V x) (e : ∀ᶠ d in atTop, x d = y d) : T.low x = T.low y :=
  dist_eq_zero.1 <| T.lim_eq (T.tendsto_dist h (h.congr e)) <| e.mono fun d hd =>
    le_antisymm (by simpa only [hd, dist_self] using dRay_le (V d) (y d) (y d)) (dRay_nonneg _ _ _)
theorem low_V : T.low V = 0 := by simpa only [zero_box, FiniteLengthSystem.Degen.fil_zero] using (T.gr_low 0).symm
theorem b_fil (g : Γ) (u : M.F) : T.b.fil g (T.gr.fil u) = T.gr.fil (a.fil g u) :=
  Fil.ext (funext fun c => T.b_gr g Unit (u.step c))

private theorem tendsto_nrm {x : ℕ → M.F} (h : Adm V x) :
    Tendsto (fun d => dist (x d) (V d)) T.U (𝓝 (nrm (T.low x))) := by
  simpa only [UltraFactors.dRay_self_right, T.low_V, nrm] using T.tendsto_dist h (adm_self V)

theorem nrm_low {x : ℕ → M.F} (h : Adm V x) {r : ℝ} (e : ∀ᶠ d in atTop, dist (x d) (V d) = r) :
    nrm (T.low x) = r := T.lim_eq (T.tendsto_nrm h) e

private theorem tendsto_inner_low_gr {x : ℕ → M.F} (hx : Adm V x) (u : M.F) :
    Tendsto (fun d => (dist (x d) (V d) ^ 2 + nrm u ^ 2 - dRay (V d) (x d) (u ⊞₂ V d) ^ 2) / 2) T.U
      (𝓝 (ip (T.low x) (T.gr.fil u))) := by
  rw [ip, FiniteLengthSystem.Degen.nrm_fil, T.gr_low]
  exact ((((T.tendsto_nrm hx).pow 2).add_const _).sub ((T.tendsto_dist hx (adm_box V u)).pow 2)).div_const 2

theorem inner_graded_sub_ge {x : ℕ → M.F} (hx : Adm V x) (u : M.F) {r : ℝ}
    (h : ∀ᶠ d in atTop, r ≤ ip (x d) u - ip (V d) u) : r ≤ ip (T.low x) (T.gr.fil u) :=
  T.lim_le tendsto_const_nhds (T.tendsto_inner_low_gr hx u) (h.mono fun _ hd => hd.trans (UltraFactors.inner_sub_inner_le_dRay _ _ _))
theorem mean_low {x : ℕ → M.F} (h : Adm V x) {r : ℝ} (e : ∀ᶠ d in atTop, (x d).mean - (V d).mean = r) :
    (T.low x).mean = r := by
  have key : ∀ c : ℝ, c * r ≤ c * (T.low x).mean := fun c => by
    have := T.inner_graded_sub_ge h (Fil.const c) (r := c * r) <| e.mono fun d hd => by
      rw [coneInner_comm, coneInner_comm (V d), Fil.inner_const_left, Fil.inner_const_left, ← hd, mul_sub]
    rwa [FiniteLengthSystem.Degen.fil, Fil.mapVal_const, coneInner_comm, Fil.inner_const_left] at this
  linarith [key 1, key (-1)]
theorem gr_iso {u u' : M.F} (h : ∀ᶠ d in atTop, ip (V d) (u ⊞₂ u') = ip (V d) u + ip (V d) u') :
    dist (T.gr.fil u) (T.gr.fil u') = dist u u' ∧ T.gr.fil (u ⊞₂ u') = T.gr.fil u ⊞₂ T.gr.fil u' := by
  have iso : dist (T.gr.fil u) (T.gr.fil u') = dist u u' := by
    rw [T.gr_low, T.gr_low]
    exact T.lim_eq (T.tendsto_dist (adm_box V u) (adm_box V u')) (h.mono fun _ => UltraFactors.dRay_box_of_add)
  exact ⟨iso, Fil.mapVal_box_of_dist _ _ _ iso⟩
theorem gr_smul (c : ℝ≥0) (u : M.F) : T.gr.fil (c • u) = c • T.gr.fil u := T.gr.fil_smul c u
theorem dist_low {x y : ℕ → M.F} (hx : Adm V x) (hy : Adm V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, ip (V d) (x d ⊞₂ y d) = ip (V d) (x d) + ip (V d) (y d) ∧ dist (x d) (y d) = r) :
    dist (T.low x) (T.low y) = r :=
  T.lim_eq (T.tendsto_dist hx hy) (h.mono fun _ hd => (UltraFactors.dRay_of_add hd.1).trans hd.2)
theorem dist_low_le {x y : ℕ → M.F} (hx : Adm V x) (hy : Adm V y) {r : ℝ}
    (h : ∀ᶠ d in atTop, dist (x d) (y d) ≤ r) : dist (T.low x) (T.low y) ≤ r :=
  T.lim_le (T.tendsto_dist hx hy) tendsto_const_nhds (h.mono fun _ hd => (dRay_le _ _ _).trans hd)
theorem low_box {x y z : ℕ → M.F} (hx : Adm V x) (hy : Adm V y) (hz : Adm V z)
    (h : ∀ᶠ d in atTop, ip (V d) (x d ⊞₂ y d) = ip (V d) (x d) + ip (V d) (y d) ∧ x d ⊞₂ y d = z d ⊞₂ V d) :
    T.low x ⊞₂ T.low y = T.low z := by
  have norm : nrm (T.low z) ^ 2 = nrm (T.low x ⊞₂ T.low y) ^ 2 := by
    have lim := ((((T.tendsto_nrm hx).pow 2).const_mul 2).add (((T.tendsto_nrm hy).pow 2).const_mul 2)).sub
      ((T.tendsto_dist hx hy).pow 2)
    have := tendsto_nhds_unique_of_eventuallyEq ((T.tendsto_nrm hz).pow 2) lim <| T.hU <| h.mono fun d hd => by
      simp only [UltraFactors.dRay_of_add hd.1]
      exact UltraFactors.dist_sq_of_box hd.1 hd.2
    rw [this, nrm_box_sq, dist_sq_eq]
    ring
  have h₁ : dist (T.low z) (T.low x) ≤ nrm (T.low y) :=
    T.lim_le (T.tendsto_dist hz hx) (T.tendsto_nrm hy) (h.mono fun _ hd => UltraFactors.dRay_le_of_box hd.2)
  have h₂ : dist (T.low z) (T.low y) ≤ nrm (T.low x) :=
    T.lim_le (T.tendsto_dist hz hy) (T.tendsto_nrm hx)
      (h.mono fun _ hd => UltraFactors.dRay_le_of_box ((box_comm _ _).trans hd.2))
  refine (eq_box ?_ ?_).symm
  · exact (pow_left_inj₀ (nrm_nonneg _) (nrm_nonneg _) two_ne_zero).1 norm |>.le
  · have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
    have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
    rw [dist_sq_eq] at h₃ h₄
    linarith
theorem low_box_gr {x : ℕ → M.F} {u : M.F} (hx : Adm V x) (hz : Adm V fun d => x d ⊞₂ u)
    (h : ∀ᶠ d in atTop, ip (V d) (x d ⊞₂ u) = ip (V d) (x d) + ip (V d) u) :
    T.low x ⊞₂ T.gr.fil u = T.low fun d => x d ⊞₂ u := by
  rw [T.gr_low]
  refine T.low_box hx (adm_box V u) hz (h.mono fun d hd => ?_)
  have e : x d ⊞₂ (u ⊞₂ V d) = x d ⊞₂ u ⊞₂ V d := by
    simpa only [HCone.zero_smul, box_zero, zero_add, one_smul] using rig_box (V d) (x d) u hd 0 1
  exact ⟨by rw [e, UltraFactors.inner_box_self₂, UltraFactors.inner_box_self₂, hd, add_assoc], e⟩
theorem gr_opp {n n' : M.F} (h : Fil.Opp n n') (hk : ∀ᶠ d in atTop, Fil.Keeps n n' (V d)) :
    Fil.Opp (T.gr.fil n) (T.gr.fil n') ∧ (∀ u, Fil.Keeps n n' u → Fil.Keeps (T.gr.fil n) (T.gr.fil n') (T.gr.fil u)) ∧
    ∀ x, Adm V x → (∀ᶠ d in atTop, Fil.Keeps n n' (x d)) → Fil.Keeps (T.gr.fil n) (T.gr.fil n') (T.low x) := by
  have zero : n ⊞₂ n' = 0 := h
  have opp : Fil.Opp (T.gr.fil n) (T.gr.fil n') := by
    have := (T.gr_iso (u := n) (u' := n') <| hk.mono fun d hd => by
      rw [zero, coneInner_zero_right, (h.keeps_iff _).1 hd]).2
    rw [zero, FiniteLengthSystem.Degen.fil_zero] at this
    exact this.symm
  refine ⟨opp, fun u hu => (opp.keeps_iff _).2 (le_antisymm (opp.ip_add_ip_nonpos _) ?_),
    fun x hx hx' => (opp.keeps_iff _).2 (le_antisymm (opp.ip_add_ip_nonpos _) ?_)⟩
  · linarith [(h.keeps_iff _).1 hu, T.gr.inner_le_inner_degeneration₂ u n, T.gr.inner_le_inner_degeneration₂ u n']
  · refine T.lim_le tendsto_const_nhds ((T.tendsto_inner_low_gr hx n).add (T.tendsto_inner_low_gr hx n')) ?_
    filter_upwards [hk, hx'] with d h₁ h₂
    linarith [(h.keeps_iff _).1 h₁, (h.keeps_iff _).1 h₂, UltraFactors.inner_sub_inner_le_dRay (V d) (x d) n, UltraFactors.inner_sub_inner_le_dRay (V d) (x d) n']
end GrTower

end AbcFoundations.JetTheory
