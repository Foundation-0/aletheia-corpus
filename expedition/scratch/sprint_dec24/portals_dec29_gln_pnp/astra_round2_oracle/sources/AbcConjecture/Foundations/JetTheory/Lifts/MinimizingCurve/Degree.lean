module

public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizingCurve.LatticeSubmodularRegularization
public import AbcConjecture.Foundations.JetTheory.Lifts.MinimizingCurve.ValuedLatticeIncrements

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Fil ValLat

variable {K : Type}

theorem Spread.expect_le {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π : ℝ} (hν : Spread ν π) {f : K → ℝ}
    (hf : ∀ s, 0 ≤ f s) {B : ℝ} (hB : ∀ T : Finset K, ∑ s ∈ T, f s ≤ B) : (𝔼 i, f (ν i)) ≤ π * B := by
  classical
  have hcard : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.2 Fintype.card_pos
  have hπ : 0 ≤ π * Fintype.card ι := (Nat.cast_nonneg _).trans (hν (ν (Classical.arbitrary ι)))
  rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hcard, Finset.sum_comp f ν, mul_right_comm]
  refine le_trans (Finset.sum_le_sum fun s _ => ?_)
    ((Finset.mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left (hB (Finset.univ.image ν)) hπ))
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by convert hν s) (hf s)

namespace CurveLat
variable [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {hM : M.mass = 1} (L : CurveLat M hM)

theorem lscSub : IsLscSubmodular L.dg where
  bot := by rw [← map_bot L.cst, L.degree_const₃]
  top := by rw [← TopHomClass.map_top L.cst, L.degree_const₃]
  sub x y := by simpa using L.drop x y ∅
  lsc := L.degreeLowerSemicontinuous

theorem ev_bot (s : K) : L.ev s ⊥ = ⊥ := RkLat.eq_bot_of_val_le (by rw [L.val_ev, RkLat.val_bot])

def loss (s : K) (x y : L.S) : ℝ := val (L.ev s x ⊓ L.ev s y) - val (x ⊓ y)

theorem loss_nonneg (s : K) (x y : L.S) : 0 ≤ L.loss s x y := by
  rw [loss, ← L.val_ev s, sub_nonneg]
  exact ValLat.val_mono ((L.ev s).mono.map_inf_le x y)

variable {L} in
theorem degree_sup_inf_ne_top {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) : L.dg (x ⊔ y) ≠ ∞ ∧ L.dg (x ⊓ y) ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.lscSub.sub x y))

variable {L} in
theorem sum_loss_le {x y : L.S} (hx : L.dg x ≠ ∞) (hy : L.dg y ≠ ∞) (T : Finset K) : ∑ s ∈ T, L.loss s x y ≤
    (L.dg x).toReal + (L.dg y).toReal - (L.dg (x ⊔ y)).toReal - (L.dg (x ⊓ y)).toReal := by
  obtain ⟨h₁, h₂⟩ := degree_sup_inf_ne_top hx hy
  have h := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (L.drop x y T)
  simp only [← loss.eq_1] at h
  rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => L.loss_nonneg s x y, ENNReal.toReal_add hx hy,
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h₁, h₂⟩) ENNReal.ofReal_ne_top, ENNReal.toReal_add h₁ h₂,
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun s _ => L.loss_nonneg s x y)] at h
  linarith

section Steps
variable {L} {ξ : Fil L.S} {R : ℝ}

theorem ae_degree_step_ne_top (h : L.dgF ξ ≠ ∞) : ∀ᵐ a, L.dg (ξ.step a) ≠ ∞ :=
  (ae_lt_top (L.lscSub.measurable_step ξ) h).mono fun _ h => h.ne

theorem integrable_degree_step (h : L.dgF ξ ≠ ∞) : Integrable fun a => (L.dg (ξ.step a)).toReal :=
  integrable_toReal_of_lintegral_ne_top (L.lscSub.measurable_step ξ).aemeasurable h

private theorem support_degree_step (hξ : InRange ξ R) :
    (Function.support fun a => (L.dg (ξ.step a)).toReal) ⊆ Ioc (-R) R := by
  intro a ha
  refine ⟨lt_of_not_ge fun h => ha ?_, le_of_not_gt fun h => ha ?_⟩
  · simp only [hξ.step_of_le h, L.lscSub.top, ENNReal.toReal_zero]
  · simp only [hξ.2 a h, L.lscSub.bot, ENNReal.toReal_zero]

theorem integral_degree_step (hξ : InRange ξ R) (h : L.dgF ξ ≠ ∞) :
    ∫ a in -R..R, (L.dg (ξ.step a)).toReal = (L.dgF ξ).toReal := by
  rw [intervalIntegral.integral_eq_integral_of_support_subset (support_degree_step hξ),
    integral_toReal (L.lscSub.measurable_step ξ).aemeasurable ((ae_degree_step_ne_top h).mono fun _ h => h.lt_top), dgF]

theorem degreeFil_ne_top (hξ : InRange ξ R) (fin : ∀ a, L.dg (ξ.step a) ≠ ∞)
    (int : IntervalIntegrable (fun a => (L.dg (ξ.step a)).toReal) volume (-R) R) : L.dgF ξ ≠ ∞ := by
  have h := (integrableOn_iff_integrable_of_support_subset (support_degree_step hξ)).1 int.1
  have e := ofReal_integral_eq_lintegral_ofReal h (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
  simp only [ENNReal.ofReal_toReal (fin _)] at e
  rw [dgF, ← e]
  exact ENNReal.ofReal_ne_top

theorem degreeF_clip_le (A : ℝ≥0) (ξ : Fil L.S) : L.dgF (ξ.clip A) ≤ L.dgF ξ := by
  refine lintegral_mono fun a => ?_
  rw [step_clip_eq_ite]
  split_ifs
  exacts [L.lscSub.top.le.trans zero_le, le_rfl, L.lscSub.bot.le.trans zero_le]

end Steps

variable {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → M.F) {π R : ℝ}

def lab (x : L.S) : ℝ := 𝔼 i, ip (z i) (ind (L.ev (ν i) x))

def degA (x : L.S) : EReal := if L.dg x = ∞ then ⊥ else (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ)

variable {z}

theorem incr_label_of_inRange (hR : 0 ≤ R) (hz : ∀ i, InRange (z i) R) : Incr R (L.lab ν z) where
  bot := by simp only [lab, L.ev_bot, ((hz _).incr hR).bot, Finset.expect_const_zero]
  abs_le {V W} h := by
    rw [lab, lab, ← Finset.expect_sub_distrib]
    refine (Finset.abs_expect_le _ _).trans (Finset.expect_le Finset.univ_nonempty fun i _ => ?_)
    simpa only [L.val_ev] using ((hz i).incr hR).abs_le ((L.ev (ν i)).mono h)

private theorem inner_ind_ev_le_supermodular {y : M.F} (hR : 0 ≤ R) (hy : InRange y R) (s : K) (x x' : L.S) :
    ip y (ind (L.ev s x)) + ip y (ind (L.ev s x')) ≤
      ip y (ind (L.ev s (x ⊔ x'))) + ip y (ind (L.ev s (x ⊓ x'))) + 2 * R * L.loss s x x' := by
  have h₁ := inner_ind_supermodular y (L.ev s x) (L.ev s x')
  simp only [coneInner_comm _ y] at h₁
  have h₂ := (abs_le.1 ((hy.incr hR).abs_le ((L.ev s).mono.le_map_sup x x'))).1
  have h₃ := (abs_le.1 ((hy.incr hR).abs_le ((L.ev s).mono.map_inf_le x x'))).2
  have e : val (L.ev s (x ⊔ x')) - val (L.ev s x ⊔ L.ev s x') = L.loss s x x' := by
    have m₁ := ValLat.modular x x'
    have m₂ := ValLat.modular (L.ev s x) (L.ev s x')
    rw [L.val_ev, L.val_ev] at m₂
    rw [loss, L.val_ev]
    linarith
  rw [e] at h₂
  rw [L.val_ev, ← loss] at h₃
  linarith

variable {ν ϑ}

omit [Nonempty ι] in
theorem penalizedDegree_of_ne_top {x : L.S} (h : L.dg x ≠ ∞) :
    L.degA ν ϑ z x = (L.lab ν z x - ϑ * (L.dg x).toReal : ℝ) := ite_eq_right h

omit [Nonempty ι] in
theorem penalizedDegree_top : L.degA ν ϑ z ⊤ = L.lab ν z ⊤ := by
  rw [L.penalizedDegree_of_ne_top (by simp [L.lscSub.top]), L.lscSub.top, ENNReal.toReal_zero, mul_zero, sub_zero]

omit [Nonempty ι] in
private theorem penalizedDegree_le_lipschitzReg (hϑ : 0 ≤ ϑ) (N : ℕ) (x : L.S) :
    L.degA ν ϑ z x ≤ (L.lab ν z x - ϑ * (lipReg L.dg N x).toReal : ℝ) := by
  rcases eq_or_ne (L.dg x) ∞ with h | h
  · rw [degA, ite_eq_left h]; exact bot_le
  · rw [L.penalizedDegree_of_ne_top h, EReal.coe_le_coe_iff]
    gcongr
    exact lipReg_le _ N x

omit [Nonempty ι] in
theorem degA_le_label (hϑ : 0 ≤ ϑ) (x : L.S) : L.degA ν ϑ z x ≤ L.lab ν z x :=
  (L.penalizedDegree_le_lipschitzReg hϑ 0 x).trans (EReal.coe_le_coe_iff.2 (sub_le_self _ (mul_nonneg hϑ ENNReal.toReal_nonneg)))

private theorem penalizedDegree_supermodular (hν : Spread ν π) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, InRange (z i) R)
    (x y : L.S) : L.degA ν ϑ z x + L.degA ν ϑ z y ≤ L.degA ν ϑ z (x ⊔ y) + L.degA ν ϑ z (x ⊓ y) := by
  rcases eq_or_ne (L.dg x) ∞ with hx | hx
  · rw [degA, ite_eq_left hx, EReal.bot_add]; exact bot_le
  rcases eq_or_ne (L.dg y) ∞ with hy | hy
  · rw [add_comm, degA, ite_eq_left hy, EReal.bot_add]; exact bot_le
  obtain ⟨h₁, h₂⟩ := degree_sup_inf_ne_top hx hy
  rw [L.penalizedDegree_of_ne_top hx, L.penalizedDegree_of_ne_top hy, L.penalizedDegree_of_ne_top h₁, L.penalizedDegree_of_ne_top h₂, ← EReal.coe_add, ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  have labelledPlaces : L.lab ν z x + L.lab ν z y ≤
      L.lab ν z (x ⊔ y) + L.lab ν z (x ⊓ y) + 2 * R * 𝔼 i, L.loss (ν i) x y := by
    simp only [lab, Finset.mul_expect, ← Finset.expect_add_distrib]
    exact Finset.expect_le_expect fun i _ => L.inner_ind_ev_le_supermodular hR (hz i) (ν i) x y
  have mean := hν.expect_le (fun s => L.loss_nonneg s x y) (sum_loss_le hx hy)
  have h₃ := mul_le_mul_of_nonneg_left mean (by positivity : 0 ≤ 2 * R)
  have h₄ := mul_le_mul_of_nonneg_right hπ (by simpa only [Finset.sum_empty] using sum_loss_le hx hy ∅)
  linarith

private theorem penalizedDegree_upperSemicontinuous (hϑ : 0 < ϑ) (hR : 0 ≤ R) (hz : ∀ i, InRange (z i) R) :
    @UpperSemicontinuous L.S _ (ValLat.metric (L := L.S)).toUniformSpace.toTopologicalSpace _ (L.degA ν ϑ z) := by
  let := ValLat.metric (L := L.S)
  intro x
  refine upperSemicontinuousAt_iff.2 fun c hc => ?_
  obtain ⟨r, hr, hrc⟩ := EReal.lt_iff_exists_real_btwn.1 hc
  obtain ⟨N, hN⟩ : ∃ N, L.lab ν z x - ϑ * (lipReg L.dg N x).toReal < r := by
    by_contra! hN
    have bd : L.dg x ≤ ENNReal.ofReal ((L.lab ν z x - r) / ϑ) := by
      rw [← L.lscSub.iSup_lipReg]
      refine iSup_le fun N => ?_
      rw [← ENNReal.ofReal_toReal (L.lscSub.lipReg_ne_top N x)]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hϑ).2 (by linarith [hN N]))
    have pos : 0 ≤ (L.lab ν z x - r) / ϑ := div_nonneg (by
      linarith [hN 0, mul_nonneg hϑ.le (ENNReal.toReal_nonneg (a := lipReg L.dg 0 x))]) hϑ.le
    rw [L.penalizedDegree_of_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bd), EReal.coe_lt_coe_iff] at hr
    have := (le_div_iff₀ hϑ).1 (ENNReal.toReal_le_of_le_ofReal pos bd)
    linarith
  have c₁ : Continuous (L.lab ν z) :=
    (LipschitzWith.of_dist_le' (K := R) fun x y => (L.incr_label_of_inRange ν hR hz).abs_sub_le_d1 x y).continuous
  have c₂ : Continuous fun x => (lipReg L.dg N x).toReal :=
    (LipschitzWith.of_le_add_mul' N fun x y => sub_le_iff_le_add'.1 ((L.lscSub.lipSub N).lip x y)).continuous
  filter_upwards [(c₁.sub (c₂.const_mul ϑ)).continuousAt.eventually_lt_const hN] with y hy
  exact ((L.penalizedDegree_le_lipschitzReg hϑ.le N y).trans_lt (EReal.coe_lt_coe_iff.2 hy)).trans hrc

private theorem sum_mul_le_coe {κ : Type*} (s : Finset κ) (w : κ → ℝ≥0) {d : κ → EReal} {g : κ → ℝ}
    (h : ∀ i, d i ≤ g i) : ∑ i ∈ s, ((w i : ℝ) : EReal) * d i ≤ (∑ i ∈ s, w i * g i : ℝ) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.sum_cons, EReal.coe_add, EReal.coe_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (h i) (EReal.coe_nonneg.2 (w i).coe_nonneg)) ih

theorem exists_harderNarasimhan_filtration (hν : Spread ν π) (hϑ : 0 < ϑ) (hR : 0 ≤ R) (hπ : 2 * R * π ≤ ϑ) (hz : ∀ i, InRange (z i) R) :
    ∃ h : Fil L.S, InRange h R ∧
      (∀ x, L.dg x ≠ ∞ → L.lab ν z x - ϑ * (L.dg x).toReal ≤ ip (ind x) h) ∧ ∀ a, L.dg (h.step a) ≠ ∞ ∧
        L.lab ν z (h.step a) - ϑ * (L.dg (h.step a)).toReal = ip (ind (h.step a)) h := by
  have incr := L.incr_label_of_inRange ν hR hz
  obtain ⟨h, hle, heq⟩ := exists_isHarderNarasimhan₂ (L.degA ν ϑ z)
    (by rw [L.penalizedDegree_of_ne_top (by simp [L.lscSub.bot])]; simp [incr.bot, L.lscSub.bot])
    (by rw [L.penalizedDegree_top]; exact EReal.coe_ne_bot _)
    (fun x => ((L.degA_le_label hϑ.le x).trans_lt (EReal.coe_lt_top _)).ne)
    (L.penalizedDegree_supermodular hν hR hπ hz) (L.penalizedDegree_upperSemicontinuous hϑ hR hz) (3 * R) fun n S w c x hS hx => by
      refine le_trans ?_ (EReal.coe_le_coe_iff.2 (incr.bound hR L.mass_S hS w c x hx))
      rw [L.penalizedDegree_top, EReal.coe_sub, EReal.coe_mul]
      refine EReal.sub_le_sub ?_ le_rfl
      exact sum_mul_le_coe _ w fun i => L.degA_le_label hϑ.le (S i)
  have fin : ∀ a, L.dg (h.step a) ≠ ∞ := fun a hd => by
    have := heq a
    rw [degA, ite_eq_left hd] at this
    exact EReal.bot_ne_coe _ this
  refine ⟨h, incr.inRange ?_ fun a => ?_, fun x hx => ?_, fun a => ⟨fin a, ?_⟩⟩
  · simpa only [L.penalizedDegree_top, EReal.coe_le_coe_iff] using hle ⊤
  · simpa only [heq, EReal.coe_le_coe_iff] using L.degA_le_label (ν := ν) (z := z) hϑ.le (h.step a)
  · simpa only [L.penalizedDegree_of_ne_top hx, EReal.coe_le_coe_iff] using hle x
  · simpa only [L.penalizedDegree_of_ne_top (fin a), EReal.coe_eq_coe_iff] using heq a

end CurveLat

end AbcFoundations.JetTheory
