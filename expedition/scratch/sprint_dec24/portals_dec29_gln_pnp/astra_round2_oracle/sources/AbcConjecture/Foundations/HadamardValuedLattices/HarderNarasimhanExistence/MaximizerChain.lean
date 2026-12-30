module

public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology MeasureTheory Set
noncomputable section
namespace AbcFoundations
namespace HNExistence
open ValLat
variable {L : Type*} [RkLat L]

structure IsRealDegreeFunction (P : Sublattice L) (d : L → ℝ) : Prop where
  bot_mem : ⊥ ∈ P
  top_mem : ⊤ ∈ P
  bot : d ⊥ = 0
  sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)
  usc : ∀ T c, (∀ ε > 0, ∃ S ∈ P, d1 S T < ε ∧ c - ε < d S) → T ∈ P ∧ c ≤ d T
  bdd : ∃ C, ∀ S ∈ P, d S ≤ C

def IsTiltedMaximizer (P : Sublattice L) (d : L → ℝ) (a : ℝ) (S : L) : Prop :=
  S ∈ P ∧ ∀ T ∈ P, d T - a * val T ≤ d S - a * val S

def supDegreeSubSlope (P : Sublattice L) (d : L → ℝ) (a : ℝ) : ℝ := sSup ((fun S => d S - a * val S) '' P)

variable {P : Sublattice L} {d : L → ℝ}

theorem IsTiltedMaximizer.le (sup : ∀ a ∈ P, ∀ b ∈ P, d a + d b ≤ d (a ⊔ b) + d (a ⊓ b)) {a a' : ℝ} (h : a < a') {S S' : L}
    (hS : IsTiltedMaximizer P d a S) (hS' : IsTiltedMaximizer P d a' S') : S' ≤ S := by
  have h₁ := hS.2 _ (P.sup_mem hS'.1 hS.1)
  have h₂ := hS'.2 _ (P.inf_mem hS'.1 hS.1)
  have h₃ := sup _ hS'.1 _ hS.1
  have h₄ : val (S' ⊔ S) = val S' + val S - val (S' ⊓ S) := by linarith [modular S' S]
  rw [h₄] at h₁
  refine le_of_rel (le_of_mul_le_mul_left ?_ (sub_pos.2 h))
  rw [rel]
  linarith

private theorem nonpos_of_mul_le {x C : ℝ} (h : ∀ n : ℕ, n * x ≤ C) : x ≤ 0 := by
  by_contra! pos
  obtain ⟨n, hn⟩ := exists_nat_gt (C / x)
  exact (h n).not_gt ((div_lt_iff₀ pos).1 hn)

namespace IsRealDegreeFunction
variable (hd : IsRealDegreeFunction P d)
include hd

theorem mem_and_le_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {S : ι → L} {u : ι → ℝ} {T : L} {c : ℝ}
    (hS : ∀ᶠ i in l, S i ∈ P ∧ u i ≤ d (S i)) (lim : Tendsto (fun i => d1 (S i) T) l (𝓝 0))
    (hu : Tendsto u l (𝓝 c)) : T ∈ P ∧ c ≤ d T := by
  refine hd.usc T c fun ε hε => ?_
  obtain ⟨i, h₁, h₂, h₃⟩ :=
    (hS.and ((lim.eventually_lt_const hε).and (hu.eventually_const_lt (sub_lt_self c hε)))).exists
  exact ⟨S i, h₁.1, h₂, h₃.trans_le h₁.2⟩

theorem bddAbove (a : ℝ) : BddAbove ((fun S => d S - a * val S) '' P) := by
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨C + |a| * mass L, ?_⟩
  rintro _ ⟨S, hS, rfl⟩
  have h₁ : -a * val S ≤ |a| * val S := mul_le_mul_of_nonneg_right (neg_le_abs a) (RkLat.val_nonneg S)
  have h₂ := mul_le_mul_of_nonneg_left (RkLat.val_le_mass S) (abs_nonneg a)
  have h₃ := hC S hS
  dsimp only
  linarith

theorem degree_sub_mul_val_le_gsup (a : ℝ) {S : L} (hS : S ∈ P) : d S - a * val S ≤ supDegreeSubSlope P d a :=
  le_csSup (hd.bddAbove a) ⟨S, hS, rfl⟩

theorem exists_near (a : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ S ∈ P, supDegreeSubSlope P d a - ε < d S - a * val S := by
  obtain ⟨_, ⟨S, hS, rfl⟩, h⟩ := exists_lt_of_lt_csSup (s := (fun S => d S - a * val S) '' P)
    ⟨_, ⊥, hd.bot_mem, rfl⟩ (sub_lt_self (supDegreeSubSlope P d a) hε)
  exact ⟨S, hS, h⟩

theorem gsup_antitone : Antitone (supDegreeSubSlope P d) := fun a b h =>
  csSup_le ⟨_, ⊥, hd.bot_mem, rfl⟩ <| by
    rintro _ ⟨S, hS, rfl⟩
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right h (RkLat.val_nonneg S)) _).trans (hd.degree_sub_mul_val_le_gsup a hS)

theorem val_near {a r : ℝ} (h : HasDerivAt (supDegreeSubSlope P d) (-r) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, supDegreeSubSlope P d a - ε < d S - a * val S → |val S - r| ≤ η := by
  have small := (hasDerivAt_iff_isLittleO_nhds_zero.1 h).def (half_pos hη)
  obtain ⟨t₂, ht₂, ht⟩ := Metric.eventually_nhds_iff.1 small
  obtain ⟨t, pos, lt⟩ : ∃ t > 0, t < t₂ := ⟨t₂ / 2, half_pos ht₂, half_lt_self ht₂⟩
  have up := ht (y := t) (by rwa [Real.dist_0_eq_abs, abs_of_pos pos])
  have down := ht (y := -t) (by rwa [Real.dist_0_eq_abs, abs_neg, abs_of_pos pos])
  rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul] at up down
  rw [abs_of_pos pos] at up
  rw [abs_neg t, abs_of_pos pos] at down
  refine ⟨η / 2 * t, by positivity, fun S hS near => abs_le.2 ⟨?_, ?_⟩⟩
  · have := hd.degree_sub_mul_val_le_gsup (a + t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (supDegreeSubSlope P d (a + t) - supDegreeSubSlope P d a - t * -r)]
  · have := hd.degree_sub_mul_val_le_gsup (a + -t) hS
    refine le_of_mul_le_mul_left ?_ pos
    linarith [le_abs_self (supDegreeSubSlope P d (a + -t) - supDegreeSubSlope P d a - -t * -r)]

theorem d1_near {a : ℝ} (h : DifferentiableAt ℝ (supDegreeSubSlope P d) a) {η : ℝ} (hη : 0 < η) :
    ∃ ε > 0, ∀ S ∈ P, ∀ T ∈ P, supDegreeSubSlope P d a - ε < d S - a * val S → supDegreeSubSlope P d a - ε < d T - a * val T →
      d1 S T < η := by
  obtain ⟨ε, hε, near⟩ := hd.val_near (a := a) (r := -deriv (supDegreeSubSlope P d) a) (by simpa using h.hasDerivAt)
    (η := η / 3) (by positivity)
  refine ⟨ε / 2, half_pos hε, fun S hS T hT h₁ h₂ => ?_⟩
  have h₃ := hd.sup S hS T hT
  have h₄ : a * val (S ⊔ T) + a * val (S ⊓ T) = a * val S + a * val T := by rw [← mul_add, modular, mul_add]
  have h₅ := hd.degree_sub_mul_val_le_gsup a (P.sup_mem hS hT)
  have h₆ := hd.degree_sub_mul_val_le_gsup a (P.inf_mem hS hT)
  have h₇ := abs_le.1 (near _ (P.sup_mem hS hT) (by linarith))
  have h₈ := abs_le.1 (near _ (P.inf_mem hS hT) (by linarith))
  rw [d1]
  linarith [h₇.2, h₈.1]

theorem exists_isTiltedMaximizer {a : ℝ} (h : DifferentiableAt ℝ (supDegreeSubSlope P d) a) : ∃ S, IsTiltedMaximizer P d a S := by
  choose S hS near using fun n : ℕ => hd.exists_near a (Nat.one_div_pos_of_nat (α := ℝ) (n := n))
  have lim₀ := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  obtain ⟨T, hT⟩ := exists_lim S fun η hη => by
    obtain ⟨ε, hε, close⟩ := hd.d1_near h hη
    obtain ⟨k, hk⟩ := eventually_atTop.1 (lim₀.eventually_lt_const hε)
    exact ⟨k, fun m hm n hn => close _ (hS m) _ (hS n) (by linarith [near m, hk m hm])
      (by linarith [near n, hk n hn])⟩
  have limv : Tendsto (fun n => val (S n)) atTop (𝓝 (val T)) :=
    tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => abs_val_sub_le _ _) hT)
  have := hd.mem_and_le_of_tendsto (u := fun n : ℕ => supDegreeSubSlope P d a - 1 / (n + 1) + a * val (S n))
    (.of_forall fun n => ⟨hS n, by linarith [near n]⟩) hT ((lim₀.const_sub _).add (limv.const_mul a))
  exact ⟨T, this.1, fun U hU => by linarith [hd.degree_sub_mul_val_le_gsup a hU, this.2]⟩

theorem dense_isTiltedMaximizer : Dense {a | ∃ S, IsTiltedMaximizer P d a S} := by
  refine (Measure.dense_of_ae (μ := volume) ?_)
  filter_upwards [hd.gsup_antitone.neg.ae_differentiableAt] with a ha
  exact hd.exists_isTiltedMaximizer (differentiableAt_neg_iff.1 ha)

theorem isTiltedMaximizer_iInf {G : Set ℝ} (hG : Dense G) {m : ℝ → L} (hm : ∀ b ∈ G, IsTiltedMaximizer P d b (m b)) (a : ℝ) :
    IsTiltedMaximizer P d a (⨅ b ∈ G ∩ Iio a, m b) := by
  have anti : ∀ b ∈ G, ∀ c ∈ G, b ≤ c → m c ≤ m b := fun b hb c hc h =>
    h.eq_or_lt.elim (fun e => e ▸ le_rfl) fun l => (hm b hb).le hd.sup l (hm c hc)
  have ne : (𝓝[G ∩ Iio a] a).NeBot := by
    refine mem_closure_iff_nhdsWithin_neBot.1 (closure_minimal ?_ isClosed_closure
      (show a ∈ closure (Iio a) by simp))
    rw [inter_comm]
    exact hG.open_subset_closure_inter isOpen_Iio
  have : Nonempty (G ∩ Iio a :) := (ne.nonempty_of_mem self_mem_nhdsWithin).to_subtype
  have dir : Directed (· ≥ ·) fun b : (G ∩ Iio a :) => m b := fun b c =>
    ⟨max b c, anti _ b.2.1 _ (max b c).2.1 (le_max_left b c), anti _ c.2.1 _ (max b c).2.1 (le_max_right b c)⟩
  have glb := RkLat.isGLB_val_iInf dir
  rw [iInf_subtype''] at glb
  generalize hT : ⨅ b ∈ G ∩ Iio a, m b = T at glb ⊢
  have le : ∀ b ∈ G ∩ Iio a, T ≤ m b := fun b hb => hT ▸ iInf₂_le b hb
  have limv : Tendsto (fun b => val (m b)) (𝓝[G ∩ Iio a] a) (𝓝 (val T)) := by
    refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b hb =>
      hc.trans_le (val_mono (le b hb)), fun c hc => ?_⟩
    obtain ⟨_, ⟨b, rfl⟩, -, hb⟩ := glb.exists_between hc
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds b.2.2)] with b' h₁ h₂
    exact (val_mono (anti _ b.2.1 _ h₁.1 (le_of_lt h₂))).trans_lt hb
  have limd : Tendsto (fun b => d1 (m b) T) (𝓝[G ∩ Iio a] a) (𝓝 0) := by
    refine (sub_self (val T) ▸ limv.sub_const (val T)).congr' (eventually_nhdsWithin_of_forall fun b hb => ?_)
    exact (d1_of_le (le b hb)).symm.trans (d1_comm _ _)
  have limb : Tendsto (fun b => b) (𝓝[G ∩ Iio a] a) (𝓝 a) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have key : ∀ S ∈ P, T ∈ P ∧ d S - a * val S + a * val T ≤ d T := fun S hS =>
    hd.mem_and_le_of_tendsto (u := fun b => d S - b * val S + b * val (m b))
      (eventually_nhdsWithin_of_forall fun b hb => ⟨(hm b hb.1).1, by linarith [(hm b hb.1).2 S hS]⟩) limd
      (((limb.mul_const _).const_sub _).add (limb.mul limv))
  exact ⟨(key ⊥ hd.bot_mem).1, fun S hS => by linarith [(key S hS).2]⟩

theorem exists_chain : ∃ s : ℝ → L, Antitone s ∧ (∀ a, s a = ⨅ b ∈ Iio a, s b) ∧ ⨆ a, s a = ⊤ ∧ ⨅ a, s a = ⊥ ∧
    ∀ a, IsTiltedMaximizer P d a (s a) := by
  have hG := hd.dense_isTiltedMaximizer
  generalize hG' : {a | ∃ S, IsTiltedMaximizer P d a S} = G at hG
  have ex : ∀ a ∈ G, ∃ S, IsTiltedMaximizer P d a S := fun a ha => by rwa [← hG'] at ha
  choose! m hm using ex
  have max := hd.isTiltedMaximizer_iInf hG hm
  have anti : Antitone fun a => ⨅ b ∈ G ∩ Iio a, m b := fun a a' h =>
    biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  obtain ⟨C, hC⟩ := hd.bdd
  refine ⟨_, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun c hc => ?_),
    RkLat.eq_top_of_val ?_, RkLat.eq_bot_of_val ?_, max⟩
  · obtain ⟨b, hcb, hba⟩ := exists_between (show c < a from hc.2)
    exact iInf₂_le_of_le b hba (iInf₂_le c ⟨hc.1, hcb⟩)
  · refine sub_nonpos.1 (nonpos_of_mul_le (C := C - d ⊤) fun n => ?_)
    have h₁ := (max (-n)).2 ⊤ hd.top_mem
    have h₂ := mul_le_mul_of_nonneg_left (val_mono (le_iSup (fun a => ⨅ b ∈ G ∩ Iio a, m b) (-n))) n.cast_nonneg
    rw [mass]
    linarith [hC _ (max (-n)).1]
  · refine nonpos_of_mul_le (C := C) fun n => ?_
    have h₁ := (max n).2 ⊥ hd.bot_mem
    have h₂ := mul_le_mul_of_nonneg_left (val_mono (iInf_le (fun a => ⨅ b ∈ G ∩ Iio a, m b) n)) n.cast_nonneg
    rw [hd.bot, RkLat.val_bot] at h₁
    linarith [hC _ (max n).1]

end IsRealDegreeFunction
end HNExistence
end AbcFoundations
