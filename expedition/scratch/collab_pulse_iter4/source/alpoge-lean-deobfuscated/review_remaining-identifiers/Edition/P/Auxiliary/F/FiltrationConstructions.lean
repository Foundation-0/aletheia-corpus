/- Reading edition
Constructs filtrations from finite step data, shifts, rescalings, rounding, monotone
Lipschitz-valued maps, pointwise joins and meets, truncations, convolution-type infima and
monotone reparametrizations with linear growth.
-/

module

public import P.Auxiliary.F.FiltrationTailCriteriaPart2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal
noncomputable section
namespace AuxiliaryTheory.RealFiltrations
open ValuedLattice CompleteValuedLattice

variable {L : Type*} [CompleteValuedLattice L]

theorem valid_finite_sup {ι : Type*} (s : Finset ι) (S : ι → L) (β : ι → ℝ) (h : ⨆ i ∈ s, S i = ⊤) :
    IsFiltration fun a => ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := by
  have mono : ∀ a b : ℝ, (∀ i ∈ s, b ≤ β i → a ≤ β i) →
      ⨆ i ∈ s, ⨆ _ : b ≤ β i, S i ≤ ⨆ i ∈ s, ⨆ _ : a ≤ β i, S i := fun a b hab =>
    iSup₂_mono fun i hi => iSup_mono' fun hb => ⟨hab i hi hb, le_rfl⟩
  refine is_filtration_of_eventually_extreme (fun a b hab => mono a b fun _ _ hb => hab.trans hb)
    (left_inf_bound_of_eventually_le fun a => ?_) ?_ ?_
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_le_iff_left a (β i)] with b hb
    exact mono a b fun i hi hHyp => (hb i hi).1 hHyp
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_gt_atTop (β i)] with a ha
    exact le_bot_iff.1 (iSup₂_le fun i hi => iSup_le fun h' => ((ha i hi).not_ge h').elim)
  · filter_upwards [(eventually_all_finset s).2 fun i _ => eventually_ge_atTop (-β i)] with a ha
    refine eq_top_iff.2 (h ▸ iSup₂_mono fun i hi => le_iSup_of_le ?_ le_rfl)
    linarith [ha i hi]

theorem valid_const (c : ℝ) : IsFiltration (L := L) fun a => if a ≤ c then ⊤ else ⊥ := by
  simpa [iSup_eq_if] using
    valid_finite_sup (L := L) Finset.univ (fun _ : Unit => ⊤) (fun _ => c) (by simp)

theorem valid_indicator (S : L) : IsFiltration fun a : ℝ => if a ≤ 0 then ⊤ else if a ≤ 1 then S else ⊥ := by
  convert valid_finite_sup Finset.univ (fun b : Bool => if b then ⊤ else S) (fun b => if b then 0 else 1)
    (by simp [iSup_bool_eq]) using 1
  funext a
  by_cases h0 : a ≤ 0 <;> by_cases h1 : a ≤ 1 <;> simp [iSup_bool_eq, iSup_eq_if, h0, h1]

theorem valid_translate (x : Filtration2 L) (c : ℝ) : IsFiltration fun a => x.step (a - c) := by
  refine is_filtration_reparametrize x (fun a b h => sub_le_sub_right h c)
    (fun a b hb => ⟨b + c, by linarith, by linarith⟩) (k := 2) two_pos ?_ ?_
  · exact (eventually_ge_atTop (2 * c)).mono fun a ha => by linarith
  · exact (eventually_ge_atTop (-2 * c)).mono fun a ha => by linarith

theorem valid_dilate (x : Filtration2 L) {t : ℝ} (ht : 0 < t) : IsFiltration fun a => x.step (a / t) := by
  refine is_filtration_reparametrize x (fun a b h => div_le_div_of_nonneg_right h ht.le)
    (fun a b hb => ⟨b * t, (lt_div_iff₀ ht).1 hb, (mul_div_cancel_right₀ b ht.ne').ge⟩) ht
    (Eventually.of_forall fun a => le_rfl) (Eventually.of_forall fun a => (neg_div t a).le)

theorem valid_discretize {δ : ℝ} (θ : ℝ) (hδ : 0 < δ) (x : Filtration2 L) :
    IsFiltration fun a => x.step (θ + δ * ⌈(a - θ) / δ⌉) := by
  have hDeltaNonneg := hδ.le
  have hCeilBounds : ∀ a : ℝ, a ≤ θ + δ * ⌈(a - θ) / δ⌉ ∧ θ + δ * ⌈(a - θ) / δ⌉ < a + δ := fun a => by
    have := mul_div_cancel₀ (a - θ) hδ.ne'
    constructor <;> nlinarith [Int.le_ceil ((a - θ) / δ), Int.ceil_lt_add_one ((a - θ) / δ)]
  refine is_filtration_reparametrize x (fun a b h => by gcongr) (fun a b hb => ?_) (k := 2) two_pos ?_ ?_
  · refine ⟨(a + (θ + δ * (⌈(a - θ) / δ⌉ - 1))) / 2, by linarith [(hCeilBounds a).2], hb.le.trans ?_⟩
    gcongr θ + δ * ?_
    exact Int.cast_le.2 (Int.le_ceil_iff.2 (by rw [lt_div_iff₀ hδ]; linarith [(hCeilBounds a).2]))
  · exact (eventually_ge_atTop 0).mono fun a ha => by linarith [(hCeilBounds a).1]
  · exact (eventually_ge_atTop (2 * δ)).mono fun a ha => by linarith [(hCeilBounds (-a)).2]

theorem valid_map_bounded {L' : Type*} [CompleteValuedLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hWitness : ∀ a b, b ≤ a → val (f a) - val (f b) ≤ C * (val a - val b)) (ht : f ⊤ = ⊤) (hb : f ⊥ = ⊥)
    (x : Filtration2 L) :
    IsFiltration fun a => f (x.step a) := by
  refine filtration_condition_of_tail_bounds (hf.comp_antitone x.anti) (fun a => ?_) ((has_vanishing_tail_val_step x).const_mul2 C)
    ((has_vanishing_tail_mass_sub_val x).const_mul2 C) (Eventually.of_forall fun a => ?_) (Eventually.of_forall fun a => ?_)
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    rw [step_eq_iInf_subtype x a, map_iInf_directed hf hWitness (directed_ge_steps_below x a)]
    exact le_iInf fun b => iInf₂_le b.1 b.2
  · simpa [hb, CompleteValuedLattice.val_bot] using hWitness (x.step a) ⊥ bot_le
  · simpa only [mass2, ht] using hWitness ⊤ (x.step (-a)) le_top

theorem valid_sup (x y : Filtration2 L) : IsFiltration fun a => x.step a ⊔ y.step a := by
  refine filtration_condition_of_tail_bounds (fun a b h => sup_le_sup (x.anti h) (y.anti h)) (fun a => ?_)
    ((has_vanishing_tail_val_step x).add (has_vanishing_tail_val_step y)) (has_vanishing_tail_mass_sub_val x) (Eventually.of_forall fun a => ?_)
    (Eventually.of_forall fun a => ?_)
  · have : Nonempty (Iio a) := ⟨⟨a - 1, by simp⟩⟩
    rw [step_eq_iInf_subtype x a, step_eq_iInf_subtype y a, sup_iInf_directed (directed_ge_steps_below y a)]
    refine le_iInf fun c => ?_
    rw [sup_comm, sup_iInf_directed (directed_ge_steps_below x a)]
    refine le_iInf fun b => (iInf₂_le (max b.1 c.1) (mem_Iio.2 (max_lt b.2 c.2))).trans ?_
    exact (sup_le_sup (x.anti (le_max_left _ _)) (y.anti (le_max_right _ _))).trans_eq
      (sup_comm _ _)
  · linarith [ValuedLattice.val_sup_add_val_inf2 (x.step a) (y.step a), val_nonneg (x.step a ⊓ y.step a)]
  · exact sub_le_sub_left (val_mono le_sup_left) _

theorem valid_inf (x y : Filtration2 L) : IsFiltration fun a => x.step a ⊓ y.step a := by
  refine filtration_condition_of_tail_bounds (fun a b h => inf_le_inf (x.anti h) (y.anti h)) (fun a => ?_)
    (has_vanishing_tail_val_step x) ((has_vanishing_tail_mass_sub_val x).add (has_vanishing_tail_mass_sub_val y)) (Eventually.of_forall fun a => ?_)
    (Eventually.of_forall fun a => ?_)
  · exact le_inf (le_pointInsertion x fun b hb => (iInf₂_le b hb).trans inf_le_left)
      (le_pointInsertion y fun b hb => (iInf₂_le b hb).trans inf_le_right)
  · exact val_mono inf_le_left
  · linarith [ValuedLattice.val_sup_add_val_inf2 (x.step (-a)) (y.step (-a)), val_le_total (x.step (-a) ⊔ y.step (-a))]

theorem valid_truncate (A : ℝ) (x : Filtration2 L) :
    IsFiltration fun a => if a ≤ -A then ⊤ else if a ≤ A then x.step a else ⊥ := by
  convert valid_sup (.of_dist_le2 _ (valid_const (-A))) (.of_dist_le2 _ (valid_inf x (.of_dist_le2 _ (valid_const A)))) using 1
  funext a
  dsimp only
  split_ifs <;> simp

theorem valid_sum (x y : Filtration2 L) :
    IsFiltration fun c => ⨅ c' ∈ Iio c, ⨆ a, x.step a ⊓ y.step (c' - a) := by
  have upper : ∀ c', ⨆ a, x.step a ⊓ y.step (c' - a) ≤ x.step (c' / 2) ⊔ y.step (c' / 2) :=
    fun c' => iSup_le fun a => by
      rcases le_total (c' / 2) a with h | h
      · exact (inf_le_left.trans (x.anti h)).trans le_sup_left
      · exact (inf_le_right.trans (y.anti (by linarith))).trans le_sup_right
  have lower : ∀ c', x.step (c' / 2) ⊓ y.step (c' / 2) ≤ ⨆ a, x.step a ⊓ y.step (c' - a) :=
    fun c' => le_iSup_of_le (c' / 2) (inf_le_inf_left _ (y.anti (by linarith)))
  refine is_filtration_of_scaled_bounds (fun a b h => biInf_mono fun c' hc => hc.trans_le h)
    (fun c => le_iInf₂ fun c' hc => (iInf₂_le ((c' + c) / 2) (by simp at hc ⊢; linarith)).trans
      (iInf₂_le c' (by simp at hc ⊢; linarith)))
    (Filtration2.of_dist_le2 _ (valid_sup x y)) (Filtration2.of_dist_le2 _ (valid_inf x y)) (k := 4) four_pos ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with c hc
    exact (iInf₂_le (c / 2) (show c / 2 < c by linarith)).trans ((upper _).trans_eq (by ring_nf))
  · filter_upwards [eventually_ge_atTop 0] with a ha
    refine le_iInf₂ fun c' hc => (inf_le_inf (x.anti ?_) (y.anti ?_)).trans (lower c') <;>
      linarith [mem_Iio.1 hc]

theorem left_inf_bound_level_sets {φ : ℝ → ℝ} (mono : Monotone φ) (x : Filtration2 L) :
    LeftInfBound fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  intro a
  beta_reduce
  set T := ⨅ a' ∈ Iio a, ⨆ b ∈ {b | a' ≤ φ b}, x.step b
  have key : ∀ d, φ d < a → T ≤ ⨆ b ∈ {b | (φ d + a) / 2 ≤ φ b}, x.step b := fun d hd =>
    iInf₂_le ((φ d + a) / 2) (mem_Iio.2 (by linarith))
  have hTLeStep : ∀ d, φ d < a → T ≤ x.step d := fun d hd => (key d hd).trans <| iSup₂_le fun b hb =>
    x.anti (le_of_not_gt fun h => by linarith [mono h.le, show (φ d + a) / 2 ≤ φ b from hb])
  set D := {b | φ b < a}
  by_cases hNonzero : D.Nonempty
  swap
  · refine le_top.trans (x.top.ge.trans (iSup_le fun b => le_iSup₂_of_le b ?_ le_rfl))
    exact show a ≤ φ b from not_lt.1 fun h => hNonzero ⟨b, h⟩
  by_cases hbdd : BddAbove D
  swap
  · refine (le_iInf fun B => ?_).trans (x.bot.le.trans bot_le)
    obtain ⟨d, hd, hIntermediate8⟩ := not_bddAbove_iff.1 hbdd B
    exact (hTLeStep d hd).trans (x.anti hIntermediate8.le)
  by_cases h3 : φ (sSup D) < a
  · refine (key _ h3).trans (iSup₂_le fun b hb => le_iSup₂_of_le b ?_ le_rfl)
    refine show a ≤ φ b from not_lt.1 fun h => ?_
    linarith [mono (le_csSup hbdd h), show (φ (sSup D) + a) / 2 ≤ φ b from hb]
  · refine (le_pointInsertion x fun B hB => ?_).trans (le_iSup₂_of_le (sSup D) (not_lt.1 h3) le_rfl)
    obtain ⟨d, hd, hIntermediate8⟩ := exists_lt_of_lt_csSup hNonzero hB
    exact (hTLeStep d hd).trans (x.anti hIntermediate8.le)

theorem levelSets_lp {φ : ℝ → ℝ} (mono : Monotone φ) {C : ℝ} (card_weightLevel_sqrt_growth : ∀ a, |φ a| ≤ C * (1 + |a|))
    (x : Filtration2 L) :
    IsFiltration fun a => ⨆ b ∈ {b | a ≤ φ b}, x.step b := by
  have hC : 0 ≤ C := by simpa using (abs_nonneg _).trans (card_weightLevel_sqrt_growth 0)
  have hk : (0 : ℝ) < 2 * (C + 1) := by linarith
  have bound : ∀ a, 0 ≤ a → φ (a / (2 * (C + 1))) ≤ C + a / 2 ∧
      -(C + a / 2) ≤ φ (-(a / (2 * (C + 1)))) := fun a ha => by
    have hq := div_nonneg ha hk.le
    have e : a / (2 * (C + 1)) * (C + 1) = a / 2 := by field_simp
    have h1 := abs_le.1 (card_weightLevel_sqrt_growth (a / (2 * (C + 1))))
    have h2 := abs_le.1 (card_weightLevel_sqrt_growth (-(a / (2 * (C + 1)))))
    rw [abs_neg, abs_of_nonneg hq] at h2
    rw [abs_of_nonneg hq] at h1
    constructor <;> nlinarith
  refine is_filtration_of_scaled_bounds (fun a b h => biSup_mono fun c hc => le_trans h hc) (left_inf_bound_level_sets mono x)
    x x hk ?_ ?_
  · filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    refine iSup₂_le fun b hb => x.anti (le_of_not_gt fun h => ?_)
    linarith [mono h.le, (bound a (by linarith)).1, show a ≤ φ b from hb]
  · filter_upwards [eventually_gt_atTop (2 * C)] with a ha
    refine le_iSup₂_of_le (-(a / (2 * (C + 1)))) ?_ le_rfl
    linarith [(bound a (by linarith)).2]

end AuxiliaryTheory.RealFiltrations
