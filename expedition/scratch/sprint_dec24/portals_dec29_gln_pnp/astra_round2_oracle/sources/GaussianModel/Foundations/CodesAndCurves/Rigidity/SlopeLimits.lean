import GaussianModel.Foundations.CurveSquare.Regular
import GaussianModel.Foundations.Slopes.ConvexAnalysis

noncomputable section
namespace GaussianFoundations.Rigid
open Lin.Sub Rules Filter Topology MeasureTheory
variable {L : Lin} [World L] {ι : Type} [Finite ι] {a b t : ℝ}

structure High (Y' Y : L.Sub ι) (a : ℝ) : Prop where
  subq : IsSubbundlePair Y' Y
  ge : SlopesGe 0 Y' Y a

namespace High
variable {X X' Y Y' : L.Sub ι}

theorem bundle_of_high (h : High Y' Y a) : Bdl Y := h.1.2
theorem self (h : Bdl Y) (a : ℝ) : High Y Y a := ⟨⟨h, h, le_rfl⟩, .self 0 Y a⟩
theorem mono (h : High Y' Y a) (l : b ≤ a) : High Y' Y b := ⟨h.1, h.2.mono l⟩
theorem sup (h : High Y' Y a) (k : High X' X a) : High (Y' ⊔ X') (Y ⊔ X) a := ⟨h.1.sup k.1, h.2.sup k.2 h.1 k.1⟩
theorem trans (h : High Y' X a) (k : High X Y a) : High Y' Y a := ⟨⟨h.1.1, k.1.2, h.1.3.trans k.1.3⟩, h.2.trans k.2 h.1 k.1⟩
theorem quot (h : High Y' Y a) (l : Y' ≤ X) (s : IsSubbundlePair X Y) : High X Y a := ⟨s, h.2.quot l⟩
protected theorem perm (h : High Y' Y a) (g) : High (perm g Y') (perm g Y) a := ⟨h.1.perm g, h.2.perm h.1 g⟩
protected theorem step (h : IsSubbundlePair Y' Y) (a : ℝ) : High Y' (step Y' Y a) a := ⟨subquotient_left_step h a, slopesGe_step h a⟩
theorem sup_right (h : High Y' Y a) (x : Bdl X) (l : Y' ≤ X) : High X (Y ⊔ X) a := by simpa [l] using h.sup (self x a)
theorem ht_le (h : High Y' Y a) : a * (rk Y - rk Y') ≤ ht Y' - ht Y := slopesGe_zero.1 h.2 _ h.1.1 le_rfl h.1.3

theorem of_tendsto {β : Type*} {l : Filter β} [l.NeBot] {Z : β → L.Sub ι} {c : β → ℝ} (z : Tendsto Z l (𝓝 Y)) (t : Tendsto c l (𝓝 a))
    (h : ∀ᶠ n in l, High Y' (Z n) (c n)) : High Y' Y a := by
  have k X (x : Bdl X) (l' : Y' ≤ X) (le : X ≤ Y) : Bdl Y ∧ ht Y ≤ ht X - a * (rk Y - rk X) := by
    have z : Tendsto (Z · ⊔ X) l (𝓝 Y) := by simpa [le] using z.sup_nhds (tendsto_const_nhds (x := X))
    refine bdl_and_height_le_of_tendsto z ((t.mul (((continuous_rk.tendsto _).comp z).sub_const _)).const_sub _) (h.mono fun n h => ?_).frequently
    exact ⟨Bdl.sup h.bundle_of_high x, le_sub_comm.1 (h.sup_right x l').ht_le⟩
  have y := h.exists.choose_spec.1.1
  have le := ge_of_tendsto z (h.mono fun _ h => h.1.3)
  exact ⟨⟨y, (k _ y le_rfl le).1, le⟩, slopesGe_zero.2 fun X x l' l => le_sub_comm.1 (k X x l' l).2⟩

theorem of_lt (h : ∀ b < a, High Y' Y b) : High Y' Y a :=
  of_tendsto (l := 𝓝[<] a) tendsto_const_nhds (tendsto_id.mono_left nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall h)

end High

variable {A I X Y Y' : L.Sub Unit}

theorem rk_layer (i' : Indep Y' A) (i : Indep Y A) (l : Y' ≤ Y) : rk (Y' ⊔ A ⊓ Y) = rk Y' + rk A * (rk Y - rk Y') := by
  simpa using rk_layer_pow i.symm i'.symm l

theorem price_deg_le_ht_add_hp_add_exc (p : SmoothingHypothesisPrice L) (i' : Indep Y' A) (i : Indep Y A) (h : High Y' Y 0) (k : SlopesLe 0 Y' Y t) (t0 : 0 ≤ t) (x : IsSubbundlePair Y' X)
    (l : X ≤ Y) (b w : ℝ) :
    ht Y' - ht X + w * (rk X - rk Y') ≤ rk A * (ht Y' - ht Y) + (rk Y - rk Y') * hp b A w + (|b| + t + 1) * exc X (Y' ⊔ A) := by
  let f S := ht S - ht (X ⊔ S) + w * (rk (X ⊔ S) - rk S) - rk A * ht S + rk S * hp b A w - (|b| + t + 1) * exc X (S ⊔ A)
  suffices f (step Y' Y (t + 1)) ≤ f (step Y' Y 0) by
    rw [step_eq_left h.1 k (lt_add_one t), (step_eq_right h.1).2 h.2] at this
    simp only [f, sup_eq_left.2 x.3, sup_eq_right.2 l, excess_eq_zero₂.2 (le_sup_of_le_left l)] at this; linarith
  refine HarderNarasimhanLattice.le_of_increments (f := fun s => f (step Y' Y s)) (m := fun s => -rk (step Y' Y s)) (by linarith) fun s s' s0 le s1 => ?_
  have q := subquotient_step_step_of_le h.1 le
  have low := ((High.step h.1 s).quot (le_step h.1 s') q).ht_le
  have up := ((slopesLe_step h.1 s').sub (step_le h.1 s)).h0_eq (w := -s') q (by simp)
  have j := i'.step i h.1 s; have j' := i'.step i h.1 s'
  generalize step Y' Y s = S at *; generalize step Y' Y s' = S' at *
  have bX := Bdl.sup x.2 q.1; have le' := q.3
  have q' : IsSubbundlePair S' ((X ⊔ S') ⊓ S) := ⟨q.1, Bdl.inf bX q.2, by order⟩
  have main := (le_h0 q' q'.2 q'.3 le_rfl _).trans (p q j' j q'.3 inf_le_right b (-s') w)
  have e : X ⊔ S' ⊔ S = X ⊔ S := by order
  have h₁ := ht_sup_add_inf bX q.2; have h₂ := rk_sup_add_inf (X ⊔ S') S
  have h₃ : exc ((X ⊔ S') ⊓ S) (S' ⊔ A) + exc X (S ⊔ A) ≤ exc X (S' ⊔ A) := by
    have := rk_sup_add_inf (X ⊔ (S' ⊔ A)) (S ⊔ A)
    rw [show X ⊔ (S' ⊔ A) ⊔ (S ⊔ A) = X ⊔ (S ⊔ A) by order] at this
    unfold exc; linarith [rk_mono (by order : (X ⊔ S') ⊓ S ⊔ (S' ⊔ A) ≤ (X ⊔ (S' ⊔ A)) ⊓ (S ⊔ A))]
  have h₄ : rk ((X ⊔ S') ⊓ S) - exc ((X ⊔ S') ⊓ S) (S' ⊔ A) ≤ rk (S' ⊔ A ⊓ S) := by
    rw [excess_eq_rank_sub_rank_inf₂, sub_sub_cancel, ← sup_inf_assoc_of_le _ le']; exact rk_mono (by order)
  rw [e] at h₁ h₂; rw [rk_layer j' j le'] at h₄
  dsimp only [f]
  linear_combination main + up + h₁ - w * h₂ + mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ |b| + t + 1) +
    mul_le_mul_of_nonneg_left h₄ (s0.trans le) + mul_le_mul_of_nonneg_right s1 (exc_nonneg ((X ⊔ S') ⊓ S) (S' ⊔ A)) +
    mul_le_mul_of_nonneg_left low (rk_nonneg A) +
    mul_le_mul_of_nonneg_right (rk_le_one A) (mul_nonneg (sub_nonneg.2 le) (sub_nonneg.2 (rk_mono le')))

theorem high_of_near (p : SmoothingHypothesisPrice L) (t0 : 0 ≤ t) (h : ∀ η > 0, ∃ Y' Y X, Indep Y' A ∧ Indep Y A ∧ rk Y' < rk Y ∧ High Y' Y 0 ∧
    SlopesLe 0 Y' Y t ∧ High Y' X (-a) ∧ X ≤ Y ∧ dist X (Y' ⊔ A ⊓ Y) ≤ η * (rk Y - rk Y')) : High ⊥ A (-(a + t)) := by
  suffices k : Bdl A ∧ ht A ≤ (a + t) * rk A - h0 ⊥ A (a + t) from ⟨isSubbundlePair_bot k.1, (slopesGe_iff (isSubbundlePair_bot k.1)).2 (by
    have := h0_sub_h1 ⊥ A (a + t); simp only [neg_neg, ht_bot, rk_bot] at this ⊢; linarith)⟩
  refine subbundle_of_h0_bound ((eventually_ge_atTop a).mono fun w hw => le_of_forall_pos_le_add fun ε hε => ?_)
  obtain ⟨b, hb⟩ := exists_hp_le A w (half_pos hε)
  obtain ⟨η, hη, small⟩ := exists_pos_mul_lt (half_pos hε) (w - a + (|b| + t + 1))
  obtain ⟨Y', Y, X, i', i, r, y, k, x, l, near⟩ := h η hη
  have j {Y : L.Sub Unit} : Indep Y A → Indep (peak A (a + t)) Y := fun ⟨S, o, o'⟩ => Indep.symm ⟨S, o, on_peak o' _⟩
  have j' := j i'; replace j := j i
  have bA := subbundle_peak A (a + t); have lA := peak_le A (a + t)
  rw [h0_eq_peak A (a + t)]
  generalize peak A (a + t) = A' at *
  have d := (adds_layer (isSubbundlePair_bot bA) y.1).ht_eq
  simp only [pow_unit, bot_inf_eq, sup_bot_eq, ht_bot, rk_bot] at d
  replace x := x.sup_right (Bdl.sup y.1.1 (Bdl.inf bA y.1.2)) le_sup_left
  have le := y.1.3
  have main := price_deg_le_ht_add_hp_add_exc p i' i y k t0 ⟨y.1.1, x.bundle_of_high, by order⟩ (by order) b w
  have h₁ := x.ht_le
  have h₂ : exc (X ⊔ (Y' ⊔ A' ⊓ Y)) (Y' ⊔ A) ≤ η * (rk Y - rk Y') := by
    grw [excess_sup_le₂, excess_eq_zero₂.2 (by order : Y' ⊔ A' ⊓ Y ≤ Y' ⊔ A), add_zero, ← near, ← excess_le_dist₂]; gcongr; exact inf_le_left
  have h₃ : rk (Y' ⊔ A ⊓ Y) - η * (rk Y - rk Y') ≤ rk (X ⊔ (Y' ⊔ A' ⊓ Y)) := by
    linarith [neg_le_of_abs_le (abs_rk_sub_le X (Y' ⊔ A ⊓ Y)), rk_mono (le_sup_left : X ≤ X ⊔ (Y' ⊔ A' ⊓ Y))]
  rw [rk_layer j'.symm j.symm le] at h₁; rw [rk_layer i' i le] at h₃
  replace r := sub_pos.2 r
  refine le_of_mul_le_mul_left ?_ r
  have h₄ := slopesLe_zero.1 k Y y.1.2 le le_rfl
  linear_combination main - d + h₁ + mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ |b| + t + 1) + mul_le_mul_of_nonneg_left h₃ (sub_nonneg.2 hw) +
    mul_le_mul_of_nonneg_left h₄ (sub_nonneg.2 (rk_mono lA)) + mul_le_mul_of_nonneg_left (add_le_add hb small.le) r.le

theorem high_of_jets (p : SmoothingHypothesisPrice L) (t0 : 0 ≤ t) (h : ∀ η > 0, ∃ S N, Indep S A ∧ Bdl S ∧ Neutral N ∧ rk S < 1 ∧ ht S ≤ (t + η) * (1 - rk S) ∧
    dist (N ⊔ S) (A ⊔ S) ≤ η * (1 - rk S)) : High ⊥ A (-t) := by
  refine .of_lt fun b l => ?_
  obtain ⟨δ, hδ, rfl⟩ : ∃ δ > 0, b = -(0 + (t + 2 * δ)) := ⟨(-t - b) / 2, by linarith, by ring⟩
  have t' : 0 < t + 2 * δ := by positivity
  refine high_of_near p t'.le fun η hη => ?_
  obtain ⟨S, N, i, s, n, r, hS, near⟩ := h (min δ (η * δ / (t + 2 * δ))) (by positivity)
  replace s := isSubbundlePair_top s; replace r := sub_pos.2 r
  have m := (mul_step_le_ht s (t + 2 * δ)).trans hS
  grw [min_le_left] at m; grw [min_le_right] at near
  have q := subquotient_step_right s (t + 2 * δ)
  refine ⟨_, ⊤, _, i.step .top_left s _, .top_left, by simp; nlinarith, ⟨q, slopesGe_top _⟩, slopesLe_step s _,
    High.sup_right ⟨isSubbundlePair_bot n.1, by simpa using slopesGe_neutral n ⊥⟩ q.1 bot_le, le_top, ?_⟩
  have := dist_sup_sup (N ⊔ S) (step S ⊤ (t + 2 * δ)) (A ⊔ S) (step S ⊤ (t + 2 * δ))
  rw [sup_assoc, sup_assoc, sup_eq_right.2 (le_step s _), dist_self, add_zero, sup_comm A] at this
  grw [inf_top_eq, this, near, div_mul_eq_mul_div, div_le_iff₀ t', rk_top, Nat.card_unique]
  linear_combination η * m

theorem adds_twist (h : IsSubbundlePair Y' Y) (b : Bdl I) (i' : Indep Y' I) (i : Indep Y I) : Adds Y' Y ⊥ I Y' (Y' ⊔ Y ⊓ I) := by
  have p := adds_pow_sub h b; have q := (adds_pow_quot h b).ht_eq; have l := h.3
  simp only [pow_unit] at p q
  refine p.alike (alike_of_sup_inf p.isSubbundlePair_tensor ⟨h.1, Bdl.sup h.1 p.isSubbundlePair_tensor.2, le_sup_left⟩ (sup_comm ..) (by order) ?_)
  have := p.ht_eq; simp at this q; linarith

theorem _root_.GaussianFoundations.Adds.cancel {I' Z Z' : L.Sub Unit} (p : Adds Y' Y I' I Z' Z) (y : IsSubbundlePair Y' Y) (i : IsSubbundlePair I' I) (h : SlopesGe 0 Z' Z (a + b)) :
    SlopesGe 0 Y' Y a ∨ SlopesGe 0 I' I b := by
  rw [slopesGe_iff_ae p.isSubbundlePair_tensor, p.slopes_eq] at h
  rw [slopesGe_iff_ae y, slopesGe_iff_ae i, or_iff_not_imp_right]
  refine fun n => (Measure.ae_ae_of_ae_prod (ae_of_ae_map (by fun_prop) h)).mono fun x h => not_lt.1 fun l => n (h.mono fun y h => ?_)
  dsimp only at h; linarith

end GaussianFoundations.Rigid
