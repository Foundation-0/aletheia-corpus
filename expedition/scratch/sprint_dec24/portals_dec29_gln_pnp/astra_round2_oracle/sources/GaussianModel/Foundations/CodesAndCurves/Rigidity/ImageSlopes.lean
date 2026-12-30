import GaussianModel.Foundations.CodesAndCurves.Rigidity.SlopeLimits
import GaussianModel.Foundations.Slopes.Main

noncomputable section
namespace GaussianFoundations.Rigid
open Lin.Sub Rules Filter Topology
variable {L K : Lin} [World L] [World K] {Z : Flow} {C : Square L Z} {ι : Type} [Finite ι] {φ : PartialRankEmbedding C.Alg K} {Y Y' : L.Sub Unit}
  {a b d s t v w : ℝ}

structure IsImage {P : Class L} (N : Class L) (φ : PartialRankEmbedding P K) : Prop where
  map_perm {ι : Type} [Finite ι] (g) {X : L.Sub ι} : P X → φ (perm g X) = perm g (φ X)
  neutral {ι : Type} [Finite ι] {X : L.Sub ι} : N X → Neutral (φ X)

namespace IsImage
variable {P N : Class L} {φ : PartialRankEmbedding P K} {κ : Type} [Finite κ] {X : L.Sub ι} {Y : L.Sub κ}

theorem on (H : IsImage N φ) {S} (x : P X) : On S X → On S (φ X) := fun ⟨T, l, c, e⟩ => ⟨T, l, c, fun g h => by rw [← H.map_perm g x, e g h]⟩
theorem indep (H : IsImage N φ) (x : P X) (y : P Y) : Indep X Y → Indep (φ X) (φ Y) := fun ⟨S, o, o'⟩ => ⟨S, H.on x o, H.on y o'⟩

end IsImage

def Bounds (φ : PartialRankEmbedding C.Alg K) (w t : ℝ) : Prop := ∀ ⦃B : L.Sub Unit⦄, C.Alg B → High ⊥ B (-w) → High ⊥ (φ B) (-t)

namespace Bounds

theorem mono (h : Bounds φ w s) (l : v ≤ w) (l' : s ≤ t) : Bounds φ v t := fun _ a k => (h a (k.mono (neg_le_neg l))).mono (neg_le_neg l')

theorem nonneg (h : Bounds φ w t) (p : 0 ≤ w) : 0 ≤ t := by
  simpa using (h C.Alg.top (.mono ⟨isSubbundlePair_bot Bdl.top, slopesGe_top _⟩ (neg_nonpos.2 p))).ht_le

theorem of_tendsto {β : Type*} {l : Filter β} {c : β → ℝ} (k : Tendsto c l (𝓝 t)) (h : ∃ᶠ n in l, Bounds φ w (c n)) : Bounds φ w t :=
  have := frequently_iff_neBot.1 h
  fun _ a b => .of_tendsto (l := l ⊓ 𝓟 {n | Bounds φ w (c n)}) tendsto_const_nhds (k.neg.mono_left inf_le_left)
    (eventually_inf_principal.2 (.of_forall fun _ h => h a b))

theorem twist (H : IsImage C.Const φ) (h : Bounds φ w t) (k : Bounds φ b v) (n : ¬Bounds φ b s) (y' : C.Alg Y') (y : C.Alg Y) (u' : High ⊥ Y' (-w))
    (u : High Y' Y (b - w)) (p : 0 ≤ b) : High (φ Y') (φ Y) (s - t) := by
  have q : IsSubbundlePair (φ Y') (φ Y) := ⟨(h y' u').bundle_of_high, (h y (u'.trans (u.mono (by linarith)))).bundle_of_high, φ.mono y' y u.1.3⟩
  refine ⟨q, by_contra fun m => n fun B a hB => ?_⟩
  obtain ⟨g, i⟩ := exists_indep (Y'.prod Y) B
  obtain ⟨i', i⟩ := i.of_prod
  suffices High ⊥ (φ (perm g B)) (-s) by simpa [H.map_perm g a] using this.perm g⁻¹
  replace hB : High ⊥ (perm g B) (-b) := by simpa using hB.perm g
  replace a := C.copious_alg.perm g a
  generalize perm g B = I at *
  have P := adds_twist u.1 hB.bundle_of_high i' i
  have Q := adds_twist q (k a hB).bundle_of_high (H.indep y' a i') (H.indep y a i)
  have R := h (C.Alg.sup y' (C.Alg.inf y a)) (u'.trans ⟨P.isSubbundlePair_tensor, (P.ge u.2 hB.2).mono (by linarith)⟩)
  rw [φ.map_sup y' (C.Alg.inf y a), φ.map_inf y a] at R
  exact ⟨(k a hB).1, (Q.cancel q (k a hB).1 ((R.2.quot bot_le).mono (by linarith))).resolve_left m⟩

theorem divide (H : IsImage C.Const φ) (p : 0 ≤ w) (n : ℕ) (h : Bounds φ ((n + 1) * w) ((n + 1) * t)) : Bounds φ w t := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    refine by_contra fun m => m (ih fun B a b => ?_)
    have := h.twist H (h.mono (le_mul_of_one_le_left p (le_add_of_nonneg_left (by positivity))) le_rfl) m C.Alg.bot a (.self Bdl.bot _)
      (b.mono (by push_cast; linarith)) p
    rw [PHom.map_bot] at this; exact this.mono (by push_cast; linarith)

theorem shrink (H : IsImage C.Const φ) (h : Bounds φ w t) (p : 0 < v) (l : v < w) : Bounds φ v (t / (w - v) * v) := by
  obtain ⟨n, e⟩ := Nat.exists_eq_add_one.2 (Nat.floor_pos.2 ((one_le_div p).2 l.le))
  obtain ⟨h₁, h₂⟩ := (Nat.floor_eq_iff (div_pos (p.trans l) p).le).1 e
  rw [le_div_iff₀ p] at h₁; rw [div_lt_iff₀ p] at h₂; push_cast at h₁ h₂
  refine divide H p.le n (h.mono h₁ ?_)
  rw [mul_left_comm, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.2 l)]
  exact mul_le_mul_of_nonneg_left (by linarith) (h.nonneg (p.trans l).le)

end Bounds

structure Ratio (φ : PartialRankEmbedding C.Alg K) (d : ℝ) : Prop extends IsImage C.Const φ where
  bounds {w t : ℝ} : 0 < w → (Bounds φ w t ↔ d * w ≤ t)

namespace Ratio
variable (R : Ratio φ d)
include R

theorem nonneg : 0 ≤ d := by simpa using ((R.bounds one_pos).2 le_rfl).nonneg zero_le_one

private theorem high_of_high (y' : C.Alg Y') (y : C.Alg Y) (u' : High ⊥ Y' v) (u : High Y' Y a) : High (φ Y') (φ Y) (d * a) := by
  obtain ⟨b, p, q, r⟩ := ((eventually_gt_atTop 0).and ((eventually_gt_atTop a).and (eventually_gt_atTop (a - v)))).exists
  refine .of_lt fun s l => ?_
  simpa using ((R.bounds (sub_pos.2 q)).2 le_rfl).twist (s := s + d * (b - a)) R.1 ((R.bounds p).2 le_rfl) (by rw [R.bounds p]; linarith) y' y
    (u'.mono (by linarith)) (by simpa) p.le

variable [C.Wide]

theorem high (y' : C.Alg Y') (y : C.Alg Y) (k : Bdl (φ Y')) (u : High Y' Y a) : High (φ Y') (φ Y) (d * a) := by
  refine .of_tendsto (l := 𝓝[<] a) tendsto_const_nhds ((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul d)
    (eventually_nhdsWithin_of_forall fun b (l : b < a) => ?_)
  have o := isSubbundlePair_bot u.1.1
  have q m : IsSubbundlePair (step ⊥ Y' m) Y := ⟨bundle_step o m, u.bundle_of_high, (step_le o m).trans u.1.3⟩
  have x' := C.alg_step C.Alg.bot y' o
  have x m := C.alg_step (x' m) y (q m) b
  have T : Tendsto (fun v => step (step ⊥ Y' (a - 2 * v)) Y b) atTop (𝓝 Y) := by
    have T {c : ℝ} (p : 0 < c) := (tendsto_h1 o).comp (tendsto_atTop_add_const_right _ (-a) (tendsto_id.const_mul_atTop p))
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (by simp) ((eventually_ge_atTop 0).mono fun v p => ?_)
      (by simpa only [mul_zero, add_zero, zero_div] using ((T two_pos).add ((T one_pos).const_mul 2)).div_const (a - b)))
    have s := subquotient_step_right o (a - 2 * v)
    have e := h1_step o (a - 2 * v)
    rw [neg_sub, sub_eq_add_neg _ a] at e
    rw [dist_of_le (step_le (q _) b), le_div_iff₀ (sub_pos.2 l)]; dsimp only [Function.comp, id]
    linarith [mul_quot_step_le (q (a - 2 * v)) b (-a), h1_subadd s u.1 (-a), u.2.h1_eq (w := -a) u.1 (by simp), h0_sub_h1 (step ⊥ Y' (a - 2 * v)) Y' (-a),
      (slopesLe_step o _).h0_eq (w := -a) s (by linarith), mul_quot_step_le o (a - 2 * v) (1 * v + -a)]
  replace T := ((φ.tendsto_iff (.of_forall fun _ => x _) y).2 T).sup_nhds (tendsto_const_nhds (x := φ Y'))
  rw [sup_eq_left.2 (φ.mono y' y u.1.3)] at T
  exact .of_tendsto T tendsto_const_nhds (.of_forall fun v =>
    (R.high_of_high (x' _) (x _) (.step o _) (.step (q _) b)).sup_right k (φ.mono (x' _) y' (step_le o _)))

private theorem tail (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) {X} (x : IsSubbundlePair (φ Y') X) (l : X ≤ φ Y) (t : ℝ) :
    Bdl (φ Y) ∧ ht (φ Y) ≤ ht X + d * t * (rk (φ Y) - rk X) + d * h1 Y' Y t := by
  have s := C.alg_step y' y h
  have k a := R.high y' (s a) x.1 (.step h a)
  have T := ((φ.tendsto_iff (.of_forall s) y).2 (tendsto_step_atBot h)).sup_nhds (tendsto_const_nhds (x := X))
  rw [sup_eq_left.2 l] at T
  refine bdl_and_height_le_of_tendsto T ((((((continuous_rk.tendsto _).comp T).sub_const _).const_mul _).const_add _).add_const _)
    ((eventually_le_atBot (-t)).mono fun a le => ⟨Bdl.sup (k a).bundle_of_high x.2, ?_⟩).frequently
  let g S := d * (ht S - t * rk S) - (ht (φ S ⊔ X) - d * t * rk (φ S ⊔ X))
  have : g (step Y' Y (-t)) ≤ g (step Y' Y a) := by
    refine HarderNarasimhanLattice.le_of_increments (f := fun a => g (step Y' Y a)) (m := fun a => -d * rk (step Y' Y a)) le fun a b _ le lt => ?_
    have q := subquotient_step_step_of_le h le; have le' := φ.mono (s b) (s a) q.3
    have h₁ := ((R.high (s b) (s a) (k b).bundle_of_high ((High.step h a).quot (le_step h b) q)).sup (.self x.2 _)).ht_le
    have h₂ := slopesLe_zero.1 (slopesLe_step h b) _ q.2 q.3 (step_le h a)
    have h₃ := excess_sup_right_le (φ (step Y' Y a)) (φ (step Y' Y b)) X
    rw [excess_of_ge₂ le', excess_of_ge₂ (sup_le_sup_right le' X), φ.rk_eq (s a), φ.rk_eq (s b)] at h₃
    dsimp only [g]
    linear_combination h₁ + mul_le_mul_of_nonneg_left h₂ R.nonneg + mul_le_mul_of_nonneg_left h₃ (mul_nonneg R.nonneg (sub_nonneg.2 (le.trans lt)))
  have h₁ := ((k (-t)).sup_right x.2 x.3).ht_le
  have h₂ : ht (step Y' Y a) - t * rk (step Y' Y a) - (ht (step Y' Y (-t)) - t * rk (step Y' Y (-t))) ≤ h1 Y' Y t := by
    have := h1_step h (-t); rw [neg_neg] at this
    linarith [ht_step_le_right h a, mul_le_mul_of_nonneg_right le (sub_nonneg.2 (rk_mono (step_le h a)))]
  dsimp only [g, Function.comp] at this ⊢; linarith [mul_le_mul_of_nonneg_left h₂ R.nonneg]

theorem bundle_image_of_algebraic (y : C.Alg Y) (b : Bdl Y) : Bdl (φ Y) := (R.tail (X := ⊥) C.Alg.bot y (isSubbundlePair_bot b) (by simpa using isSubbundlePair_bot Bdl.bot) bot_le 0).1

theorem isSubbundlePair_image_of_algebraic (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) : IsSubbundlePair (φ Y') (φ Y) := ⟨R.bundle_image_of_algebraic y' h.1, R.bundle_image_of_algebraic y h.2, φ.mono y' y h.3⟩

theorem ht_eq (y : C.Alg Y) (b : Bdl Y) : ht (φ Y) = d * ht Y := by
  have k {Y' Y : L.Sub Unit} (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) : ht (φ Y) - ht (φ Y') + d * (ht Y' - ht Y) ≤ d * 0 := by
    refine ge_of_tendsto' ((tendsto_h0 h).const_mul d) fun t => ?_
    have := (R.tail y' y h (R.isSubbundlePair_image_of_algebraic y' y' ⟨h.1, h.1, le_rfl⟩) (φ.mono y' y h.3) t).2
    rw [φ.rk_eq y, φ.rk_eq y'] at this; linear_combination this - d * h0_sub_h1 Y' Y t
  have h₁ := k C.Alg.bot y (isSubbundlePair_bot b); have h₂ := k y C.Alg.top (isSubbundlePair_top b)
  simp at h₁ h₂; linarith

theorem h0_eq (y' : C.Alg Y') (y : C.Alg Y) (h : IsSubbundlePair Y' Y) (t : ℝ) : h0 (φ Y') (φ Y) (d * t) = d * h0 Y' Y t := by
  have q := R.isSubbundlePair_image_of_algebraic y' y h
  refine le_antisymm (h0_le q fun X x l' l => ?_) ?_
  · linear_combination (R.tail y' y h ⟨q.1, x, l'⟩ l t).2 - d * h0_sub_h1 Y' Y t + R.ht_eq y' h.1 - R.ht_eq y h.2 + d * t * (φ.rk_eq y - φ.rk_eq y')
  · have s := C.alg_step y' y h (-t); have b := bundle_step h (-t); have e := h0_step h (-t)
    rw [neg_neg] at e
    linear_combination le_h0 q (R.bundle_image_of_algebraic s b) (φ.mono y' s (le_step h _)) (φ.mono s y (step_le h _)) (d * t) + d * e - R.ht_eq y' h.1 + R.ht_eq s b +
      d * t * (φ.rk_eq y' - φ.rk_eq s)

end Ratio
end GaussianFoundations.Rigid
