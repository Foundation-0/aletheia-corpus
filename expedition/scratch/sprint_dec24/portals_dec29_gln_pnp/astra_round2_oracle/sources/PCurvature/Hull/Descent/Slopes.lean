import PCurvature.Hull.Descent.Model

noncomputable section

namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Integers Filter Topology NumberField GaussianVarieties RankTwoForms.Planes Setting Ground
open GaussianFoundations.Motives (GalQ)
open GaussianVarieties.Pascal (translate)
open GaussianFoundations.Rules Function
open Arakelov.Places (smallHeight_zero_iff)

variable [Ground] {F : Type} [Field F] [NumberField F] [Algebra F Qbar] {σ κ : Type} [Fintype σ] [DecidableEq σ] [Finite κ] {ε b v w : ℝ}

namespace Descent
variable {A X : L.Sub κ} {u : L.Map κ κ} {h : ℝ}

theorem exc_sub (X Y : L.Sub κ) : exc X Y = rk (X ⊔ Y) - rk Y := rfl

theorem dist_smoothing (x : Bdl X) (pos : 0 < v) (k : hp b A (w + v) ≤ -ht X - |b| * exc X A + (w + v) * rk X + v * ε) :
    dist (smoothing b A w) X ≤ rk (smoothing b A (w + 2 * v)) - rk (smoothing b A w) + 3 * ε := by
  have s := subbundle_smoothing b A w; have e := hp_eq b A w
  generalize smoothing b A w = S at *
  have : exc (X ⊔ S) A + exc (X ⊓ S) A ≤ exc X A + exc S A := by
    simp only [exc_sub]
    have := rk_sup_add_inf (X ⊔ A) (S ⊔ A); rw [← sup_sup_distrib_right] at this
    linarith [rk_mono (show X ⊓ S ⊔ A ≤ (X ⊔ A) ⊓ (S ⊔ A) by order)]
  refine le_of_mul_le_mul_left ?_ pos
  have d : dist S X = rk S + rk X - 2 * rk (X ⊓ S) := by rw [dist_eq_excess_add_excess, exc_sub, exc_sub, sup_comm S]; linarith [rk_sup_add_inf X S]
  have a := le_hp (Bdl.sup x s) b A (w + v); rw [eq_sub_of_add_eq (rk_sup_add_inf X S)] at a
  rw [d]; linarith [le_hp (Bdl.inf x s) b A w, ht_sup_add_inf x s, mul_le_mul_of_nonneg_left this (abs_nonneg b), le_hp x b A (w + 2 * v), hp_eq b A (w + 2 * v),
    le_hp (subbundle_smoothing b A (w + 2 * v)) b A (w + v)]

theorem descent_lemma26 {A'} (i : Injective u) (c : Arakelov.Places.IsNearBoundedHeight 0 h u.graph) (near : dist (u.image A) A' ≤ ε) (x : Bdl X) (b w : ℝ) : Bdl (u.image X) ∧
    -ht X - |b| * exc X A + w * rk X ≤ -ht (u.image X) - |b| * exc (u.image X) A' + w * rk (u.image X) + (h + |b| * ε) := by
  obtain ⟨k, l⟩ := smallHeight_zero_iff.1 c
  refine ⟨Class.HasMap.image k x, ?_⟩
  grw [excess_triangle₄ (u.image X) (u.image A) A', excess_le_dist₂ _ A', near]
  simp only [exc_sub, ← u.image_sup, u.rk_image_eq _ i]
  linarith [show ht (u.image X) ≤ _ from ht_relImage_le k x]

end Descent

namespace Descends
variable {X X' : Board σ → GalQ → L.Sub κ} (h : Descends F X)
include h

theorem eventually_optimal (b w : ℝ) (pos : 0 < ε) : ∀ᶠ A in fine F σ, ∃ Y c, KF F Y ∧ ∀ B g u, A.Carries B g u →
    hp (B.M.scale * b) (X B g) (B.M.scale * w) ≤ B.M.scale * (c + ε) ∧ ∃ T, Bdl T ∧ (each κ u).image T = B.shift g Y ∧
      B.M.scale * (c - ε) ≤ -ht T - |B.M.scale * b| * exc T (X B g) + B.M.scale * w * rk T := by
  obtain ⟨δ, p, small⟩ := exists_pos_mul_lt pos (Nat.card κ + |b|)
  filter_upwards [h δ p, eventually_precise p] with A ⟨Y, y, near⟩ le
  refine ⟨_, hp b Y w, Descent.mem_smoothing y b w, fun B g u c => ?_⟩
  have bij : Bijective (each κ u) := c.bijective_each
  have cheap := (c.cheap.diag κ).mono (mul_zero _).le le_rfl
  have loss : Nat.card κ * (A.δ * B.M.scale) + |B.M.scale * b| * δ ≤ B.M.scale * ε := by
    have := B.pos; grw [le, ← small, abs_mul, abs_of_pos this]; linarith
  obtain ⟨e, eq⟩ := Descent.translate_smoothing y.1 (Real.log B.M.scale) g b w
  rw [Real.exp_log B.pos] at e eq
  specialize near B g u c
  obtain ⟨t, l⟩ := Descent.descent_lemma26 (u := .inv _ bij) (A := B.shift g Y) (A' := X B g) (Equiv.ofBijective _ bij).symm.injective
    ((Lin.Map.graph_inv _ bij).symm.subst (motive := Arakelov.Places.IsNearBoundedHeight _ _) (cheap.comap (.pair .snd .fst))) (le_trans (by
      simpa only [← Lin.Map.image_comp, Lin.Map.inv_comp, Lin.Map.image_one, dist_comm] using
        (Lin.Map.inv _ bij).dist_image_le ((each κ u).image (X B g)) (B.shift g Y)) near)
    (subbundle_smoothing (B.M.scale * b) (B.shift g Y) (B.M.scale * w)) (B.M.scale * b) (B.M.scale * w)
  refine ⟨hp_le fun T t => ?_, _, t, by rw [← Lin.Map.image_comp, Lin.Map.comp_inv, Lin.Map.image_one, eq], by rw [← Rules.hp_eq, e] at l; linarith⟩
  obtain ⟨t, l⟩ := Descent.descent_lemma26 bij.1 cheap near t (B.M.scale * b) (B.M.scale * w)
  linarith [(le_hp t ..).trans_eq e]

theorem hp_eq (b w : ℝ) (B g B' g') :
    hp (B.M.scale * b) (X B g) (B.M.scale * w) / B.M.scale = hp (B'.M.scale * b) (X B' g') (B'.M.scale * w) / B'.M.scale := eq_of_forall_dist_le fun ε pos => by
  obtain ⟨A, ⟨-, all⟩, _, c, -, k⟩ := ((frequently_carries F σ pos).and_eventually (h.eventually_optimal b w (half_pos pos))).exists
  have key B g : dist (hp (B.M.scale * b) (X B g) (B.M.scale * w) / B.M.scale) c ≤ ε / 2 := by
    obtain ⟨hi, T, t, -, lo⟩ := k B g _ ((all B).choose_spec g)
    exact abs_le.2 ⟨by linarith [(le_div_iff₀' B.pos).2 (lo.trans (le_hp t ..))], by linarith [(div_le_iff₀' B.pos).2 hi]⟩
  grw [dist_triangle_right _ _ c, key, key, add_halves]

theorem rk_eq (B g B' g') : rk (X B g) = rk (X B' g') := eq_of_forall_dist_le fun ε pos => by
  obtain ⟨A, ⟨-, all⟩, Y, y, k⟩ := ((frequently_carries F σ pos).and_eventually (h _ (half_pos pos))).exists
  have key B g : dist (rk (X B g)) (rk Y) ≤ ε / 2 := by
    obtain ⟨u, c⟩ := all B
    have := (abs_rk_sub_le ..).trans (k B g u (c g))
    rwa [(B.shift g).rk_eq y.1, Lin.Map.rk_image_eq _ _ (c g).bijective_each.1] at this
  grw [dist_triangle_right _ _ (rk Y), key, key, add_halves]

theorem dist_eq (k : Descends F X') (B g B' g') : dist (X B g) (X' B g) = dist (X B' g') (X' B' g') := by
  simp only [dist_eq_excess_add_excess, exc, h.rk_eq B g B' g', k.rk_eq B g B' g', (h.sup k).rk_eq B g B' g', (k.sup h).rk_eq B g B' g']

theorem rk_smoothing_le (b w : ℝ) (B g B' g') :
    rk (Rules.smoothing (B.M.scale * b) (X B g) (B.M.scale * w)) ≤ rk (Rules.smoothing (B'.M.scale * b) (X B' g') (B'.M.scale * w)) := by
  have key B g v w : (v - w) * rk (Rules.smoothing (B.M.scale * b) (X B g) (B.M.scale * w)) ≤
      hp (B.M.scale * b) (X B g) (B.M.scale * v) / B.M.scale - hp (B.M.scale * b) (X B g) (B.M.scale * w) / B.M.scale := by
    grw [← sub_div, le_div_iff₀ B.pos, ← le_hp (subbundle_smoothing (B.M.scale * b) (X B g) (B.M.scale * w)) _ _ (B.M.scale * v), Rules.hp_eq]; linarith
  refine ge_of_tendsto ((continuous_rk.tendsto _).comp ((tendsto_smoothing_right ..).mono_left (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)))
    (eventually_nhdsWithin_of_forall ((mul_left_surjective₀ B'.pos.ne').forall.2 fun v l => ?_))
  refine le_of_mul_le_mul_left ?_ (sub_pos.2 (lt_of_mul_lt_mul_left l B'.pos.le))
  dsimp only [comp_apply]; linarith [key B g v w, key B' g' w v, h.hp_eq b v B g B' g', h.hp_eq b w B g B' g']

theorem smoothing (b w : ℝ) : Descends F fun B g => Rules.smoothing (B.M.scale * b) (X B g) (B.M.scale * w) := by
  obtain _ | ⟨⟨C⟩⟩ := isEmpty_or_nonempty (Board σ)
  · exact h.congr isEmptyElim
  intro ε pos
  obtain ⟨v, right, (p : 0 < v)⟩ := (((((continuous_rk.tendsto _).comp (tendsto_smoothing_right (C.M.scale * b) (X C 1) (C.M.scale * w))).comp
    (tendsto_nhdsWithin_iff.2 ⟨((show Continuous fun v => C.M.scale * (w + 2 * v) by fun_prop).tendsto' 0 _ (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall (s := .Ioi 0) fun v (p : 0 < v) => by simp [C.pos, p.le]⟩)).eventually_le_const
        (lt_add_of_pos_right _ (show 0 < ε / 4 by positivity))).and self_mem_nhdsWithin).exists
  refine (h.eventually_optimal b (w + v) (show 0 < v * ε / 8 by positivity)).mono fun A ⟨Y, c, y, k⟩ => ⟨Y, y, fun B g u carries => ?_⟩
  obtain ⟨hi, T, t, e, lo⟩ := k B g u carries
  rw [mul_add _ w] at hi lo
  grw [← e, Lin.Map.dist_image_le, Descent.dist_smoothing (ε := ε / 4) t (mul_pos B.pos p) (by linarith), mul_left_comm 2, ← mul_add]
  dsimp only [comp_apply] at right
  linarith [h.rk_smoothing_le b (w + 2 * v) B g C 1, h.rk_smoothing_le b w C 1 B g]

theorem peak (w : ℝ) : Descends F fun B g => Rules.peak (X B g) (B.M.scale * w) := by
  obtain _ | ⟨⟨C⟩⟩ := isEmpty_or_nonempty (Board σ)
  · exact h.congr isEmptyElim
  have lim B g := (continuous_rk.tendsto _).comp (tendsto_smoothing (X B g) (B.M.scale * w))
  refine limit fun ε pos => ?_
  obtain ⟨n, near⟩ := ((lim C 1).eventually_le_const (lt_add_of_pos_right _ pos)).exists
  refine ⟨_, h.smoothing (n / C.M.scale) w, fun B g => ?_⟩
  have : rk (Rules.peak (X C 1) (C.M.scale * w)) ≤ _ := ge_of_tendsto' (lim B g) fun n => by
    simpa [mul_div_cancel₀ _ B.pos.ne'] using (rk_mono (peak_le_smoothing ..)).trans (h.rk_smoothing_le (n / B.M.scale) w C 1 B g)
  grw [dist_of_le (peak_le_smoothing ..), h.rk_smoothing_le _ w B g C 1, mul_div_cancel₀ _ C.pos.ne']
  dsimp only [comp_apply] at near; linarith

theorem h0_eq (w : ℝ) (B g B' g') : h0 ⊥ (X B g) (B.M.scale * w) / B.M.scale = h0 ⊥ (X B' g') (B'.M.scale * w) / B'.M.scale := by
  suffices ∀ B g B' g', h0 ⊥ (X B g) (B.M.scale * w) / B.M.scale ≤ h0 ⊥ (X B' g') (B'.M.scale * w) / B'.M.scale from (this ..).antisymm (this ..)
  refine fun B g B' g' => le_of_forall_pos_le_add fun ε pos => ?_
  have p := B.pos; have p' := B'.pos
  obtain ⟨b, l⟩ := (mul_left_surjective₀ p'.ne').exists.1 (exists_hp_le (X B' g') (B'.M.scale * w) (mul_pos pos p'))
  grw [h0_le_hp (B.M.scale * b) (X B g), h.hp_eq b w B g B' g', l, add_div, mul_div_cancel_right₀ _ p'.ne']

theorem ht_eq {B g} (b : Bdl (X B g)) (B' g') : Bdl (X B' g') ∧ ht (X B' g') / B'.M.scale = ht (X B g) / B.M.scale := by
  have key {B g} (b : Bdl (X B g)) B' g' : Bdl (X B' g') ∧ ht (X B' g') / B'.M.scale ≤ ht (X B g) / B.M.scale := by
    have p := B.pos; have p' := B'.pos
    refine (subbundle_of_h0_bound (.of_forall ((mul_left_surjective₀ p'.ne').forall.2 fun w => ?_))).imp_right (div_le_iff₀ p').2
    grw [← (eq_div_iff p'.ne').1 (h.h0_eq w B g B' g'), ← le_h0_bot b le_rfl, h.rk_eq B g B' g']
    exact le_of_eq (by field)
  exact have k := key b B' g'; ⟨k.1, k.2.antisymm (key k.1 B g).2⟩

end Descends

end PCurvatureTheory.Hull
