import PCurvature.Hull.Complex.Mean
import PCurvature.Hull.Complex.Dirichlet
noncomputable section
namespace PCurvatureTheory.Hull
open GaussianFoundations GaussianFoundations.Places Filter Topology MeasureTheory GaussianVarieties Setting Ground RankTwoForms.Planes NumberField Arch
open Arakelov.Places (Over powers)
open Maass.Reduction.ValuationRanks.Valuations
variable [Ground] {ι κ E Λ : Type} [Finite ι] [Finite κ] [Fintype Λ] [Field E] [NumberField E] {s t H : ℝ} (e : E →+* Qbar) {w : InfinitePlace E}
  {x : Λ → τ → E} {C : Λ → L.Map ι κ}
local notation "𝔪" => Fintype.card Λ

theorem Arch.Close.rk_le {t b} (h : Close w H x t b) (pos : 0 < H) (adm : ∀ l, Adm fun i => e (x l i)) (const : ∀ l, Neutral.HasMap (C l)) (le : (𝔪 * 2 + 1) * H ≤ s) :
    rk (∑ l, (scal fun i => e (b l i)) • C l).range ≤ (4 * 𝔪 + 1) * meanRk e w s (∑ l, (scal fun i => e (x l i)) • C l) := by
  have k := Arch.liouville (.sum (s := .univ) fun l _ => (h.whole l).mor e (const l)) (by positivity) (half_pos pos) (half_lt_self pos)
  have B (l) := ((h.whole l).size e).adm; have T := (h.factor.size e).adm
  have few : meanRk e w H (∑ l, (scal fun i => e (b l i)) • C l) ≤ meanRk e w s (∑ l, (scal fun i => e (x l i)) • C l) := by
    have z (l) := (meanRk_smul e w (by simpa using (B l).sub (T.mul (adm l))) (h.near l) (C l) (add_zero H).ge).trans_eq (meanRk_neutral e w (const l) le_rfl)
    refine le_of_eq_of_le (congrArg _ ?_) ((meanRk_add ..).trans (add_le_of_le_of_nonpos (meanRk_smul e w T (h.factor.2 w) _ (by linarith))
      ((meanRk_sum ..).trans (Finset.sum_nonpos (s := .univ) fun l _ => z l))))
    simp only [map_sub, map_mul, scal_sub (B _) (T.mul (adm _)), scal_mul T (adm _), Finset.smul_sum, sub_smul, mul_smul, ← Finset.sum_add_distrib, add_sub_cancel]
  obtain ⟨m, p, eq⟩ := integral_placesOver e w
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero (s := {v | Above e w v}) (f := (rkBelow · 0 _)), eq] at k
  · generalize ∑ l, (scal fun i => e (b l i)) • C l = f at *
    have l := setIntegral_le_integral (s := {v | Above e w v}) (f := (rk f.range - rkBelow · H f)) ((integrable_const _).sub (integrable_rkBelow ..))
      (ae_arch_over.mono fun _ o => sub_nonneg.2 ((powers o).r_le_rk ..))
    rw [eq, integral_sub (integrable_const _) (integrable_rkBelow ..), ← meanRk] at l
    grw [← l, ← meanRk, meanRk_mono e w f pos.le, few] at k
    exact le_of_mul_le_mul_left (by simp at k; linarith) (mul_pos p pos)
  filter_upwards [ae_arch_over] with v o no
  obtain ⟨w', a, -⟩ := existsUnique_above e o
  exact le_antisymm (r_sum o _ fun l =>
    (a.smul (B l) (h.far l w' fun k => no (k ▸ a)) _ (add_zero 0).ge).trans_eq ((powers o).r_of_nonpos (pol_neutral (const l)).le le_rfl)) (by simp)

theorem Arch.rk_le (h : Unrelated w 0 x) (adm : ∀ l, Adm fun i => e (x l i)) (const : ∀ l, Neutral.HasMap (C l)) (pos : 0 < s) (k) :
    rk (C k).range ≤ 8 * 𝔪 ^ 2 * meanRk e w s (∑ l, (scal fun i => e (x l i)) • C l) := by
  classical
  obtain ⟨H, p, le⟩ := exists_pos_mul_lt pos (𝔪 * 2 + 1)
  obtain ⟨B, ne, whole, rows⟩ := exists_basis h .univ p
  have a (j) := ((Whole.adjugate whole (by positivity) k j).size e).adm; have b (j l) := ((whole j l).size e).adm
  have eq (l) : ∑ j, (scal fun i => e (B.adjugate k j i)) * (scal fun i => e (B j l i)) = if k = l then scal fun i => e (B.det i) else 0 := by
    simp only [← scal_mul (a _) (b _ _)]; rw [← scal_sum _ fun j => (a j).mul (b j l)]
    have this (i) := congr(e ($B.adjugate_mul k l i))
    simp only [Matrix.mul_apply, Finset.sum_apply, Pi.mul_apply, map_sum, map_mul] at this
    split_ifs with n <;> simp only [this] <;> simp [n, scal_zero]
  rw [← range_smul (scal_ne_zero ((Whole.det whole).size e).adm (by simpa using ne)),
    show _ • C k = ∑ j, (scal fun i => e (B.adjugate k j i)) • ∑ l, (scal fun i => e (B j l i)) • C l by
      simp only [Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; simp [← Finset.sum_smul, eq]]
  have z := meanRk_nonneg e w s (∑ l, (scal fun i => e (x l i)) • C l)
  have one : (1 : ℝ) ≤ 𝔪 := mod_cast Fintype.card_pos_iff.2 ⟨k⟩
  refine (Finset.le_sum_of_subadditive (fun a : L.Map ι κ => rk a.range) (by simp [Lin.Map.range]) (fun a b => ?_) ..).trans
    ((Finset.sum_le_card_nsmul _ _ (8 * 𝔪 * meanRk e w s (∑ l, (scal fun i => e (x l i)) • C l)) fun j m => ?_).trans_eq (by simp; ring))
  · exact (rk_mono (Lin.Map.image_le_iff.2 fun u _ => Lin.Map.mem_preimage.2
      (add_mem (le_sup_left (a := a.range) (b := b.range) (x := a u) (by simp)) (le_sup_right (a := a.range) (b := b.range) (x := b u) (by simp))))).trans (rk_sup_le ..)
  obtain ⟨H', ⟨p, l⟩, t, close⟩ := rows j m
  grw [smul_def, rk_comp_le_right, close.rk_le e (s := s) p adm const (by grw [l, le])]; gcongr; linarith

theorem Unrelated.rk_le (h : Unrelated w t x) (adm : ∀ l, Adm fun i => e (x l i)) {C : Λ → L.Map ι κ} (const : ∀ l, Neutral.HasMap (C l))
    (lt : t < s) (k) : rk (C k).range ≤ 8 * Fintype.card Λ ^ 2 * meanRk e w s (∑ l, (scal fun i => e (x l i)) • C l) := by
  obtain ⟨p, a, deep, big⟩ : ∃ p : τ → E, Adm (fun i => e (p i)) ∧ Deep (-t) (fun i => w (p i)) ∧ ∀ i, Real.exp (t * τ.N i) ≤ w (p i) := by
    obtain ⟨f, near, a⟩ := exists_approx e w.embedding (-t)
    have d (c) := (Deep.const c).mul (r := -t) (.exp (neg_neg t).ge)
    have this (i) := abs_le.1 ((abs_norm_sub_norm_le ..).trans (near i (2 * Real.exp (t * τ.N i) : ℝ) fun _ => rfl).1)
    simp only [w.norm_embedding_eq, neg_neg, Complex.norm_of_nonneg (mul_nonneg zero_le_two (Real.exp_nonneg _))] at this
    exact ⟨_, a (z := fun i => (2 * Real.exp (t * τ.N i) : ℝ)) ((d 2).le fun _ => (Complex.norm_of_nonneg (by positivity)).le) fun _ _ => rfl,
      (d 3).le fun i => by linarith [(this i).2], fun i => by linarith [(this i).1]⟩
  have u : Unrelated w 0 fun l i => p i * x l i := ⟨fun l => (deep.mul (r := 0) (h.le l)).le (by simp), fun c pos =>
    (h.ge (t + c) (by simpa)).imp fun δ => And.imp_right (·.mono fun i h a n l => by
      simp only [mul_left_comm _ (p i), ← Finset.mul_sum, map_mul]; grw [← h a n l, ← big, ← Real.exp_add]; gcongr; linarith)⟩
  grw [Arch.rk_le e u (fun l => by simpa using a.mul (adm l)) const (sub_pos.2 lt)]
  simp only [map_mul, scal_mul a (adm _), mul_smul, ← Finset.smul_sum]
  grw [meanRk_smul e w (s := s) a deep _ (by linarith)]
end PCurvatureTheory.Hull
