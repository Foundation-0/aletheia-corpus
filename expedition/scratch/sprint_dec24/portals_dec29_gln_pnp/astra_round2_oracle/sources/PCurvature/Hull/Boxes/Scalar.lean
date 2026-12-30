import PCurvature.Hull.Boxes.Round
import PCurvature.Hull.Boxes.Size

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter NumberField Real

variable {F : Type} [Field F] [NumberField F] {σ α κ κ' : Type} {b η : ℝ} {ι : F →+* ℂ}

theorem low_iff {r : ℝ} {v : κ → F} : Low r v ↔ (∀ k, IsIntegral ℤ (v k)) ∧ ∀ (φ : F →+* ℂ) k, ‖φ (v k)‖ ≤ r := by
  simp only [Low, forall_and, house, pi_norm_le_iff_of_nonempty, canonicalEmbedding.apply_at, forall_comm (α := κ)]

omit [NumberField F] in
theorem comp_mulVec [Fintype κ] (φ : F →+* ℂ) (T : Matrix κ' κ F) (x : κ → F) : φ ∘ T.mulVec x = (T.map φ).mulVec (φ ∘ x) :=
  funext (φ.map_mulVec T x)

theorem norm_le_exp [Fintype κ] {x : κ → ℂ} {t : ℝ} : ‖x‖ ≤ exp t ↔ ∀ k, ‖x k‖ ≤ exp t := pi_norm_le_iff_of_nonneg (exp_nonneg _)

theorem le_exp_of {x y s t u : ℝ} (h : x ≤ exp s * y) (hy : y ≤ exp t) (hu : s + t ≤ u) : x ≤ exp u := by
  grw [h, hy, ← exp_add, hu]

variable [Fintype σ] [DecidableEq σ]

def Stage.Scalar (s : Stage F α) (U : Word F σ Cut α) (β : F) (η : ℝ) : Prop :=
  ∀ φ x, ‖s.act φ U x‖ ≤ exp ((η + log ‖φ β‖) * s.M) * ‖x‖ ∧ ‖x‖ ≤ exp ((η - log ‖φ β‖) * s.M) * ‖s.act φ U x‖

theorem scalar_of_alike {s : Stage F α} {U : Word F σ Cut α} {β D : F} (hβ : β ≠ 0)
    (h : Alike D (exp (η * s.M)) (Word.eval s.env s.M U) (β ^ s.M • 1)) : s.Scalar U β η := fun φ x => by
  have e : ‖((β ^ s.M • 1 : Matrix (σ → Fin s.M) (σ → Fin s.M) F).map φ).mulVec x‖ = exp (log ‖φ β‖ * s.M) * ‖x‖ := by
    rw [mul_comm (log _), exp_nat_mul, exp_log (by simpa), ← norm_pow, ← norm_smul]
    congr 1
    ext k
    simp [Matrix.smul_one_eq_diagonal, Matrix.mulVec_diagonal]
  refine ⟨(h.norm_le φ x).trans_eq (by rw [e, add_mul, exp_add, mul_assoc]), ?_⟩
  rw [sub_mul, exp_sub, div_mul_eq_mul_div, le_div_iff₀' (exp_pos _), ← e]
  exact h.symm.norm_le φ x

variable (σ α) [Nonempty σ]

theorem boxes_lemma11 (hb : 0 < b) {β : F} (hβ : β ≠ 0) (hη : 0 < η) : ∃ U : Word F σ Cut α, ∀ᶠ s in late F α b, s.Scalar U β η := by
  obtain ⟨D, -, h⟩ := exists_scalar σ α id hβ zero_le_one
  obtain ⟨K, ⟨-, W, hW⟩, hK⟩ := ((h η hη).and (eventually_gt_atTop 0)).exists
  refine ⟨Word.rename (strips K) id W, (boxes_lemma5 hb hK).mono fun s hs => scalar_of_alike (D := D ^ (s.M / K)) hβ ?_⟩
  rw [Word.eval_rename]
  exact hW (s.env.comap (strips K) id) s.M s.M hs (by simp; positivity)

theorem boxes_lemma6 (hb : 0 < b) {β : F} (hβ : β ≠ 0) (hi : IsIntegral ℤ β) (hη : 0 < η) : ∃ U : Word F σ Cut α, ∀ᶠ s in late F α b,
    s.Scalar U β η ∧ ∀ q p, IsIntegral ℤ (Word.eval s.env s.M U q p / β ^ (s.M / 2)) := by
  obtain ⟨K, ⟨W, hW⟩, hK⟩ := ((exists_integer σ α id hβ hi zero_le_one (lt_min hη one_half_pos)).and (eventually_gt_atTop 0)).exists
  refine ⟨Word.rename (strips K) id W, (boxes_lemma5 hb hK).mono fun s hs => ?_⟩
  have h := hW (s.env.comap (strips K) id) s.M s.M hs (by simp; positivity)
  rw [← Word.eval_rename] at h
  refine ⟨scalar_of_alike hβ (h.1.mono (by grw [min_le_left])), h.2 _ ?_⟩
  grw [min_le_right, Nat.cast_div_le]
  push_cast
  linarith

theorem exists_gauge (hb : 0 < b) (t : InfinitePlace F → ℝ) {D : ℕ} (hD : 0 < D) (hη : 0 < η) :
    ∀ᶠ c : ℝ in atTop, ∃ U : Word F σ Cut α, ∀ᶠ s in late F α b, ∀ y : (σ → Fin s.M) → F,
      ((∀ k, IsIntegral ℤ (D ^ s.M * y k)) → (∀ φ k, ‖φ (y k)‖ ≤ exp (t (.mk φ) * s.N)) →
        Low (exp (c * s.M)) ((Word.eval s.env s.M U).mulVec y)) ∧
      (Low (exp ((c + η) * s.M)) ((Word.eval s.env s.M U).mulVec y) → ∀ φ k, ‖φ (y k)‖ ≤ exp ((t (.mk φ) + 7 * b * η) * s.N)) := by
  filter_upwards [exists_sizes (fun w => 3 * η + t w / b) (pow_pos hD 2) hη] with c ⟨β, h0, ⟨β', hβ'⟩, hβ⟩
  have h0 : (β : F) ≠ 0 := by simpa using h0
  obtain ⟨U, hU⟩ := boxes_lemma6 σ α hb h0 β.2 hη
  have ht (w : InfinitePlace F) : ∀ᶠ s in late F α b, |t w / b * s.M - t w * s.N| ≤ b * η / 2 * s.N := by
    simpa only [div_mul_cancel₀ _ hb.ne'] using boxes_lemma8 (F := F) (α := α) (b := b) (t w / b) (show 0 < b * η / 2 by positivity)
  refine ⟨U, ?_⟩
  filter_upwards [hU, eventually_all.2 ht, boxes_lemma8 η (show 0 < b * η / 12 by positivity), boxes_lemma4 two_pos] with s ⟨hU, hI⟩ ht hM ⟨n, hn⟩ y
  have hβ (φ : F →+* ℂ) := abs_le.1 (hβ (.mk φ))
  simp only [InfinitePlace.apply, abs_le] at hβ ht hM
  have : 0 ≤ b * η * s.N := by positivity
  refine ⟨fun hy hs => low_iff.2 ⟨fun q => IsIntegral.sum _ fun p _ => ?_, fun φ => norm_le_exp (x := φ ∘ _) |>.1 ?_⟩, fun h φ => ?_⟩
  · convert ((hI q p).mul (hy p)).mul (β'.isIntegral_coe.pow n) using 1
    have e : (β : F) ^ (s.M / 2) = D ^ s.M * β' ^ n := by simp [hn, hβ', mul_pow, pow_mul]
    have := pow_ne_zero (s.M / 2) h0
    field_simp
    rw [e]
    ring
  · rw [comp_mulVec]
    refine le_exp_of (hU φ _).1 (norm_le_exp.2 (hs φ)) ?_
    linarith [mul_le_mul_of_nonneg_right (hβ φ).2 s.M.cast_nonneg, (ht (.mk φ)).1, hM.1]
  · have h := norm_le_exp (x := φ ∘ _) |>.2 ((low_iff.1 h).2 φ)
    rw [comp_mulVec] at h
    refine norm_le_exp.1 (le_exp_of (hU φ (φ ∘ y)).2 h ?_)
    linarith [mul_le_mul_of_nonneg_right (hβ φ).1 s.M.cast_nonneg, (ht (.mk φ)).2, hM.2]

theorem exists_net (hι : ¬ComplexEmbedding.IsReal ι) (hb : 0 < b) (a t : ℝ) : ∃ (U : Word F σ Cut α) (C : ℝ), ∀ᶠ s in late F α b,
    ∀ y, ‖y‖ ≤ exp (a * s.N) → ∃ g, Low (exp (C * s.N)) g ∧ ‖s.act ι U (ι ∘ g) - y‖ ≤ exp (t * s.N) := by
  obtain ⟨r, hr, hround⟩ := exists_round_at hι
  choose g hg hg' using hround
  obtain ⟨n, hn, h0⟩ := (((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (1 - (t - 2) / b)).and
    (eventually_ne_atTop 0)).exists
  obtain ⟨U, hU⟩ := boxes_lemma11 σ α hb (β := (n : F)⁻¹) (by simpa using h0) one_pos
  have hn : (1 - log n) * b ≤ t - 2 := (le_div_iff₀ hb).1 (by simp only [Function.comp] at hn; linarith)
  let C := |(1 + log n) * b + 1 + a|
  refine ⟨U, C + 1, ?_⟩
  filter_upwards [hU, boxes_lemma8 (1 - log n) one_pos, boxes_lemma8 (1 + log n) one_pos, boxes_lemma9 (r + 1) 0 one_pos] with s hU h1 h2 h3 y hy
  specialize hU ι
  simp only [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast, log_inv, pow_zero, mul_one, abs_le] at hU h1 h2 h3
  obtain ⟨x, rfl⟩ := LinearMap.surjective_of_injective ((injective_iff_map_eq_zero (s.act ι U)).2 fun x h => by simpa [h] using (hU x).2) y
  have hx : ‖x‖ ≤ exp (C * s.N) := le_exp_of (hU x).2 hy (by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self _ : _ ≤ C) s.N.cast_nonneg, h2.2])
  refine ⟨fun k => g (x k), low_iff.2 ⟨fun k => (g _).2, fun φ k => ?_⟩, ?_⟩
  · have h4 : 1 ≤ exp (C * s.N) := one_le_exp (by positivity)
    suffices InfinitePlace.mk φ (g (x k)) ≤ r + exp (C * s.N) from this.trans (by rw [add_mul, exp_add]; nlinarith)
    by_cases e : InfinitePlace.mk φ = .mk ι
    · rw [e]
      exact (norm_le_norm_sub_add _ (x k)).trans (add_le_add (hg _) (norm_le_exp.1 hx k))
    · linarith [hg' (x k) _ e]
  · rw [← map_sub]
    refine le_exp_of (t := 1 * s.N) (hU _).1 (norm_le_exp.2 fun k => (hg _).trans (by linarith)) ?_
    linarith [mul_le_mul_of_nonneg_right hn s.N.cast_nonneg, h1.2]

end PCurvatureTheory.Hull.Boxes
