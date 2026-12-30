import PCurvature.Hull.Boxes.Scalar
import PCurvature.Hull.Boxes.Size
import Mathlib.Data.Matrix.ColumnRowPartitioned

noncomputable section
namespace PCurvatureTheory.Hull.Boxes
open Filter NumberField Real Matrix

variable {F : Type} [Field F] [NumberField F] {m σ α I J : Type} [Fintype m] [Fintype I] [Fintype J] [Fintype σ] [DecidableEq σ]
  {b : ℝ} {ι : F →+* ℂ}

theorem diagonal_mulVec {γ : Type} {M : ℕ} [DecidableEq I] (e : Env F γ α) (U : I → Word F σ γ α) (x : Jet I σ M F) (k) :
    (e.mat M (diagonal U) *ᵥ x) k = (Word.eval e M (U k.1) *ᵥ fun l => x (k.1, l)) k.2 := by
  rw [mat_mulVec, Fintype.sum_eq_single k.1 fun j h => by simp [h.symm], diagonal_apply_eq]

variable [Nonempty σ]

theorem exists_test (hb : 0 < b) (T : Matrix I J (Word F σ Cut α)) (P : I → InfinitePlace F → Prop) (t : I → ℝ) (C : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (T' : Matrix I J (Word F σ Cut α)) (c c' : ℝ), c < c' ∧ ∀ᶠ s in late F α b, ∀ x,
      (Low (exp (C * s.N)) x → (∀ i w, P i w → ∀ k, w ((s.env.mat s.M T *ᵥ x) (i, k)) ≤ exp (t i * s.N)) →
        x ∈ step (s.env.mat s.M T') (exp (c * s.M))) ∧
      (Low (exp (c' * s.M)) (s.env.mat s.M T' *ᵥ x) → ∀ i w, P i w → ∀ k, w ((s.env.mat s.M T *ᵥ x) (i, k)) ≤ exp ((t i + ε) * s.N)) := by
  classical
  obtain ⟨D, hD, C', hC'⟩ := exists_size hb T
  obtain ⟨η, hη, rfl⟩ : ∃ η > 0, ε = 7 * b * η := ⟨ε / (7 * b), by positivity, by field_simp⟩
  obtain ⟨c, hU, hc⟩ := ((eventually_all.2 fun i => exists_gauge σ α hb (fun w => if P i w then t i else C' + C) hD hη).and
    (eventually_ge_atTop ((C + 1) / b))).exists
  choose U hU using hU
  refine ⟨diagonal U * T, c, c + η, by linarith, ?_⟩
  filter_upwards [eventually_all.2 hU, hC', boxes_lemma8 c one_pos] with s hU hC' hM x
  have hU (i : I) := hU i fun k => (s.env.mat s.M T *ᵥ x) (i, k)
  have e (k) := diagonal_mulVec s.env U (s.env.mat s.M T *ᵥ x) k
  rw [mulVec_mulVec, ← mat_mul] at e
  refine ⟨fun hx h => Submodule.subset_span ⟨fun k => ⟨(hx k).1, (hx k).2.trans (exp_le_exp.2 ?_)⟩, fun k => ?_⟩, fun h i w hw k => ?_⟩
  · linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).1 hc) s.N.cast_nonneg, (abs_le.1 hM).1]
  · rw [e]
    refine (hU k.1).1 (fun l => ?_) (fun φ l => ?_) k.2
    · simp only [mulVec, dotProduct, Finset.mul_sum, ← mul_assoc]
      exact IsIntegral.sum _ fun p _ => (hC'.integral _ p).mul (hx p).1
    · split_ifs with hw
      · exact h _ _ hw l
      · rw [φ.map_mulVec]
        exact norm_le_exp.1 (le_exp_of (hC'.norm_mulVec_le φ _) (norm_le_exp.2 ((low_iff.1 hx).2 φ)) (by linarith)) _
  · rw [← w.mk_embedding] at hw ⊢
    simpa only [hw, ite_true, InfinitePlace.apply] using (hU i).2 (fun l => e (i, l) ▸ h (i, l)) w.embedding k

theorem exists_hull (hι : ¬ComplexEmbedding.IsReal ι) (hb : 0 < b) (R : Recipe F m σ Cut α) (L : ℝ) {a a' : ℝ} (h : a < a') :
    ∃ (R' : Recipe F m σ Cut α) (c c' : ℝ), c < c' ∧ ∀ᶠ s in late F α b,
      hull ι (R.body ι s.env s.M) L a s.N ≤ R'.hull s.env s.M c ∧ R'.hull s.env s.M c' ≤ hull ι (R.body ι s.env s.M) L a' s.N := by
  classical
  obtain ⟨ε, hε, rfl⟩ : ∃ ε > 0, a' = a + ε + ε := ⟨(a' - a) / 2, by linarith, by ring⟩
  obtain ⟨_, -, C₁, h₁⟩ := exists_size hb R.out
  obtain ⟨_, -, C₂, h₂⟩ := exists_size hb R.test
  obtain ⟨t, t₀, t₁, t₂⟩ := ((eventually_le_atBot a).and ((eventually_le_atBot (a - L - C₁)).and (eventually_le_atBot (a - C₂)))).exists
  obtain ⟨U, C, hU⟩ := exists_net σ α hι hb a t
  let V : Matrix m (m ⊕ R.J) (Word F σ Cut α) := fromCols (diagonal fun _ => 1) 0
  let Y : Matrix R.J (m ⊕ R.J) (Word F σ Cut α) := fromCols 0 (diagonal fun _ => U)
  obtain ⟨T, c, c', hc, hT⟩ := exists_test hb (fromRows V (fromRows (V - R.out * Y) (fromRows Y (R.test * Y))))
    (fun i w => i.isRight → w = .mk ι) (Sum.elim (fun _ => a + ε) (Sum.elim (fun _ => a + ε - L) fun _ => a + ε)) (max a C) hε
  refine ⟨⟨_, _, T, V⟩, c, c', hc, ?_⟩
  filter_upwards [h₁, h₂, hU, hT, boxes_lemma9 2 0 hε] with s h₁ h₂ hU hT h2
  have hV (x) : s.env.mat s.M V *ᵥ x = fun k => x (.inl k.1, k.2) := by
    ext ⟨i, k⟩
    simpa [mat_mulVec, V] using diagonal_mulVec s.env (fun _ => 1) (fun k => x (.inl k.1, k.2)) (i, k)
  have key (x) (r : ℝ) : (∀ i (w : InfinitePlace F), (Sum.isRight i → w = .mk ι) → ∀ k,
        w ((s.env.mat s.M (fromRows V (fromRows (V - R.out * Y) (fromRows Y (R.test * Y)))) *ᵥ x) (i, k)) ≤
          exp (Sum.elim (fun _ => r) (Sum.elim (fun _ => r - L) fun _ => r) i * s.N)) ↔
      (∀ (φ : F →+* ℂ) k, ‖φ ((s.env.mat s.M V *ᵥ x) k)‖ ≤ exp (r * s.N)) ∧ ‖ι ∘ (s.env.mat s.M (V - R.out * Y) *ᵥ x)‖ ≤ exp ((r - L) * s.N) ∧
      ‖ι ∘ (s.env.mat s.M Y *ᵥ x)‖ ≤ exp (r * s.N) ∧ ‖ι ∘ (s.env.mat s.M (R.test * Y) *ᵥ x)‖ ≤ exp (r * s.N) := by
    simp only [norm_le_exp]
    refine ⟨fun h => ⟨fun φ k => h (.inl k.1) (.mk φ) (by simp) k.2, fun k => h (.inr (.inl k.1)) _ (fun _ => rfl) k.2,
      fun k => h (.inr (.inr (.inl k.1))) _ (fun _ => rfl) k.2, fun k => h (.inr (.inr (.inr k.1))) _ (fun _ => rfl) k.2⟩, ?_⟩
    rintro h (i | i) w hw k
    · rw [← w.mk_embedding]
      exact h.1 _ (i, k)
    · rw [hw rfl]
      obtain i | i | i := i
      exacts [h.2.1 (i, k), h.2.2.1 (i, k), h.2.2.2 (i, k)]
  have hι' (u v : Jet m σ s.M F) : ι ∘ (u - v) = ι ∘ u - ι ∘ v := by ext; simp
  simp only [Env.mat_sub, mat_mul, sub_mulVec, ← mulVec_mulVec, hι', comp_mulVec ι (s.env.mat s.M R.out), comp_mulVec ι (s.env.mat s.M R.test)] at key
  have hN : (0 : ℝ) ≤ s.N := s.N.cast_nonneg
  constructor
  · refine Submodule.span_le.2 ?_
    rintro v ⟨hv, _, ⟨z, ⟨hz, hTz⟩, rfl⟩, hvz⟩
    have scale {κ : Type} [Fintype κ] {z : κ → ℂ} (h : ‖z‖ ≤ 1) : ‖exp (a * s.N) • z‖ ≤ exp (a * s.N) := by
      grw [norm_smul, h]; simp
    choose g hg hgz using fun j => hU (fun k => (exp (a * s.N) • z) (j, k)) (norm_le_exp.2 fun k => norm_le_exp.1 (scale hz) _)
    let x : Jet (m ⊕ R.J) σ s.M F := fun k => Sum.elim (fun i => v (i, k.2)) (g · k.2) k.1
    have hx : s.env.mat s.M V *ᵥ x = v := hV x
    obtain ⟨u, hu, hY⟩ : ∃ u, ‖u‖ ≤ exp (t * s.N) ∧ ι ∘ (s.env.mat s.M Y *ᵥ x) = exp (a * s.N) • z + u := by
      refine ⟨_, norm_le_exp.2 fun ⟨j, k⟩ => ?_, (add_sub_cancel _ _).symm⟩
      have : (s.env.mat s.M Y *ᵥ x) (j, k) = (Word.eval s.env s.M U *ᵥ g j) k := by
        simpa [mat_mulVec, Y, x] using diagonal_mulVec s.env (fun _ => U) (fun k => g k.1 k.2) (j, k)
      simpa only [Pi.sub_apply, Function.comp_apply, this, ι.map_mulVec (Word.eval _ _ _), s.act_apply] using norm_le_exp.1 (hgz j) k
    have two {x y z r r' : ℝ} (h : x ≤ y + z) (hy : y ≤ exp (r * s.N)) (hz : z ≤ exp (r * s.N)) (e : r' = r + ε) : x ≤ exp (r' * s.N) := by
      grw [e, add_mul, exp_add, ← h2]; linarith
    refine ⟨x, (hT x).1 ?_ ((key x _).2 ?_), hx⟩
    · rintro ⟨i | j, k⟩
      exacts [⟨(hv _).1, (hv _).2.trans (by gcongr; simp)⟩, ⟨(hg j k).1, (hg j k).2.trans (by gcongr; simp)⟩]
    simp only [hx, hY, mulVec_add, mulVec_smul, ← sub_sub]
    exact ⟨fun φ k => ((low_iff.1 hv).2 φ k).trans (by gcongr; linarith),
      two (norm_sub_le _ _) hvz (le_exp_of (h₁.norm_mulVec_le ι u) hu (by nlinarith only [t₁, hN])) (by ring),
      two (norm_add_le _ _) (scale hz) (hu.trans (by gcongr)) rfl,
      two (norm_add_le _ _) (scale hTz) (le_exp_of (h₂.norm_mulVec_le ι u) hu (by nlinarith only [t₂, hN])) rfl⟩
  · refine Submodule.map_le_iff_le_comap.2 (Submodule.span_le.2 fun x hx => ?_)
    obtain ⟨hv, hO, hY, hTY⟩ := (key x (a + ε + ε)).1 fun i w hw k => ((hT x).2 hx.2 i w hw k).trans_eq (by
      obtain i | i | i := i <;> simp only [Sum.elim_inl, Sum.elim_inr, sub_add_eq_add_sub])
    have scale {κ : Type} [Fintype κ] {z : κ → ℂ} {r : ℝ} (h : ‖z‖ ≤ exp r) : ‖(exp r)⁻¹ • z‖ ≤ 1 := by
      grw [norm_smul, h]; simp
    refine Submodule.subset_span ⟨low_iff.2 ⟨fun k => ?_, hv⟩, _, ⟨_, ⟨scale hY, ?_⟩, rfl⟩, ?_⟩
    · simpa only [mulVecLin_apply, hV] using (hx.1 _).1
    · simpa only [mulVec_smul] using scale hTY
    · rwa [mulVec_smul, smul_inv_smul₀ (exp_ne_zero _)]

end PCurvatureTheory.Hull.Boxes
