import PCurvature.ConjugateConnections.GeometricSpaces.FramesForPairs

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real Module Geometric
open scoped PowerSeries

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] {e : F →+* ℂ} {q : ℂ[X]} {c : ℂ → ℂ → Matrix ι ι F}

theorem Geometric.le_finrank {T : Sys F ι} (hR : Rigid fun i : ι × ι => (T.map e).fund i.1 i.2) :
    ∀ᶠ w : ℕ in atTop, ∀ N ≥ 1, Fintype.card (ι × ι) * N ≤ finrank F (space (κ := Empty) 0 (copies Unit T.fund) 0 N (w * N)) := by
  obtain ⟨w₀, C, hR⟩ := hR
  filter_upwards [eventually_ge_atTop w₀] with w hw N hN
  let f := cut (w * N) ∘ₗ rowAt 0 (copies Unit T.fund) ∘ₗ back 0 N
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun v hv => by
    ext ⟨⟨i, j, ⟨⟩⟩, k⟩
    have := hR N hN (fun i => (back 0 N v (i.1, i.2, ())).map e) 0 le_rfl (fun _ => natDegree_map_le.trans (natDegree_le_of_degree_le (degree_back ..).le))
      (fun l hl => by
        simpa [f, rowAt_apply, copies, Fintype.sum_prod_type, PowerSeries.coeff_mul, Sys.fund_map, -map_eq_zero]
          using congr(e ($hv ((), ⟨l, hl.trans_le (by gcongr)⟩)))) (i, j) k
    rw [← taylor_zero (back 0 N v _), taylor_back] at this
    simpa [coeff_X_pow, Fin.val_inj] using this
  refine le_trans (by simp [LinearMap.finrank_range_of_inj inj]) (Submodule.finrank_mono (s := f.range) ?_)
  rintro _ ⟨v, rfl⟩
  exact Submodule.subset_span ⟨_, degree_back v, Subsingleton.elim .., rfl⟩

theorem approximable [IsGalois ℚ F] (K : Hull.TheoremK) (he : ¬NumberField.ComplexEmbedding.IsReal e) {S : (F ≃ₐ[ℚ] F) → Sys ℂ ι}
    (h : ∀ τ, Has (S τ) q (conj e τ c)) {T : Sys F ι} (h1 : S 1 = T.map e) (hG : T.IsG) (hR : Rigid fun i : ι × ι => (S 1).fund i.1 i.2) (τ) :
    Approximable e q fun i : ι × ι => (S τ).fund i.1 i.2 := by
  intro η hη
  filter_upwards [le_finrank (h1 ▸ hR)] with w dim
  obtain ⟨a, ha⟩ := ((good_solutions hG).le_hull e 0 w).exists
  refine ⟨a + 1, fun L => ?_⟩
  obtain ⟨B, box, hB⟩ := (presented_solutions h).exists_body (lt_min hη one_pos) w (a + 1 + L + 1)
  filter_upwards [ha, hB 1, hB τ, box.finrank_le K he w (a + 1 + L + 1) (lt_add_one a) τ 1 hη, eventually_ge_atTop 1, Hull.poly_le_exp 2 0 one_pos]
    with N ha ⟨inside, _⟩ ⟨_, n, hn, outside⟩ rank hN two
  rw [pow_zero, mul_one] at two
  have big := (Nat.cast_le (α := ℝ)).2 ((dim N hN).trans (Submodule.finrank_mono (t := Hull.hullOf₁ e (B (1, N)) w (a + 1 + L + 1) a N)
    (ha _ _ (by simpa [h1, Sys.fund_map, copies_map] using inside))))
  refine ⟨n, hn.trans (Nat.floor_le_of_le (mul_le_of_le_one_left N.cast_nonneg (min_le_right ..))), ?_⟩
  refine le_trans (b := (finrank F (Hull.hullOf₁ e (B (τ, N)) w (a + 1 + L + 1) (a + 1) N) : ℝ)) (by push_cast at big; linarith) (Nat.cast_le.2 ?_)
  rw [← (LinearEquiv.funCongrLeft F F (Equiv.punitProd _).symm).finrank_map_eq]
  refine Submodule.finrank_mono ((Submodule.map_span_le ..).2 fun v ⟨low, b, hb, near⟩ => Submodule.subset_span ⟨fun _ => low _, ?_⟩)
  let Φ := cut (w * N) ∘ₗ (((q : ℂ⟦X⟧) ^ n)⁻¹ • rowAt 0 (copies Unit (S τ).fund))
  have combo {s x} (hx : Hull.Combo (Hull.jet₁ (w * N) '' B (τ, N)) s x) :
      ∃ h : _ → ℂ[X], (∀ i, (h i).natDegree ≤ N + ⌊min η 1 * N⌋₊) ∧ ‖x - Φ h‖ ≤ s * exp (-(a + 1 + L + 1) * N) := by
    induction hx with
    | zero => exact ⟨0, by simp⟩
    | mem mem => rw [one_mul]; exact (outside _ mem).imp fun _ h => ⟨h.1, h.2.1⟩
    | add _ _ ih ih' =>
      obtain ⟨⟨g, deg, le⟩, g', deg', le'⟩ := And.intro ih ih'
      exact ⟨g + g', fun i => natDegree_add_le_of_degree_le (deg i) (deg' i), by rw [map_add, add_sub_add_comm, add_mul]; exact norm_add_le_of_le le le'⟩
    | smul z _ ih =>
      obtain ⟨g, deg, le⟩ := ih
      exact ⟨z • g, fun i => (natDegree_smul_le ..).trans (deg i), by grw [map_smul, ← smul_sub, norm_smul, le, mul_assoc]⟩
    | mono _ _ ih => exact ih.imp fun g hg => ⟨hg.1, hg.2.trans (by gcongr)⟩
  obtain ⟨g, deg, le⟩ := combo (Hull.Combo.smul (exp ((a + 1) * N) : ℝ) hb)
  refine ⟨fun i => g (i.1, i.2, ()), fun i => ?_, fun k => ?_⟩
  · grw [deg, Nat.cast_add, Nat.floor_le (by positivity), min_le_left, one_add_mul]
  have := (norm_le_pi_norm _ ((), k)).trans ((norm_sub_le_norm_sub_add_norm_sub ..).trans (add_le_add near le))
  rw [Complex.norm_of_nonneg (exp_nonneg _), mul_one, ← exp_add, ← add_mul, ← sub_eq_add_neg, ← two_mul] at this
  refine le_trans (by simp [Φ, rowAt_apply, copies, Fintype.sum_prod_type]) (this.trans ?_)
  grw [two, ← exp_add]
  exact exp_le_exp.2 (by linarith)

variable {S : (F ≃ₐ[ℚ] F) → Sys F ι} (h : ∀ τ, Has ((S τ).map e) q (conj e τ c)) (hG : ∀ τ, (S τ).IsG)
include h hG

theorem geometric_solutions (w : ℕ) : Hull.Geometric₁ e w fun τ N => solutions (S τ).fund N (w * N) := by
  simp only [solutions_eq]
  exact Presented.geometric (q := q) (by simpa [copies_map, Sys.fund_map] using presented_solutions h) (fun τ => good_solutions (hG τ)) w

theorem geometric_pairs {α : F} {Q : ℕ} (hQ : Q ≠ 0) (fix : α ^ Q = α) (hα : q.eval (e α) ≠ 0) (κ : Type) [Fintype κ] (w : ℕ) :
    Hull.Geometric₁ e w fun τ N => pairs κ (S τ) ((S τ).expand Q hQ) α N (w * N) := by
  classical
  have hS (τ) : IsUnit ((S τ).q.eval α) := by simpa [Sys.map] using ((h τ).2.choose_spec.2 _ hα).1
  have hT (τ) : IsUnit (((S τ).expand Q hQ).q.eval α) := by simpa [Sys.expand, fix] using hS τ
  have alg := (IsFractionRing.isAlgebraic_iff ℤ ℚ F).2 (.of_finite ℚ α)
  simp only [pairs_eq (hS _) (hT _)]
  exact (presented_pairs h hQ fix hα hS hT).geometric
    (fun τ => good_pairs (hG τ) ((hG τ).expand ..) ((hG τ).shift alg _) (((hG τ).expand ..).shift alg _)) w

end PCurvatureTheory.Conjugate
