module

public import AbcConjecture.Foundations.Heights.PairSizes.Pair

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.PairSizes
open Regime ShearDivision

variable {R : Regime} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendsto_log_J : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_J

theorem one_le_log_J : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendsto_J).eventually_ge_atTop 1

theorem J_le_exp {z : ℕ → ℝ} (hz : R.IsSize z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, one_le_log_J, eventually_J_pos] with i h₁ h₂ hJ
  rw [← Real.log_le_iff_le_exp hJ]
  rw [LogScaleSq] at h₁
  nlinarith

theorem negligible_pair_error {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.IsSize x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.IsNegligible₂ fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine IsNegligible₂.add (IsNegligible₂.add ?_ (negligible_div_exp (h.mono fun _ h => h.2.1))) (negligible_div_exp ?_)
  · refine isBigO_of_nonneg_of_le (negligible_const_div 4) (fun i => by positivity) ?_
    filter_upwards [h, J_le_exp hx, eventually_J_pos] with i h hx hJ
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) hJ]
    linarith
  · filter_upwards [h, J_le_exp hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr

theorem pi_map_two (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (hne : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun hne
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem size_shear {Z : σ → IntVariableSeq} {z : σ → ℕ → ℝ} (h : R.Config Z z) {α γ : σ} (hne : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.IsSize fun i => z α i + Real.log (c i)) :
    R.HasSize (cst c • Z α + cst a • Z γ) fun i => z α i + Real.log (c i) := by
  refine hasSize_of_law (fun i => ((h.1 α i).pair (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.negligible_map_config fun i v => (c i : ℤ) * v α + a i * v γ).add (negligible_pair_error (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => totalVariation_nonneg _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (totalVariation_triangle _ _ _).trans (add_le_add le_rfl ?_)
  have := totalVariation_pair_fst_le (z α i) (z γ i) hc.1 hac
  rwa [← pi_map_two (fun α => boxLaw (z α i)) hne, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this

theorem negligible_boxLaw_residue {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.Exp (cst Q)) (hQ : Q = 1 ∨ R.sz (fun i => Real.log (Q i)) < t) :
    R.IsNegligible₂ fun i => tv ((boxLaw (z i)).map fun x => x % (Q i : ℤ)) (resLaw (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, map_emod_one, totalVariation_self]
    exact negligible_zero₂
  refine (negligible_div_exp ?_).mono (fun _ => totalVariation_nonneg _ _) fun i => totalVariation_boxLaw_emod_le _ (h1 i)
  have h₁ := tendsto_log_J.add hE.tendsto_log.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, eventually_J_pos] with i hi hJ
  have hQ0 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right hJ, ← Real.log_mul hJ.ne' hQ0.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos hJ hQ0)).1 hi).le

theorem uniformResidues_shear {X Y : κ → IntVariableSeq} {W : τ → IntVariableSeq} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.Config (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.JointlyUniformResidues (Sum.elim (fun k => cst u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.sz (w β))) := by
  intro Q h1 hE hQ
  have h1' : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have hpair : ∀ k, R.IsNegligible₂ fun i => tv (((boxLaw (x i)).prod (boxLaw (y i))).map (φ i k))
      ((resLaw (Q (.inl k) i)).prod (resLaw (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.IsSize x := h.2.1 (.inl k)
    refine ((negligible_pair_error (a := fun _ => 1) hx hu).add ((negligible_boxLaw_residue ht (h1 (.inl k)) (hE _) (hQ _)).add
      (negligible_boxLaw_residue ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => totalVariation_nonneg _ _) ?_
    filter_upwards [hu] with i hu using totalVariation_pair_residues_le _ _ hu.1 (h1' _ _) (h1' _ _)
  have hW : ∀ β, R.IsNegligible₂ fun i => tv ((boxLaw (w β i)).map (ψ i β)) (resLaw (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.IsSize (w β) := h.2.1 (.inr (.inr β))
    negligible_boxLaw_residue hw.tendsto (h1 _) (hE _) (hQ (.inr (.inr β)))
  have hmap := h.negligible_map_config fun i v =>
    glue (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (hmap.add ((IsNegligible₂.sum hpair).add (IsNegligible₂.sum hW))).mono (fun _ => totalVariation_nonneg _ _) fun i => ?_
  have := fun s => resLaw_prob (h1' s i)
  have hglue := totalVariation_pairs_le_sum (fun s => boxLaw (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => resLaw (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at hglue
  refine (totalVariation_triangle _ _ _).trans (add_le_add (le_of_eq ?_) hglue)
  refine congrArg (fun F => tv (UniformNameMeasure.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl

end AbcFoundations.Heights.PairSizes
