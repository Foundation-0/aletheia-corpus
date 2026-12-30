module

public import AbcConjecture.Foundations.WittJets.LiouvillePoints.CongruentVariables.NearbyPoints

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.FreshCopies
open Regime LimData AlmostIsometry

variable {R : Regime} (W : LimData R) {σ : Type} [Fintype σ]

theorem nrm_K_ordWt_sq_le {Z : σ → IntVariableSeq} (h : Fam R Z) (o : σ → Fin R.n) {t : σ → ℝ≥0} {b : ℝ}
    (ht : ∀ α, (t α : ℝ) ≤ b) : nrm (W.K Z (ordWt o t)) ^ 2 ≤ Fintype.card σ * (b ^ 2 * W.z2) := by
  rw [BoxCone.nrm_sq, W.inner_cone_cone h, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun α _ => ?_
  have block : ∑ j : Fin R.n, ∑ j' : Fin R.n, (ordWt o t (α, j) : ℝ) * ordWt o t (α, j') *
      ((min (j : ℕ) j' + 1) * W.κ) = t α ^ 2 * ((((o α : ℕ) + 1 : ℕ) : ℝ) * W.κ) := by
    simp [ordWt, sing, apply_ite NNReal.toReal, sq]
  have hκ := W.κ_pos.le
  have hb : 0 ≤ b := (t α).coe_nonneg.trans (ht α)
  rw [block, z2]
  gcongr
  exacts [ht α, (o α).2]

variable [DecidableEq σ] {𝔖 : Set (ℕ → ℝ)} {P : ℕ → ℕ} {z : σ → ℕ → ℝ} {A C : σ → IntVariableSeq}

theorem hybrid_step (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) (hg : W.Good 𝔖 P) (hz : ∀ α, Tower R 𝔖 (z α))
    (o : σ → Fin R.n) (k : σ → ℕ) (h : R.Config A z) {α : σ} {X : IntVariableSeq} (h' : R.Config (Function.update A α X) z)
    (hc : R.Congr (fun i => P i ^ k α) (A α) X) {δ N : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : (32 * R.n * k α + 64 * R.n ^ 2) * W.z2 ≤ δ ^ 2) (hN : nrm (W.K A (ordWt o fun α => k α)) ≤ N) :
    dist (W.ν (.fin P) (W.K A (ordWt o fun α => k α)))
      (W.ν (.fin P) (W.K (Function.update A α X) (ordWt o fun α => k α))) ^ 2 ≤ 8 * δ * N + 4 * δ ^ 2 := by
  have hX : R.HasSize X (z α) := by simpa only [Function.update_self] using h'.hasSize α
  have h8 := (congr_dist_sq W (o α) hP hg (hz α) (h.hasSize α) hX (k α) hc).trans hδ
  refine (W.dist_ν_update (o := o α) (admissible_of_mem_window hP) hg.1 (fun β => tower_mem (hz β)) α h h' _ (fun _ => rfl)
    (le_of_sq_le_sq h8 hδ0)).trans ?_
  gcongr

theorem dist_le_of_steps {𝔭 : LimitPlaceIndex} (a : σ × Fin R.n → ℝ≥0) {e : ℝ}
    (step : ∀ (s : Finset σ) (α : σ), α ∉ s →
      dist (W.ν 𝔭 (W.K (s.piecewise C A) a)) (W.ν 𝔭 (W.K ((insert α s).piecewise C A) a)) ≤ e) :
    dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K C a)) ≤ Fintype.card σ * e := by
  have chain : ∀ s : Finset σ, dist (W.ν 𝔭 (W.K A a)) (W.ν 𝔭 (W.K (s.piecewise C A) a)) ≤ s.card * e := fun s => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert α s hα ih =>
      rw [Finset.card_insert_of_notMem hα, Nat.cast_succ, add_one_mul]
      exact (dist_triangle _ _ _).trans (add_le_add ih (step s α hα))
  simpa only [Finset.piecewise_univ, Finset.card_univ] using chain Finset.univ

theorem dist_hybrid_le (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.win i) (hg : W.Good 𝔖 P)
    (hz : ∀ α, Tower R 𝔖 (z α)) (o : σ → Fin R.n) (k : σ → ℕ) (h : ∀ s : Finset σ, R.Config (s.piecewise C A) z)
    (hc : ∀ α, R.Congr (fun i => P i ^ k α) (A α) (C α)) {b δ e : ℝ} (hk : ∀ α, (k α : ℝ) ≤ b) (hδ0 : 0 ≤ δ)
    (hδ : (32 * R.n * b + 64 * R.n ^ 2) * W.z2 ≤ δ ^ 2) (he0 : 0 ≤ e)
    (he : 8 * δ * √(Fintype.card σ * (b ^ 2 * W.z2)) + 4 * δ ^ 2 ≤ e ^ 2) :
    dist (W.ν (.fin P) (W.K A (ordWt o fun α => k α))) (W.ν (.fin P) (W.K C (ordWt o fun α => k α))) ≤
      Fintype.card σ * e := by
  refine dist_le_of_steps W _ fun s α hα => le_of_sq_le_sq (le_trans ?_ he) he0
  have h' := h (insert α s)
  rw [Finset.piecewise_insert] at h' ⊢
  refine hybrid_step W hP hg hz o k (h s) h' ?_ hδ0 (le_trans ?_ hδ)
    (Real.le_sqrt_of_sq_le (nrm_K_ordWt_sq_le W (.of_config (h s)) o hk))
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hα]
    exact hc α
  · have := z2_nonneg W
    gcongr
    exact hk α

theorem eventually_small_steps (c c' : ℝ) {M η : ℝ} (hM : 0 ≤ M) (hη : 0 < η) :
    ∀ᶠ r : ℕ in atTop, ∃ δ, 0 ≤ δ ∧ c * r + c' ≤ δ ^ 2 ∧ 8 * δ * (M * r) + 4 * δ ^ 2 ≤ (η * r) ^ 2 := by
  set θ := min 1 (η ^ 2 / (8 * M + 4)) with hθ
  have θ0 : 0 < θ := by positivity
  have θ1 : θ ≤ 1 := min_le_left _ _
  have θη : θ * (8 * M + 4) ≤ η ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 : ℝ),
    tendsto_natCast_atTop_atTop.eventually_ge_atTop ((|c| + |c'|) / θ ^ 2)] with r h1 hr
  rw [div_le_iff₀ (by positivity)] at hr
  refine ⟨θ * r, by positivity, ?_, ?_⟩
  · have hc' : c' ≤ |c'| * r := (le_abs_self c').trans (le_mul_of_one_le_right (abs_nonneg _) h1)
    calc c * r + c' ≤ |c| * r + |c'| * r := add_le_add (by gcongr; exact le_abs_self c) hc'
      _ = (|c| + |c'|) * r := by ring
      _ ≤ r * θ ^ 2 * r := by gcongr
      _ = (θ * r) ^ 2 := by ring
  · calc 8 * (θ * r) * (M * r) + 4 * (θ * r) ^ 2 = θ * (8 * M + 4 * θ) * r ^ 2 := by ring
      _ ≤ θ * (8 * M + 4 * 1) * r ^ 2 := by gcongr
      _ ≤ η ^ 2 * r ^ 2 := by rw [mul_one]; gcongr
      _ = (η * r) ^ 2 := by ring

end AbcFoundations.Heights.FreshCopies
