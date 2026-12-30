module

public import AbcConjecture.Foundations.JetTheory.Bands.MixedCells
import AbcConjecture.Foundations.JetTheory.Bands.Refinement.Curve

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M N : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
theorem dist_gradedFiber_refinement_le (hM : M.mass = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' : M.F}
    (h : Fil.Opp α α') (ϱ : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ j₀, ∀ j ≥ j₀, ∀ (e c : HarderNarasimhan.Cells M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ v ∈ T, Fil.Keeps e.z e.z' (z v)) → Fil.Keeps e.z e.z' α → Fil.Keeps e.z e.z' α' →
      IsMix e c (fun m => cell₃ p h j (τ m) ϱ) → ∃ j₁, ∀ j' ≥ j₁,
        dist ((hC p T z).curveFiltrationGradedFiber j' (0 : K) (cell₃ p h j' 0 ϱ))
          ((cell₃ p h j' 0 ϱ).degen.fil ((hC p T z).curveFiltrationGradedFiber j (0 : K) c)) ≤ ε := by
  obtain ⟨f, hf⟩ := ((Metric.tendsto_nhds.1 (tendsto_hC p T z)) (ε / 3) (by positivity)).exists
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (Refine.curve_refine hM h ϱ f (levData (Lev.frob K p) T z f).hn
    (inv_ne_zero ((Lev.frob K p).Q_pos f).ne') (show 0 < ε / 3 by positivity))
  refine ⟨j₀, fun j hj e c τ hτ hz h₁ h₂ hc => ?_⟩
  obtain ⟨j₁, hj₁⟩ := eventually_atTop.1 (hj₀ j hj e c τ hτ
    (fun u hu => Refine.mapEnd_levData T z f u fun v hv a => hu _ (hz v hv a)) h₁ h₂ hc)
  refine ⟨j₁, fun j' hj' => (dist_triangle4 _ _ _ _).trans ((add_le_add_three
    ((CurveFiltration.dist_gradedFiber_le ..).trans ((dist_comm ..).trans_le hf.le)) (hj₁ j' hj')
    (((Fil.mapVal_lip _ _ _).dist_le_mul _ _).trans ?_)).trans (add_thirds ε).le)⟩
  rw [NNReal.coe_one, one_mul]
  exact (CurveFiltration.dist_gradedFiber_le ..).trans hf.le
theorem one_fibre (hM : M.mass = 1) (T : Finset (OnePoint K)) (z : OnePoint K → M.F) {α α' β β' : M.F}
    (H : Comm₂ α α' β β') (hβ : Fil.Opp β' β) (hz : ∀ v ∈ T, Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') (z v)) {ε : ℝ}
    (hε : 0 < ε) (j₀ ϱ₀ : ℕ) : ∃ ϱ ≥ ϱ₀, ∃ j ≥ j₀, ∃ j' ≥ j₀, ∃ θ' ∈ Set.Ico (0 : ℝ) 1,
      dist ((hC p T z).curveFiltrationGradedFiber j' (0 : K) (cell₃ p H.opp₁ j' 0 ϱ))
        ((cell₃ p H.opp₁ j' 0 ϱ).degen.fil ((hC p T z).curveFiltrationGradedFiber j (0 : K) (cell₃ p hβ j θ' ϱ))) ≤ ε := by
  obtain ⟨kα, kα'⟩ := keeps_symm H.opp₂ H.opp₁ H.keeps.1 H.keeps.2
  obtain ⟨oppV, parV⟩ := opp_box H.opp₂ H.opp₁ (H.opp₂.keeps_iff_par.1 kα) (H.opp₂.keeps_iff_par.1 kα')
  have oppV : Fil.Opp (α ⊞₂ β) (α' ⊞₂ β') := oppV
  have keepsV {x} (h₁ : Fil.Keeps α α' x) (h₂ : Fil.Keeps β β' x) : Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') x :=
    oppV.keeps_iff_par.2 (parV x (H.opp₂.keeps_iff_par.1 h₂) (H.opp₁.keeps_iff_par.1 h₁))
  have fib (t) : Fil.Keeps (α ⊞₂ β) (α' ⊞₂ β') ((hC p T z).fib t) := hC_fib p T z t ▸ hInf_keeps p T z t oppV hz
  obtain ⟨ϱ₁, J, hJ, near⟩ := exists_near_mix hM H hβ (hC p T z) fib (0 : K) (half_pos hε)
  obtain ⟨j₁, refine⟩ := dist_gradedFiber_refinement_le (p := p) hM T z H.opp₁ (max ϱ₀ ϱ₁) (half_pos hε)
  obtain ⟨e, c, keeps, -, mix, sum⟩ := near (max ϱ₀ ϱ₁) (le_max_right _ _) (max j₀ j₁)
  have : Nonempty (Fin J) := ⟨⟨0, hJ⟩⟩
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le (g := fun _ => ε / 2) Finset.univ_nonempty
    (sum.trans_eq (by simp))
  obtain ⟨j₂, fine⟩ := refine (max j₀ j₁) (le_max_right _ _) e (c i) _
    (fun _ => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩) (fun v hv t => keeps _ (hz v hv t))
    (fun t => keeps _ (keepsV H.opp₁.keeps_left kα t)) (fun t => keeps _ (keepsV H.opp₁.keeps_right kα' t)) (mix i)
  have pos : (0 : ℝ) < J := Nat.cast_pos.2 hJ
  refine ⟨max ϱ₀ ϱ₁, le_max_left _ _, max j₀ j₁, le_max_left _ _, max j₀ j₂, le_max_left _ _, (i : ℕ) / J,
    ⟨by positivity, (div_lt_one pos).2 (Nat.cast_lt.2 i.2)⟩, ?_⟩
  have cut := (degen_lip (cell₃ p H.opp₁ (max j₀ j₂) 0 (max ϱ₀ ϱ₁)).degen).dist_le_mul_of_le hi
  rw [NNReal.coe_one, one_mul] at cut
  exact (dist_triangle _ _ _).trans ((add_le_add (fine _ (le_max_right _ _)) cut).trans_eq (add_halves ε))

end AbcFoundations.JetTheory
