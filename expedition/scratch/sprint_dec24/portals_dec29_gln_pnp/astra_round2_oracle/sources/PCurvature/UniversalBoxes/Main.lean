import PCurvature.UniversalBoxes.Existence
import PCurvature.UniversalBoxes.FixedSystem

noncomputable section
namespace PCurvatureTheory.Orbifold
open Filter Real Polynomial
open scoped PowerSeries
variable (O : Orbifold) {ι : Type} [Fintype ι] [DecidableEq ι]

def degree (ν : ℕ) : ℕ := (Body.exists_order O).choose * ν + 1

def universal (O : Orbifold) (ν w : ℕ) (L : ℝ) : Universal O.P :=
  ((Universal.exists_good O.zero O.pos (O.degree ν) w).choose_spec (L + 1)).choose

theorem good (ν w : ℕ) : ∃ C, ∀ L, (O.universal ν w L).Good O.e (O.degree ν) w (L + 1) C :=
  ⟨_, fun L => ((Universal.exists_good O.zero O.pos (O.degree ν) w).choose_spec (L + 1)).choose_spec⟩

theorem bound (ν w : ℕ) : ∃ C : ℝ, ∀ L, ∀ᶠ N : ℕ in atTop, ∀ b ∈ (O.universal ν w L).jets (w * N) N, ∀ γ n, ‖b γ n‖ ≤ exp (C * N) :=
  (O.good ν w).imp fun _ h L => (h L).bound

theorem lower (ν w : ℕ) (L : ℝ) {R : Type} [NormedCommRing R] [NormedAlgebra ℂ R] [FiniteDimensional ℂ R] [Algebra ℚ R] {S : Sys R ι}
    {M : Cochain O.P (Matrix ι ι R)} (hS : S.HasMonodromy M) (hM : IsRep O.e M) :
    ∃ (m : ℕ) (o : Fin m → R) (a c : Fin m → ι), ∀ᶠ N : ℕ in atTop, ∀ y ∈ O.solutions S (ν * N),
      ∃ b : Fin m → _, (∀ μ, b μ ∈ (O.universal ν w L).jets (w * N) N) ∧
        ∀ n : Fin (w * N), ‖PowerSeries.coeff n y - ∑ μ, o μ * (O.universal ν w L).value (b μ) M n (a μ) (c μ)‖ ≤ exp (-L * N) := by
  obtain ⟨κ, _, o, a, c, H⟩ := Body.lower ((O.good ν w).choose_spec L) O.zero hS hM
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, o ∘ e, a ∘ e, c ∘ e, H.mono fun N H y hy => ?_⟩
  obtain ⟨g, hg, i, j, rfl⟩ := (Body.exists_order O).choose_spec R ι S _ y hy
  obtain ⟨b, hb, near⟩ := H g (by rwa [mul_assoc]) i j
  exact ⟨b ∘ e, fun _ => hb _, fun n => by have := near n; rwa [← e.sum_comp] at this⟩

theorem upper (ν : ℕ) : ∃ ν' : ℕ, ∀ (w : ℕ) (L : ℝ) (ι : Type) [Fintype ι] [DecidableEq ι] (S : Sys ℂ ι) (M : Cochain O.P (Matrix ι ι ℂ)),
    S.Tame → S.HasMonodromy M → IsRep O.e M → ∀ᶠ N : ℕ in atTop, ∀ b ∈ (O.universal ν w L).jets (w * N) N, ∀ a c,
      ∃ y ∈ Submodule.span ℂ (O.solutions S (ν' * N)),
        ∀ n : Fin (w * N), ‖(O.universal ν w L).value b M n a c - PowerSeries.coeff n y‖ ≤ exp (-L * N) := by
  refine ⟨O.degree ν + 10 + 1, fun w L ι _ _ S M hS h hM => ?_⟩
  obtain ⟨δ, hδ, H⟩ := ((O.good ν w).choose_spec L).upper
  filter_upwards [H ι, Body.germs_subset_span O hS h, eventually_all.2 fun p : Chart O.P × Chart O.P × ι × ι =>
    Body.const_le_exp ‖M p.1 p.2.1 p.2.2.1 p.2.2.2‖ hδ] with N H span le b hb a c
  obtain ⟨y, hy, near⟩ := H M hM (fun i j a c => le (i, j, a, c)) b hb c
  exact ⟨y a, add_one_mul _ N ▸ span _ y hy a, fun n => (near a n).trans (by gcongr; linarith)⟩

theorem gain (ν D : ℕ) (ι σ τ : Type) [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype τ]
    (h : Fintype.card τ ≤ 2 * Fintype.card σ) (G : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ w : ℕ in atTop, ∀ᶠ L : ℝ in atTop, ∃ δ > 0, ∀ᶠ N : ℕ in atTop, ∀ M : Cochain O.P (Matrix ι ι (MvPolynomial τ ℂ)), IsRep O.e M →
      (∀ i j a c, (M i j a c).totalDegree ≤ D ∧ ∀ m, ‖(M i j a c).coeff m‖ ≤ exp (δ * N)) →
      ∃ E : Submodule ℂ ((σ → Fin (w * N)) → ℂ), Module.finrank ℂ E ≤ ε * (w * N) ^ Fintype.card σ ∧
        ∀ t : τ → ℂ, ‖t‖ ≤ 1 → ∀ b : σ → _, (∀ s, b s ∈ (O.universal ν w L).jets (w * N) N) → ∀ a c : σ → ι, ∃ z ∈ E, ∀ k,
          ‖∏ s, (O.universal ν w L).value (b s) (fun i j => (M i j).map (MvPolynomial.eval t)) (k s) (a s) (c s) - z k‖ ≤ exp (-G * (w * N)) :=
  (Body.gain O.zero O.pos (O.degree ν) D ι σ τ h G hε).mono fun w H =>
    ((tendsto_atTop_add_const_right _ 1 tendsto_id).eventually H).mono fun L H => H _ _ ((O.good ν w).choose_spec L)

end PCurvatureTheory.Orbifold
