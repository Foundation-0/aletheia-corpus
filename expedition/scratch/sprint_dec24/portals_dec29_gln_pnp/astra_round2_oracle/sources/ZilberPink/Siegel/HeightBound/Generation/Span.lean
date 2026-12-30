import ZilberPink.Siegel.HeightBound.GeometricStatements
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace SiegelZilberPink.SiegelHeightBound
open Matrix Complex Filter Topology Metric
open SiegelZilberPink.AxSchanuelOnArc (NN SymmetricCoordinateSpace sym upperTriangleCoords HS actV SiegelComplexStructureOfCoords spR AdR Fib Tot actF IsCov UpperHalfPlaneSet₃ kap Normal)
open MvPolynomial (eval)
variable {g : ℕ}

theorem entryBound_mul₂ {l m n R : Type} [Fintype m] [NormedRing R] {P Q : ℝ} {A : Matrix l m R} {B : Matrix m n R}
    (hA : Bd P A) (hB : Bd Q B) : Bd (Fintype.card m * (P * Q)) (A * B) := fun i j => by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (P * Q) fun k _ => ?_).trans_eq ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul (hA i k) (hB k j) (norm_nonneg _) ((norm_nonneg _).trans (hA i k)))
  · rw [nsmul_eq_mul, Finset.card_univ]

theorem entryBound_mono {m n R : Type} [Norm R] {P Q : ℝ} {A : Matrix m n R} (hA : Bd P A) (h : P ≤ Q) : Bd Q A :=
  fun i j => (hA i j).trans h

theorem entryBound_adjointTensor {B : ℝ} {γ : Sp g} (h : Bd B γ.1) (h' : Bd B (γ⁻¹).1) : Bd (B ^ 2) (AdjointTensor γ) := fun i j => by
  rw [sq]
  exact (norm_mul_le _ _).trans (mul_le_mul (h _ _) (h' _ _) (norm_nonneg _) ((norm_nonneg _).trans (h i.1 j.1)))

theorem exists_succ_le_of_monotone_submodule {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (U : ℕ → Submodule ℝ V)
    (h : ∀ k, U k ≤ U (k + 1)) : ∃ k ≤ Module.finrank ℝ V, U (k + 1) ≤ U k := by
  by_contra hn
  have : ∀ k ≤ Module.finrank ℝ V + 1, k ≤ Module.finrank ℝ (U k) := fun k hk => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (Submodule.finrank_lt_finrank_of_lt
        (lt_of_le_not_ge (h k) fun h' => hn ⟨k, by omega, h'⟩)))
  have h1 := this _ le_rfl
  have h2 := Submodule.finrank_le (U (Module.finrank ℝ V + 1))
  omega

theorem spn : WordSpanOfParts := by
  intro ten g
  obtain ⟨hmul, hone, -⟩ := ten g
  set N := Fintype.card (SymplecticIndex g × SymplecticIndex g) with hN
  refine ⟨Module.finrank ℝ (MatrixTensorSquare₂ g ℝ) + 2 * (N + 2), fun G _ σ σ' A y B hB hy hA => ⟨?_, ?_⟩⟩
  · have hB1 : 1 ≤ B := by linarith
    have hNB : (N : ℝ) ≤ B ^ N :=
      (by exact_mod_cast Nat.lt_two_pow_self.le : (N : ℝ) ≤ 2 ^ N).trans (pow_le_pow_left₀ zero_le_two hB N)
    have h1 : Bd 1 (1 : MatrixTensorSquare₂ g ℤ) := fun i j => by
      rw [one_apply]
      split_ifs <;> simp
    have word : ∀ τ : G →* Sp g, (∀ a ∈ A, Bd B (τ a).1 ∧ Bd B (τ a)⁻¹.1) → ∀ k γ, Word A k γ →
        Bd (B ^ ((N + 2) * k)) (AdjointTensor (τ γ)) ∧ Bd (B ^ ((N + 2) * k)) (AdjointTensor (τ γ)⁻¹) := by
      rintro τ hτ k _ ⟨L, hL, hLA, rfl⟩
      suffices h : Bd (B ^ ((N + 2) * L.length)) (AdjointTensor (τ L.prod)) ∧ Bd (B ^ ((N + 2) * L.length)) (AdjointTensor (τ L.prod)⁻¹) by
        have := pow_le_pow_right₀ hB1 (Nat.mul_le_mul_left (N + 2) hL)
        exact ⟨entryBound_mono h.1 this, entryBound_mono h.2 this⟩
      clear hL
      induction L with
      | nil => simpa [hone] using h1
      | cons δ L ih =>
        obtain ⟨h2, h3⟩ := ih fun x hx => hLA x (List.mem_cons_of_mem _ hx)
        obtain ⟨h4, h5⟩ := hτ δ (hLA δ List.mem_cons_self)
        have h6 : N * (B ^ 2 * B ^ ((N + 2) * L.length)) ≤ B ^ ((N + 2) * (L.length + 1)) :=
          (mul_le_mul_of_nonneg_right hNB (by positivity)).trans_eq (by ring)
        rw [List.prod_cons, map_mul, _root_.mul_inv_rev, hmul, hmul, List.length_cons]
        exact ⟨entryBound_mono (entryBound_mul₂ (entryBound_adjointTensor h4 h5) h2) h6,
          entryBound_mono (entryBound_mul₂ h3 (entryBound_adjointTensor h5 (by rwa [inv_inv]))) (by rwa [mul_comm _ (B ^ 2)])⟩
    intro k γ hγ
    obtain ⟨h2, h3⟩ := word σ (fun a ha => ⟨(hA a ha).1, (hA a ha).2.1⟩) k γ hγ
    obtain ⟨-, h4⟩ := word σ' (fun a ha => (hA a ha).2.2) k γ hγ
    rw [← pow_mul]
    have h5 : B ^ ((N + 2) * k) ≤ B ^ ((Module.finrank ℝ (MatrixTensorSquare₂ g ℝ) + 2 * (N + 2)) * (k + 1)) :=
      pow_le_pow_right₀ hB1 (Nat.mul_le_mul (by omega) (by omega))
    refine ⟨entryBound_mono (entryBound_mul₂ (entryBound_mul₂ h2 hy) h4) ?_, entryBound_mono h2 h5, entryBound_mono h3 h5⟩
    calc (N : ℝ) * (N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k))
        ≤ B ^ N * (B ^ N * (B ^ ((N + 2) * k) * B) * B ^ ((N + 2) * k)) := by gcongr
      _ = B ^ (2 * (N + 2) * k + 2 * N + 1) := by ring
      _ ≤ _ := pow_le_pow_right₀ hB1 (by nlinarith [Nat.zero_le (Module.finrank ℝ (MatrixTensorSquare₂ g ℝ) * (k + 1))])
  set o : G → MatrixTensorSquare₂ g ℤ := fun γ => AdjointTensor (σ γ) * y * AdjointTensor (σ' γ)⁻¹ with ho
  have tmul : ∀ a b : MatrixTensorSquare₂ g ℤ, tR (a * b) = tR a * tR b := fun a b => Matrix.map_mul (f := Int.castRingHom ℝ)
  let U : ℕ → Submodule ℝ (MatrixTensorSquare₂ g ℝ) := fun k => Submodule.span ℝ (Set.range fun γ : {γ // Word A k γ} => tR (o γ))
  have wm : ∀ k m γ, k ≤ m → Word A k γ → Word A m γ := fun k m γ h ⟨L, h1, h2⟩ => ⟨L, h1.trans h, h2⟩
  obtain ⟨k, hk, hU⟩ := exists_succ_le_of_monotone_submodule U fun k => Submodule.span_mono (by
    rintro _ ⟨γ, rfl⟩
    exact ⟨⟨γ.1, wm _ _ _ (Nat.le_succ k) γ.2⟩, rfl⟩)
  have hstep : ∀ a γ, tR (o (a * γ)) = tR (AdjointTensor (σ a)) * tR (o γ) * tR (AdjointTensor (σ' a)⁻¹) := fun a γ => by
    simp only [ho, map_mul, _root_.mul_inv_rev, hmul, tmul, Matrix.mul_assoc]
  have hall : ∀ γ ∈ Submonoid.closure A, tR (o γ) ∈ U k := fun γ hγ => by
    induction hγ using Submonoid.closure_induction_left with
    | one => exact Submodule.subset_span ⟨⟨1, [], Nat.zero_le _, by simp, rfl⟩, rfl⟩
    | mul_left a ha γ _ ih =>
      rw [hstep]
      refine Submodule.span_le (p := (U k).comap ((LinearMap.mulRight ℝ (tR (AdjointTensor (σ' a)⁻¹))).comp
        (LinearMap.mulLeft ℝ (tR (AdjointTensor (σ a)))))) |>.2 ?_ ih
      rintro _ ⟨⟨_, L, h1, h2, rfl⟩, rfl⟩
      refine hU (Submodule.subset_span ⟨⟨a * L.prod, a :: L, by simpa using h1, ?_, List.prod_cons⟩, hstep _ _⟩)
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      exacts [ha, h2 x hx]
  obtain ⟨κ, a, -, hsp, hli⟩ := exists_linearIndependent' ℝ fun γ : {γ // Word A k γ} => tR (o γ)
  have : Finite κ := hli.finite
  have : Fintype κ := Fintype.ofFinite κ
  have hc := hli.fintype_card_le_finrank
  let e := (Fintype.equivFin κ).symm
  refine ⟨_, fun i => (a (e i)).1, by omega, fun i => wm _ _ _ (by omega) (a (e i)).2, hli.comp e e.injective,
    fun γ hγ => ?_⟩
  refine Submodule.span_mono ?_ (hsp.symm.le (hall γ hγ))
  rintro _ ⟨i, rfl⟩
  obtain ⟨i, rfl⟩ := e.surjective i
  exact ⟨_, ⟨i, rfl⟩, rfl⟩

end SiegelZilberPink.SiegelHeightBound
