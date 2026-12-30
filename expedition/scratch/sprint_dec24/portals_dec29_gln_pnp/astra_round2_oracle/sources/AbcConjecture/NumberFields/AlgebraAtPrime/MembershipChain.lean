import AbcConjecture.NumberFields.AlgebraAtPrime.Statement

noncomputable section
namespace AbcNumberFields.A
open AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.UniformInequality

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : Pt p κ (O K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → O K fun _ : ι => n}

theorem chain_dLe_mono {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    weightedDegreeLE p (fun _ : ι => n) K ω a ≤ weightedDegreeLE p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact mem_dLe.2 fun x hx => (mem_dLe.1 hQ x hx).trans h

theorem chain_dLe_mul {ω : ι → ℝ} {a b : ℝ} :
    weightedDegreeLE p (fun _ : ι => n) K ω a * weightedDegreeLE p (fun _ : ι => n) K ω b ≤ weightedDegreeLE p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => dLe_mul hQ hR

theorem chain_mul_le_mul {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem chain_mem_null_succ {j : ℕ} {x : O K fun _ : ι => n} (h1 : x ∈ weightedDegreeLE p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weightedDegreeLE p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U j) *
      weightedDegreeLE p (fun _ : ι => n) K 1 k) :
    x ∈ AbcNumberFields.null p K n k rr τ γ U (j + 1) := by
  rw [AbcNumberFields.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem chain_null {d kk : ℕ} (F : ℕ → O K fun _ : ι => n) (hd : 1 ≤ d) (hk : 2 * kk ≤ k)
    (h0 : F 0 ∈ (AbcNumberFields.null p K n k rr τ γ U 1 ⊔ null₀ p K n k rr) * weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ null₀ p K n k rr ⊔
      Submodule.span K {F j}) * weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ))
    (hdeg : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ weightedDegreeLE p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ weightedDegreeLE p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ AbcNumberFields.null p K n k rr τ γ U (d + 1) := by
  have hkk : (kk : ℝ) ≤ k := by exact_mod_cast (by omega : kk ≤ k)
  have h2 : (kk : ℝ) + kk ≤ k := by exact_mod_cast (by omega : kk + kk ≤ k)
  have hD : weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ) ≤ weightedDegreeLE p (fun _ : ι => n) K 1 (k : ℝ) := chain_dLe_mono hkk
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ AbcNumberFields.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjd
      obtain ⟨hd1, hd2⟩ := hdeg (j + 1) (by omega) hjd
      refine chain_mem_null_succ hd1 hd2 fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : null₀ p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : AbcNumberFields.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U (j + 1)) *
            weightedDegreeLE p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (AbcNumberFields.null p K n k rr τ γ U 1 ⊔ null₀ p K n k rr) * weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ)
              ≤ (AbcNumberFields.null p K n k rr τ γ U 1 ⊔ null₀ p K n k rr) * weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ) *
                  weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ) := chain_mul_le_mul hs0 le_rfl
            _ = (AbcNumberFields.null p K n k rr τ γ U 1 ⊔ null₀ p K n k rr) * (weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ) *
                  weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := chain_mul_le_mul (sup_le hC hB) (chain_dLe_mul.trans (chain_dLe_mono h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact chain_mul_le_mul hs1 hD
      have hall : (Submodule.span K {U (j + 1) f} ⊔ null₀ p K n k rr ⊔ Submodule.span K {F j}) *
          weightedDegreeLE p (fun _ : ι => n) K 1 (kk : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ null₀ p K n k rr ⊔ AbcNumberFields.null p K n k rr τ γ U (j + 1)) *
            weightedDegreeLE p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (chain_mul_le_mul hA hD) (chain_mul_le_mul hB hD)) hF
      exact hall (hs j (by omega) f)
  exact key d hd le_rfl
end

theorem stageChain : StageChain := by
  intro p _ d r m k kk τ γ g F hd hk h0 hs hdeg
  exact chain_null (rr := relPointConj p (AbcFoundations.JetTheory.Kb p) d r m) (τ := fun x => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, bar p (depEmb d r m) (AbcFoundations.JetTheory.Kb p) (X (placeLetter r j, i))) ^ g j)
    F hd hk h0 (fun j hj _ => hs j hj) hdeg

end AbcNumberFields.A
