/- Reading edition
Uses successive bounded decompositions and two weight estimates at each stage to place the
final polynomial in the null submodule at level d + 1.
-/

import P.Arithmetic.I.InterpolatedProductMembershipStatements

noncomputable section
namespace ArithmeticCore.A
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.HeightElimination

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {ι κ φ : Type} {n k : ℕ}
  {rr : CoordinateFamily p κ (CoordPolynomial K fun _ : ι => n)} {τ : ι → ℝ} {γ : ℕ → ℝ} {U : ℕ → φ → CoordPolynomial K fun _ : ι => n}

theorem weight_at_most_mono10 {ω : ι → ℝ} {a b : ℝ} (h : a ≤ b) :
    weightAtMost p (fun _ : ι => n) K ω a ≤ weightAtMost p (fun _ : ι => n) K ω b := by
  intro Q hQ
  exact mem_weightAtMost_iff.2 fun x hx => (mem_weightAtMost_iff.1 hQ x hx).trans h

theorem weight_at_most_mul_le2 {ω : ι → ℝ} {a b : ℝ} :
    weightAtMost p (fun _ : ι => n) K ω a * weightAtMost p (fun _ : ι => n) K ω b ≤ weightAtMost p (fun _ : ι => n) K ω (a + b) :=
  Submodule.mul_le.2 fun _ hQ _ hR => mul_mem_weightAtMost hQ hR

theorem submodule_mul_mono2 {A : Type} [CommRing A] [Algebra K A] {M N P Q : Submodule K A} (h₁ : M ≤ P) (h₂ : N ≤ Q) :
    M * N ≤ P * Q :=
  Submodule.mul_le.2 fun _ ha _ hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)

theorem mem_null_succ_of_weight_bounds {j : ℕ} {x : CoordPolynomial K fun _ : ι => n} (h1 : x ∈ weightAtMost p (fun _ : ι => n) K 1 k)
    (h2 : x ∈ weightAtMost p (fun _ : ι => n) K τ (γ j))
    (h3 : ∀ f, x ∈ (Submodule.span K {U j f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U j) *
      weightAtMost p (fun _ : ι => n) K 1 k) :
    x ∈ ArithmeticCore.null p K n k rr τ γ U (j + 1) := by
  rw [ArithmeticCore.null]
  exact Submodule.mem_sup_right (Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨h1, h2⟩, (Submodule.mem_iInf _).2 h3⟩)

theorem mem_null_of_iterated_decompositions {d levelStepCount : ℕ} (F : ℕ → CoordPolynomial K fun _ : ι =>
    n) (hd : 1 ≤ d) (hk : 2 * levelStepCount ≤ k)
    (h0 : F 0 ∈ (ArithmeticCore.null p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) * weightAtMost p (fun _ : ι =>
        n) K 1 (levelStepCount : ℝ))
    (hs : ∀ j < d, ∀ f, F (j + 1) ∈ (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔
      Submodule.span K {F j}) * weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ))
    (hIndexWeightEq : ∀ j, 1 ≤ j → j ≤ d →
      F j ∈ weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) ∧ F j ∈ weightAtMost p (fun _ : ι => n) K τ (γ j)) :
    F d ∈ ArithmeticCore.null p K n k rr τ γ U (d + 1) := by
  have hStepCountLeK : (levelStepCount : ℝ) ≤ k := by exact_mod_cast (by omega : levelStepCount ≤ k)
  have h2 : (levelStepCount : ℝ) + levelStepCount ≤ k := by exact_mod_cast (by omega : levelStepCount + levelStepCount ≤ k)
  have hD : weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ) ≤ weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) :=
      weight_at_most_mono10 hStepCountLeK
  have key : ∀ j, 1 ≤ j → j ≤ d → F j ∈ ArithmeticCore.null p K n k rr τ γ U (j + 1) := by
    intro j
    induction j with
    | zero => intro h; omega
    | succ j ih =>
      intro _ hjBound
      obtain ⟨hdPos, hdBound⟩ := hIndexWeightEq (j + 1) (by omega) hjBound
      refine mem_null_succ_of_weight_bounds hdPos hdBound fun f => ?_
      have hA : Submodule.span K {U (j + 1) f} ≤
          Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1) :=
        le_sup_left.trans le_sup_left
      have hB : relationSpace p K n k rr ≤
          Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1) :=
        le_sup_right.trans le_sup_left
      have hC : ArithmeticCore.null p K n k rr τ γ U (j + 1) ≤
          Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1) :=
        le_sup_right
      have hF : Submodule.span K {F j} * weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1)) *
            weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) := by
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hs0 : Submodule.span K {F 0} ≤
              (ArithmeticCore.null p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) * weightAtMost p (fun _ : ι =>
                  n) K 1 (levelStepCount : ℝ) :=
            (Submodule.span_singleton_le_iff_mem _ _).2 h0
          calc Submodule.span K {F 0} * weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ)
              ≤ (ArithmeticCore.null p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) * weightAtMost p (fun _ : ι =>
                  n) K 1 (levelStepCount : ℝ) *
                  weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ) := submodule_mul_mono2 hs0 le_rfl
            _ = (ArithmeticCore.null p K n k rr τ γ U 1 ⊔ relationSpace p K n k rr) * (weightAtMost p (fun _ : ι =>
                n) K 1 (levelStepCount : ℝ) *
                  weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ)) := mul_assoc _ _ _
            _ ≤ _ := submodule_mul_mono2 (sup_le hC hB) (weight_at_most_mul_le2.trans (weight_at_most_mono10 h2))
        · have hs1 : Submodule.span K {F j} ≤
              Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1) :=
            ((Submodule.span_singleton_le_iff_mem _ _).2 (ih hj (by omega))).trans hC
          exact submodule_mul_mono2 hs1 hD
      have hSubmoduleProduct : (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ Submodule.span K {F j}) *
          weightAtMost p (fun _ : ι => n) K 1 (levelStepCount : ℝ) ≤
          (Submodule.span K {U (j + 1) f} ⊔ relationSpace p K n k rr ⊔ ArithmeticCore.null p K n k rr τ γ U (j + 1)) *
            weightAtMost p (fun _ : ι => n) K 1 (k : ℝ) := by
        rw [Submodule.sup_mul, Submodule.sup_mul]
        exact sup_le (sup_le (submodule_mul_mono2 hA hD) (submodule_mul_mono2 hB hD)) hF
      exact hSubmoduleProduct (hs j (by omega) f)
  exact key d hd le_rfl
end

theorem iterated_null_membership : iteratedNullMembership := by
  intro p _ d r m k levelStepCount τ γ g F hd hk h0 hs hIndexWeightEq
  exact mem_null_of_iterated_decompositions (rr := copiedWittRelations p
      (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) d r m) (τ := fun x => τ x.1) (γ := γ)
    (U := fun j (_ : Unit) => (∏ i, wittFrobeniusSubstitution p (copiedAuxVarDepth d r m)
        (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p) (X (energyThenC r j, i))) ^ g j)
    F hd hk h0 (fun j hj _ => hs j hj) hIndexWeightEq

end ArithmeticCore.A
