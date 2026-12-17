/- Reading edition
Shows maps given by fibrewise bijective actions are balanced and preserve nondegeneracy,
and that saturation of families preserves comparison bounds up to additive errors 20o +
100/t.
-/

module

public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.A.ActionComparisonCalculus
public import P.Zeta.S.SaturatedLiftAdditivity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {w : ZeroEstimates.Setup2}

namespace TransferCertificate

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {k : ℕ}

namespace SaturationCompatibility

theorem balanced_of_bijective_act {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) :
    isBalancedMap fun p : Γ × Δ => act p.1 p.2 := by
  classical
  intro c
  have e : {p : Γ × Δ // act p.1 p.2 = c} ≃ Δ :=
    { toFun := fun p => p.1.2
      invFun := fun d => ⟨(((hb d).2 c).choose, d), ((hb d).2 c).choose_spec⟩
      left_inv := by
        rintro ⟨⟨a, d⟩, h⟩
        have : ((hb d).2 c).choose = a := (hb d).1 (((hb d).2 c).choose_spec.trans h.symm)
        simp [this]
      right_inv := fun d => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_prod]
  ring

theorem nondegenerate_pair_of_bijective_action3 {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : SampleDomain → Γ}
    {X : SampleDomain → Δ} (hAIdentity : Uniform2 fun o => (A o, X o)) : Uniform2 fun o => (act (A o) (X o), X o) := by
  have hbij : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    refine ⟨fun p p' hpp => ?_, fun q => ?_⟩
    · simp only [Prod.mk.injEq] at hpp
      obtain ⟨h1, h2⟩ := hpp
      obtain ⟨a, d⟩ := p
      obtain ⟨a', d'⟩ := p'
      simp only at h1 h2
      subst h2
      rw [(hb d).1 h1]
    · obtain ⟨a, ha⟩ := (hb q.2).2 q.1
      exact ⟨(a, q.2), by simp [ha]⟩
  exact nondegenerate_comp_balanced (uniform_fibers_equiv (Equiv.ofBijective _ hbij)) _ hAIdentity

end SaturationCompatibility

theorem saturated_le_of_le {act : Γ → Δ → Γ} {ν : Fin k → ℤ} (hν : Function.Injective ν) {pt : ℤ × ℤ}
    (hCoeffBound15 : admissiblePoint ν pt) (hk : 0 < k) {t : ℝ≥0} (ht : 0 < t) {R R' : ℕ} {ξ : Fin k → StructuralData w Γ} {y : Fin k → StructuralData w Δ}
    {δ o : ℝ} (h : ∀ v, Le act (ξ v) (y v) δ) (hξ : ∀ v, HasUniformBoundedApproximation (ξ v) (R / t) o) (hy : ∀ v, HasUniformBoundedApproximation (y v) (R' / t) o) :
    Le act (averagedStructuralData hν pt t R ξ) (averagedStructuralData hν pt t R' y) (δ + 20 * o + 100 / t) := by
  classical
  refine ⟨(h ⟨0, hk⟩).1, ?_⟩
  intro A X hAIdentity
  have hb := (h ⟨0, hk⟩).1
  have hBConsequence := SaturationCompatibility.balanced_of_bijective_act hb
  have hBWithAX := SaturationCompatibility.nondegenerate_pair_of_bijective_action3 hb hAIdentity
  have hA : Uniform2 A := nondegenerate_comp_balanced fst_isBalanced _ hAIdentity
  have ho : 0 ≤ o := by
    obtain ⟨u, -, hu⟩ := hξ ⟨0, hk⟩ A hA
    exact dist_nonneg.trans hu
  set pairedSum : Fin k → StructuralData w (Γ × Δ) := fun v =>
    add (comap2 Prod.fst fst_isBalanced (ξ v)) (comap2 Prod.snd snd_isBalanced (y v)) with hzs
  set zs' : Fin k → StructuralData w (Γ × Δ) := fun v =>
    add (comap2 (fun p : Γ × Δ => act p.1 p.2) hBConsequence (ξ v)) (comap2 Prod.snd snd_isBalanced (y v)) with hAddComap
  have hN : ∀ v, ControlledApprox (pairedSum v) (zs' v) δ := fun v W hW => (h v).2 _ _ hW
  have hC := ControlledApprox.averagedStructuralData hν hCoeffBound15 hk ht (R + R') hN (pair2 A X) hAIdentity
  have heq : (averagedStructuralData hν pt t (R + R') zs').Y (pair2 A X) =
      (averagedStructuralData hν pt t (R + R') pairedSum).Y (pair2 (fun o => act (A o) (X o)) X) := rfl
  have h1 := SaturatedLiftAdditivity.dist_box_saturated_lift_le hν hCoeffBound15 hk ht hξ hy (B := A) (X := X) hAIdentity
  have h2 := SaturatedLiftAdditivity.dist_box_saturated_lift_le hν hCoeffBound15 hk ht hξ hy (B := fun o => act (A o) (X o)) (X := X) hBWithAX
  rw [heq] at hC
  have hInvTNonneg : (0 : ℝ) ≤ 1 / (t : ℝ) := by positivity
  calc _ ≤ dist ((averagedStructuralData hν pt t R ξ).Y A ⊞₂ (averagedStructuralData hν pt t R' y).Y X)
          ((averagedStructuralData hν pt t (R + R') pairedSum).Y (pair2 A X)) +
        dist ((averagedStructuralData hν pt t (R + R') pairedSum).Y (pair2 A X))
          ((averagedStructuralData hν pt t (R + R') pairedSum).Y (pair2 (fun o => act (A o) (X o)) X)) +
        dist ((averagedStructuralData hν pt t (R + R') pairedSum).Y (pair2 (fun o => act (A o) (X o)) X))
          ((averagedStructuralData hν pt t R ξ).Y (fun o => act (A o) (X o)) ⊞₂ (averagedStructuralData hν pt t R' y).Y X) :=
        dist_triangle4 _ _ _ _
    _ ≤ (4 * o + 44 / t) + (δ + 2 / t) + (4 * o + 44 / t) := by
        rw [dist_comm] at h2
        gcongr
    _ ≤ δ + 20 * o + 100 / t := by
        have e1 : (44 : ℝ) / t = 44 * (1 / t) := by ring
        have e2 : (2 : ℝ) / t = 2 * (1 / t) := by ring
        have hHundredDivTEq : (100 : ℝ) / t = 100 * (1 / t) := by ring
        rw [e1, e2, hHundredDivTEq]
        nlinarith

end TransferCertificate

end ZetaTheory
