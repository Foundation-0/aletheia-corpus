import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

private theorem eq_of_near (lim : NearLimit) {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (JetTheory.Kb p)} {x y : M.F}
    (C : ℝ) (h : ∀ ε > 0, Near x y (C * ε)) : x = y := by
  have hp : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  refine (lim p M fun _ => x).2.1 x y ⟨0, .of_forall fun D => Near.refl x (by simp)⟩ ⟨C, .of_forall fun D => ?_⟩
  have e := h (1 / (p : ℝ) ^ D) (by positivity)
  rwa [mul_one_div] at e

private theorem near_smul {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (JetTheory.Kb p)} {x y : M.F} {c : ℝ} (t : ℝ≥0) (h : Near x y c) : Near (t • x) (t • y) (t * c) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [HCone.zero_smul, HCone.zero_smul]
    exact Near.refl _ (by simp)
  have tpos : (0 : ℝ) < t := by positivity
  refine ⟨fun a => ?_, fun a => ?_⟩ <;> rw [Fil.smul_step ht, Fil.smul_step ht]
  · convert h.1 (a / t) using 2
    field_simp
  · convert h.2 (a / t) using 2
    field_simp

private theorem isFrame_one {p : ℕ} [Fact p.Prime] {σ : Type} [Fintype σ] [DecidableEq σ] :
    IsFrame (1 : Matrix σ σ (Witt p)) := by
  have e : (fun α l => ((1 : Matrix σ σ (Witt p)) α l).coeff 0) = fun α => Pi.basisFun (JetTheory.Kb p) σ α := by
    ext α l
    simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    split_ifs <;> simp
  unfold IsFrame
  rw [e]
  exact (Pi.basisFun _ _).linearIndependent

theorem addSmulOf : AddSmulOf := by
  intro lim p _ _ W n ζ ξ κ _ _ ex rule tr
  obtain ⟨κ₁, l, z⟩ := ex.zeta
  classical
  refine ⟨fun {A σ} _ _ _ Z w a b hZ hw => ?_, fun {A σ} _ _ _ Z w t a hZ hw => ?_⟩
  · obtain ⟨E, hE, near⟩ := tr (I := Fin 3) (τ := fun _ => σ) Z w (fun _ => 1) ![a, b, a + b] hZ hw
      fun _ => isFrame_one
    refine eq_of_near lim 3 fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := near ε hε
    have n0 := hN 0
    have n1 := hN 1
    have n2 := hN 2
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, rule.base E _ hE, z.add E a b hE] at n0 n1 n2
    rw [homFiltration, FiniteLengthSystem.mapFiltration_box] at n2
    have := n2.symm.trans (n0.box n1)
    exact this.mono (by linarith)
  · obtain ⟨E, hE, near⟩ := tr (I := Fin 2) (τ := fun _ => σ) Z w (fun _ => 1) ![a, t • a] hZ hw
      fun _ => isFrame_one
    refine eq_of_near lim (1 + t) fun ε hε => ?_
    obtain ⟨Φ, Ψ, hΦ, hΨ, -, hN⟩ := near ε hε
    have n0 := hN 0
    have n1 := hN 1
    simp only [Matrix.one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, rule.base E _ hE,
      z.smul E t a hE] at n0 n1
    rw [homFiltration, FiniteLengthSystem.mapFiltration_smul₂] at n1
    have := n1.symm.trans (near_smul t n0)
    exact this.mono (by nlinarith)

end AbcNumberFields.DegreeFree.Continued.Frames
