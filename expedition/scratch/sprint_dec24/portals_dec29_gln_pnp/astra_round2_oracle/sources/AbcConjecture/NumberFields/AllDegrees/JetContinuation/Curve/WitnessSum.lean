import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.WitnessSumStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.WitnessConstant

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

namespace WitnessBoxAt

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem planeMass_add {n : ℕ} (κ : ℝ) {σ B : Type} [Fintype B] (top bot : B → σ) (a b : σ × Fin n → ℝ≥0) :
    planeMass κ top bot (a + b) = planeMass κ top bot a + planeMass κ top bot b := by
  unfold planeMass
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun β _ => ?_
  simp only [Heights.mass, Pi.add_apply, NNReal.coe_add, add_mul, Finset.sum_add_distrib]
  ring

theorem inner_continuedPoint_add_right {W : JetTheory.ResData p} {n : ℕ} {ξ : CombOver W n} {κ : ℝ} {ζ : Comb W n}
    (hR : IsFrameRule ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ]
    {Z : A → NameSampleSpace → ZMod (p ^ n)} {w : Matrix σ A (Witt p)} (hZ : Unif (fun ω α => Z α ω)) (hw : IsFrame w)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) :
    ip (ξ Z w a) (ξ Z w (b₁ + b₂)) = ip (ξ Z w a) (ξ Z w b₁) + ip (ξ Z w a) (ξ Z w b₂) := by
  rw [hR.gram Z w a _ hZ hw, hR.gram Z w a _ hZ hw, hR.gram Z w a _ hZ hw, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Pi.add_apply, NNReal.coe_add]
  ring

theorem inner_witness_eq_sum_gram {W : JetTheory.ResData p} {n : ℕ} {ξ : CombOver W n} {κ : ℝ} {ζ : Comb W n}
    (hR : IsFrameRule ζ ξ κ) {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    {Z : A → NameSampleSpace → ZMod (p ^ n)} {w : Matrix σ A (Witt p)} {top bot : B → σ} {k : ℕ} {N : Fin k → ℤ} {s : Witt p}
    {a b₁ b₂ : σ × Fin n → ℝ≥0} {c₁ c₂ : HarderNarasimhan.CurveFiltration (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) W.M}
    (hZ : Unif (fun ω α => Z α ω)) (hw : IsFrame w) (hinj : Function.Injective (Sum.elim top bot))
    (h₁ : IsWitness ξ κ Z w top bot N s a b₁ c₁) (h₂ : IsWitness ξ κ Z w top bot N s a b₂ c₂) :
    ip c₁ c₂ = ∑ x, ∑ y, (b₁ x : ℝ) * Heights.gram σ n κ x y * b₂ y := by
  have hlim := (HarderNarasimhan.CurveFiltration.tendsto_inner_fiber_cofinite c₁ c₂).comp
    (OnePoint.coe_injective (X := JetTheory.Kb p)).tendsto_cofinite
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
  filter_upwards [h₁.generic, h₂.generic] with t e₁ e₂
  simp only [Function.comp_apply, e₁, e₂]
  exact (hR.gram _ _ _ _ hZ (WitnessConst.isFrame_shearRows hinj _ hw)).symm

end WitnessBoxAt

theorem witnessBoxAt : WitnessBoxAt := by
  intro p _ _ W n ξ κ ζ hR A σ B _ _ _ _ _ Z w top bot k N s a b₁ b₂ c₁ c₂ hZ hw hinj hN h₁ h₂
  have hfr : ∀ x, IsFrame (shearRows top bot x w) := fun x => WitnessConst.isFrame_shearRows hinj x hw
  have hip := WitnessBoxAt.inner_witness_eq_sum_gram hR hZ hw hinj h₁ h₂
  have hbox : ∀ t x, c₁.fib t = ξ Z (shearRows top bot x w) b₁ → c₂.fib t = ξ Z (shearRows top bot x w) b₂ →
      (c₁ ⊞₂ c₂).fib t = ξ Z (shearRows top bot x w) (b₁ + b₂) := by
    intro t x e₁ e₂
    rw [HarderNarasimhan.CurveFiltration.fib_box c₁ c₂ t (le_of_eq (by rw [e₁, e₂, hip, hR.gram _ _ _ _ hZ (hfr x)])), e₁, e₂,
      hR.add _ _ _ _ hZ (hfr x)]
  refine ⟨h₁.fin.box h₂.fin, hbox _ _ h₁.fib h₂.fib, ?_, ?_⟩
  · filter_upwards [h₁.generic, h₂.generic] with t e₁ e₂ using hbox _ _ e₁ e₂
  · have hpt : Function.Injective fun v => ptK (N v : ZMod p) := fun u v h =>
      hN (RingHom.injective _ (OnePoint.coe_injective h))
    have hD : ∀ c : HarderNarasimhan.CurveFiltration (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) W.M,
        HarderNarasimhan.CurveFiltration.Deg (Finset.univ.map ⟨_, hpt⟩)
          (Function.extend (fun v => ptK (N v : ZMod p))
            (fun v => ξ Z (shearRows top bot (N v : Witt p) w) a) fun _ => 0) c =
        ∑ v, c.con (ptK (N v : ZMod p)) (ξ Z (shearRows top bot (N v : Witt p) w) a) - c.dg := by
      intro c
      rw [HarderNarasimhan.CurveFiltration.Deg, Finset.sum_map]
      refine congrArg (· - c.dg) (Finset.sum_congr rfl fun v _ => ?_)
      exact congrArg (fun y => HarderNarasimhan.CurveFiltration.con _ y c) (hpt.extend_apply _ (fun _ => 0) v)
    have hsup := HarderNarasimhan.CurveFiltration.Deg_box (Finset.univ.map ⟨_, hpt⟩)
      (Function.extend (fun v => ptK (N v : ZMod p))
        (fun v => ξ Z (shearRows top bot (N v : Witt p) w) a) fun _ => 0) h₁.fin h₂.fin
    rw [hD, hD, hD] at hsup
    have e₁ := h₁.deg
    have e₂ := h₂.deg
    rw [WitnessBoxAt.planeMass_add, Finset.sum_congr rfl fun v _ => WitnessBoxAt.inner_continuedPoint_add_right hR hZ (hfr _) a b₁ b₂,
      Finset.sum_add_distrib]
    linarith

end AbcNumberFields.DegreeFree.Continued.Curve
