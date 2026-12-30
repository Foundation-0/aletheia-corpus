module

public import AbcConjecture.Foundations.HarderNarasimhan.LatticeCompleteness
import AbcConjecture.Foundations.HarderNarasimhan.CurveDegree.Contact

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace Cv
theorem exists_con (s : OnePoint K) (z : M.F) : ∃ c : Cv Λ M → ℝ,
    (∀ f 𝔟 h, c (gen Λ f 𝔟 h) = 𝔟.conAt Λ f s z) ∧ ∀ x y, c x - c y ≤ nrm z * √(ValLat.d1 x y) := CurveDegree.exists_isCon s z
def con (s : OnePoint K) (z : M.F) : Cv Λ M → ℝ := (exists_con s z).choose
theorem con_gen (s : OnePoint K) (z : M.F) (f : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) :
    con s z (gen Λ f 𝔟 h) = 𝔟.conAt Λ f s z := (exists_con s z).choose_spec.1 f 𝔟 h
theorem con_sub_le (s : OnePoint K) (z : M.F) (x y : Cv Λ M) :
    con s z x - con s z y ≤ nrm z * √(ValLat.d1 x y) := (exists_con s z).choose_spec.2 x y
private theorem isCon (s : OnePoint K) (z : M.F) : CurveDegree.IsCon s z (con (Λ := Λ) s z) := (exists_con s z).choose_spec
theorem degree_gen_le_div (f : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) : dg (gen Λ f 𝔟 h) ≤ ENNReal.ofReal (𝔟.dg / Λ.Q f) :=
  CurveDegree.degree_gen_le f 𝔟 h
theorem degree_const₃ (S : M.Sub Unit) : dg (cst Λ S) = 0 := by
  simpa [CurveDegree.cst_eq_gen, (Subbundle₂.const_finDeg S).2] using degree_gen_le_div (Λ := Λ) 0 _ (Subbundle₂.const_finDeg S).1
theorem curveDegree_le_of_tendsto (x : ℕ → Cv Λ M) (y : Cv Λ M) (c : ℝ≥0∞) (h : Tendsto (fun i => ValLat.d1 (x i) y) atTop (𝓝 0))
    (hc : ∀ i, dg (x i) ≤ c) : dg y ≤ c := CurveDegree.degreeEnvelope_le_of_tendsto x y c h hc
theorem exists_near (x : Cv Λ M) (h : dg x ≠ ∞) {ε : ℝ} (hε : 0 < ε) (f₀ : ℕ) :
    ∃ f ≥ f₀, ∃ 𝔟, Near Λ x.1 f 𝔟 ε ∧ 𝔟.dg / Λ.Q f ≤ (dg x).toReal + ε := by
  obtain ⟨f, hf, 𝔟, hb, near, deg⟩ := ((eventually_ge_atTop f₀).and (CurveDegree.exists_near x h hε)).exists
  exact ⟨f, hf, 𝔟, (CurveDegree.near_iff hb).2 near, deg⟩
theorem degree_sup_add_degree_inf_le (x y : Cv Λ M) : dg (x ⊔ y) + dg (x ⊓ y) ≤ dg x + dg y := CurveDegree.degree_submodular x y
theorem drop (x y : Cv (Lev.one K) M) (T : Finset (OnePoint K)) :
    dg (x ⊔ y) + dg (x ⊓ y) + ∑ s ∈ T, ENNReal.ofReal (val (x.1 s ⊓ y.1 s) - val (x ⊓ y)) ≤ dg x + dg y :=
  CurveDegree.drop x y T
theorem con_cst (s : OnePoint K) (z : M.F) (S : M.Sub Unit) : con s z (cst Λ S) = ip (Fil.ind S) z := (isCon s z).cst S
theorem con_zero (s : OnePoint K) (x : Cv Λ M) : con s (0 : M.F) x = 0 := (isCon s 0).zero x
theorem con_addConst (s : OnePoint K) (z : M.F) (a : ℝ) (x : Cv Λ M) :
    con s (z.addConst a) x = con s z x + a * val x := (isCon s z).addConst (isCon s _) x
theorem con_incr_mono (s : OnePoint K) {x y : Cv Λ M} (h : y ≤ x) {z z' : M.F} (hz : ∀ a, z.step a ≤ z'.step a) :
    con s z x - con s z y ≤ con s z' x - con s z' y := (isCon s z).incr_mono (isCon s z') h hz
theorem con_width (s : OnePoint K) {z : M.F} {a : ℝ} (h₀ : z.step a = ⊤) (h₁ : ∀ b > a + 1, z.step b = ⊥)
    (x : Cv (Lev.one K) M) : con s z x = ip (Fil.ind (x.1 s)) z := (isCon s z).width h₀ h₁ x

end Cv
end HarderNarasimhan
end AbcFoundations
