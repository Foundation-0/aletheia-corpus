module

public import AbcConjecture.Foundations.HarderNarasimhan.LatticeOfCurves
import AbcConjecture.Foundations.HarderNarasimhan.CurveLattice.LatticeOperations
import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}

namespace Cv
theorem exists_sSup (S : Set (Cv Λ M)) : ∃ b, IsLUB S b := CurveLattice.exists_isLUB S
instance : SupSet (Cv Λ M) := ⟨fun S => (exists_sSup S).choose⟩
instance instCompleteLattice : CompleteLattice (Cv Λ M) := completeLatticeOfSup _ fun S => (exists_sSup S).choose_spec
theorem rk_modular (x y : Cv Λ M) : rk (x ⊔ y) + rk (x ⊓ y) = rk x + rk y :=
  CurveLattice.rk_modular isLUB_pair isGLB_pair
set_option linter.unusedSectionVars false in
theorem rk_strict : StrictMono (rk : Cv Λ M → ℝ) := CurveLattice.rk_strict
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem rk_up (a : ℕ → Cv Λ M) (h : Monotone a) (hb : BddAbove (Set.range fun n => rk (a n))) :
    ∃ b, (∀ n, a n ≤ b) ∧ Tendsto (fun n => rk (a n)) atTop (𝓝 (rk b)) := CurveLattice.rk_up a h
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem rk_down (a : ℕ → Cv Λ M) (h : Antitone a) (hb : BddBelow (Set.range fun n => rk (a n))) :
    ∃ b, (∀ n, b ≤ a n) ∧ Tendsto (fun n => rk (a n)) atTop (𝓝 (rk b)) := CurveLattice.rk_down a h
private theorem bot_ev' (s : OnePoint K) : (⊥ : Cv Λ M).1 s = ⊥ :=
  le_bot_iff.1 ((bot_le : (⊥ : Cv Λ M) ≤ ⟨_, CurveLattice.isCurvePoint_const ⊥⟩) s)
theorem rk_bot : rk (⊥ : Cv Λ M) = 0 := by rw [rk, bot_ev', FiniteLengthSystem.length_bot₂]
instance : RkLat (Cv Λ M) where
  val := rk
  modular := rk_modular
  strict := rk_strict
  up := rk_up
  down := rk_down
  val_bot := rk_bot

theorem val_ev (s : OnePoint K) (x : Cv Λ M) : val (x.1 s) = val x := CurveLattice.val_ev x s
theorem top_ev (s : OnePoint K) : (⊤ : Cv Λ M).1 s = ⊤ :=
  top_le_iff.1 (le_top (α := Cv Λ M) (a := ⟨_, CurveLattice.isCurvePoint_const ⊤⟩) s)
theorem bot_ev (s : OnePoint K) : (⊥ : Cv Λ M).1 s = ⊥ := bot_ev' s
theorem mass_eq : mass (Cv Λ M) = M.mass := congrArg FiniteLengthSystem.lg (top_ev OnePoint.infty)
def ev (s : OnePoint K) : Cv Λ M →o M.Sub Unit := ⟨fun x => x.1 s, fun _ _ h => h s⟩
theorem tendsto_inf (x y : Cv Λ M) : Tendsto (fun s => val (x.1 s ⊓ y.1 s)) cofinite (𝓝 (val (x ⊓ y))) :=
  CurveLattice.tendsto_val_of_d1 (CurveLattice.tendsto_of_isGLB isGLB_pair)
theorem d1_le_iff (x y : Cv Λ M) (ε : ℝ) : ValLat.d1 x y ≤ ε ↔ ∀ s, ValLat.d1 (x.1 s) (y.1 s) ≤ ε := by
  refine ⟨fun h s => (ValLat.d1_map_le (ev s).monotone (val_ev s) x y).trans h, fun h => ?_⟩
  simp only [ValLat.d1_eq_add_sub, val_ev] at h ⊢
  exact le_of_tendsto' (((tendsto_inf x y).const_mul 2).const_sub (val x + val y)) h
theorem val_gen (f : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) : val (gen Λ f 𝔟 h) = 𝔟.rk := CurveLattice.val_at 𝔟 f _
theorem gen_inf (f : ℕ) {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) :
    gen Λ f (𝔟.inf 𝔟') (h.inf h') = gen Λ f 𝔟 h ⊓ gen Λ f 𝔟' h' :=
  IsGLB.unique (CurveLattice.isGLB_of_tendsto (x := gen Λ f 𝔟 h) (y := gen Λ f 𝔟' h') (CurveLattice.tendsto_at_inf h h' f)) isGLB_pair
theorem gen_join (f : ℕ) {𝔟 𝔟' : Subbundle₂ M} (h : 𝔟.FinDeg) (h' : 𝔟'.FinDeg) :
    gen Λ f (𝔟.join 𝔟') (h.join h') = gen Λ f 𝔟 h ⊔ gen Λ f 𝔟' h' :=
  IsLUB.unique (CurveLattice.isLUB_of_tendsto (x := gen Λ f 𝔟 h) (y := gen Λ f 𝔟' h') (CurveLattice.tendsto_at_join h h' f)) isLUB_pair
set_option linter.unusedSectionVars false in
theorem gen_pull (f : ℕ) {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) :
    gen Λ (f + 1) (𝔟.pull Λ) ((𝔟.pull_rank_degree Λ).2.1.2 h) = gen Λ f 𝔟 h := Subtype.ext (CurveLattice.at_pull 𝔟 f)
set_option linter.unusedSectionVars false in
theorem isCurvePoint_const_fun (S : M.Sub Unit) : IsCurvePoint Λ fun _ => S := CurveLattice.isCurvePoint_const S
def cst (Λ : Lev K) (S : M.Sub Unit) : Cv Λ M := ⟨_, isCurvePoint_const_fun S⟩
theorem cst_inf (S T : M.Sub Unit) : cst Λ (S ⊓ T) = cst Λ S ⊓ cst Λ T :=
  (CurveLattice.isGLB_of_tendsto (by simp [cst, ValLat.d1_self])).unique isGLB_pair
theorem cst_sup (S T : M.Sub Unit) : cst Λ (S ⊔ T) = cst Λ S ⊔ cst Λ T :=
  (CurveLattice.isLUB_of_tendsto (by simp [cst, ValLat.d1_self])).unique isLUB_pair
theorem cst_top : cst Λ (⊤ : M.Sub Unit) = ⊤ := ext fun s => (top_ev s).symm
theorem cst_bot : cst Λ (⊥ : M.Sub Unit) = ⊥ := ext fun s => (bot_ev s).symm
def cstHom (Λ : Lev K) (M : FiniteLengthSystem.{0} K) : BoundedLatticeHom (M.Sub Unit) (Cv Λ M) where
  toFun := cst Λ
  map_sup' := cst_sup
  map_inf' := cst_inf
  map_top' := cst_top
  map_bot' := cst_bot

theorem le_of_tendsto_rel {x y : Cv Λ M} (h : Tendsto (fun s => ValLat.rel (x.1 s) (y.1 s)) cofinite (𝓝 0)) :
    x ≤ y := CurveLattice.le_of_tendsto_rel h fun _ => le_rfl
theorem exists_generic {g : OnePoint K → M.Sub Unit}
    (h : ∀ ε > 0, ∃ c : Cv Λ M, ∀ᶠ s in cofinite, ValLat.d1 (c.1 s) (g s) ≤ ε) :
    ∃ c : Cv Λ M, Tendsto (fun s => ValLat.d1 (c.1 s) (g s)) cofinite (𝓝 0) := CurveLattice.exists_generic h
theorem exists_gen_pair (x y : Cv Λ M) {ε : ℝ} (hε : 0 < ε) : ∃ f 𝔞 𝔟 ha hb,
    ValLat.d1 x (gen Λ f 𝔞 ha) ≤ ε ∧ ValLat.d1 y (gen Λ f 𝔟 hb) ≤ ε := by
  obtain ⟨f, 𝔞, 𝔟, ha, hb⟩ := CurveLattice.exists_near_pair x y hε
  exact ⟨f, 𝔞, 𝔟, ha.1, hb.1, (d1_le_iff ..).2 ha.2, (d1_le_iff ..).2 hb.2⟩

end Cv
end HarderNarasimhan
end AbcFoundations
