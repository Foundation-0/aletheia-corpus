module

public import AbcConjecture.Foundations.Heights.Transfer.FiberBounds
import AbcConjecture.Foundations.Heights.NodeIncrement.IncrementAtZero

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AbcFoundations.Heights

open HCone
namespace Setup
variable {R : Regime} (S : Setup R)
theorem height_sub_le_depth_mul_busemann (hn : 0 < R.n) :
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (Z : σ → IntVariableSeq) z (α γ : σ) w (𝔭 : LimitPlaceIndex), α ≠ γ →
    R.Config Z z → (∀ᶠ i in (R.U : Filter ℕ), z γ i + 2 * Real.log (R.J i) ≤ z α i) → 𝔭.IsAdmissiblePlace R →
    Interlace (fun j => w (α, j)) (fun j => w (γ, j)) →
    (∃ zL, R.HasSize (𝔭.form (Z α) (Z γ)) zL) →
    ∀ ε > 0, ∃ x : S.X, dist x (S.K (Function.update Z α (𝔭.form (Z α) (Z γ))) w) ≤ ε ∧
      𝔭.depth R * (nrm (S.K Z w) ^ 2 - (mass R.n S.κ (fun j => w (α, j)) - mass R.n S.κ fun j => w (γ, j))) + S.D x
        - S.D (S.K Z w) - ε ≤ 𝔭.depth R * S.data.auxiliaryFunction₃ 𝔭 x (S.data.ν 𝔭 (S.K Z w)) := by
  intro σ _ _ Z z α γ w 𝔭 hne hZ hz h𝔭 hw hL ε hε
  have hz' : ∀ᶠ i in (R.U : Filter ℕ), z γ i + Real.log (R.J i) ≤ z α i := by
    filter_upwards [hz, Regime.tendsto_J.eventually_ge_atTop 1] with i hi hJ
    linarith [Real.log_nonneg hJ]
  set m := mass R.n S.κ (fun j => w (α, j)) - mass R.n S.κ fun j => w (γ, j)
  have nodes : ∀ c : ℝ, Tendsto (fun k : ℕ => c / (k + 1)) atTop (𝓝 0) := fun c =>
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have root : Tendsto (fun k : ℕ => √(2 * m / (k + 1))) atTop (𝓝 0) := by simpa using (nodes (2 * m)).sqrt
  obtain ⟨k, hk₁, hk₂⟩ := ((root.eventually_le_const (half_pos hε)).and
    ((nodes (𝔭.depth R * m)).eventually_le_const (half_pos hε))).exists
  have tail : Tendsto (fun a => dist (S.K Z w) (S.clip a (S.K Z w))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := S.K Z w)).dist (S.tendsto_clip_atTop (S.K Z w))
  have tail' := tail.const_mul (𝔭.depth R * (k + 3) * nrm (S.K Z w))
  rw [mul_zero] at tail'
  obtain ⟨a, ha₁, ha₂⟩ :=
    ((tail.eventually_le_const (half_pos hε)).and (tail'.eventually_le_const (half_pos hε))).exists
  obtain ⟨x, near, ineq⟩ := NodeGain.step (S := S) hn hne hZ hz' h𝔭 hw hL k a
  rw [mul_div_assoc] at hk₂
  exact ⟨x, by linarith, le_trans (by linarith) ineq⟩

private theorem exists_isIntegerLabel_of_three {x y z : S.A.M.F} (hx : ∃ ρ, HarderNarasimhan.IsIntegerLabel x ρ) (hy : ∃ ρ, HarderNarasimhan.IsIntegerLabel y ρ)
    (hz : ∃ ρ, HarderNarasimhan.IsIntegerLabel z ρ) (v : Fin 3) : ∃ ρ, HarderNarasimhan.IsIntegerLabel (![x, y, z] v) ρ := by
  fin_cases v
  exacts [hx, hy, hz]

private theorem Rep.lab {x : S.SetupConeUltralimit} {y} (h : S.Rep y x) (i : ℕ) : ∃ ρ, HarderNarasimhan.IsIntegerLabel (y i) ρ :=
  ⟨_, h.1.range.choose_spec.1 i⟩

variable {S} in
private theorem tri_lip {x y z u v w : S.SetupConeUltralimit} {x' y' z' u' v' w'} (hx : S.Rep x' x) (hy : S.Rep y' y)
    (hz : S.Rep z' z) (hu : S.Rep u' u) (hv : S.Rep v' v) (hw : S.Rep w' w) (i : ℕ) :
    HCone.nrm (S.tri (x' i) (y' i) (z' i)) / S.lam i - HCone.nrm (S.tri (u' i) (v' i) (w' i)) / S.lam i ≤
      dist (x' i) (u' i) / S.lam i + dist (y' i) (v' i) / S.lam i + dist (z' i) (w' i) / S.lam i ∧
    HCone.nrm (S.tri (x' i) (y' i) (z' i)) / S.lam i ≤
      HCone.nrm (x' i) / S.lam i + HCone.nrm (y' i) / S.lam i + HCone.nrm (z' i) / S.lam i := by
  have lip := hI_lip S.A.mass N3_injective (S.exists_isIntegerLabel_of_three (Rep.lab S hx i) (Rep.lab S hy i) (Rep.lab S hz i))
    (S.exists_isIntegerLabel_of_three (Rep.lab S hu i) (Rep.lab S hv i) (Rep.lab S hw i)) (s := (0, 1)) (by simp)
  simp only [Fin.sum_univ_three, Matrix.cons_val] at lip
  have tri := dist_triangle (S.tri (x' i) (y' i) (z' i)) (S.tri (u' i) (v' i) (w' i)) 0
  simp only [← sub_div, ← add_div]
  exact ⟨div_le_div_of_nonneg_right ((sub_le_iff_le_add.2 tri).trans lip.1) (Nat.cast_nonneg _),
    div_le_div_of_nonneg_right lip.2 (Nat.cast_nonneg _)⟩

variable {S} in
private theorem tendsto_tri {x y z : S.SetupConeUltralimit} {x' y' z'} (hx : S.Rep x' x) (hy : S.Rep y' y) (hz : S.Rep z' z) :
    Tendsto (fun i => HCone.nrm (S.tri (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ)
      (𝓝 (ulim R.U fun i => HCone.nrm (S.tri (x' i) (y' i) (z' i)) / S.lam i)) := by
  have sum := ((Rep.tendsto_nrm hx).1.add (Rep.tendsto_nrm hy).1).add (Rep.tendsto_nrm hz).1
  refine tendsto_ultralimit_of_bounded R.U (C := HCone.nrm x + HCone.nrm y + HCone.nrm z + 1)
    ((sum.eventually_le_const (lt_add_one _)).mono fun i hi => ?_)
  rw [abs_of_nonneg (div_nonneg (HCone.nrm_nonneg _) (Nat.cast_nonneg _))]
  exact (tri_lip hx hy hz hx hy hz i).2.trans hi

variable {S} in
private theorem ultralimit_norm_threeNode_lipschitz {x y z u v w : S.SetupConeUltralimit} {x' y' z' u' v' w'} (hx : S.Rep x' x) (hy : S.Rep y' y)
    (hz : S.Rep z' z) (hu : S.Rep u' u) (hv : S.Rep v' v) (hw : S.Rep w' w) :
    (ulim R.U fun i => HCone.nrm (S.tri (x' i) (y' i) (z' i)) / S.lam i) -
      (ulim R.U fun i => HCone.nrm (S.tri (u' i) (v' i) (w' i)) / S.lam i) ≤ dist x u + dist y v + dist z w :=
  le_of_tendsto_of_tendsto' ((tendsto_tri hx hy hz).sub (tendsto_tri hu hv hw))
    (((Rep.tendsto_dist hx hu).add (Rep.tendsto_dist hy hv)).add (Rep.tendsto_dist hz hw))
    fun i => (tri_lip hx hy hz hu hv hw i).1

theorem tendsto_norm_threeNode_div {x y z : S.X} {x' y' z'} (hx : S.Rep x' x.1) (hy : S.Rep y' y.1) (hz : S.Rep z' z.1) :
    Tendsto (fun i => HCone.nrm (S.tri (x' i) (y' i) (z' i)) / S.lam i) (R.U : Filter ℕ) (𝓝 (S.LimitTripleNorm x y z)) := by
  have le := ultralimit_norm_threeNode_lipschitz hx hy hz (S.rep_rep x) (S.rep_rep y) (S.rep_rep z)
  have ge := ultralimit_norm_threeNode_lipschitz (S.rep_rep x) (S.rep_rep y) (S.rep_rep z) hx hy hz
  simp only [dist_self, add_zero, sub_nonpos] at le ge
  rw [LimitTripleNorm, le_antisymm ge le]
  exact tendsto_tri hx hy hz
theorem lipschitz_SS_sub_le_sum_dist (x y z x' y' z' : S.X) : S.LimitTripleNorm x y z - S.LimitTripleNorm x' y' z' ≤ dist x x' + dist y y' + dist z z' :=
  ultralimit_norm_threeNode_lipschitz (S.rep_rep x) (S.rep_rep y) (S.rep_rep z) (S.rep_rep x') (S.rep_rep y') (S.rep_rep z')
end Setup

end AbcFoundations.Heights
