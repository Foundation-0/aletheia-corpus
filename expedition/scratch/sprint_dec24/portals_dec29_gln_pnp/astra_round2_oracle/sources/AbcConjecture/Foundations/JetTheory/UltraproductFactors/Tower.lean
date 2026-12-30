module

public import AbcConjecture.Foundations.JetTheory.UltraproductFactors.SquareIntegrableDifferences
public import AbcConjecture.Foundations.HadamardValuedLattices.GradedAlongFiltration

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.UltraFactors
open HCone Hadamard
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K}

section Factor
variable {d : FiniteLengthSystem.Degen M N} {V : M.F} {V' : N.F} (h : FiniteLengthSystem.IsGrAlong d V V')
include h

theorem law_low (x : M.F) : (d.fil x ⊞₂ V').law = diffLaw x V := by
  have pair : Fil.law2 (d.fil x) (d.fil V) = Fil.law2 x V := Fil.law2_mapVal_of_inner _ _ _ (h.ip_eq x).le
  have back : d.fil V ⊞₂ (d.fil x ⊞₂ V') = d.fil x := by
    rw [box_comm]; exact h.opp.symm.box_cancel (h.keeps x).symm
  have sum := Fil.law2_box (d.fil V) (d.fil x ⊞₂ V')
  rw [back] at sum
  rw [diffLaw, ← pair, Fil.jointLaw_swap, sum, ← Fil.map_snd_jointLaw (d.fil V), Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext q
  simp

theorem dist_low (x y : M.F) : dist (d.fil x ⊞₂ V') (d.fil y ⊞₂ V') = dRay V x y := by
  rw [h.opp.symm.dist_box (h.keeps x).symm (h.keeps y).symm, dRay_eq h]

theorem low_box (u : M.F) : d.fil (u ⊞₂ V) ⊞₂ V' = d.fil u := by
  rw [d.fil_box (h.ip_eq u), h.opp.box_cancel (h.keeps u)]

theorem dist_clip_sq_le_integral_diffLaw (x : M.F) (A : ℝ) :
    dist (d.fil x ⊞₂ V') ((d.fil x ⊞₂ V').clip A.toNNReal) ^ 2 ≤ ∫ t, (max (|t| - A) 0) ^ 2 ∂diffLaw x V := by
  rw [Fil.dist_clip_sq, law_low h]
  refine integral_mono (integrable_tail (memLp_diffLaw x V) _) (integrable_tail (memLp_diffLaw x V) _) fun t => ?_
  exact pow_le_pow_left₀ (le_max_right _ _) (max_le_max_right _ (by linarith [Real.le_coe_toNNReal A])) 2
end Factor

theorem exists_act_germ {I : Type} {𝒰 : Ultrafilter I} {P : I → FiniteLengthSystem.{0} K} (U : FiniteLengthSystem.IsUltra 𝒰 P N)
    {Γ : Type} [Group Γ] (H : I → Subgroup Γ) (hH : ∀ g, ∀ᶠ i in (𝒰 : Filter I), g ∈ H i)
    (b : ∀ i, FiniteLengthSystem.Act (H i) (P i)) : ∃ (B : FiniteLengthSystem.Act Γ N) (π : Γ → ∀ i, H i),
      (∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g) ∧
      ∀ g ι [Fintype ι] S, (B.hom g).app ι (U.cls S) = U.cls fun i => ((b i).hom (π g i)).app ι (S i) := by
  classical
  obtain ⟨B, hB⟩ := U.exists_act b
  let π : Γ → ∀ i, H i := fun g i => if h : g ∈ H i then ⟨g, h⟩ else 1
  have hπ : ∀ g, ∀ᶠ i in (𝒰 : Filter I), (π g i : Γ) = g := fun g => (hH g).mono fun i hi => by simp [π, hi]
  have germ : ∀ {σ τ : ∀ i, H i}, (∀ᶠ i in (𝒰 : Filter I), σ i = τ i) →
      ∀ ι [Fintype ι] S, (B.hom σ).app ι S = (B.hom τ).app ι S := fun e ι _ S => by
    obtain ⟨S, rfl⟩ := U.cls_surjective S
    rw [hB, hB]
    exact U.cls_congr (e.mono fun i hi => by rw [hi])
  refine ⟨⟨⟨fun g => B.hom (π g), fun ι _ S => ?_, fun g g' ι _ S => ?_⟩, fun g => B.lg (π g)⟩, π, hπ,
    fun g => hB (π g)⟩
  · exact (germ ((hπ 1).mono fun i hi => Subtype.ext hi) ι S).trans (B.one ι S)
  · refine (germ ?_ ι S).trans (B.mul (π g) (π g') ι S)
    filter_upwards [hπ g, hπ g', hπ (g * g')] with i h₁ h₂ h₃
    exact Subtype.ext (by rw [h₃, Pi.mul_apply, Subgroup.coe_mul, h₁, h₂])

end AbcFoundations.JetTheory.UltraFactors
