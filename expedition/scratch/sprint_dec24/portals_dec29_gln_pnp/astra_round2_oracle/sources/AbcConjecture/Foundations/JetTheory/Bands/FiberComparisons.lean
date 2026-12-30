module

public import AbcConjecture.Foundations.JetTheory.Bands.FiniteLevelFibers
public import AbcConjecture.Foundations.JetTheory.Bands.Refinement
public import AbcConjecture.Foundations.JetTheory.Bands.Plane
import AbcConjecture.Foundations.JetTheory.Bands.FiberCuts.Cuts
import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.CommonCut
import AbcConjecture.Foundations.JetTheory.Bands.FlatFamily.SmallFrames

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
open Member FinFib FlatFamily FiberCuts
variable [IsAlgClosed K]
theorem exists_fib_cut (hM : M.mass = 1) {ι : Type} [Fintype ι] (𝒢 : ι → Member a)
    (h : ∀ i k, Compat (𝒢 i) (𝒢 k)) (i₀ : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : Fib (𝒢 i₀) ε) (Ψ : Fib (𝒢 i₀).dual ε), Φ.Stable ε ∧ (∀ i, Φ.KeptBy (𝒢 i) ε) ∧
      ip Ψ.sig Ψ.bl - ε ≤ ip Φ.sig (a.fil (finitarySwap p 0 1) Ψ.bl) := by
  set X := 𝒢 i₀
  have hc : ∀ i, Compat X (𝒢 i) := h i₀
  obtain ⟨η, hη, cuts⟩ := exists_cuts hM hc h hε Finset.univ hε
  obtain ⟨j₁, ϱ₁, fibre⟩ := exists_finFib hM X hη
  obtain ⟨j₂, ϱ₂, fibre'⟩ := exists_finFib hM X.dual hε
  set B := nrm X.dual.lineStar + ε + (p + 1) / 2 * nrm (X.dual.f 0)
  have hB : 0 < B := add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos (nrm_nonneg _) hε)
    (mul_nonneg (by positivity) (nrm_nonneg _))
  obtain ⟨ϱ, hϱ, j, hj, j', hj', θ', hθ', near⟩ := one_fibre (p := p) hM (allRationalNodes p K) (onRat p X.leg) (comm₂ X)
    (opp_at X 1).symm (forall_mem_rationalNodes fun s => by rw [onRat_rat]; exact (X.compatible_self.V_keeps_leg s).1)
    (div_pos hε hB) (max j₁ j₂) (max ϱ₁ ϱ₂)
  obtain ⟨Φ₀, H₀, pos, -, stable⟩ := fibre j' (le_of_max_le_left hj') ϱ (le_of_max_le_left hϱ) 0 ⟨le_rfl, one_pos⟩
  obtain ⟨Ψ, HΨ, pos', -, -⟩ := fibre' j (le_of_max_le_right hj) ϱ (le_of_max_le_right hϱ) θ' hθ'
  rw [← cAll_eq, ← finiteLevelFiber_box_eq_gradedFiber hM, ← finiteLevelFiber_dual_box_eq_gradedFiber hM, ← H₀, ← HΨ, ← Fib.sig, ← Fib.sig] at near
  obtain ⟨Φ, D, cut, small⟩ := cuts Φ₀
  refine ⟨Φ, Ψ, stable_mono (cut.stable 0 stable) hε.le, fun i n hn => ?_, ?_⟩
  · have V := (cut.defect_le fun k => keepsAt_V (h i k)).trans (defect_V pos (hc i))
    have two := (cut.defect_le fun k => keepsAt_zero (h i k) 2).trans (defect_two pos (hc i))
    have zero := small i (Finset.mem_univ i)
    interval_cases n
    · exact zero
    · linarith [defect_one_le (𝒢 i) Φ.H₀]
    · exact two.trans hε.le
  · set u := a.fil (finitarySwap p 0 1) Ψ.bl
    have kept : ∀ i, (𝒢 i).KeepsAt 0 u := fun i => keepsAt_swap_dual_planeBarycenter pos' (hc i)
    have rise := inner_le_inner_cut _ (cells_keeps (p := p) X.opp j' 0 ϱ (kept i₀)) (a.fil (finitarySwap p 0 1) Ψ.sig)
    have lip := product_sub_product_le u ((cell₃ p X.opp j' 0 ϱ).degen.fil (a.fil (finitarySwap p 0 1) Ψ.sig)) Φ₀.sig
    have err : nrm u * dist ((cell₃ p X.opp j' 0 ϱ).degen.fil (a.fil (finitarySwap p 0 1) Ψ.sig)) Φ₀.sig ≤ ε := by
      rw [dist_comm, act_nrm]
      exact (mul_le_mul (norm_planeBarycenter_le Ψ) near dist_nonneg hB.le).trans_eq (mul_div_cancel₀ ε hB.ne')
    rw [coneInner_comm u, coneInner_comm u] at lip
    rw [cut.sig hc (defect_V pos X.compatible_self), ← inner_act_act a (finitarySwap p 0 1)]
    linarith [cut.inner_le_inner_fil_of_keepsAt kept Φ₀.sig]
theorem exists_fib_offset (hM : M.mass = 1) (d : EDegen a b) {X : Member a} {X' : Member b} (hX : d.Carries X X')
    (z : N.F) (hz : Fil.Keeps X'.V X'.V' z) {ε : ℝ} (hε : 0 < ε) :
    ∃ (Φ : Fib X ε) (Ψ : Fib X.dual ε), (∀ Z, Φ.Pos ε Z) ∧ (∀ Y, Φ.Var ε Y) ∧ (∀ Z, Ψ.Pos ε Z) ∧
      (∀ Y, Ψ.Var ε Y) ∧ ip (d.fil (a.fil (finitarySwap p 0 1) Ψ.sig)) z - ε ≤ ip (d.fil Φ.sig) z := by
  obtain ⟨hV, hV'⟩ := carries_V hX
  obtain ⟨ϱ₀, offsets⟩ := exists_offsets hM (comm₂ X) (opp_at X 1).symm (cAll X.leg) (V_keeps_fib X) (0 : K)
    d.toDegen (hV ▸ hV' ▸ X'.opp_V :) z (hV ▸ hV' ▸ hz :) hε
  obtain ⟨j₁, ϱ₁, fibre⟩ := exists_finFib hM X hε
  obtain ⟨j₂, ϱ₂, fibre'⟩ := exists_finFib hM X.dual hε
  obtain ⟨θ, hθ, θ', hθ', le⟩ := offsets (max ϱ₀ (max ϱ₁ ϱ₂)) (le_max_left _ _) (max j₁ j₂)
  obtain ⟨Φ, HΦ, pos, var, -⟩ := fibre _ (le_max_left j₁ j₂) _ (le_max_of_le_right (le_max_left ϱ₁ ϱ₂)) θ hθ
  obtain ⟨Ψ, HΨ, pos', var', -⟩ := fibre' _ (le_max_right j₁ j₂) _ (le_max_of_le_right (le_max_right ϱ₁ ϱ₂)) θ' hθ'
  rw [← finiteLevelFiber_box_eq_gradedFiber hM, ← finiteLevelFiber_dual_box_eq_gradedFiber hM, ← HΦ, ← HΨ] at le
  exact ⟨Φ, Ψ, fun Z => pos_mono (pos Z) hε.le, var, fun Z => pos_mono (pos' Z) hε.le, var', le⟩

end AbcFoundations.JetTheory
