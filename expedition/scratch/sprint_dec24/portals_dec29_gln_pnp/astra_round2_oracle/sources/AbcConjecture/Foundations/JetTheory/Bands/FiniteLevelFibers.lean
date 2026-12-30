module

public import AbcConjecture.Foundations.JetTheory.Bands.FiniteLevelFibers.Defs
import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.PlaneCount
import AbcConjecture.Foundations.JetTheory.Bands.GradedFibers.CommonCut
import AbcConjecture.Foundations.Preliminaries.Filtrations.Finite

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
open HarderNarasimhan
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteLengthSystem.{0} K} {a : Act (FinitaryGL p) M} {b : Act (FinitaryGL p) N}
open Member FinFib
variable [IsAlgClosed K] (hM : M.mass = 1) (X : Member a)
include hM
theorem exists_finFib {ε : ℝ} (hε : 0 < ε) : ∃ j₀ ϱ₀, ∀ j ≥ j₀, ∀ ϱ ≥ ϱ₀, ∀ θ ∈ Set.Ico (0 : ℝ) 1,
    ∃ Φ : Fib X ε, Φ.H = X.finiteLevelFiber j θ ϱ ∧ (∀ Z, Φ.Pos 0 Z) ∧ (∀ Y, Φ.Var ε Y) ∧ Φ.Stable 0 := by
  have hS := nrm_nonneg X.lineStar
  obtain ⟨η, small₁, small₂, hη⟩ := ((eventually_le (E := fun η => 4 * (p + 1) * η * nrm X.lineStar)
    (by fun_prop) (by simp) hε).and ((eventually_le (E := fun η =>
      (p + 1) * (2 * η * nrm X.lineStar) + p * (2 * η * nrm (X.f 0) + η ^ 2) +
        2 * ((2 * p + 1) * η) * ((p + 1) * nrm X.lineStar + p * nrm (X.f 0)) + ((2 * p + 1) * η) ^ 2)
    (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have small₃ : 2 * η * nrm X.lineStar ≤ ε := by nlinarith [mul_nonneg hη.le hS, Nat.cast_nonneg (α := ℝ) p]
  have mesh : Tendsto (fun j : ℕ => 2 / (p : ℝ) ^ j) atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt)).const_div_atTop 2
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.1 (mesh.eventually (eventually_le_nhds (half_pos hη)))
  obtain ⟨ϱ₀, hϱ₀⟩ :=
    eventually_atTop.1 ((Fil.tendsto_dist_clip (X.f 0)).eventually (eventually_le_nhds (half_pos hη)))
  refine ⟨j₀, ϱ₀, fun j hj ϱ hϱ θ hθ => ?_⟩
  have fine := fine_cells hM X j hθ ϱ
  have le : dist (X.f 0) ((X.f 0).clip ϱ) + 2 / p ^ j ≤ η := by linarith [hj₀ j hj, hϱ₀ ϱ hϱ]
  have h : Fine X j (cell₃ p X.opp j θ ϱ) η := ⟨fine.inv, fine.keeps, fine.near.trans le, fine.near'.trans le⟩
  refine ⟨{ H := fibAt X j (cell₃ p X.opp j θ ϱ)
            H_g := fun g _ => h.fibAt_g g
            H_smul := fun _ v hr => fibAt_smul X j _ hr v
            tail := fun A => by rw [tail_fibAt]; linarith
            norm := by rw [nrm_fibAt, sub_self, abs_zero]; exact hε.le
            mean := by rw [mean_fibAt, abs_zero]; exact hε.le
            kept := fun i hi => (h.kept i hi).trans small₃
            ipV := h.abs_inner_fibAt_add_sub_le.trans small₃
            plane := h.plane.trans (add_le_add le_rfl small₂) }, rfl, fun Z hZ => ?_, fun Y hY => ?_,
    fun N φ hφ n n' hn hk => ?_⟩
  · simpa using h.pos hZ
  · refine (h.var hY).trans (add_le_add le_rfl (small₁.trans ?_))
    exact le_mul_of_one_le_right hε.le (one_le_pow₀ (le_add_of_nonneg_right (nrm_nonneg _)))
  · simpa using stable_cells X j θ ϱ φ (hφ Unit) hn hk
theorem finiteLevelFiber_box_eq_gradedFiber (j θ ϱ) : X.finiteLevelFiber j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.V' =
    (cAll X.leg).curveFiltrationGradedFiber j (0 : K) (cell₃ p X.opp j θ ϱ) := by
  have keep := gradedFiber_rationalCurve_box_level j (0 : K) X.opp_V (fun s => (X.compatible_self.V_keeps_leg s).1)
    (cells_keeps (p := p) X.opp j θ ϱ (l_keeps_V X)) (cells_keeps X.opp j θ ϱ (l_keeps_V' X)) (1 / 2)
  simp only [(X.leg_box_V _).1, mul_one_div] at keep
  rw [finiteLevelFiber, lineAt_e, keep]
theorem finiteLevelFiber_dual_box_eq_gradedFiber (h : Fil.Opp (X.h 1) (X.f 1)) (j θ ϱ) :
    a.fil (finitarySwap p 0 1) (X.dual.finiteLevelFiber j θ ϱ (e p 0) ⊞₂ (((p : ℝ≥0) + 1) / 2) • X.dual.V') =
      (cAll X.leg).curveFiltrationGradedFiber j (0 : K) (cell₃ p h j θ ϱ) := by
  obtain ⟨γ, h₁, h₂⟩ := exists_dilation (p := p) (neg_ne_zero.2 one_ne_zero)
  have opp := (opp_mapFiltration_iff (a.hom (finitarySwap p 0 1)) (a.lg _ Unit)).2 X.dual.opp
  have cells := cells_hom (p := p) X.dual.opp j θ ϱ _ _ opp
  have hf : a.fil (finitarySwap p 0 1) (X.dual.f 0) = X.h 1 := by rw [dual_f, swap_h, Equiv.swap_apply_left]
  have hh : a.fil (finitarySwap p 0 1) (X.dual.h 0) = X.f 1 := by rw [dual_h, swap_f, Equiv.swap_apply_left]
  rw [cells_congr₂ (p := p) opp h hf hh] at cells
  have legs : (fun s => FiniteLengthSystem.mapFiltration₂ (a.hom (finitarySwap p 0 1)) (a.lg _ Unit) (X.dual.leg s)) = fun s => X.leg (γ • s) :=
    funext (swap_leg_dual X h₁ h₂)
  rw [finiteLevelFiber_box_eq_gradedFiber hM, Act.fil, gradedFiber_rationalCurve_hom _ _ _ _ _ _ _ cells.1 cells.2, legs, ← rat_zero (p := p), gradedFiber_rationalCurve_mobius,
    h₂, mul_zero]
theorem Fib.exists_cut {ε : ℝ} (hε : 0 < ε) : ∃ η > 0, ∀ (Φ : Fib X η) (c : HarderNarasimhan.Cells M),
    (∀ g, a.fil (reidx p shE g) c.z = c.z ∧ a.fil (reidx p shE g) c.z' = c.z') →
    (∀ i ≤ 1, Fil.Keeps c.z c.z' (X.f i) ∧ Fil.Keeps c.z c.z' (X.h i)) →
    ∃ Φ' : Fib X ε, (∀ v, Φ'.H v = c.degen.fil (Φ.H v)) ∧ ∀ δ, Φ.Stable δ → Φ'.Stable δ := by
  obtain ⟨η, small₁, small₂, hη⟩ := ((eventually_le (E := fun η => 3 * η) (by fun_prop) (by simp) hε).and
    ((eventually_le (E := fun η => η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (nrm X.lineStar + η + nrm (X.f 0))))
      (by fun_prop) (by simp) hε).and self_mem_nhdsWithin)).exists
  have hη : 0 < η := hη
  have le : η ≤ ε := by linarith
  refine ⟨η, hη, fun Φ c inv keeps => ?_⟩
  have h : Common X c := ⟨inv, keeps⟩
  have tail (A : ℝ≥0) : dist (c.degen.fil Φ.H₀) ((c.degen.fil Φ.H₀).clip A) = dist Φ.H₀ (Φ.H₀.clip A) := by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, Fil.dist_clip_sq, Fil.dist_clip_sq, degen_law]
  refine ⟨{ H := fun v => c.degen.fil (Φ.H v)
            H_g := fun g v hv => by rw [h.act_cut, Φ.H_g g v hv]
            H_smul := fun r v hr => by rw [Φ.H_smul r v hr]
            tail := fun A => (tail A).trans_le ((Φ.tail A).trans (add_le_add le_rfl le))
            norm := by rw [degen_nrm]; exact Φ.norm.trans le
            mean := by rw [degen_mean]; exact Φ.mean.trans le
            kept := fun i hi => (h.kept Φ i hi).trans le
            ipV := (h.abs_inner_degen_add_sub_le Φ).trans small₁
            plane := (h.plane Φ hM).trans (add_le_add le_rfl small₂) }, fun _ => rfl,
    fun δ stable N φ hφ n n' hn hk => ?_⟩
  exact (stable N φ hφ n n' hn hk).trans (inner_hom_le_inner_cut c φ (hφ Unit) hn hk _)

end AbcFoundations.JetTheory
