module

public import AbcConjecture.Foundations.HarderNarasimhan.IntegerLabels
import AbcConjecture.Foundations.HarderNarasimhan.RangeChange.Maps
import AbcConjecture.Foundations.HarderNarasimhan.RangeChange.CellsOfGrading
import AbcConjecture.Foundations.Preliminaries.Filtrations.Associativity
import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {k : ℕ}

theorem hnCurve_step_congr {k' : ℕ} (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).addConst (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (a : ℝ) : D'.hn.step (a + (∑ v, q v : ℤ)) = D.hn.step a := by
  let R : Fin k → ℕ := fun v => D.R v + 2 * (q v).natAbs
  let R' : Fin k' → ℕ := Function.extend e (fun v => (R v + q v).toNat) 0
  have hR : ∀ v, (R' (e v) : ℤ) = R v + q v := fun v => by
    simp only [R', R, e.injective.extend_apply]
    omega
  have hR0 : ∀ w ∉ Set.range e, R' w = 0 := fun w hw => Function.extend_apply' _ _ _ hw
  have int : ∀ v, IsIntegerLabel (D.z v) (R v) := fun v => (D.int v).mono le_self_add
  have int' : ∀ w, IsIntegerLabel (D'.z w) (R' w) := fun w => by
    by_cases hw : w ∈ Set.range e
    · obtain ⟨v, rfl⟩ := hw
      have := hR v
      rw [hz]
      exact ((D.int v).addConst (q v)).mono (by simp only [R] at this; omega)
    · rw [h0 w hw, hR0 w hw]
      exact IsIntegerLabel.zero
  have sum : ((∑ w, R' w : ℕ) : ℤ) = (∑ v, R v : ℕ) + ∑ v, q v := by
    rw [← Fintype.sum_of_injective e e.injective (fun v => R' (e v)) R' hR0 fun _ => rfl]
    simp only [Nat.cast_sum, hR, Finset.sum_add_distrib]
  rw [← RangeChange.hnCurve_step_setRange D R int, ← RangeChange.hnCurve_step_setRange D' R' int']
  exact RangeChange.harderNarasimhan_shift (RangeChange.Gam_shift (D := RangeChange.withRanges D R int) (D' := RangeChange.withRanges D' R' int') hg hz h0 hR hR0) sum a
theorem hnCurve_fiber_congr {k' : ℕ} (D : Data M k) (D' : Data M k') (e : Fin k ↪ Fin k') (q : Fin k → ℤ)
    (hg : ∀ v, ∃ c : K, D'.g (e v) 0 = c • D.g v 0) (hz : ∀ v, D'.z (e v) = (D.z v).addConst (q v))
    (h0 : ∀ w ∉ Set.range e, D'.z w = 0) (p : K × K) (c : K) (hc : c ≠ 0) :
    D'.hn.fib (c • p) = (D.hn.fib p).addConst (∑ v, q v : ℤ) := by
  refine Fil.ext (funext fun a => ?_)
  change (D'.hn.step a).fib (c • p) = (D.hn.step (a - (∑ v, q v : ℤ))).fib p
  rw [Subbundle₂.fib_smul _ p hc, ← HarderNarasimhan.hnCurve_step_congr D D' e q hg hz h0, sub_add_cancel]
theorem hnCurve_step_mono (D D' : Data M k) (hg : D.g = D'.g) (hz : ∀ v a, (D.z v).step a ≤ (D'.z v).step a) (a : ℝ) :
    D.hn.step a ≤ D'.hn.step a := fun e => by
  simpa only [PP.Sub.mapEnd_one] using
    RangeChange.hnCurve_mapEnd_le (f := 1) hg.symm (fun v b => (PP.Sub.mapEnd_one _).trans_le (hz v b)) a e
theorem hnCurve_step_mobius (D D' : Data M k) (γ : GL (Fin 2) K) (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (a : ℝ) :
    D'.hn.step a = (D.hn.step a).subbundleMobius γ := by
  have int : ∀ v, IsIntegerLabel (D'.z v) (D.R v) := fun v => hz ▸ D.int v
  rw [← RangeChange.hnCurve_step_setRange D' D.R int]
  exact RangeChange.labelWordSubbundle_mobius (D' := RangeChange.withRanges D' D.R int) γ hg hz rfl _
theorem hnCurve_fiber_pgl (D D' : Data M k) (γ : Matrix (Fin 2) (Fin 2) K) (hγ : γ.det ≠ 0)
    (hg : ∀ v, D'.g v = D.g v * γ) (hz : D'.z = D.z) (p : K × K) :
    D'.hn.fib p = D.hn.fib (γ 0 0 * p.1 + γ 0 1 * p.2, γ 1 0 * p.1 + γ 1 1 * p.2) :=
  Fil.ext (funext fun a => (congrArg (Subbundle₂.fib · p)
    (hnCurve_step_mobius D D' (Matrix.GeneralLinearGroup.mkOfDetNeZero γ hγ) hg hz a)).trans (Subbundle₂.mobius_fib _ _ p))
theorem hnCurve_step_hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (D : Data M k) (D' : Data N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteLengthSystem.mapFiltration₂ φ hφ (D.z v)) (a : ℝ) :
    D'.hn.step a = (D.hn.step a).hom φ := by
  obtain ⟨R, h, h'⟩ := RangeChange.exists_common_range D D'
  rw [← RangeChange.hnCurve_step_setRange D R h, ← RangeChange.hnCurve_step_setRange D' R h']
  exact Subbundle₂.ext (funext (RangeChange.hFam_hom (fun ι _ => length_hom φ hφ ι) (D := RangeChange.withRanges D R h) (D' := RangeChange.withRanges D' R h') hg
    (fun v b => congrArg (Fil.step · b) (hz v)) rfl _))
theorem hnCurve_fiber_hom {N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP)
    (hφ : ∀ A : M.Sub Unit, FiniteLengthSystem.lg (M := N) (φ.app Unit A) = FiniteLengthSystem.lg A) (D : Data M k) (D' : Data N k)
    (hg : D'.g = D.g) (hz : ∀ v, D'.z v = FiniteLengthSystem.mapFiltration₂ φ hφ (D.z v)) (p : K × K) :
    D'.hn.fib p = FiniteLengthSystem.mapFiltration₂ φ hφ (D.hn.fib p) :=
  Fil.ext (funext fun a => (congrArg (Subbundle₂.fib · p) (hnCurve_step_hom φ hφ D D' hg hz a)).trans (Subbundle₂.hom_fib _ φ hφ p))
theorem norm_harderNarasimhan_fiber_le_degeneration {N : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M N) (D : Data M k) (D' : Data N k) (hg : D'.g = D.g)
    (hz : ∀ v, D'.z v = d.fil (D.z v)) (p p' : K × K) (hp : p ≠ 0) (hp' : p' ≠ 0) :
    nrm (D.hn.fib p) ≤ nrm (D'.hn.fib p') := by
  obtain ⟨R, h, h'⟩ := RangeChange.exists_common_range D D'
  rw [← RangeChange.fiber_withRanges D R h, ← RangeChange.fiber_withRanges D' R h']
  set D₁ := RangeChange.withRanges D R h
  set D₁' := RangeChange.withRanges D' R h'
  have range : D₁'.RR = D₁.RR := rfl
  have means : ∑ v, (D₁'.z v).mean = ∑ v, (D₁.z v).mean :=
    Finset.sum_congr rfl fun v _ => (congrArg Fil.mean (hz v)).trans (d.mean_fil _)
  have lengths := Finset.sum_le_sum fun e (_ : e ∈ Finset.range (2 * D₁.RR)) =>
    (d.lengthGr _ _).ge.trans (FiniteLengthSystem.length_mono₂ (gr_Gam_le d D₁ D₁' hg rfl hz (e + 1)))
  rw [D₁.sum_length_sections hp, ← range, D₁'.sum_length_sections hp', means, d.mass] at lengths
  exact (sq_le_sq₀ (nrm_nonneg _) (nrm_nonneg _)).1 (by linarith)
theorem mapEnd_hFam (D : Data M k) (f : M.toPP.defEnd) (hf : ∀ v a, ((D.z v).step a).mapEnd f ≤ (D.z v).step a) :
    (∀ e, (D.Gam e).mapEnd f ≤ D.Gam e) ∧ (∀ e e', (D.hFam e e').mapEnd f ≤ D.hFam e e') ∧
      ∀ p ≠ 0, ∀ a, ((D.hn.fib p).step a).mapEnd f ≤ (D.hn.fib p).step a :=
  ⟨RangeChange.Gam_mapEnd rfl rfl hf, RangeChange.hFam_mapEnd rfl rfl hf, fun p _ a => RangeChange.fib_mapEnd (RangeChange.hnCurve_mapEnd_le rfl hf a) p⟩
theorem keeps_harderNarasimhan_fiber (n n' : M.F) (hn : Fil.Opp n n') (D : Data M k) (hk : ∀ v, Fil.Keeps n n' (D.z v))
    (p : K × K) (hp : p ≠ 0) : Fil.Keeps n n' (D.hn.fib p) := fun a => by
  have word : PP.Word {U | Fil.KeepsSub n n' U} Unit ((D.hn.fib p).step a) := by
    rw [D.hnCurve_fiber_step, D.labelWordSubbundle_fib _ hp]
    exact (D.word_hFam (fun v b => .gen (hk v b)) _ _).1.map _
  simpa only [FiniteLengthSystem.powFiltration_unit₂] using FiniteLengthSystem.keepsSub_word hn (fun _ hU => hU) word
theorem hnCurve_fiber_boxAdd_level (c : Cells M) (D D' : Data M k) (hg : D'.g = D.g)
    (hk : ∀ v, Fil.Keeps c.z c.z' (D.z v)) (a : Fin k → ℕ) (hz : ∀ v, D'.z v = D.z v ⊞₂ (a v : ℝ≥0) • c.z)
    (p : K × K) (hp : p ≠ 0) : D'.hn.fib p = D.hn.fib p ⊞₂ ((∑ v, a v : ℕ) : ℝ≥0) • c.z := by
  obtain ⟨π, -, orth, total, img, steps, -, keeps⟩ := c.exists_idem
  refine (Fil.box_eq_of_levels (RangeChange.inf_le_of_cells orth total steps fun m b => ?_) (le_of_eq ?_)).symm
  ·
    let Dm : Data M k :=
      { D with z := fun v => (D.z v).addConst (a v * m : ℤ), R := _, int := fun v => (D.int v).addConst _ }
    have shift := hnCurve_step_congr D Dm (.refl _) (fun v => a v * m) (fun v => ⟨1, (one_smul _ _).symm⟩) (fun _ => rfl)
      (fun w hw => (hw ⟨w, rfl⟩).elim) b
    rw [← Finset.sum_mul, ← Nat.cast_sum, Int.cast_mul, Int.cast_natCast] at shift
    change ((D.hn.step b).fib p).mapEnd (π m) ≤ _
    rw [← shift]
    refine RangeChange.fib_mapEnd (RangeChange.hnCurve_mapEnd_le (D := Dm) hg (fun v b' => ?_) _) p
    rw [hz]
    exact RangeChange.mapEnd_le_box img (fun b'' => (keeps _).1 (hk v b'')) (a v) m b'
  · simp only [D.mean_fib hp, D'.mean_fib hp, hz, Fil.mean_box, Fil.mean_smul, Finset.sum_add_distrib,
      ← Finset.sum_mul, NNReal.coe_natCast, NNReal.coe_sum, Nat.cast_sum]
end HarderNarasimhan
end AbcFoundations
