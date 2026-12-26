/- Reading edition
Uses nondegeneracy of the trace pairing to characterize the Lie algebra associated with a
Siegel point as the orthogonal complement of a central subspace inside a larger algebra.
-/

import P.AdditionalResults.P.PreliminaryMatrixHeightHypotheses
import P.Siegel.R.RealSpanOfRationalSubspaces
import P.Siegel.R.RealSpanUniformizationLemmas
import P.Siegel.T.TraceFormProjectionStructure
import P.AdditionalResults.T.TraceDualityAndCongruenceLifting
import P.AdditionalResults.E.ExplicitTracePairingExponentBounds

set_option autoImplicit false
noncomputable section
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace TorsionPoints2.P.TraceOrthogonalDecomposition

variable {g : ℕ}

theorem to_real_mul (a b : Siegel2.MatrixFamily g ℚ) : Siegel2.toR (a * b) = Siegel2.toR a * Siegel2.toR b := by
  ext i j; simp [Siegel2.toR, Matrix.mul_apply]

theorem trace_to_real (a : Siegel2.MatrixFamily g ℚ) : (Siegel2.toR a).trace = (a.trace : ℝ) := by
  simp [Siegel2.toR, Matrix.trace]

theorem to_real_add (a b : Siegel2.MatrixFamily g ℚ) : Siegel2.toR (a + b) = Siegel2.toR a + Siegel2.toR b := by
  ext i j; simp [Siegel2.toR]

theorem to_real_smul (r : ℚ) (a : Siegel2.MatrixFamily g ℚ) : Siegel2.toR (r • a) = (r : ℝ) • Siegel2.toR a := by
  ext i j; simp [Siegel2.toR]

theorem to_real_zero : Siegel2.toR (0 : Siegel2.MatrixFamily g ℚ) = 0 := by
  ext i j; simp [Siegel2.toR]

theorem trace_zero_on_real_span (S : Set (Siegel2.MatrixFamily g ℚ)) (w : Siegel2.MatrixFamily g ℚ) (h : ∀ a ∈ S, (w * a).trace = 0) :
    ∀ Z ∈ Siegel2.realSpan2 S, (Siegel2.toR w * Z).trace = 0 := by
  intro Z hZMem
  induction hZMem using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    change (Siegel2.toR w * Siegel2.toR a).trace = 0
    rw [← to_real_mul, trace_to_real, h a ha, Rat.cast_zero]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]

theorem commutes_of_mem_span (S : Set (Siegel2.MatrixFamily g ℚ)) (z : Siegel2.MatrixFamily g ℚ) (h : ∀ b ∈ S, z * b = b * z) :
    ∀ Y ∈ Siegel2.realSpan2 S, Y * Siegel2.toR z = Siegel2.toR z * Y := by
  intro Y hY
  induction hY using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, hb, rfl⟩ := hx
    change Siegel2.toR b * Siegel2.toR z = Siegel2.toR z * Siegel2.toR b
    rw [← to_real_mul, ← to_real_mul, h b hb]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.mul_add, hx, hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.mul_smul, hx]

theorem left_combined_of_linear_input {𝔩 : Siegel2.Lie g} {τ : Siegel2.CoordinateFamily g} (hs : τ ∈ Siegel2.siegelProof g) (hLie4 : Siegel2.IsSymplecticLieSubalgebra 𝔩)
    (hc : Siegel2.hcLe2 τ ∈ Siegel2.project2 𝔩) : Siegel2.TorsionMatrixCompatibility 𝔩 τ :=
  ⟨hs, hLie4, fun A hA => ((Siegel2.estimates3 g).2.2 𝔩).2.2.1 _ hc _ ((((Siegel2.estimates3 g).2.2 𝔩).2.1 A).2 hA)⟩

theorem eq_zero_of_trace_orthogonal {𝔩 : Siegel2.Lie g} {τ : Siegel2.CoordinateFamily g} (hN : Siegel2.TorsionMatrixCompatibility 𝔩 τ) {w : Siegel2.MatrixFamily g ℚ} (hw : w ∈ 𝔩)
    (h : ∀ a ∈ 𝔩, (w * a).trace = 0) : w = 0 := by
  have h1 := (Siegel2.projection_structure_bounds g 𝔩 τ hN).2.1 (Siegel2.toR w) ((((Siegel2.estimates3 g).2.2 𝔩).2.1 w).2 hw)
    (trace_zero_on_real_span (𝔩 : Set (Siegel2.MatrixFamily g ℚ)) w h)
  ext i j
  have := congrArg (fun M => M i j) h1
  simpa [Siegel2.toR] using this

theorem exists_pos_nat_smul_eq_map_int {ι : Type} [Fintype ι] (a : Matrix ι ι ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ A : Matrix ι ι ℤ, (d : ℚ) • a = A.map (Int.cast : ℤ → ℚ) := by
  classical
  have hd : ∀ i j, (a i j).den ∣ ∏ p : ι × ι, (a p.1 p.2).den := fun i j =>
    Finset.dvd_prod_of_mem (fun p : ι × ι => (a p.1 p.2).den) (Finset.mem_univ (i, j))
  refine ⟨∏ p : ι × ι, (a p.1 p.2).den, Finset.prod_pos fun p _ => (a p.1 p.2).den_pos,
    Matrix.of fun i j => (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℤ) * (a i j).num, ?_⟩
  ext i j
  simp only [Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul]
  have e : ((∏ p : ι × ι, (a p.1 p.2).den : ℕ) : ℚ) =
      (((∏ p : ι × ι, (a p.1 p.2).den) / (a i j).den : ℕ) : ℚ) * (a i j).den := by
    rw [← Nat.cast_mul, Nat.div_mul_cancel (hd i j)]
  rw [e, mul_assoc, mul_comm ((a i j).den : ℚ) (a i j), Rat.mul_den_eq_num, Int.cast_mul, Int.cast_natCast]

theorem exists_scaled_trace_projection {τ : Siegel2.CoordinateFamily g} (hN : Siegel2.TorsionMatrixCompatibility (Siegel2.partner τ) τ) (a : Siegel2.MatrixFamily g ℚ) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ Siegel2.partner τ, ∀ y ∈ Siegel2.partner τ, (((n : ℚ) • a - m) * y).trace = 0 := by
  have P := Siegel2.projection_structure_bounds g _ τ hN
  obtain ⟨N, hN'⟩ := P.2.2.1
  obtain ⟨v, hNPos, hv⟩ := (P.2.2.2.1 N).1 hN'
  obtain ⟨d, hd, A, hA⟩ := exists_pos_nat_smul_eq_map_int a
  have hA' : (d : ℚ) • a = Siegel2.intToRat A := hA
  obtain ⟨h1, h2⟩ := hv A
  refine ⟨N * d, Nat.mul_pos hNPos hd, _, h1, fun y hy => ?_⟩
  rw [Nat.cast_mul, ← smul_smul, hA']
  exact h2 y hy

def matrixCentralizer (𝔥 : Siegel2.Lie g) : Submodule ℚ (Siegel2.MatrixFamily g ℚ) where
  carrier := {x | ∀ y ∈ 𝔥, x * y = y * x}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.mul_add, ha y hy, hb y hy]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.mul_smul, hx y hy]

theorem centralizer_eq_commutator_preimage (𝔥 : Siegel2.Lie g) : (matrixCentralizer 𝔥 : Set (Siegel2.MatrixFamily g ℚ)) =
    ThetaMatrixArithmetic.commutatorPreimage (𝔥.toSubmodule : Set (Siegel2.MatrixFamily g ℚ)) ((⊥ : Submodule ℚ (Siegel2.MatrixFamily g ℚ)) : Set (Siegel2.MatrixFamily g ℚ)) := by
  ext x
  show (∀ y ∈ 𝔥, x * y = y * x) ↔ ∀ y ∈ (𝔥.toSubmodule : Set (Siegel2.MatrixFamily g ℚ)),
    x * y - y * x ∈ ((⊥ : Submodule ℚ (Siegel2.MatrixFamily g ℚ)) : Set (Siegel2.MatrixFamily g ℚ))
  simp [sub_eq_zero]

def lieCenter (𝔥 : Siegel2.Lie g) : Submodule ℚ (Siegel2.MatrixFamily g ℚ) := 𝔥.toSubmodule ⊓ matrixCentralizer 𝔥

def traceOrthogonalCenter (𝔥 : Siegel2.Lie g) (τ : Siegel2.CoordinateFamily g) : Submodule ℚ (Siegel2.MatrixFamily g ℚ) where
  carrier := {z | z ∈ lieCenter 𝔥 ∧ (Siegel2.hcLe2 τ * Siegel2.toR z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [to_real_add, Matrix.mul_add, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by rw [to_real_zero, Matrix.mul_zero, Matrix.trace_zero]⟩
  smul_mem' := fun r z hz =>
    ⟨Submodule.smul_mem _ r hz.1, by rw [to_real_smul, Matrix.mul_smul, Matrix.trace_smul, hz.2, smul_zero]⟩

theorem mem_trace_orthogonal_center_elim {𝔥 : Siegel2.Lie g} {τ : Siegel2.CoordinateFamily g} {z : Siegel2.MatrixFamily g ℚ} (h : z ∈ traceOrthogonalCenter 𝔥 τ) :
    z ∈ 𝔥 ∧ (∀ b ∈ 𝔥, z * b = b * z) ∧ (Siegel2.hcLe2 τ * Siegel2.toR z).trace = 0 :=
  ⟨(Submodule.mem_inf.1 h.1).1, (Submodule.mem_inf.1 h.1).2, h.2⟩

def pp (U : Submodule ℚ (Siegel2.MatrixFamily g ℚ)) : Submodule ℚ (Siegel2.MatrixFamily g ℚ) where
  carrier := {x | ∀ y ∈ U, (x * y).trace = 0}
  add_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    intro y hy
    rw [Matrix.add_mul, Matrix.trace_add, ha y hy, hb y hy, add_zero]
  zero_mem' := by simp
  smul_mem' := fun r x hx => by
    simp only [Set.mem_ofPred_eq] at hx ⊢
    intro y hy
    rw [Matrix.smul_mul, Matrix.trace_smul, hx y hy, smul_zero]

def traceZeroSubalgebra (𝔥 : Siegel2.Lie g) (z : Siegel2.MatrixFamily g ℚ) (hz : ∀ b ∈ 𝔥, z * b = b * z) : Siegel2.Lie g where
  carrier := {x | x ∈ 𝔥 ∧ (x * z).trace = 0}
  add_mem' := fun {a b} ha hb =>
    ⟨add_mem ha.1 hb.1, by rw [Matrix.add_mul, Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  zero_mem' := ⟨zero_mem _, by simp⟩
  smul_mem' := fun r x hx =>
    ⟨𝔥.smul_mem r hx.1, by rw [Matrix.smul_mul, Matrix.trace_smul, hx.2, smul_zero]⟩
  lie_mem' := fun {x y} hx hy => ⟨𝔥.lie_mem hx.1 hy.1, by
    rw [Ring.lie_def, Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm y, Matrix.mul_assoc, hz y hy.1, sub_self]⟩

theorem mem_real_span_trace_kernel {𝔥 : Siegel2.Lie g} {τ : Siegel2.CoordinateFamily g} (hc : Siegel2.hcLe2 τ ∈ Siegel2.project2 𝔥) {z : Siegel2.MatrixFamily g ℚ}
    (hz : ∀ b ∈ 𝔥, z * b = b * z) (ht : (Siegel2.hcLe2 τ * Siegel2.toR z).trace = 0) :
    Siegel2.hcLe2 τ ∈ Siegel2.project2 (traceZeroSubalgebra 𝔥 z hz) := by
  obtain ⟨T, hT⟩ := ((Siegel2.estimates3 g).1 𝔥.toSubmodule).2
  have e1 : (𝔥 : Set (Siegel2.MatrixFamily g ℚ)) = {A | ∀ B ∈ (T : Set (Siegel2.MatrixFamily g ℚ)), (B * A).trace = 0} :=
    Set.ext hT
  have e2 : ((traceZeroSubalgebra 𝔥 z hz : Siegel2.Lie g) : Set (Siegel2.MatrixFamily g ℚ)) =
      {A | ∀ B ∈ insert z (T : Set (Siegel2.MatrixFamily g ℚ)), (B * A).trace = 0} := by
    ext A
    have hA := hT A
    simp only [LieSubalgebra.mem_toSubmodule] at hA
    show (A ∈ 𝔥 ∧ (A * z).trace = 0) ↔ ∀ B ∈ insert z (T : Set (Siegel2.MatrixFamily g ℚ)), (B * A).trace = 0
    rw [Set.forall_mem_insert, hA, Matrix.trace_mul_comm A z]
    exact and_comm
  have h1 : Siegel2.hcLe2 τ ∈ Siegel2.realSpan2 {A | ∀ B ∈ (T : Set (Siegel2.MatrixFamily g ℚ)), (B * A).trace = 0} := by
    rw [← e1]; exact hc
  rw [(Siegel2.estimates3 g).2.1] at h1
  show Siegel2.hcLe2 τ ∈ Siegel2.realSpan2 ((traceZeroSubalgebra 𝔥 z hz : Siegel2.Lie g) : Set (Siegel2.MatrixFamily g ℚ))
  rw [e2, (Siegel2.estimates3 g).2.1, Set.forall_mem_insert]
  exact ⟨by rw [Matrix.trace_mul_comm]; exact ht, h1⟩

theorem trace_zero_on_orthogonal_center {𝔥 : Siegel2.Lie g} {τ : Siegel2.CoordinateFamily g} (hs : τ ∈ Siegel2.siegelProof g) (hc : Siegel2.hcLe2 τ ∈ Siegel2.project2 𝔥) :
    ∀ x ∈ Siegel2.partner τ, ∀ z ∈ traceOrthogonalCenter 𝔥 τ, (x * z).trace = 0 := by
  intro x hx z hz
  obtain ⟨-, hCommH, ht⟩ := mem_trace_orthogonal_center_elim hz
  exact (show x ∈ 𝔥 ∧ (x * z).trace = 0 from
    ((Siegel2.local_uniformization g).2.2.2.2 τ hs).2 _ (mem_real_span_trace_kernel hc hCommH ht) hx).2

theorem exists_scaled_central_remainder {𝔥 : Siegel2.Lie g} {τ : Siegel2.CoordinateFamily g} (hA : Siegel2.ThetaAndLieBounds.IsCommutingModCentralizer 𝔥 τ) {a : Siegel2.MatrixFamily g ℚ} (ha : a ∈ 𝔥) :
    ∃ n : ℕ, 0 < n ∧ ∃ m ∈ Siegel2.partner τ, (n : ℚ) • a - m ∈ traceOrthogonalCenter 𝔥 τ := by
  have hs := hA.1.1
  have hFramework := (Siegel2.local_uniformization g).2.2.2.2 τ hs
  have hLeftCombined := left_combined_of_linear_input hs hFramework.1.2.1 hFramework.1.2.2
  have hLeft16 := left_combined_of_linear_input hs hA.1.2.1 hA.1.2.2
  have le := hFramework.2 𝔥 hA.1.2.2
  obtain ⟨n, hn, m, hm, ho⟩ := exists_scaled_trace_projection hLeftCombined a
  refine ⟨n, hn, m, hm, ?_⟩
  set w := (n : ℚ) • a - m with hwDef3
  clear_value w
  have hw : w ∈ 𝔥 := by rw [hwDef3]; exact sub_mem (𝔥.smul_mem _ ha) (le hm)
  have hcz : ∀ b ∈ 𝔥, w * b = b * w := fun b hb => by
    have hl : w * b - b * w ∈ 𝔥 := by
      have := 𝔥.lie_mem hw hb
      rwa [Ring.lie_def] at this
    refine sub_eq_zero.1 (eq_zero_of_trace_orthogonal hLeft16 hl fun c hc => ?_)
    calc ((w * b - b * w) * c).trace = (w * (b * c - c * b)).trace := by
          rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc,
            Matrix.mul_assoc, Matrix.trace_mul_comm b, Matrix.mul_assoc]
      _ = 0 := ho _ (hA.2 b hb c hc)
  have hTraceZero : (Siegel2.hcLe2 τ * Siegel2.toR w).trace = 0 := by
    rw [Matrix.trace_mul_comm]
    exact trace_zero_on_real_span (Siegel2.partner τ : Set (Siegel2.MatrixFamily g ℚ)) w ho _ hFramework.1.2.2
  show w ∈ lieCenter 𝔥 ∧ (Siegel2.hcLe2 τ * Siegel2.toR w).trace = 0
  exact ⟨Submodule.mem_inf.2 ⟨hw, (show ∀ y ∈ 𝔥, w * y = y * w from hcz)⟩, hTraceZero⟩

theorem lie_eq_inter_trace_orthogonal {𝔥 : Siegel2.Lie g} {τ : Siegel2.CoordinateFamily g} (hA : Siegel2.ThetaAndLieBounds.IsCommutingModCentralizer 𝔥 τ) :
    Siegel2.ThetaAndLieBounds.intStep (Siegel2.partner τ) = (𝔥.toSubmodule : Set (Siegel2.MatrixFamily g ℚ)) ∩ (pp (traceOrthogonalCenter 𝔥 τ) : Set (Siegel2.MatrixFamily g ℚ)) := by
  have hs := hA.1.1
  have le := ((Siegel2.local_uniformization g).2.2.2.2 τ hs).2 𝔥 hA.1.2.2
  have d1 := trace_zero_on_orthogonal_center (𝔥 := 𝔥) hs hA.1.2.2
  have hLeft16 := left_combined_of_linear_input hs hA.1.2.1 hA.1.2.2
  ext x
  constructor
  · intro hx
    exact ⟨le hx, d1 x hx⟩
  · rintro ⟨hx, hp⟩
    have hx' : x ∈ 𝔥 := hx
    have hp' : ∀ y ∈ traceOrthogonalCenter 𝔥 τ, (x * y).trace = 0 := hp
    obtain ⟨n, hn, m, hm, hw⟩ := exists_scaled_central_remainder hA hx'
    have wp : ∀ y ∈ traceOrthogonalCenter 𝔥 τ, (((n : ℚ) • x - m) * y).trace = 0 := fun y hy => by
      rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, hp' y hy,
        d1 m hm y hy, smul_zero, sub_zero]
    have hSubZero : (n : ℚ) • x - m = 0 := by
      refine eq_zero_of_trace_orthogonal hLeft16 (mem_trace_orthogonal_center_elim hw).1 fun a ha => ?_
      obtain ⟨n', hn', m', hm', hw'⟩ := exists_scaled_central_remainder hA ha
      have h1 := wp _ hw'
      have h2 : (((n : ℚ) • x - m) * m').trace = 0 := by
        rw [Matrix.trace_mul_comm]; exact d1 m' hm' _ hw
      rw [Matrix.mul_sub, Matrix.trace_sub, h2, sub_zero, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_zero] at h1
      exact h1.resolve_left (by exact_mod_cast hn'.ne')
    have h3 : (n : ℚ) • x ∈ Siegel2.partner τ := by rw [sub_eq_zero.1 hSubZero]; exact hm
    have := (Siegel2.partner τ).smul_mem ((n : ℚ)⁻¹) h3
    rwa [smul_smul, inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul] at this

end TorsionPoints2.P.TraceOrthogonalDecomposition

namespace TorsionPoints2.P
open TorsionPoints2.P.TraceOrthogonalDecomposition

theorem relation_consequence_of_bounds (rel : BoundedSeminormKernelGenerators) (num : NumericalBounds) : MinimalSubspaceSpanBound := by
  intro h R X τ 𝔥 hR h4 hA hX
  have hκ : Fintype.card (Fin h ⊕ Fin h) ≤ R := by
    simp only [Fintype.card_sum, Fintype.card_fin]; omega
  obtain ⟨c1, hc1, hC1Spec⟩ := ThetaMatrixArithmetic.Z.effective_trace_orthogonal_bounds (Fin h ⊕ Fin h) R hR hκ
  obtain ⟨c2, hC2Le, hC2Spec⟩ := ThetaMatrixArithmetic.Z.effective_matrix_subspace_bounds ThetaMatrixArithmetic.trace_duality_and_real_span (Fin h ⊕ Fin h) R hR hκ
  have norm_pow_sub_pow_le2 : ∀ (k c Y : ℕ), c ≤ GrowthBounds.E k R → ((Y : ℝ) + 2) ^ c ≤ (scale2 k R Y : ℝ) := fun k c Y hc => by
    simp only [TorsionPoints2.scale2, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by linarith [(Nat.cast_nonneg Y : (0 : ℝ) ≤ Y)]) hc
  have up : ∀ (a b c Y Z : ℕ), a < c → b < c → Y ≤ scale2 b R Z → (scale2 a R Y : ℝ) ≤ (scale2 c R Z : ℝ) :=
    fun a b c Y Z h1 h2 h3 => by exact_mod_cast num.1 a b c R Y Z hR h1 h2 h3
  have hLeTensorPow : ∀ a Y : ℕ, (Y : ℝ) ≤ (scale2 a R Y : ℝ) := fun a Y => by
    exact_mod_cast (num.2.1 a R Y hR).1
  have mono : ∀ (U : Set (Siegel2.MatrixFamily h ℚ)) (Y Z : ℝ), 0 ≤ Y → Y ≤ Z → ThetaMatrixArithmetic.Small2 U Y → ThetaMatrixArithmetic.Small2 U Z :=
    fun U Y Z h0 h1 hs => (hC2Spec Y h0).1 U Z h1 hs
  have hs := hA.1.1
  have hBotBound : ThetaMatrixArithmetic.Small2 ((⊥ : Submodule ℚ (Siegel2.MatrixFamily h ℚ)) : Set (Siegel2.MatrixFamily h ℚ)) (X : ℝ) := fun x hx => by
    rw [SetLike.mem_coe, Submodule.mem_bot] at hx
    subst hx; exact zero_mem _
  have sh : ThetaMatrixArithmetic.Small2 ((𝔥.toSubmodule : Submodule ℚ (Siegel2.MatrixFamily h ℚ)) : Set (Siegel2.MatrixFamily h ℚ)) (X : ℝ) := hX
  have hSubmoduleSmall : ThetaMatrixArithmetic.Small2 ((matrixCentralizer 𝔥 : Submodule ℚ (Siegel2.MatrixFamily h ℚ)) : Set (Siegel2.MatrixFamily h ℚ)) (scale2 2 R X : ℝ) := by
    rw [centralizer_eq_commutator_preimage]
    exact mono _ _ _ (by positivity) (norm_pow_sub_pow_le2 2 c2 X hC2Le) ((hC2Spec X (by positivity)).2.2 _ _ sh hBotBound).2.2
  have hCenterSmall : ThetaMatrixArithmetic.Small2 ((lieCenter 𝔥 : Submodule ℚ (Siegel2.MatrixFamily h ℚ)) : Set (Siegel2.MatrixFamily h ℚ)) (scale2 3 R X : ℝ) := by
    have := ((hC2Spec (scale2 2 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (hLeTensorPow 2 X) sh) hSubmoduleSmall).2.1
    exact mono _ _ _ (by positivity)
      ((norm_pow_sub_pow_le2 2 c2 _ hC2Le).trans (up 2 2 3 _ X (by norm_num) (by norm_num) le_rfl)) this
  have hOrthogonalCenter : ThetaMatrixArithmetic.Small2 ((traceOrthogonalCenter 𝔥 τ : Submodule ℚ (Siegel2.MatrixFamily h ℚ)) : Set (Siegel2.MatrixFamily h ℚ)) (scale2 6 R X : ℝ) := by
    have := rel h R (scale2 3 R X) τ (lieCenter 𝔥) hR h4 hs (fun z hz => ⟨hA.1.2.1 z (Submodule.mem_inf.1 hz).1,
      commutes_of_mem_span (𝔥 : Set (Siegel2.MatrixFamily h ℚ)) z (Submodule.mem_inf.1 hz).2 _ hA.1.2.2⟩) hCenterSmall
    exact mono _ _ _ (by positivity) (up 5 3 6 _ X (by norm_num) (by norm_num) le_rfl) this
  have hPerpCenterSmall : ThetaMatrixArithmetic.Small2 ((pp (traceOrthogonalCenter 𝔥 τ) : Submodule ℚ (Siegel2.MatrixFamily h ℚ)) : Set (Siegel2.MatrixFamily h ℚ)) (scale2 7 R X : ℝ) := by
    have := (hC1Spec (traceOrthogonalCenter 𝔥 τ) (scale2 6 R X) (by positivity) hOrthogonalCenter).1
    exact mono _ _ _ (by positivity)
      ((norm_pow_sub_pow_le2 1 c1 _ hc1).trans (up 1 6 7 _ X (by norm_num) (by norm_num) le_rfl)) this
  have := ((hC2Spec (scale2 7 R X) (by positivity)).2.2 _ _ (mono _ _ _ (by positivity) (hLeTensorPow 7 X) sh) hPerpCenterSmall).2.1
  rw [lie_eq_inter_trace_orthogonal hA]
  exact mono _ _ _ (by positivity)
    ((norm_pow_sub_pow_le2 2 c2 _ hC2Le).trans (up 2 7 9 _ X (by norm_num) (by norm_num) le_rfl)) this

end TorsionPoints2.P
