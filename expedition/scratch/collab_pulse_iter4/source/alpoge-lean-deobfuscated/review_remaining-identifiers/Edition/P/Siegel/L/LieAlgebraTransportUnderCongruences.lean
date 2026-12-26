/- Reading edition
Proves linearity of matrix casts and trace identities, then shows Galois-induced
congruences preserve the relevant Lie algebras and intertwine adjoint-type projections
modulo every level.
-/

import P.Siegel.D.DyadicThetaDependenceHypotheses
import P.Siegel.M.MatrixCongruenceAndThetaOrbitLemmas

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusInputs
open Matrix Complex Siegel2.CongruenceAndGaloisLifting
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Siegel2.ThetaAndLieBounds (HodgeDecomposition ValuationFieldModels PeriodMatrixStructure IsCommutingModCentralizer IsOptimalLieSubalgebra)

theorem toRat_add (A B : MatrixFamily g ℤ) : intToRat (A + B) = intToRat A + intToRat B := by ext i j; simp [intToRat]
theorem toRat_sub (A B : MatrixFamily g ℤ) : intToRat (A - B) = intToRat A - intToRat B := by ext i j; simp [intToRat]
theorem toRat_zsmul (n : ℤ) (A : MatrixFamily g ℤ) : intToRat (n • A) = (n : ℚ) • intToRat A := by
  ext i j; simp only [intToRat, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem toR_mul5 (A B : MatrixFamily g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem toR_sub (A B : MatrixFamily g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem toR_mem_realSpan {𝔩 : Lie g} {A : MatrixFamily g ℚ} (h : A ∈ 𝔩) : toR A ∈ project2 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem trace_toR (A : MatrixFamily g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, Matrix.trace]
theorem trace_intCast3 (A : MatrixFamily g ℤ) : (intToRat A).trace = (A.trace : ℤ) := by simp [intToRat, Matrix.trace]
theorem trace_gather_eq (N : ℕ) (A : MatrixFamily g ℤ) : (gatherAt N A).trace = (A.trace : ℤ) := by simp [gatherAt, Matrix.trace]
theorem mem_lowerLeftTraceZero_iff {τ : CoordinateFamily g} {Y : MatrixFamily g ℝ} : Y ∈ anticommutingSubmodule τ ↔ hcLe2 τ * Y + Y * hcLe2 τ = 0 := Iff.rfl

theorem commutes_with_complex_structure (l1 : coefficientNorm2) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (localUniformization3 : LocalUniformization) (hBlock5 : BlockLieProducts) {𝔥 𝔩 : Lie g} {τ : CoordinateFamily g}
    (a : IsCommutingModCentralizer 𝔥 τ) (hl : IsOptimalLieSubalgebra 𝔩 τ) {C : MatrixFamily g ℚ} (hC : C ∈ 𝔥) (o : ∀ Y ∈ 𝔩, (C * Y).trace = 0) :
    hcLe2 τ * toR C = toR C * hcLe2 τ := by
  have hTau := ((l1 g).1 τ a.1.1).1
  have am := ((localUniformization3 g).2.2.2.2 τ a.1.1).1
  have hCommMem : ∀ Z ∈ project2 𝔥, Z * toR C - toR C * Z ∈ project2 (partner τ) := fun Z hDataZ => by
    induction hDataZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have := toR_mem_realSpan (a.2 A hA C hC)
      rwa [toR_sub, toR_mul5, toR_mul5] at this
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul c x _ hx => convert Submodule.smul_mem _ c hx using 1; rw [smul_sub, smul_mul_assoc, mul_smul_comm]
  have hTauCommMem : hcLe2 τ * toR C - toR C * hcLe2 τ ∈ project2 𝔩 := by
    refine (((energyBounds g _ τ ((hBlock5 g τ).2.1 _ am).1).2.2.2.1 𝔩 hl.1.1).1.1 hl.2.2.ge) ⟨hCommMem _ a.1.2.2, mem_lowerLeftTraceZero_iff.2 ?_⟩
    rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc (toR C), hTau]; noncomm_ring
  have o' : ∀ Z ∈ project2 𝔩, (toR C * Z).trace = 0 := fun Z hDataZ => by
    induction hDataZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact (congrArg Matrix.trace (toR_mul5 C A)).symm.trans (by rw [trace_toR, o A hA, Rat.cast_zero])
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine sub_eq_zero.1 ((overflow_le_bucket_capacity g 𝔩 τ hl.1.1).2.1 _ hTauCommMem fun Z hDataZ => ?_)
  induction hDataZ using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := o' _ (hl.1.1.2.2 A hA)
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (toR C * toR A), ← mul_assoc] at this
    rw [sub_mul, trace_sub, ← neg_sub, neg_eq_zero]
    exact this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

theorem isNearInteger_of_scaled {D N : ℕ} (h : 0 < D) {A B : MatrixFamily g ℤ} (c : CongruentMod (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    CongruentMod N A B := fun i j => by
  have := c i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) this

theorem maps_lie_algebra_to_self (l1 : coefficientNorm2) (localUniformization3 : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (hBlock5 : BlockLieProducts) (c0 : ArithmeticComputability) (g2 : HodgeDecomposition) (hComp10 : ValuationFieldModels)
    (hDoubleG : PeriodMatrixStructure) {σ : ℂ ≃+* ℂ} {τ : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (mk : GaloisCompatibleData σ τ τ u)
    (h4 : CongruentMod 4 (u 4) 1 ∨ CongruentMod 4 (u 4) (-1)) {𝔥 : Lie g} (a : IsCommutingModCentralizer 𝔥 τ) : IsModularlyIntertwined u 𝔥 𝔥 := by
  intro N hPos13 A hA
  obtain ⟨𝔩, hl⟩ := (hDoubleG g τ mk.src).2.2.1
  have le : 𝔩 ≤ 𝔥 := hl.2.1.trans (((localUniformization3 g).2.2.2.2 τ mk.src).2 𝔥 a.1.2.2)
  obtain ⟨D, hDSpec, hD⟩ := (overflow_le_bucket_capacity g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨B, hB, o⟩ := hD A
  have p : 0 < D * N := by positivity
  have hMapSubEq : intToRat ((D : ℤ) • A - B) = (D : ℚ) • intToRat A - intToRat B := by rw [toRat_sub, toRat_zsmul, Int.cast_natCast]
  have hMapSubMem : intToRat ((D : ℤ) • A - B) ∈ 𝔥 := hMapSubEq ▸ sub_mem (𝔥.smul_mem _ hA) (le hB)
  have hCongruenceDN : CongruentMod (D * N) _ _ := g2 g σ τ u mk h4 _ p ((D : ℤ) • A - B) (by
    have := commutes_with_complex_structure l1 overflow_le_bucket_capacity energyBounds localUniformization3 hBlock5 a hl hMapSubMem (hMapSubEq ▸ o)
    rw [neg_mul, mul_neg]; exact congrArg Neg.neg this)
  obtain ⟨B', hB', hRelation31⟩ := (hComp10 g σ τ u _ mk p).2 𝔩 hl B hB
  replace hRelation31 : CongruentMod (D * N) _ _ := hRelation31
  have c1 : CongruentMod (D * N) ((D : ℤ) • (u (D * N) * A)) ((B' + ((D : ℤ) • A - B)) * u (D * N)) := by
    rw [matrix_congr_iff_exists_smul] at hRelation31 hCongruenceDN ⊢
    rw [add_mul, map_add, ← hRelation31, ← hCongruenceDN, ← map_add, ← mul_add, add_sub_cancel, mul_smul_comm]
  obtain ⟨u', -, hu⟩ := (c0 g σ τ τ u mk).1
  have c2 : ∀ i j, (D : ℤ) ∣ (B' + ((D : ℤ) • A - B)) i j := fun i j => by
    have e := congrMod_mul (matrix_congr_refl _ (B' + ((D : ℤ) • A - B))) (hu _ p).2.1
    rw [← mul_assoc] at e
    have := matrix_congr_of_dvd (Dvd.intro N rfl) (matrix_congr_trans (congrMod_mul c1 (matrix_congr_refl _ (u' (D * N)))) e) i j
    rw [mul_one, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact (dvd_sub_right (Dvd.intro _ rfl)).1 this
  choose E hE using c2
  have hMatrixSumEq : B' + ((D : ℤ) • A - B) = (D : ℤ) • Matrix.of E := by ext i j; exact hE i j
  refine ⟨Matrix.of E, ?_, ?_⟩
  · have m : intToRat (B' + ((D : ℤ) • A - B)) ∈ 𝔥 := toRat_add B' _ ▸ add_mem (le hB') hMapSubMem
    rw [hMatrixSumEq, toRat_zsmul] at m
    have := 𝔥.smul_mem ((D : ℤ) : ℚ)⁻¹ m
    rwa [inv_smul_smul₀ (by positivity)] at this
  · rw [hMatrixSumEq, smul_mul_assoc] at c1
    have co := mk.action_entry_compatible N (D * N) p (Dvd.intro_left D rfl)
    exact matrix_congr_trans (congrMod_mul co (matrix_congr_refl _ A))
      (matrix_congr_trans (isNearInteger_of_scaled hDSpec c1) (congrMod_mul (matrix_congr_refl _ _) (matrix_congr_symm co)))

theorem trace_projection_mul2 {𝔥 : Lie g} {D : ℕ} {v : TensorMatrix g ℤ} (p : IsCellProjection 𝔥 D v) (A : MatrixFamily g ℤ) {Y : MatrixFamily g ℤ} (h : intToRat Y ∈ 𝔥) :
    (map_mem2 v A * Y).trace = D * (A * Y).trace := by
  have := (p.2 A).2 _ h
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, ← rat_matrix_mul, ← rat_matrix_mul, trace_intCast3, trace_intCast3, sub_eq_zero,
    smul_eq_mul] at this
  exact_mod_cast this.symm
theorem congr_tensor_map {N : ℕ} (v : TensorMatrix g ℤ) {A B : MatrixFamily g ℤ} (h : CongruentMod N A B) : CongruentMod N (map_mem2 v A) (map_mem2 v B) := fun i j => by
  simp only [map_mem2, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun q _ => mul_sub (v _ q) _ _ ▸ (h q.1 q.2).mul_left _

theorem intertwine_projection_congr {u u' : ℕ → MatrixFamily g ℤ} (action_entry_compatible : ∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u N) (u N'))
    (inv : ∀ N, 0 < N → CongruentMod N (u' N * u N) 1 ∧ CongruentMod N (u N * u' N) 1) {𝔥 hPrime7 : Lie g} (k : IsModularlyIntertwined u 𝔥 hPrime7)
    (k' : IsModularlyIntertwined u' hPrime7 𝔥) {D : ℕ} {v v' : TensorMatrix g ℤ} (p : IsCellProjection 𝔥 D v) (p' : IsCellProjection hPrime7 D v') {N : ℕ} (hPos13 : 0 < N)
    {A B : MatrixFamily g ℤ} (h : CongruentMod N (u N * A) (B * u N)) : CongruentMod N (u N * map_mem2 v A) (map_mem2 v' B * u N) := by
  have q : 0 < D * N := Nat.mul_pos p.1 hPos13
  have d : N ∣ D * N := Dvd.intro_left D rfl
  have co := action_entry_compatible N _ q d
  obtain ⟨hInvLeft, hInvRight⟩ := inv _ q
  obtain ⟨E, hE, hECongruence⟩ := k _ q (map_mem2 v A) (p.2 A).1
  have hLift := k' _ q
  generalize u (D * N) = U at *
  generalize u' (D * N) = U' at *
  have hRelation31 : CongruentMod N (U * A * U') B := by
    have a := matrix_congr_iff_exists_smul.1 h
    have b := matrix_congr_iff_exists_smul.1 (matrix_congr_of_dvd d hInvRight)
    rw [matrix_congr_iff_exists_smul] at co ⊢
    simp only [map_mul, map_one] at *
    rw [co] at a
    rw [a, mul_assoc, b, mul_one]
  have mZ : intToRat (E - map_mem2 v' (U * A * U')) ∈ hPrime7 := toRat_sub E _ ▸ sub_mem hE (p'.2 _).1
  have hECongruentModN : CongruentMod N E (map_mem2 v' (U * A * U')) := fun i j => by
    obtain ⟨Y', hY', hYCongruence⟩ := hLift _ (p'.2 (single j i 1)).1
    have t1 := trace_projection_mul2 p' (single j i 1) mZ
    have t2 := trace_projection_mul2 p' (U * A * U') (p'.2 (single j i 1)).1
    have hTracePair := trace_projection_mul2 p A hY'
    generalize map_mem2 v' (single j i 1) = Y at *
    have hDNDvdTrace : ((D * N : ℕ) : ℤ) ∣ (Y * (E - map_mem2 v' (U * A * U'))).trace := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, trace_mul_comm, sub_mul, trace_sub, t2]
      have s : ∀ X : MatrixFamily g ℤ, (((U * X * U' * Y).trace : ℤ) : ZMod (D * N)) = ((X * Y').trace : ℤ) := fun X => by
        rw [← trace_gather_eq, ← trace_gather_eq, mul_assoc, mul_assoc, map_mul, trace_mul_comm, map_mul, matrix_congr_iff_exists_smul.1 hYCongruence, mul_assoc,
          map_mul, mul_assoc, ← map_mul _ U', matrix_congr_iff_exists_smul.1 hInvLeft, map_one, mul_one, map_mul]
      have s2 : (((E * Y).trace : ℤ) : ZMod (D * N)) = ((U * map_mem2 v A * U' * Y).trace : ℤ) := by
        rw [← trace_gather_eq, ← trace_gather_eq, map_mul _ _ Y, map_mul _ _ Y, map_mul _ _ U', matrix_congr_iff_exists_smul.1 hECongruence, map_mul, mul_assoc _ (gatherAt _ U),
          ← map_mul _ U, matrix_congr_iff_exists_smul.1 hInvRight, map_one, mul_one]
      rw [Int.cast_sub, Int.cast_mul, s2, s, s, hTracePair, Int.cast_mul, sub_self]
    rw [t1, trace_single_mul, one_smul, Nat.cast_mul] at hDNDvdTrace
    exact Int.dvd_of_mul_dvd_mul_left (by have := p.1; positivity) hDNDvdTrace
  exact matrix_congr_trans (congrMod_mul co (matrix_congr_refl _ _)) (matrix_congr_trans (matrix_congr_of_dvd d hECongruence)
    (congrMod_mul (matrix_congr_trans hECongruentModN (congr_tensor_map v' hRelation31)) (matrix_congr_symm co)))

theorem isNearInteger_map_of_isNearInteger (l1 : coefficientNorm2) (localUniformization3 : LocalUniformization) (overflow_le_bucket_capacity : SpecialLieStructure) (energyBounds : SubvarietyBasicProperties) (hBlock5 : BlockLieProducts) (c0 : ArithmeticComputability) (g2 : HodgeDecomposition) (hComp10 : ValuationFieldModels)
    (hDoubleG : PeriodMatrixStructure) {σ : ℂ ≃+* ℂ} {τ : CoordinateFamily g} {u : ℕ → MatrixFamily g ℤ} (mk : GaloisCompatibleData σ τ τ u)
    (h4 : CongruentMod 4 (u 4) 1 ∨ CongruentMod 4 (u 4) (-1)) {𝔥 : Lie g} (a : IsCommutingModCentralizer 𝔥 τ) {D : ℕ} {v : TensorMatrix g ℤ} (p : IsCellProjection 𝔥 D v)
    {N : ℕ} (hPos13 : 0 < N) {A B : MatrixFamily g ℤ} (h : CongruentMod N (u N * A) (B * u N)) :
    CongruentMod N (u N * map_mem2 v A) (map_mem2 v B * u N) := by
  obtain ⟨u', mk', hu⟩ := (c0 g σ τ τ u mk).1
  refine intertwine_projection_congr mk.action_entry_compatible (fun N h => ⟨(hu N h).1, (hu N h).2.1⟩)
    (maps_lie_algebra_to_self l1 localUniformization3 overflow_le_bucket_capacity energyBounds hBlock5 c0 g2 hComp10 hDoubleG mk h4 a)
    (maps_lie_algebra_to_self l1 localUniformization3 overflow_le_bucket_capacity energyBounds hBlock5 c0 g2 hComp10 hDoubleG mk' (h4.imp (fun h => ?_) fun h => ?_) a) p p hPos13 h
  all_goals
    have e := matrix_congr_iff_exists_smul.1 (hu 4 (by norm_num)).1
    rw [matrix_congr_iff_exists_smul] at h ⊢
    rw [map_mul, h] at e
    simpa [neg_eq_iff_eq_neg] using e

end Siegel2.FrobeniusInputs
