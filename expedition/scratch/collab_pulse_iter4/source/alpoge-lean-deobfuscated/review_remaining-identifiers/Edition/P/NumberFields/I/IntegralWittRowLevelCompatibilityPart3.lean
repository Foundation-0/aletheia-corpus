/- Reading edition
Proves level compatibility for frame rows congruent to integer rows by eliminating higher
powers of p and commuting reduction with integer linear combinations.
-/

import P.NumberFields.C.CrossLevelResidueFrameReductionsPart3

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.AuxiliaryEstimates
open AuxiliaryTheory AuxiliaryTheory.GrowthScaleModels MetricCone AuxiliaryTheory.CoordinateModels ArithmeticCore.NumberFields
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure LevelVector LinearGroup basisVector ResidueClosureModel WeightedSupportSystem Core)

namespace IntegralRowLevelCompatibility
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem coeff_zero_eq_of_prime_pow_dvd_sub2 {i : ℕ} (hi : i ≠ 0) {x y : ResidueClosureWittVectors p} (h : (p : ResidueClosureWittVectors p) ^ i ∣ x - y) : x.coeff 0 = y.coeff 0 := by
  obtain ⟨c, hc⟩ := h
  have e := congrArg WittVector.constantCoeff hc
  rw [map_sub, map_mul, map_pow, map_natCast, CharP.cast_eq_zero, zero_pow hi, zero_mul, sub_eq_zero] at e
  exact e

theorem isUnit_intCast_of_witt_coeff_ne_zero {z : ℤ} (hz : ((z : ResidueClosureWittVectors p)).coeff 0 ≠ 0) (N : ℕ) : IsUnit (z : ZMod (p ^ (N + 1))) := by
  have hz' : (z : PrimeFieldClosure p) ≠ 0 := by
    have e : ((z : ResidueClosureWittVectors p)).coeff 0 = (z : PrimeFieldClosure p) := map_intCast (WittVector.constantCoeff (p := p) (R := PrimeFieldClosure p)) z
    rwa [e] at hz
  rw [PrimeCoordinates.isUnit_iff_digit_zero_ne_zero, PrimeCoordinates.slotCompression, pow_zero, Nat.div_one, ZMod.natCast_val,
    ZMod.cast_intCast (dvd_pow_self p N.succ_ne_zero)]
  intro h0
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
  exact hz' ((CharP.intCast_eq_zero_iff (PrimeFieldClosure p) p z).2 h0)

theorem nondegenerate_unit_matrix_transform {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) :
    Uniform2 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (↑ha.unit⁻¹ * y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same, ← mul_assoc,
      ha.mul_val_inv, one_mul]⟩
  exact hDataZ.comp (PrimeCoordinates.uniform_fibers_surjective_add_hom f hf)

theorem is_frame_one3 : IsFrame2 (1 : Matrix Unit Unit (ResidueClosureWittVectors p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem isFrame_row_single_of_coeff_ne_zero {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → ResidueClosureWittVectors p) (hr : (r a).coeff 0 ≠ 0) :
    IsFrame2 (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (ResidueClosureWittVectors p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → ResidueClosureWittVectors p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IsFrame2
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Pi.single_apply, hab, ite_false,
      WittVector.zero_coeff, mul_zero, add_zero] at ha
    exact (mul_eq_zero.1 ha).resolve_right hr
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {W : ResidueClosureModel p} {ζ : PrimePowerCombination W n} {ξ : WittFrameCombination W n} {κ : ℝ}

theorem combination_int_row_eq_linear_combination (F : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : IsUnit (L a : ZMod (p ^ n))) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : ResidueClosureWittVectors p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d hDataZ (nondegenerate_unit_matrix_transform hDataZ L ha) is_frame_one3
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (nondegenerate_unit_matrix_transform hDataZ L ha)] at h
  rw [h]
  rfl

theorem comb_first_row_of_two (F : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) (r s : A → ResidueClosureWittVectors p) (hw : IsFrame2 (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ hDataZ hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem comb_add_p_pow_single_of_lt (F : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) (r : A → ResidueClosureWittVectors p) (hr : (r a).coeff 0 ≠ 0) (x : ResidueClosureWittVectors p)
    {i : ℕ} (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => r + ((p : ResidueClosureWittVectors p) ^ i * x) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  have hr' : ((r + ((p : ResidueClosureWittVectors p) ^ i * x) • Pi.single b 1 : A → ResidueClosureWittVectors p) a).coeff 0 ≠ 0 := by
    simpa [Pi.single_apply, hab] using hr
  have hShiftedSingleBound : ∀ k, level2 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + i) ≤
      level2 (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold level2
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.shearMatrix Z (Matrix.of ![r, Pi.single b 1]) _ 0 1 i x (by decide) hDataZ (isFrame_row_single_of_coeff_ne_zero hab r hr) hShiftedSingleBound
  have row : (Matrix.of ![r, Pi.single b 1]).updateRow 0
      ((Matrix.of ![r, Pi.single b 1]) 0 + ((p : ResidueClosureWittVectors p) ^ i * x) • (Matrix.of ![r, Pi.single b 1]) 1) =
      Matrix.of ![r + ((p : ResidueClosureWittVectors p) ^ i * x) • Pi.single b 1, Pi.single b 1] := by
    ext α l
    fin_cases α <;> simp
  rw [row] at sh
  rw [← comb_first_row_of_two F hDataZ _ _ (isFrame_row_single_of_coeff_ne_zero hab r hr), ← sh, comb_first_row_of_two F hDataZ _ _ (isFrame_row_single_of_coeff_ne_zero hab _ hr')]

theorem comb_eq_integral_row_of_congr (F : WittFrameCombinationLaws ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → SampleDomain → ZMod (p ^ n)}
    (hDataZ : Uniform2 fun ω α => Z α ω) (w : A → ResidueClosureWittVectors p) (r : A → ℤ) {k₀ : A} (hk₀ : (w k₀).coeff 0 ≠ 0) {i : ℕ}
    (hi : i ≠ 0) (hwr : ∀ k, (p : ResidueClosureWittVectors p) ^ i ∣ w k - r k) (j : Fin n) (hj : (j : ℕ) < i) :
    ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ β => (r β : ResidueClosureWittVectors p)) (Pi.single ((), j) 1) := by
  have hc : IsUnit (w k₀) := WittVector.isUnit_of_coeff_zero_ne_zero _ hk₀
  have hrc : ((r k₀ : ResidueClosureWittVectors p)).coeff 0 = (w k₀).coeff 0 := (coeff_zero_eq_of_prime_pow_dvd_sub2 hi (hwr k₀)).symm
  obtain ⟨v, hRightInverse⟩ : ∃ v : ResidueClosureWittVectors p, w k₀ * v = 1 := ⟨_, hc.mul_val_inv⟩
  obtain ⟨u, hUEq⟩ : ∃ u : ResidueClosureWittVectors p, u = (r k₀ : ResidueClosureWittVectors p) * v := ⟨_, rfl⟩
  have huc : u * w k₀ = r k₀ := by rw [hUEq, mul_assoc, mul_comm v, hRightInverse, mul_one]
  have hu : IsUnit u := by
    refine WittVector.isUnit_of_coeff_zero_ne_zero u fun h0 => hk₀ ?_
    have e := congrArg WittVector.constantCoeff huc
    rw [map_mul] at e
    change u.coeff 0 * (w k₀).coeff 0 = ((r k₀ : ResidueClosureWittVectors p)).coeff 0 at e
    rw [h0, zero_mul, hrc] at e
    exact e.symm
  have hw : IsFrame2 (Matrix.of fun _ : Unit => w) :=
    linearIndependent_unique_iff.2 fun h => hk₀ (by simpa using congrFun h k₀)
  have scale : ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) :=
    F.unit Z (Matrix.of fun _ : Unit => w) (Pi.single ((), j) 1) (fun _ => u) hDataZ hw fun _ => hu
  rw [← scale]
  have hd : ∀ k, (p : ResidueClosureWittVectors p) ^ i ∣ (r k : ResidueClosureWittVectors p) - u * w k := by
    intro k
    have e : (r k : ResidueClosureWittVectors p) - u * w k = -(w k - r k) + (w k₀ - r k₀) * v * w k := by
      linear_combination (-(w k)) * hUEq + (-(w k)) * hRightInverse
    rw [e]
    exact (hwr k).neg_right.add (((hwr k₀).mul_right _).mul_right _)
  choose y hy using hd
  obtain ⟨x, hx⟩ : ∃ x : A → ResidueClosureWittVectors p, x = fun k => if k = k₀ then 0 else y k := ⟨_, rfl⟩
  have hx₀ : x k₀ = 0 := by simp [hx]
  have hConstCoeffNeZero : (u * w k₀).coeff 0 ≠ 0 := by
    rw [huc, hrc]
    exact hk₀
  have step : ∀ T : Finset A, ξ Z (Matrix.of fun _ : Unit =>
      (fun k => u * w k) + ∑ b ∈ T, ((p : ResidueClosureWittVectors p) ^ i * x b) • Pi.single b 1) (Pi.single ((), j) 1) =
      ξ Z (Matrix.of fun _ : Unit => fun k => u * w k) (Pi.single ((), j) 1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert b T hBetaT2 ih =>
      rw [Finset.sum_insert hBetaT2, add_left_comm, add_comm (((p : ResidueClosureWittVectors p) ^ i * x b) • Pi.single b 1)]
      by_cases hb : b = k₀
      · subst hb
        rw [hx₀, mul_zero, zero_smul, add_zero, ih]
      · have zero : (∑ b' ∈ T, ((p : ResidueClosureWittVectors p) ^ i * x b') • (Pi.single b' 1 : A → ResidueClosureWittVectors p)) k₀ = 0 := by
          rw [Finset.sum_apply]
          refine Finset.sum_eq_zero fun b' _ => ?_
          by_cases e : b' = k₀
          · subst e
            simp [hx₀]
          · simp [Ne.symm e]
        rw [comb_add_p_pow_single_of_lt F hDataZ (Ne.symm hb) _ (by rw [Pi.add_apply, zero, add_zero]; exact hConstCoeffNeZero) _ j hj, ih]
  rw [← step Finset.univ]
  congr 2
  funext _ k
  simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  by_cases hk : k = k₀
  · subst hk
    rw [hx₀, mul_zero, add_zero]
    exact huc
  · rw [show x k = y k by simp [hx, hk], ← hy k]
    ring

end Rule

theorem reduce_sum_intCast_mul {A : Type} [Fintype A] {j N : ℕ} (h : j ≤ N) (L : A → ℤ) (Z : A → ZMod (p ^ N)) :
    PrimeCoordinates.reduce2 p j (∑ β, (L β : ZMod (p ^ N)) * Z β) = ∑ β, (L β : ZMod (p ^ j)) * PrimeCoordinates.reduce2 p j (Z β) := by
  simp only [PrimeCoordinates.reduce_eq_castHom h, map_sum, map_mul, map_intCast]

section Dense
variable [NeZero p] {W : ResidueClosureModel p} {D : WeightedSupportSystem W} (S : Scheme2 D) (U : Set ℝ) [W.IsDense]

theorem single_comb_reduce_level (hγ : isWindowWeight p (indicatorWeight U)) {m o : ℕ} (ho : o < m + 1) {L : SampleDomain → ZMod (p ^ (m + 1))}
    (hL : Uniform2 fun ω (_ : Unit) => L ω) :
    S.primePowerCombination (indicatorWeight U) (o + 1) (fun _ : Unit => fun ω => PrimeCoordinates.reduce2 p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.primePowerCombination (indicatorWeight U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : Uniform2 fun ω (_ : Unit) => PrimeCoordinates.reduce2 p (o + 1) (L ω) :=
    nondegenerate_coord_reduction hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.weightedGeneratorSum_single hγ hL', S.weightedGeneratorSum_single hγ hL, Fin.val_last]
  rw [← S.generator_up (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end IntegralRowLevelCompatibility

open IntegralRowLevelCompatibility in
theorem integral_row_level_compatibility : IntegralRowLevelCompatibility := by
  intro p _ _ W _ D S U lam m _ _ ok o ho ξ xiParam hξ hXiSpec A _ _ Z w hDataZ hw hr
  choose r hr using hr
  obtain ⟨k₀, hk₀⟩ : ∃ k, (w () k).coeff 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact (linearIndependent_unique_iff.1 hw) (funext fun k => h k)
  have hrk : ((r k₀ : ResidueClosureWittVectors p)).coeff 0 ≠ 0 := by
    rwa [← coeff_zero_eq_of_prime_pow_dvd_sub2 (Nat.succ_ne_zero o) (hr k₀)]
  have hZ' : Uniform2 fun ω α => PrimeCoordinates.reduce2 p (o + 1) (Z α ω) :=
    nondegenerate_coord_reduction hDataZ (k := fun _ => o + 1) fun _ => by omega
  have low := hXiSpec.1.1.congr (fun α ω => PrimeCoordinates.reduce2 p (o + 1) (Z α ω)) w (Matrix.of fun _ β => (r β : ResidueClosureWittVectors p))
    (Pi.single ((), Fin.last o) 1) hZ' hw fun _ l => hr l
  have h1 := low.trans (combination_int_row_eq_linear_combination hXiSpec.2 hZ' r (isUnit_intCast_of_witt_coeff_ne_zero hrk o) _)
  have h2 := (comb_eq_integral_row_of_congr hξ.2 hDataZ (w ()) r hk₀ (Nat.succ_ne_zero o) hr ⟨o, ho⟩ (by simp)).trans
    (combination_int_row_eq_linear_combination hξ.2 hDataZ r (isUnit_intCast_of_witt_coeff_ne_zero hrk m) _)
  have e : (fun ω => ∑ β, (r β : ZMod (p ^ (o + 1))) * PrimeCoordinates.reduce2 p (o + 1) (Z β ω)) =
      fun ω => PrimeCoordinates.reduce2 p (o + 1) (∑ β, (r β : ZMod (p ^ (m + 1))) * Z β ω) :=
    funext fun ω => (reduce_sum_intCast_mul (by omega) r fun β => Z β ω).symm
  rw [e] at h1
  exact h1.trans ((single_comb_reduce_level S U ok.pf ho (nondegenerate_unit_matrix_transform hDataZ r (isUnit_intCast_of_witt_coeff_ne_zero hrk m))).trans h2.symm)

end ArithmeticCore.NumberFields.AuxiliaryEstimates
