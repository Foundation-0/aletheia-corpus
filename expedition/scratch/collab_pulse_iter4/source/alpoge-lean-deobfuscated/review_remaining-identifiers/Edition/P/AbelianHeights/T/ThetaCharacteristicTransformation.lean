/- Reading edition
Expresses theta derivatives with characteristics as phase-weighted lattice sums, tracks
lattice shifts and characteristic permutations, and derives transformation laws for theta
constants, gradients and paired products under a symplectic transformation.
-/

import P.AbelianHeights.H.HarmonicPairingThetaSeries
import P.Periods.T.ThetaChangesAlongPeriodTransformations

noncomputable section
namespace ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ThetaTransformationExists
open Transcendence.K PeriodLatticeRealization Matrix Complex MvPolynomial ArithmeticCore.AbelianHeights2

variable {g M : ℕ} {Ω W : Matrix (Fin g) (Fin g) ℂ} {T : ShiftCompatibleCorrespondence (Fin g)} {κ : ℂ}

def thetaSum (Ω : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) (z : Fin g → ℂ) : ℂ :=
  ∑' l, ex (2 * (characteristicShift a l ⬝ᵥ z)) * term Ω a l

theorem translate_eq_thetaSum (h : Ω.IsSymm) (c a : V (Fin g)) :
    translateWitt 1 c (thetaChar Ω) a = ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a) * thetaSum Ω c (remaining_condition Ω a) := by
  rw [translateWitt, ofReal_one, one_mul, ← jets_none_eq_theta h, jet_eq_truncatedFamily_chart, thetaSum, ← tsum_mul_left, ← tsum_mul_left]
  exact tsum_congr fun l => by simp only [Option.elim, one_mul]; rw [theta_term_translate h c a l]

theorem thetaDeriv_eq_phase_tsum (s : Multiset (Fin g)) (z : Fin g → ℂ) (b : LayeredIndex (Fin g) M) :
    weightedThetaSeries2 s M Ω z b = thetaCharacteristicPhase b * ∑' l, multisetMonomial s (fun j => (l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M) *
      (ex (2 * (characteristicShift (point2 b) l ⬝ᵥ z)) * term Ω (point2 b) l) := by
  rw [weightedThetaSeries2, weightedShiftedThetaSum, ← tsum_mul_left]
  refine tsum_congr fun l => ?_
  have e : (fun j => (((l j : ℝ) + ((b.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) = characteristicShift (point2 b) l := by
    funext j; simp [characteristicShift, point2]
  have k : 2 * (characteristicShift (point2 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M) =
      hcLe2 (point2 b).1 ⬝ᵥ hcLe2 (point2 b).2 + (fun i => 2 * (l i : ℂ) + (point2 b).1 i) ⬝ᵥ hcLe2 (point2 b).2 := by
    simp only [dotProduct, characteristicShift, hcLe2, point2, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by push_cast; ring
  have k' : (characteristicShift (point2 b) l ⬝ᵥ fun j => z j + ((b.2 j : ℕ) : ℂ) / M) =
      characteristicShift (point2 b) l ⬝ᵥ z + characteristicShift (point2 b) l ⬝ᵥ fun j => ((b.2 j : ℕ) : ℂ) / M := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib]
  simp only [thetaExpTerm]
  rw [e, thetaCharacteristicPhase, term, ← ex_add2, mul_left_comm, ← ex_add2, ex, k']
  congr 2
  linear_combination (Real.pi * I : ℂ) * k

theorem thetaDeriv_zero_eq_phase_sum (z : Fin g → ℂ) (b : LayeredIndex (Fin g) M) :
    weightedThetaSeries2 0 M Ω z b = thetaCharacteristicPhase b * thetaSum Ω (point2 b) z := by
  rw [thetaDeriv_eq_phase_tsum, thetaSum]
  simp [multisetMonomial]

theorem thetaDeriv_single_eq_jets (j : Fin g) (b : LayeredIndex (Fin g) M) :
    weightedThetaSeries2 {j} M Ω 0 b = thetaCharacteristicPhase b * jets Ω (point2 b) (some j) := by
  rw [thetaDeriv_eq_phase_tsum, jet_eq_truncatedFamily_chart]
  congr 1
  refine tsum_congr fun l => ?_
  simp [multisetMonomial, characteristicShift, point2, ex_zero2]

theorem jets_translate_lattice (a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) (j : Option (Fin g)) :
    jets Ω (a + localShiftPoint l) j = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (localShiftPoint l)) * jets Ω a j := by
  rw [jet_eq_truncatedFamily_chart, jet_eq_truncatedFamily_chart, ← (Equiv.addRight l.1).tsum_eq (fun n => j.elim 1 (characteristicShift a n) * term Ω a n),
    ← tsum_mul_left]
  refine tsum_congr fun n => ?_
  have e : characteristicShift (a + localShiftPoint l) n = characteristicShift a (n + l.1) := by
    funext i; simp [characteristicShift, localShiftPoint]; ring
  have e' : (fun i => 2 * (n i : ℂ) + (a + localShiftPoint l).1 i) ⬝ᵥ hcLe2 (a + localShiftPoint l).2 =
      ((l.1 ⬝ᵥ l.2 : ℤ) + sym a (localShiftPoint l)) + (fun i => 2 * ((n + l.1) i : ℂ) + a.1 i) ⬝ᵥ hcLe2 a.2 +
        2 * (n ⬝ᵥ l.2 : ℤ) := by
    simp only [dotProduct, sym, hcLe2, localShiftPoint, Prod.fst_add, Prod.snd_add, Pi.add_apply]
    push_cast
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [Equiv.coe_addRight, term, term, e, e', mul_left_comm, ← ex_add2, ← add_assoc, ex_add2 _ (2 * _),
    ex_two_mul_int, mul_one, add_left_comm]

theorem translate_shift_lattice (h : W.IsSymm) (c a : V (Fin g)) (l : (Fin g → ℤ) × (Fin g → ℤ)) :
    translateWitt 1 (c + localShiftPoint l) (thetaChar W) a = ex ((l.1 ⬝ᵥ l.2 : ℤ) + sym c (localShiftPoint l)) * translateWitt 1 c (thetaChar W) a := by
  have e := quadratic_jet_add_lattice (Ω := W) (a + c) l none
  rw [quadratic_jet_none_eq_theta_char h, quadratic_jet_none_eq_theta_char h] at e
  rw [translateWitt, translateWitt, ← add_assoc, e, ← mul_assoc, ← mul_assoc, ← PiIExponential.ex_add, ← PiIExponential.ex_add]
  congr 2
  rw [PiIExponential.sym_add_left, PiIExponential.sym_add_left, PiIExponential.sym_antisymm (localShiftPoint l) a]
  push_cast
  ring

theorem exists_char_permutation_lift (T : ShiftCompatibleCorrespondence (Fin g)) (hM : M ≠ 0) (h₄ : 4 ∣ M) :
    ∃ (s : CharacteristicPermutation g M) (l : LayeredIndex (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)), (∀ b,
      T.map (point2 b) + scaledShiftPoint 2 T.cellsFromWires = point2 (s.map b) + localShiftPoint (l b) ∧
      s.phase b = thetaCharacteristicPhase b * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map (point2 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (point2 (s.map b)) (localShiftPoint (l b))) / thetaCharacteristicPhase (s.map b)) ∧
      ∀ b, CongruentModLattice (M / 2) (point2 b) 0 → CongruentModLattice (M / 2) (point2 (s.map b)) 0 := by
  have h₂ : Even M := (even_iff_two_dvd.2 (dvd_trans (by norm_num) h₄))
  obtain ⟨γ, hγ, hφ⟩ := T.exists_shift_transform
  have h₁ (b : LayeredIndex (Fin g) M) : ∃ (b' : LayeredIndex (Fin g) M) (l : _), γ.map (point2 b) = point2 b' + localShiftPoint l := by
    obtain ⟨b', l, e⟩ := (((γ.reducesTo_map M _ _).2 (layered_point_reduces_to_zero_of_dvd hM dvd_rfl b)).trans
      (γ.map_zero.of_level_two_of_even h₂ hM)).exists_point_of_nested_bound hM
    exact ⟨b', l, by simpa [scaledShiftPoint, sub_eq_iff_eq_add'] using e⟩
  choose σ l hσ using h₁
  have h₃ (b) : CongruentModLattice 1 (γ.map (point2 b)) (point2 (σ b)) := ⟨l b, by simp [hσ, scaledShiftPoint]⟩
  refine ⟨⟨σ, fun b => thetaCharacteristicPhase b * γ.phase (point2 b) * ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (point2 (σ b)) (localShiftPoint (l b))) /
    thetaCharacteristicPhase (σ b), fun b => ?_, fun b => ?_, fun χ hχ q hq => ?_⟩, l,
      fun b => ⟨by rw [← hγ, hσ], by dsimp only; rw [hφ]⟩, fun b hb => ?_⟩
  · obtain ⟨b', e⟩ := γ.exists_torsion_preimage_mod_lattice hM h₂ (layered_point_reduces_to_zero_of_dvd hM dvd_rfl b)
    exact ⟨b', index_eq_of_reduces_to_mod_one ((h₃ b').symm.trans e)⟩
  · have k (b : LayeredIndex (Fin g) M) : thetaCharacteristicPhase b ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 2 * M ^ 2 * 2 by ring, pow_mul, theta_phase_pow_eq_one2, one_pow]
    have k' : γ.phase (point2 b) ^ (4 * M ^ 2) = 1 := by
      rw [show 4 * M ^ 2 = 4 * M * M by ring, pow_mul, PiIExponential.torsionPoint_eq_inv_smul, ← scaledShiftPoint, γ.hPhasePow M _ h₂, one_pow]
    rw [div_pow, mul_pow, mul_pow, k, k, k', show 4 * M ^ 2 = 2 * M * (2 * M) by ring, pow_mul, phase_pow_eq_one2 hM]
    simp
  · obtain ⟨q, rfl⟩ := γ.map.surjective q
    obtain ⟨c, hc⟩ := hχ q ((γ.reducesTo_map 4 _ _).1 (hq.trans (γ.map_zero.of_level_two_of_even (by decide) four_ne_zero).symm))
    exact ⟨c, ((h₃ _).symm.of_dvd3 two_ne_zero (one_dvd 2)).trans ((γ.reducesTo_map 2 _ _).2 hc)⟩
  · have hM2 : M / 2 ≠ 0 := by omega
    have hE : Even (M / 2) := even_iff_two_dvd.2 (Nat.dvd_div_of_mul_dvd (by simpa using h₄))
    exact ((h₃ b).symm.of_dvd3 hM2 (one_dvd _)).trans
      (((γ.reducesTo_map (M / 2) _ _).2 hb).trans (γ.map_zero.of_level_two_of_even hE hM2))

theorem even_iff_reducesTo_half (hM : 0 < M) (h₂ : 2 ∣ M) (b : LayeredIndex (Fin g) M) :
    (∀ j, Even (b.1 j : ℕ) ∧ Even (b.2 j : ℕ)) ↔ CongruentModLattice (M / 2) (point2 b) 0 := by
  obtain ⟨k, rfl⟩ := h₂
  have hk : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [show 2 * k / 2 = k by omega]
  constructor
  · intro h
    refine ⟨(fun j => ((b.1 j : ℕ) / 2 : ℕ), fun j => ((b.2 j : ℕ) / 2 : ℕ)), ?_⟩
    have e (x : ℕ) (hx : Even x) : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (((x / 2 : ℕ) : ℤ) : ℝ) := by
      have h2 : ((x / 2 : ℕ) : ℝ) * 2 = x := by exact_mod_cast Nat.div_mul_cancel (even_iff_two_dvd.1 hx)
      rw [Int.cast_natCast, Nat.cast_mul, Nat.cast_ofNat, ← h2]
      field_simp
    ext j
    · simpa [point2, scaledShiftPoint, localShiftPoint] using e _ (h j).1
    · simpa [point2, scaledShiftPoint, localShiftPoint] using e _ (h j).2
  · rintro ⟨l, hl⟩ j
    have e (x : ℕ) (m : ℤ) (hx : (x : ℝ) / ((2 * k : ℕ) : ℝ) = (k : ℝ)⁻¹ * (m : ℝ)) : Even x := by
      have h1 : (x : ℝ) = 2 * m := by
        push_cast at hx
        field_simp at hx
        linarith
      have h2 : (x : ℤ) = 2 * m := by exact_mod_cast h1
      exact Int.even_coe_nat x |>.1 ⟨m, by omega⟩
    exact ⟨e _ (l.1 j) (by simpa [point2, scaledShiftPoint, localShiftPoint] using congrFun (congrArg Prod.fst hl) j),
      e _ (l.2 j) (by simpa [point2, scaledShiftPoint, localShiftPoint] using congrFun (congrArg Prod.snd hl) j)⟩

def transformPhaseExponent (T : ShiftCompatibleCorrespondence (Fin g)) (Ω W : Matrix (Fin g) (Fin g) ℂ) (a : V (Fin g)) : ℂ :=
  hcLe2 (T.map a).1 ⬝ᵥ remaining_condition W (T.map a) - hcLe2 a.1 ⬝ᵥ remaining_condition Ω a

theorem phaseExponent_neg_of_rotation (hPos22 : Ω.IsSymm) (hW : W.IsSymm) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, remaining_condition W (T.map a) = A *ᵥ remaining_condition Ω a) {a a' : V (Fin g)} (ha : remaining_condition Ω a' = I • remaining_condition Ω a) :
    transformPhaseExponent T Ω W a' = -transformPhaseExponent T Ω W a := by
  let β : V (Fin g) → V (Fin g) → ℂ := fun x y => hcLe2 (T.map x).1 ⬝ᵥ remaining_condition W (T.map y) - hcLe2 x.1 ⬝ᵥ remaining_condition Ω y
  have hβ (x y : V (Fin g)) : β x y = (hcLe2 (T.map x).1 ᵥ* A - hcLe2 x.1) ⬝ᵥ remaining_condition Ω y := by
    simp only [β, hA, dotProduct_mulVec, sub_dotProduct]
  have hsym (x y : V (Fin g)) : β x y = β y x := by
    simp only [β]
    rw [dotProduct_periodMap_swap hW (T.map x) (T.map y), dotProduct_periodMap_swap hPos22 x y, T.sym_map]
    ring
  calc transformPhaseExponent T Ω W a' = β a' a' := rfl
    _ = (hcLe2 (T.map a').1 ᵥ* A - hcLe2 a'.1) ⬝ᵥ (I • remaining_condition Ω a) := by rw [hβ, ha]
    _ = I * β a' a := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = I * β a a' := by rw [hsym]
    _ = I * ((hcLe2 (T.map a).1 ᵥ* A - hcLe2 a.1) ⬝ᵥ (I • remaining_condition Ω a)) := by rw [hβ, ha]
    _ = I * (I * β a a) := by rw [dotProduct_smul, smul_eq_mul, hβ]
    _ = -transformPhaseExponent T Ω W a := by rw [← mul_assoc, I_mul_I, neg_one_mul]; rfl

section FiniteDistribution
variable {s : CharacteristicPermutation g M} {l : LayeredIndex (Fin g) M → (Fin g → ℤ) × (Fin g → ℤ)}
  (hs : ∀ b, T.map (point2 b) + scaledShiftPoint 2 T.cellsFromWires = point2 (s.map b) + localShiftPoint (l b) ∧
      s.phase b = thetaCharacteristicPhase b * ex (sym (scaledShiftPoint 2 T.cellsFromWires) (T.map (point2 b))) *
        ex (((l b).1 ⬝ᵥ (l b).2 : ℤ) + sym (point2 (s.map b)) (localShiftPoint (l b))) / thetaCharacteristicPhase (s.map b))
include hs

theorem thetaDeriv_transform (h : T.IsThetaTransformation Ω W κ) (hPos22 : CellAssignment Ω) (hW : CellAssignment W) (a : V (Fin g)) (b : LayeredIndex (Fin g) M) :
    weightedThetaSeries2 0 M Ω (remaining_condition Ω a) b =
      κ * s.phase b * ex (transformPhaseExponent T Ω W a) * weightedThetaSeries2 0 M W (remaining_condition W (T.map a)) (s.map b) := by
  have e := h.translate_theta_transform2 (point2 b) a
  rw [(hs b).1, translate_shift_lattice hW.1, translate_eq_thetaSum hW.1, translate_eq_thetaSum hPos22.1] at e
  have hq : ex (transformPhaseExponent T Ω W a) * ex (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a) = ex (hcLe2 (T.map a).1 ⬝ᵥ remaining_condition W (T.map a)) := by
    rw [← ex_add2, transformPhaseExponent, sub_add_cancel]
  rw [← hq] at e
  have n0 : thetaCharacteristicPhase (s.map b) ≠ 0 := PiIExponential.ex_ne_zero _
  rw [thetaDeriv_zero_eq_phase_sum, thetaDeriv_zero_eq_phase_sum, (hs b).2]
  apply mul_left_cancel₀ (ex_ne_zero2 (hcLe2 a.1 ⬝ᵥ remaining_condition Ω a))
  field_simp
  linear_combination (thetaCharacteristicPhase b) * e

theorem thetaConstant_transform (h : T.IsThetaTransformation Ω W κ) (hPos22 : CellAssignment Ω) (hW : CellAssignment W) (b : LayeredIndex (Fin g) M) :
    thetaConstant M Ω b = κ * s.null W b := by
  have p0 (X : Matrix (Fin g) (Fin g) ℂ) : remaining_condition X (0 : V (Fin g)) = 0 := by
    funext i; simp [remaining_condition, hcLe2, mulVec, dotProduct]
  have e := thetaDeriv_transform hs h hPos22 hW 0 b
  rw [map_zero, p0, p0, transformPhaseExponent, map_zero, p0, p0, dotProduct_zero, sub_zero, ex_zero2,
    mul_one] at e
  rw [thetaConstant, theta_eq_weightedTheta_zero, e, CharacteristicPermutation.null, thetaConstant,
    theta_eq_weightedTheta_zero]
  ring

theorem thetaGrad_transform (h : T.IsThetaTransformation Ω W κ) (hPos22 : CellAssignment Ω) (hW : CellAssignment W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, remaining_condition W (T.map a) = A *ᵥ remaining_condition Ω a) (e : LayeredIndex (Fin g) M) (j : Fin g) :
    weightedThetaSeries2 {j} M Ω 0 e = κ * s.phase e * ∑ i, weightedThetaSeries2 {i} M W 0 (s.map e) * A i j := by
  have n0 : thetaCharacteristicPhase (s.map e) ≠ 0 := PiIExponential.ex_ne_zero _
  rw [thetaDeriv_single_eq_jets, h.first_theta_jet_transform hPos22 hW hA, (hs e).1]
  simp only [jets_translate_lattice, thetaDeriv_single_eq_jets, (hs e).2, mul_assoc, ← Finset.mul_sum]
  field_simp

theorem theta_pair_product_transform (h : T.IsThetaTransformation Ω W κ) (hPos22 : CellAssignment Ω) (hW : CellAssignment W) {A : Matrix (Fin g) (Fin g) ℂ}
    (hA : ∀ a, remaining_condition W (T.map a) = A *ᵥ remaining_condition Ω a) (c : LayeredIndex (Fin g) M × LayeredIndex (Fin g) M) (z : Fin g → ℂ) :
    weightedThetaSeries2 0 M Ω z c.1 * weightedThetaSeries2 0 M Ω (I • z) c.2 = κ ^ 2 * s.phase c.1 * s.phase c.2 *
      (weightedThetaSeries2 0 M W (A *ᵥ z) (s.map c.1) * weightedThetaSeries2 0 M W (I • (A *ᵥ z)) (s.map c.2)) := by
  obtain ⟨P, hP⟩ := hPos22.exists_differential_equiv_rat
  obtain ⟨a, rfl⟩ : ∃ a, remaining_condition Ω a = z := ⟨P.symm z, by rw [← hP]; exact P.apply_symm_apply z⟩
  obtain ⟨a', ha'⟩ : ∃ a', remaining_condition Ω a' = I • remaining_condition Ω a := ⟨P.symm _, by rw [← hP]; exact P.apply_symm_apply _⟩
  have e1 := thetaDeriv_transform hs h hPos22 hW a c.1
  have e2 := thetaDeriv_transform hs h hPos22 hW a' c.2
  rw [hA] at e1
  rw [hA, ha', mulVec_smul] at e2
  have k : ex (transformPhaseExponent T Ω W a) * ex (transformPhaseExponent T Ω W a') = 1 := by
    rw [phaseExponent_neg_of_rotation hPos22.1 hW.1 hA ha', ← ex_add2, add_neg_cancel, ex_zero2]
  rw [e1, e2]
  linear_combination (κ ^ 2 * s.phase c.1 * s.phase c.2 * weightedThetaSeries2 0 M W (A *ᵥ remaining_condition Ω a) (s.map c.1) *
    weightedThetaSeries2 0 M W (I • (A *ᵥ remaining_condition Ω a)) (s.map c.2)) * k

end FiniteDistribution

end ArithmeticCore.AbelianHeights2.VectorFiltrationSystem.ThetaTransformationExists
