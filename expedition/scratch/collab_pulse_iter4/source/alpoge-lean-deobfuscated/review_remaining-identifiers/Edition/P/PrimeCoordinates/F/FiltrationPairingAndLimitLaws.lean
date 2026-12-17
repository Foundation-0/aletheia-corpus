/- Reading edition
Develops pairing identities, equivalence and sum rules for filtration pairs, proves
convergence properties and derives a pairing inequality for compatible extremal pairs.
-/

module

public import P.PrimeCoordinates.C.CrossPairingOfEquivariantFiltrationPairs

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
open MetricCone CompleteCATZeroSpace EquivariantFiltrationPair
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M}
variable {A B C W X Y Z : EquivariantFiltrationPair a}
theorem pairing_comm2 (A B : EquivariantFiltrationPair a) : pairing4 A B = pairing4 B A := inner_comm _ _
theorem pairing_self (A : EquivariantFiltrationPair a) : pairing4 A A = norm2 (A.f 0) ^ 2 := inner_self _
theorem pairing_self_nonneg (A : EquivariantFiltrationPair a) : 0 ≤ pairing4 A A := by rw [pairing_self]; positivity
theorem pairing_smul_left (c : ℝ≥0) (A B : EquivariantFiltrationPair a) : pairing4 (c • A) B = c * pairing4 A B :=
  inner_smul_left2 c _ _
theorem pairing_smul_right (c : ℝ≥0) (A B : EquivariantFiltrationPair a) : pairing4 A (c • B) = c * pairing4 A B :=
  inner_smul_right2 c _ _
theorem pairing_congr_eqv {A' B' : EquivariantFiltrationPair a} (h : Eqv A A') (h' : Eqv B B') : pairing4 A B = pairing4 A' B' := by
  rw [pairing4, pairing4, h.1, h'.1]
theorem eqv_refl (A : EquivariantFiltrationPair a) : Eqv A A := ⟨rfl, rfl⟩
theorem eqv_symm (h : Eqv A B) : Eqv B A := ⟨h.1.symm, h.2.symm⟩
theorem eqv_trans (h : Eqv A B) (h' : Eqv B C) : Eqv A C := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
theorem eqv_smul (h : Eqv A B) (c : ℝ≥0) : Eqv (c • A) (c • B) :=
  ⟨congrArg (c • ·) h.1, congrArg (c • ·) h.2⟩
theorem sum_certificate_unique {Z' : EquivariantFiltrationPair a} (h : IsCompatibleSum X Y Z) (h' : IsCompatibleSum X Y Z') : Eqv Z Z' :=
  ⟨h.2.1.trans h'.2.1.symm, h.2.2.trans h'.2.2.symm⟩
theorem compatible_smul_left (h : Compatible3 A B) (c : ℝ≥0) : Compatible3 (c • A) B := by
  simpa only [EquivariantFiltrationPair.one_smul3] using h.smul c 1
theorem compatible_smul_right (h : Compatible3 A B) (c : ℝ≥0) : Compatible3 A (c • B) := by
  simpa only [EquivariantFiltrationPair.one_smul3] using h.smul 1 c
theorem pairing_sum_eq_add (h : IsCompatibleSum X Y Z) (hX : Compatible3 X W) (hY : Compatible3 Y W) :
    pairing4 W Z = pairing4 W X + pairing4 W Y := by
  rw [pairing_comm2 W Z, h.pairing4 hX hY, pairing_comm2 X, pairing_comm2 Y]
theorem sum_certificate_compatible_left (h : IsCompatibleSum X Y Z) : Compatible3 Z X := (Le.realizations_compatible ⟨Y, h⟩).symm
theorem sum_certificate_compatible_right (h : IsCompatibleSum X Y Z) : Compatible3 Z Y := sum_certificate_compatible_left h.symm
theorem dist_sq_eq_pairing_expansion (A B : EquivariantFiltrationPair a) :
    dist (A.f 0) (B.f 0) ^ 2 = pairing4 A A + pairing4 B B - 2 * pairing4 A B := by
  rw [dist_sq_eq_norm_sq_sub_inner, pairing_self, pairing_self]
theorem dist_h_eq_dist_f_of_compatible (h : Compatible3 A B) : dist (A.h 0) (B.h 0) = dist (A.f 0) (B.f 0) :=
  (sq_eq_sq₀ dist_nonneg dist_nonneg).1 (by
    rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, A.norm_H_eq (admissible_coordForm 0), B.norm_H_eq (admissible_coordForm 0),
      h.gram_H_H_same (admissible_coordForm 0)])
theorem eqv_of_pairing_expansion_nonpos (h : Compatible3 A B) (h0 : pairing4 A A + pairing4 B B - 2 * pairing4 A B ≤ 0) : Eqv A B := by
  have e : A.f 0 = B.f 0 := dist_eq_zero.1
    (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (dist_sq_eq_pairing_expansion A B ▸ h0) (sq_nonneg _)))
  exact ⟨e, dist_eq_zero.1 (by rw [dist_h_eq_dist_f_of_compatible h, e, dist_self])⟩
theorem sum_certificate_congr_eqv {X' Y' Z' : EquivariantFiltrationPair a} (h : IsCompatibleSum X Y Z) (hX : Eqv X X') (hY : Eqv Y Y')
    (hDataZ : Eqv Z Z') : IsCompatibleSum X' Y' Z' :=
  ⟨h.1.congr hX hY, by rw [← hDataZ.1, ← hX.1, ← hY.1]; exact h.2.1,
    by rw [← hDataZ.2, ← hX.2, ← hY.2]; exact h.2.2⟩
theorem sum_certificate_of_pairings (hAB : Compatible3 A B) (hAC : Compatible3 A C) (hBC : Compatible3 B C)
    (h₁ : pairing4 C A = pairing4 A A + pairing4 B A) (h₂ : pairing4 C B = pairing4 A B + pairing4 B B)
    (h₃ : pairing4 C C = pairing4 A C + pairing4 B C) : IsCompatibleSum A B C := by
  have s := is_sum_box hAB
  have e := eqv_of_pairing_expansion_nonpos (s.realizations_compatible hAC hBC).symm (by
    linarith [pairing_sum_eq_add s hAC hBC, s.pairing4 A.compatible_refl hAB.symm, s.pairing4 hAB B.compatible_refl,
      pairing_sum_eq_add s (sum_certificate_compatible_left s).symm (sum_certificate_compatible_right s).symm, pairing_comm2 A C,
      pairing_comm2 B C])
  exact ⟨hAB, e.1, e.2⟩
theorem sum_certificate_zero_smul_right (h : Compatible3 A B) : IsCompatibleSum A ((0 : ℝ≥0) • B) A :=
  ⟨compatible_smul_right h 0, by simp, by simp⟩
theorem eqv_zero_of_pairing_self_nonpos (h : Compatible3 A B) (h0 : pairing4 A A ≤ 0) : Eqv A ((0 : ℝ≥0) • B) :=
  eqv_of_pairing_expansion_nonpos (compatible_smul_right h 0) (by simpa [pairing_smul_left, pairing_smul_right] using h0)
theorem sum_certificate_difference {P D D' V R R' : EquivariantFiltrationPair a} (h : IsCompatibleSum P D R) (h' : IsCompatibleSum P D' R')
    (hV : IsCompatibleSum R V R') : IsCompatibleSum D V D' := by
  have hCompat := (hV.compatible_right_of_sum (sum_certificate_compatible_left h) (sum_certificate_compatible_left h')).symm
  have hCompatMid := h.compatible_right_of_sum hCompat hV.1
  have hCompatSymm := (h'.compatible_right_of_sum h.1 (h.compatible_right_of_sum (sum_certificate_compatible_left h').symm
    (sum_certificate_compatible_left hV).symm).symm).symm
  have hCompat10 := (h'.compatible_right_of_sum hCompat (sum_certificate_compatible_right hV)).symm
  have lin : ∀ U, Compatible3 P U → Compatible3 D U → Compatible3 V U → Compatible3 D' U →
      pairing4 D' U = pairing4 D U + pairing4 V U := fun U hP hD hV' hD' => by
    have hR := h.realizations_compatible hP hD
    linarith [hV.pairing4 hR hV', h.pairing4 hP hD, h'.pairing4 hP hD']
  exact sum_certificate_of_pairings hCompatMid hCompatSymm hCompat10 (lin D h.1 D.compatible_refl hCompatMid.symm hCompatSymm.symm)
    (lin V hCompat hCompatMid V.compatible_refl hCompat10.symm)
    (lin D' h'.1 hCompatSymm hCompat10 D'.compatible_refl)
private theorem tendsto_gram3 {E : Type*} [MetricSpace E] [MetricCone E] [CompleteCATZeroSpace E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => pairing2 (x n) (y n)) atTop (𝓝 (pairing2 x' y')) := by
  simpa only [Function.comp_def] using (continuous_inner2.tendsto (x', y')).comp (hx.prodMk_nhds hy)
private theorem tendsto_box_add {E : Type*} [MetricSpace E] [MetricCone E] [CompleteCATZeroSpace E] {x y : ℕ → E}
    {x' y' : E} (hx : Tendsto x atTop (𝓝 x')) (hy : Tendsto y atTop (𝓝 y')) :
    Tendsto (fun n => x n ⊞₂ y n) atTop (𝓝 (x' ⊞₂ y')) := by
  simpa only [Function.comp_def] using
    (MetricCone.continuous_box.tendsto (x', y')).comp (hx.prodMk_nhds hy)
def HasTaggedMatrixLimit (A : ℕ → EquivariantFiltrationPair a) (B : EquivariantFiltrationPair a) : Prop :=
  Tendsto (fun n => (A n).f 0) atTop (𝓝 (B.f 0)) ∧ Tendsto (fun n => (A n).h 0) atTop (𝓝 (B.h 0))
theorem ultraproduct_const (B : EquivariantFiltrationPair a) : HasTaggedMatrixLimit (fun _ => B) B := ⟨tendsto_const_nhds, tendsto_const_nhds⟩
theorem HasTaggedMatrixLimit.pairing4 {A : ℕ → EquivariantFiltrationPair a} (h : HasTaggedMatrixLimit A B) (W : EquivariantFiltrationPair a) :
    Tendsto (fun n => pairing4 (A n) W) atTop (𝓝 (pairing4 B W)) := tendsto_gram3 h.1 tendsto_const_nhds
theorem HasTaggedMatrixLimit.pairing_self {A : ℕ → EquivariantFiltrationPair a} (h : HasTaggedMatrixLimit A B) :
    Tendsto (fun n => EquivariantFiltrationPair.pairing4 (A n) (A n)) atTop (𝓝 (EquivariantFiltrationPair.pairing4 B B)) := tendsto_gram3 h.1 h.1
theorem HasTaggedMatrixLimit.shift {A : ℕ → EquivariantFiltrationPair a} (h : HasTaggedMatrixLimit A B) (k : ℕ) : HasTaggedMatrixLimit (fun n => A (n + k)) B :=
  ⟨h.1.comp (tendsto_add_atTop_nat k), h.2.comp (tendsto_add_atTop_nat k)⟩
theorem ultraproduct_smul {c : ℕ → ℝ≥0} {c' : ℝ≥0} {A : ℕ → EquivariantFiltrationPair a} (hc : Tendsto c atTop (𝓝 c'))
    (h : HasTaggedMatrixLimit A B) : HasTaggedMatrixLimit (fun n => c n • A n) (c' • B) :=
  ⟨(MetricCone.continuous_smul2.tendsto _).comp (hc.prodMk_nhds h.1),
    (MetricCone.continuous_smul2.tendsto _).comp (hc.prodMk_nhds h.2)⟩
theorem limit_of_sum_certificates {X Y Z : ℕ → EquivariantFiltrationPair a} {X' Y' Z' : EquivariantFiltrationPair a} (h : ∀ n, IsCompatibleSum (X n) (Y n) (Z n))
    (h' : IsCompatibleSum X' Y' Z') (hX : HasTaggedMatrixLimit X X') (hY : HasTaggedMatrixLimit Y Y') : HasTaggedMatrixLimit Z Z' := by
  rw [HasTaggedMatrixLimit, h'.2.1, h'.2.2]
  exact ⟨(tendsto_box_add hX.1 hY.1).congr fun n => (h n).2.1.symm,
    (tendsto_box_add hX.2 hY.2).congr fun n => (h n).2.2.symm⟩
theorem le_of_limits {X Y : ℕ → EquivariantFiltrationPair a} {X' Y' : EquivariantFiltrationPair a} (h : ∀ᶠ n in atTop, Le (X n) (Y n))
    (hXBound9 : ∀ m n, Compatible3 (X m) (X n)) (hXY : ∀ m n, Compatible3 (X m) (Y n))
    (hPairwiseY : ∀ m n, Compatible3 (Y m) (Y n)) (hX : HasTaggedMatrixLimit X X') (hY : HasTaggedMatrixLimit Y Y') : Le X' Y' := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  exact Le.of_tendsto (X := fun n => X (n + N)) (Y := fun n => Y (n + N))
    (fun n => hN _ (Nat.le_add_left N n)) (fun _ _ => hXBound9 _ _) (fun _ _ => hXY _ _)
    (fun _ _ => hPairwiseY _ _) (hX.shift N) (hY.shift N)
variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem crossPairing_le_half_diff_add {R D π : EquivariantFiltrationPair a} (hX : IsCompatibleSum R D X) (hA : IsCompatibleSum R C A) (hNondegPair10 : Compatible3 X A)
    (hR : Compatible3 R π) (hXCompat : Compatible3 X π) (hACompat2 : Compatible3 A π) :
    crossPairing X A π ≤ (pairing4 X π - pairing4 A π) / 2 + pairing4 C π := by
  have hRA := (sum_certificate_compatible_left hA).symm
  have hDA := hX.compatible_right_of_sum hRA hNondegPair10
  have hXCompat2 := hX.compatible_right_of_sum hR hXCompat; have hACompat := hA.compatible_right_of_sum hR hACompat2
  have sub := crossPairing_subadd_left hX (sum_certificate_zero_smul_right hDA.symm) hRA (compatible_smul_right hX.1 0) hDA
    (compatible_smul_right D.compatible_refl 0) π
  rw [crossPairing_comm R A, crossPairing_of_sum hA hACompat, crossPairing_of_sum (sum_certificate_zero_smul_right D.compatible_refl).symm hXCompat2] at sub
  linarith [hX.pairing4 hR hXCompat2, hA.pairing4 hR hACompat]
theorem extremal_S_sq_eq (h : A.IsExtremal) : A.S ^ 2 = (p - 1) ^ 2 * pairing4 A A / 2 := by
  classical
  have e := A.compatible_refl.gram_projective_midpoints OnePoint.infty OnePoint.infty
  rw [ite_eq_left rfl, inner_self] at e
  rw [show A.S = _ from h, mul_pow, e]; ring
theorem extremal_pairing_bound [IsAlgClosed K] (hM : M.mass2 = 1) {P R : EquivariantFiltrationPair a} (hP : P.IsExtremal)
    (hR : R.IsExtremal) (h : Compatible3 P R) : (p + 1) * pairing4 P R ≤ p * pairing4 P P + pairing4 R R := by
  have le : P.S ^ 2 ≤ scaledInftyDist P R ^ 2 := pow_le_pow_left₀ (normOf_nonneg _) (S_le_scaled_coordinate_dist hM P hR) 2
  rw [extremal_S_sq_eq hP, scaled_coordinate_dist_sq h, ← pairing_self, ← pairing_self] at le
  linear_combination (1 / 2 : ℝ) * le
end AuxiliaryTheory.PrimeCoordinates.FiltrationIntegration
