/- Reading edition
Expands (1 + 3A)ᵐ − 1 to transfer kernels, shows congruence images are bounded
inverse-closed submonoids, and combines these with spanning hypotheses to approximate
near-identity automorphisms ℓ-adically by level-three elements.
-/

import P.PureShimura.E.ExtendedGaloisImageStatements
import P.PureShimura.P.PadicTangentLocusOfSubmonoid
import P.PureShimura.K.KillingFormFiltrationCriteria
import P.PureShimura.L.LatticeActionImages

set_option autoImplicit false
noncomputable section
namespace PureShimura2.E.LevelThreeApproximation
open Matrix Filter Topology PureShimura2.L
open Transfer4 (queryKey)
variable {n : ℕ} {L : LieLattice2 n}

theorem shiftedCentralBlock (A : SquareMatrix n ℤ) (m : ℕ) : ∃ C : SquareMatrix n ℤ, (1 + (3 : ℤ) • A) ^ m - 1 = ((m : ℤ) • 1 + (3 : ℤ) • C) * ((3 : ℤ) • A) := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨C, e⟩ := ih
    refine ⟨C + ((m : ℤ) • 1 + (3 : ℤ) • C) * A, ?_⟩
    rw [pow_succ, eq_add_of_sub_eq e]
    simp only [Nat.cast_succ, add_mul, mul_add, one_mul, mul_one, smul_add, add_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
    module

theorem det_add_three_smul_ne_zero (C : SquareMatrix n ℤ) {m : ℕ} (h : ¬ 3 ∣ m) : (((m : ℤ) • 1 + (3 : ℤ) • C : SquareMatrix n ℤ)).det ≠ 0 := fun e => by
  have e1 := (Int.castRingHom (ZMod 3)).map_det ((m : ℤ) • 1 + (3 : ℤ) • C : SquareMatrix n ℤ)
  have e2 : (Int.castRingHom (ZMod 3)).mapMatrix ((m : ℤ) • 1 + (3 : ℤ) • C : SquareMatrix n ℤ) = (m : ZMod 3) • 1 := by
    rw [map_add, map_zsmul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul (ZMod 3), ← Int.cast_smul_eq_zsmul (ZMod 3) 3,
      show ((3 : ℤ) : ZMod 3) = 0 from rfl, zero_smul, add_zero, Int.cast_natCast]
  rw [e, map_zero, e2, det_smul, det_one, mul_one] at e1
  exact h ((ZMod.natCast_eq_zero_iff m 3).1 (zmod3_eq_zero_of_pow e1.symm))
where zmod3_eq_zero_of_pow {x : ZMod 3} {k : ℕ} (h : x ^ k = 0) : x = 0 := eq_zero_of_pow_eq_zero h

variable {K : Type} [Field K] [CharZero K]

theorem mulVec_eq_zero_of_det_ne_zero (S T : SquareMatrix n ℤ) (h : S.det ≠ 0) (b : Vec2 n K) (e : (Int.castRingHom K).mapMatrix (S * T) *ᵥ b = 0) :
    (Int.castRingHom K).mapMatrix T *ᵥ b = 0 := by
  rw [map_mul, ← mulVec_mulVec] at e
  refine eq_zero_of_mulVec_eq_zero ?_ e
  rw [← RingHom.map_det]
  exact Int.cast_ne_zero.2 h

theorem finite_order_congruent_four_eq_id (b : Vec2 n K) (m : ℕ) : m ≠ 0 → ∀ A : SquareMatrix n ℤ, (Int.castRingHom K).mapMatrix ((1 + (3 : ℤ) • A) ^ m - 1) *ᵥ b = 0 →
    (Int.castRingHom K).mapMatrix ((3 : ℤ) • A) *ᵥ b = 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro h0 A e
    by_cases h : 3 ∣ m
    · obtain ⟨m, rfl⟩ := h
      have e3 : (1 + (3 : ℤ) • A) ^ 3 = 1 + (3 : ℤ) • ((((1 : ℕ) : ℤ) • 1 + (3 : ℤ) • (A + A * A)) * ((3 : ℤ) • A)) := by
        simp only [pow_succ, pow_zero, Nat.cast_one, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
          mul_assoc]
        module
      rw [pow_mul, e3] at e
      have hIhApplied := ih m (by omega) (by omega) _ e
      rw [map_zsmul, smul_mulVec, ← Int.cast_smul_eq_zsmul K, smul_eq_zero_iff_right (by norm_num)] at hIhApplied
      exact mulVec_eq_zero_of_det_ne_zero _ _ (det_add_three_smul_ne_zero _ (by norm_num)) b hIhApplied
    · obtain ⟨C, e1⟩ := shiftedCentralBlock A m
      rw [e1] at e
      exact mulVec_eq_zero_of_det_ne_zero _ _ (det_add_three_smul_ne_zero C h) b e

def SymplecticGrowth (V : Set (Vec2 n K)) (V' : Submodule K (Vec2 n K)) : Submodule K (SquareMatrix n K) where
  carrier := {A | ∀ x ∈ V, A *ᵥ x ∈ V'}
  add_mem' h h' x m := by rw [add_mulVec]; exact V'.add_mem (h x m) (h' x m)
  zero_mem' x _ := by rw [zero_mulVec]; exact V'.zero_mem
  smul_mem' c _ h x m := by rw [smul_mulVec]; exact V'.smul_mem c (h x m)

theorem ratCast_intCast_eq_cast (γ : IntGL n) : (queryKey γ.1).map (Rat.cast : ℚ → K) = hgZero2 K γ := by
  ext i j; simp [queryKey]

theorem ad_mem_of_generators {Γ : Subgroup (IntGL n)} (h : ∀ x, ad L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = queryKey γ.1 - 1})
    (S : Submodule K (SquareMatrix n K)) (hS : ∀ γ ∈ Γ, hgZero2 K γ - 1 ∈ S) (y : Vec2 n K) : ad L K y ∈ S := by
  have k : ∀ A ∈ Submodule.span ℚ {A | ∃ γ ∈ Γ, A = queryKey γ.1 - 1}, (Rat.castHom K).mapMatrix A ∈ S := fun A m => by
    induction m using Submodule.span_induction with
    | mem A m =>
      obtain ⟨γ, m, rfl⟩ := m
      rw [map_sub, map_one]
      have := hS γ m
      rwa [← ratCast_intCast_eq_cast] at this
    | zero => rw [map_zero]; exact S.zero_mem
    | add A B _ _ a b => rw [map_add]; exact S.add_mem a b
    | smul c A _ a =>
      have : (Rat.castHom K).mapMatrix (c • A) = (c : K) • (Rat.castHom K).mapMatrix A := by ext i j; simp
      rw [this]; exact S.smul_mem _ a
  refine S.sum_mem fun i _ => S.smul_mem _ ?_
  convert k _ (h (Pi.single i 1)) using 1
  ext p q
  simp [ad, Matrix.sum_apply, Pi.single_apply]

variable {l : ℕ} [Fact l.Prime]

theorem shiftDerivation {J : Vec2 n ℝ} (hIndexJ : J ∈ periodPoints2 L) (X : SquareMatrix n ℚ_[l]) (t : ℕ → ℚ_[l]) (a : ℕ → SquareMatrix n ℚ_[l])
    (h : ∀ i, t i ≠ 0 ∧ harm L (1 + t i • a i)) (ht : Tendsto t atTop (𝓝 0)) (ha : Tendsto a atTop (𝓝 X)) :
    ∃ y, X = ad L ℚ_[l] y := by
  refine exists_ad_of_derivation hIndexJ fun x => ?_
  have c0 : Continuous (ad L ℚ_[l]) := (adLinear L ℚ_[l]).continuous_on_pi
  have c1 : Continuous fun A : SquareMatrix n ℚ_[l] => ad L ℚ_[l] (A *ᵥ x) := c0.comp (continuous_id.matrix_mulVec continuous_const)
  have t1 := (c1.tendsto X).comp ha
  have t2 := ((ha.mul_const (ad L ℚ_[l] x)).sub (ha.const_mul (ad L ℚ_[l] x))).sub (ht.smul (t1.mul ha))
  rw [zero_smul, sub_zero] at t2
  refine tendsto_nhds_unique t1 (t2.congr fun i => ?_)
  refine smul_right_injective _ (h i).1 ?_
  have e := (h i).2 x
  simp only [add_mulVec, one_mulVec, smul_mulVec, ad_add, ad_smul, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
    mul_smul_comm] at e
  simp only [Function.comp]
  linear_combination (norm := module) e

open TorsionApproximation

variable (l) in
def fourPermutations (Γ : Subgroup (IntGL n)) : Submonoid (SquareMatrix n ℚ_[l]) where
  carrier := {g | ∃ γ ∈ Γ, g = hgZero2 ℚ_[l] γ}
  one_mem' := ⟨1, Γ.one_mem, cast_integral_matrix_one.symm⟩
  mul_mem' := by
    rintro _ _ ⟨γ, m, rfl⟩ ⟨δ, m', rfl⟩
    exact ⟨_, Γ.mul_mem m m', (cast_integral_matrix_mul γ δ).symm⟩

theorem congruence_image_isBoundedInvClosed (Γ : Subgroup (IntGL n)) : Control (fourPermutations l Γ) := by
  rintro _ ⟨γ, m, rfl⟩
  exact ⟨(matrix_norm_le_iff zero_le_one).2 fun i j => Padic.norm_int_le_one _, _, ⟨_, Γ.inv_mem m, rfl⟩, cast_integral_matrix_inv_products γ⟩

theorem exists_finite_valuation_conditions : LAdicDensity := by
  intro D l _ Γ le sp
  have hGammaProps : ∀ γ ∈ Γ, IsAut2 D.L D.y₀ γ ∧ sameValueAt 3 γ.1 1 := fun γ m => ((canonical_heights_holds3 D 3).1 γ).1 (le m)
  have hm : ∀ g ∈ fourPermutations l Γ, harm D.L g := by
    rintro _ ⟨γ, m, rfl⟩
    exact cast_matrix_intertwines_ad (hGammaProps γ m).1
  have hClosure := congruence_image_isBoundedInvClosed (l := l) Γ
  obtain ⟨W, hW⟩ : ∃ W : Submodule ℚ_[l] (Vec2 D.n ℚ_[l]), ∀ x, x ∈ W ↔ IsTangentAtOne l (fourPermutations l Γ) (ad D.L ℚ_[l] x) :=
    ⟨(tangentSubmodule l (fourPermutations l Γ)).comap (adLinear D.L ℚ_[l]), fun _ => Iff.rfl⟩
  have id : ∀ y, ad D.L ℚ_[l] y ∈ SymplecticGrowth (W : Set (Vec2 D.n ℚ_[l])) W := ad_mem_of_generators sp _ fun γ m x hMax2 => by
    rw [sub_mulVec, one_mulVec]
    refine W.sub_mem ((hW _).2 ?_) hMax2
    rw [ad_mul_vec_eq_conjugate (hGammaProps γ m).1]
    exact ((hW x).1 hMax2).conj hClosure ⟨γ, m, rfl⟩ ⟨_, Γ.inv_mem m, rfl⟩ (cast_integral_matrix_inv_products γ).1
  obtain ⟨o, hOperatorSpec, hOperatorProperty⟩ := exists_killing_orthogonal_involutive (K := ℚ_[l]) D.mem
  have z : ∀ b ∈ o W, b = 0 := fun b hbMem => by
    have hAdB : ∀ w ∈ W, ad D.L ℚ_[l] w *ᵥ b = 0 := fun w hwMem =>
      eq_zero_of_mulVec_eq_zero (killing_det_ne_zero (R := ℚ_[l]) D.mem) (funext fun i => by
        have e := killing_ad_mulVec_left (L := D.L) w (Pi.single i 1) b
        rw [ad_mul_vec_antisymm, neg_dotProduct, (hOperatorSpec W b).1 hbMem _ (id _ w hwMem), neg_inj] at e
        simpa using e.symm)
    have hAdMem : ∀ y, ad D.L ℚ_[l] y ∈ SymplecticGrowth {b} ⊥ := ad_mem_of_generators sp _ fun γ m x hMax2 => by
      obtain rfl : x = b := hMax2
      obtain ⟨j, hjPos, hjSpec⟩ := scale2 hClosure ⟨γ, m, rfl⟩ (pow_pos (hrZeroCond (l := l)) 2)
      obtain ⟨a, X, a1, a2, a3⟩ := size2 (l := l) hjSpec.le
      have hOnePlusMem : ∀ k, 1 + (l : ℚ_[l]) ^ k • a k ∈ fourPermutations l Γ := fun k => by
        rw [a1]; exact pow_mem (pow_mem (show hgZero2 ℚ_[l] γ ∈ fourPermutations l Γ from ⟨γ, m, rfl⟩) j) _
      obtain ⟨w, rfl⟩ := shiftDerivation D.mem X _ a (fun k => ⟨pow_ne_zero k relativeMass, hm _ (hOnePlusMem k)⟩) tendsto_pow_prime_zero a2
      have e1 := a3 (of fun i _ => x i) (Matrix.ext fun i _ => congrFun (hAdB w ((hW w).2 (IsTangentAtOne.of_tendsto_scaled_mem hOnePlusMem a2))) i)
      have e2 : (hgZero2 ℚ_[l] γ ^ j - 1) *ᵥ x = 0 := funext fun i => congrFun (congrFun e1 i) i
      choose A hA using (hGammaProps γ m).2
      have e3 : γ.1 - 1 = (3 : ℤ) • (of A : SquareMatrix D.n ℤ) := Matrix.ext fun p q => hA p q
      have hIhApplied := finite_order_congruent_four_eq_id x j hjPos.ne' (of A) (by rw [← e3, add_sub_cancel, map_sub, map_pow, map_one]; exact e2)
      rw [← e3, map_sub, map_one] at hIhApplied
      exact hIhApplied
    refine eq_zero_of_ad_eq_zero D.mem (matrix_ext_of_dot_mul_vec fun u v => ?_)
    rw [ad_mul_vec_antisymm, show ad D.L ℚ_[l] v *ᵥ b = 0 from hAdMem v b rfl, neg_zero, zero_mulVec]
  have al : ∀ y, y ∈ W := fun y => by
    rw [← hOperatorProperty W, hOperatorSpec]
    intro x hMax2
    rw [z x hMax2, zero_dotProduct]
  obtain ⟨ε, e0, h⟩ := TorsionApproximation.exists_finite_valuation_conditions (l := l) hClosure {g | harm D.L g} (fun g m x hMax2 => (hm g m).mul hMax2) fun X t a h1 h2 h3 => by
    obtain ⟨y, rfl⟩ := shiftDerivation D.mem X t a h1 h2 h3
    exact (hW y).1 (al y)
  refine ⟨ε, e0, fun g hgMem d ε' e' => ?_⟩
  obtain ⟨_, ⟨γ, m, rfl⟩, d'⟩ := h g hgMem.2 ((norm_lt_iff_entries e0).2 d).le ε' e'
  refine ⟨γ, m, ?_⟩
  rw [toPadicSquareMatrix, ratCast_intCast_eq_cast]
  exact (norm_lt_iff_entries e').1 d'

end PureShimura2.E.LevelThreeApproximation
