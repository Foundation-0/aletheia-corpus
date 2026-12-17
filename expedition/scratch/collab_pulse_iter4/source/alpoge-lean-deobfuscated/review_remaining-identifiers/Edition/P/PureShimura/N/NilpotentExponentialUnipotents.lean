/- Reading edition
Equips vectors with the induced Lie algebra structure and shows exponentials of nilpotent
adjoint operators are invertible bracket-preserving matrices with valuation bounds,
yielding the unipotent exponential hypothesis.
-/

import Mathlib
import P.PureShimura.P.PadicLieGroupUnipotentApproximationFramework

set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds
open Matrix
section LocalBounds
variable {K : Type} [Field K] (v : Val K)

theorem val_natCast_le_one3 (m : ℕ) : v.ν (m : K) ≤ 1 := by
  induction m with
  | zero => simp
  | succ k ih => push_cast; exact (v.add7 _ _).trans (max_le ih (by simp))

theorem val_intCast_le_one3 (m : ℤ) : v.ν (m : K) ≤ 1 := by
  cases m with
  | ofNat k => simpa using val_natCast_le_one3 v k
  | negSucc k => simp only [Int.cast_negSucc, AbsoluteValue.map_neg]; exact_mod_cast val_natCast_le_one3 v (k + 1)

variable {n : ℕ} (L : LieLattice2 n)

theorem val_killing_det_le_one : v.ν (killingMatrix2 L K).det ≤ 1 := by
  have e : (killingMatrix2 L K).det = (((killingMatrix2 L ℤ).det : ℤ) : K) := (Int.cast_det (killingMatrix2 L ℤ)).symm
  rw [e]; exact val_intCast_le_one3 v _

theorem withinBounds_factorial {c : ℕ} {b : ℝ} (ok : withinBounds L v c b) : 1 ≤ b ∧ ∀ k : ℕ, k ≤ 2 * c → 1 ≤ b * v.ν (k.factorial : K) := by
  have h1 := ok.2
  rw [map_mul] at h1
  have a := val_killing_det_le_one v L
  have f := val_natCast_le_one3 v (2 * c).factorial
  have a0 := v.ν.nonneg (killingMatrix2 L K).det
  have hFactNonneg := v.ν.nonneg ((2 * c).factorial : K)
  have bp : 0 < b := by
    by_contra hb; push_neg at hb
    nlinarith [mul_nonneg hFactNonneg a0]
  refine ⟨?_, fun k hk => ?_⟩
  · nlinarith [mul_le_mul f a a0 zero_le_one]
  · obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial hk
    have e : ((2 * c).factorial : K) = (k.factorial : K) * (q : K) := by exact_mod_cast congrArg (Nat.cast : ℕ → K) hq
    have hle : v.ν ((2 * c).factorial : K) ≤ v.ν (k.factorial : K) := by
      rw [e, map_mul]
      exact (mul_le_mul_of_nonneg_left (val_natCast_le_one3 v q) (v.ν.nonneg _)).trans (mul_one _).le
    nlinarith [mul_le_mul_of_nonneg_right hle a0, mul_le_mul_of_nonneg_left a (v.ν.nonneg (k.factorial : K))]

theorem matBound_ad {r : ℝ} {x : Vec2 n K} (hRNonneg10 : 0 ≤ r) (hx : logT v r x) : RationalPeriodMap v r (ad L K x) := fun p q => by
  simp only [ad, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact nu_sum_le _ hRNonneg10 fun i _ => by
    rw [map_mul]; exact (mul_le_mul (hx i) (val_intCast_le_one3 v _) (v.ν.nonneg _) hRNonneg10).trans (mul_one r).le

variable {v} in
theorem matBound_mono5 {r s : ℝ} {A : SquareMatrix n K} (a : RationalPeriodMap v r A) (h : r ≤ s) : RationalPeriodMap v s A := fun p q => (a p q).trans h

variable {v} in
theorem matBound_pow {r : ℝ} (hRNonneg10 : 0 ≤ r) {A : SquareMatrix n K} (a : RationalPeriodMap v r A) (k : ℕ) : RationalPeriodMap v (r ^ k) (A ^ k) := by
  induction k with
  | zero => simpa using (entryBound_one : RationalPeriodMap v 1 (1 : SquareMatrix n K))
  | succ k ih => rw [pow_succ, pow_succ]; exact ih.mul a (pow_nonneg hRNonneg10 _) hRNonneg10

variable [CharZero K]

variable {v} in
theorem matBound_rat_smul {s t : ℝ} {q : ℚ} (hq : v.ν (q : K) ≤ s) (s0 : 0 ≤ s) {A : SquareMatrix n K} (a : RationalPeriodMap v t A) :
    RationalPeriodMap v (s * t) (q • A) := fun p p' => by
  rw [Matrix.smul_apply, Rat.smul_def, map_mul]
  exact mul_le_mul hq (a p p') (v.ν.nonneg _) s0

theorem nilpotent_pow_dim_eq_zero {A : SquareMatrix n K} (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have := Matrix.aeval_self_charpoly A
  rwa [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at this

theorem commute_exp_of_commute {A w : SquareMatrix n K} (hA : IsNilpotent A) (hc : Commute w A) : Commute w (IsNilpotent.exp A) := by
  rw [IsNilpotent.exp_eq_sum (nilpotent_pow_dim_eq_zero hA)]
  exact Commute.sum_right _ _ _ fun i _ => (hc.pow_right i).smul_right _

end LocalBounds

section ValuationEstimates
variable {n : ℕ} (L : LieLattice2 n) (K : Type) [Field K] [CharZero K]

def LieVectorSpace {n : ℕ} (_ : LieLattice2 n) (K : Type) : Type := Vec2 n K

instance lieVectorAddCommGroup : AddCommGroup (LieVectorSpace L K) := inferInstanceAs (AddCommGroup (Vec2 n K))

instance lieVectorLieRing : LieRing (LieVectorSpace L K) :=
  { (inferInstance : AddCommGroup (LieVectorSpace L K)) with
    bracket := fun x y => (ad L K x *ᵥ y : Vec2 n K)
    add_lie := fun x y z => (congrArg (· *ᵥ (id z : Vec2 n K)) (PureShimura2.L.ad_add (L := L) (id x : Vec2 n K) (id y))).trans
      (add_mulVec _ _ _)
    lie_add := fun x y z => mulVec_add (ad L K x) (id y : Vec2 n K) (id z)
    lie_self := fun x => PureShimura2.L.ad_mulVec_self (L := L) x
    leibniz_lie := fun x y z => PureShimura2.L.base_scale_input (L := L) x y z }

instance lieVectorModule : Module K (LieVectorSpace L K) := inferInstanceAs (Module K (Vec2 n K))
instance lieVectorLieAlgebra : LieAlgebra K (LieVectorSpace L K) where
  lie_smul := fun t x y => Matrix.mulVec_smul (ad L K x) t (id y : Vec2 n K)
instance lieVectorRatModule : Module ℚ (LieVectorSpace L K) := inferInstanceAs (Module ℚ (Vec2 n K))

variable {L K}

theorem exp_ad_preserves_bracket {y : Vec2 n K} (hy : IsNilpotent (ad L K y)) : PureShimura2.L.harm L (IsNilpotent.exp (ad L K y)) := by
  let D := LieDerivation.ad K (LieVectorSpace L K) (y : LieVectorSpace L K)
  have e : ∀ z : Vec2 n K, (D : Module.End K (LieVectorSpace L K)) z = ad L K y *ᵥ z := fun z => by
    first
    | exact (LieDerivation.ad_apply_apply K (LieVectorSpace L K) y z).trans rfl
    | (rw [LieDerivation.coeFn_coe]; exact (LieDerivation.ad_apply_apply K (LieVectorSpace L K) y z).trans rfl)
    | (simp only [D, LieDerivation.coeFn_coe, LieDerivation.ad_apply_apply]; rfl)
  have hp : ∀ (k : ℕ) (z : Vec2 n K), ((D : Module.End K (LieVectorSpace L K)) ^ k) z = (ad L K y ^ k) *ᵥ z := by
    intro k
    induction k with
    | zero => intro z; rw [pow_zero, pow_zero, one_mulVec]; rfl
    | succ k ih => intro z; rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; exact e _
  have hD : IsNilpotent (D : Module.End K (LieVectorSpace L K)) := by
    obtain ⟨k, hk⟩ := hy
    exact ⟨k, LinearMap.ext fun (z : Vec2 n K) => (hp k z).trans (by rw [hk, zero_mulVec]; rfl)⟩
  have hk := nilpotent_pow_dim_eq_zero hy
  have hExpEq : ∀ z : Vec2 n K, (IsNilpotent.exp (D : Module.End K (LieVectorSpace L K))) z = IsNilpotent.exp (ad L K y) *ᵥ z := by
    intro z
    have hNilpotent : (D : Module.End K (LieVectorSpace L K)) ^ n = 0 := LinearMap.ext fun (w : Vec2 n K) => (hp n w).trans (by rw [hk, zero_mulVec]; rfl)
    rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum hNilpotent, Matrix.sum_mulVec]
    refine (show ∀ (s : Finset ℕ) (F : ℕ → Module.End K (LieVectorSpace L K)), (∑ i ∈ s, F i) z = ∑ i ∈ s, F i z from
      fun s F => by
        first
        | exact LinearMap.sum_apply s F z
        | simp only [LinearMap.coeFn_sum, Finset.sum_apply]) _ _ |>.trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.smul_mulVec, ← hp i z]
    rfl
  intro x
  refine Matrix.ext_of_mulVec_single fun j => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have hx : ∀ w : Vec2 n K, (D.exp hD) w = IsNilpotent.exp (ad L K y) *ᵥ w := fun w =>
    (LieDerivation.exp_map_apply D hD w).trans (hExpEq w)
  have hl := (D.exp hD).map_lie (@id (LieVectorSpace L K) x) (@id (LieVectorSpace L K) (Pi.single j 1))
  exact (hx (⁅@id (LieVectorSpace L K) x, @id (LieVectorSpace L K) (Pi.single j 1)⁆ : LieVectorSpace L K)).symm.trans
    (hl.trans (congrArg₂ (fun p q : Vec2 n K => ad L K p *ᵥ q) (hx x) (hx (Pi.single j 1))))

end ValuationEstimates


section Approximation7
variable {n : ℕ} {L : LieLattice2 n} {K : Type} [Field K] [CharZero K]

def expAdUnit {y : Vec2 n K} (hy : IsNilpotent (ad L K y)) : GL (Fin n) K :=
  ⟨IsNilpotent.exp (ad L K y), IsNilpotent.exp (-ad L K y), IsNilpotent.exp_mul_exp_neg_self hy,
    IsNilpotent.exp_neg_mul_exp_self hy⟩

theorem exp_ad_mem_G {y : Vec2 n K} (hy : IsNilpotent (ad L K y)) {g : GL (Fin n) K}
    (hg : g.1 = IsNilpotent.exp (ad L K y)) : g ∈ G L K := by
  have hy' : IsNilpotent (ad L K (-y)) := by rw [PureShimura2.L.ad_neg]; exact hy.neg
  have hinv : (g⁻¹ : GL (Fin n) K).1 = IsNilpotent.exp (ad L K (-y)) := by
    rw [PureShimura2.L.ad_neg]
    exact Units.inv_eq_of_mul_eq_one_right (by rw [hg]; exact IsNilpotent.exp_mul_exp_neg_self hy)
  refine Subgroup.mem_inf.2 ⟨(Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩, (Submonoid.mem_units_iff _ _).2 ⟨?_, ?_⟩⟩
  · show PureShimura2.L.harm L g.1
    rw [hg]; exact exp_ad_preserves_bracket hy
  · show PureShimura2.L.harm L (g⁻¹ : GL (Fin n) K).1
    rw [hinv]; exact exp_ad_preserves_bracket hy'
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hg]; exact commute_exp_of_commute hy (hw y)
  · rw [Submonoid.mem_centralizer_iff]
    intro w hw
    rw [hinv]; exact commute_exp_of_commute hy' (hw (-y))

def conjRingHom (k : GL (Fin n) K) : SquareMatrix n K →+* SquareMatrix n K where
  toFun M := k.1 * M * (k⁻¹ : GL (Fin n) K).1
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' M N := by
    show k.1 * (M * N) * (k⁻¹ : GL (Fin n) K).1 =
      (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1)
    rw [show (k.1 * M * (k⁻¹ : GL (Fin n) K).1) * (k.1 * N * (k⁻¹ : GL (Fin n) K).1) =
      k.1 * M * ((k⁻¹ : GL (Fin n) K).1 * k.1) * N * (k⁻¹ : GL (Fin n) K).1 by simp only [mul_assoc],
      Units.inv_mul, mul_one]
    simp only [mul_assoc]
  map_zero' := by simp
  map_add' M N := by simp [mul_add, add_mul]

end Approximation7

theorem unipotent_exponential_bounds : NilpotentExpEstimates := by
  intro c
  refine ⟨c, fun n L K _ _ v b ok => ?_⟩
  obtain ⟨hBLower, hf⟩ := withinBounds_factorial v L ok
  have hBNonneg : (0 : ℝ) ≤ b := by linarith
  refine ⟨(Subgroup.closure_le _).2 ?_, ?_, ?_⟩
  · rintro g ⟨y, hn, hg⟩
    exact exp_ad_mem_G hn hg
  · rintro y g k ⟨hn, hg⟩ hk
    have hAdEquivariant : ad L K (k.1 *ᵥ y) = conjRingHom k (ad L K y) := hk.ad_mulVec_eq_conj k.mul_inv y
    refine ⟨by rw [hAdEquivariant]; exact hn.map (conjRingHom k), ?_⟩
    rw [hAdEquivariant, ← IsNilpotent.map_exp hn (conjRingHom k), ← hg]
    rfl
  · intro y hy
    refine ⟨expAdUnit hy, ⟨hy, rfl⟩, ⟨by rw [PureShimura2.L.ad_neg]; exact hy.neg, ?_⟩, ?_⟩
    · show IsNilpotent.exp (-ad L K y) = _
      rw [PureShimura2.L.ad_neg]
    intro r hRNonneg10 hRAux hr
    have hA := matBound_ad v L hRNonneg10 hr
    show RationalPeriodMap v (b ^ c * r) (IsNilpotent.exp (ad L K y) - 1)
    rw [IsNilpotent.exp_eq_sum (nilpotent_pow_dim_eq_zero hy)]
    have hn2 := ok.1
    rcases n with _ | m
    · intro i; exact i.elim0
    rw [Finset.sum_range_succ', pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, add_sub_cancel_right]
    refine Finset.sum_induction _ (RationalPeriodMap v (b ^ c * r)) (fun _ _ p q => p.add q)
      (fun _ _ => by simpa using mul_nonneg (pow_nonneg hBNonneg c) hRNonneg10) fun i hi => ?_
    have hi' : i + 1 ≤ c := by have := Finset.mem_range.1 hi; omega
    have hq : v.ν ((((i + 1).factorial : ℚ)⁻¹ : ℚ) : K) ≤ b := by
      rw [Rat.cast_inv, Rat.cast_natCast, map_inv₀]
      have h1 := hf (i + 1) (by omega)
      have hp : 0 < v.ν ((i + 1).factorial : K) := by
        by_contra hh; push_neg at hh; nlinarith [v.ν.nonneg ((i + 1).factorial : K)]
      calc (v.ν ((i + 1).factorial : K))⁻¹ = (v.ν ((i + 1).factorial : K))⁻¹ * 1 := (mul_one _).symm
        _ ≤ (v.ν ((i + 1).factorial : K))⁻¹ * (b * v.ν ((i + 1).factorial : K)) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hp.le)
        _ = b := by field_simp
    refine matBound_mono5 (matBound_rat_smul hq hBNonneg (matBound_pow hRNonneg10 hA (i + 1))) ?_
    calc b * r ^ (i + 1) = b * r ^ i * r := by ring
      _ ≤ b * b ^ i * r := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRNonneg10 hRAux i) hBNonneg) hRNonneg10
      _ = b ^ (i + 1) * r := by ring
      _ ≤ b ^ c * r := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hBLower hi') hRNonneg10

end PureShimura2.PadicLevelBounds
