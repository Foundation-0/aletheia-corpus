/- Reading edition
Proves spanning and cut-out height descriptions of rational subspaces are polynomially
equivalent, bounds adjoint entries linearly, and bounds denominators of cell projections
polynomially.
-/

import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.R.RationalSubspaceRealSpans
import P.PureShimura.S.SiegelFinitenessReductionLemmas
import P.AdditionalResults.T.TraceOrthogonalPolynomialBounds

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.HeightBoundedSubspaces
open Matrix PureShimura2.L PureShimura2.Datum2
open PureShimura2.PrimeFiltrationFamily (int_cast_mulVec_rat)
open ThetaMatrixArithmetic (queryKey)
variable {n : ℕ} {U V W : RationalSubspace n} {X Y : ℕ}

theorem exists_eval_le_pow (p : Polynomial ℕ) : ∃ c, ∀ x, p.eval x ≤ (x + 2) ^ c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨a, ha⟩ := hp
    obtain ⟨b, hb⟩ := hq
    refine ⟨a + b + 1, fun x => ?_⟩
    have := (ha x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
    have := (hb x).trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
    rw [Polynomial.eval_add, pow_succ, mul_add]
    omega
  | monomial k a =>
    refine ⟨a + k, fun x => ?_⟩
    rw [Polynomial.eval_monomial, pow_add]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left (by omega) k)

theorem mono (h : SpannedByBounded U X) (l : X ≤ Y) : SpannedByBounded U Y := le_trans h (Submodule.span_mono
  fun _ ⟨m, a, e, b⟩ => ⟨m, a, e, fun i => (b i).trans (Int.ofNat_le.2 l)⟩)
theorem sup2 (h : SpannedByBounded U X) (k : SpannedByBounded V X) : SpannedByBounded (U ⊔ V) X :=
  sup_le (le_trans h (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_left m.1, m.2⟩))
    (le_trans k (Submodule.span_mono fun _ m => ⟨Submodule.mem_sup_right m.1, m.2⟩))
theorem indicator2 (h : SpannedByBounded U X) (k : ∀ a, matrixCentralizer a ∈ U → (∀ i, |a i| ≤ X) → matrixCentralizer a ∈ W) : U ≤ W :=
  le_trans h (Submodule.span_le.2 (by rintro _ ⟨m, a, rfl, b⟩; exact k a m b))
theorem rowSchedule {f g : Fin n → ℤ} {a b : ℕ} (hf : ∀ i, |f i| ≤ a) (hg : ∀ i, |g i| ≤ b) : |∑ i, f i * g i| ≤ (n * (a * b) : ℕ) := by
  have := ThetaMatrixArithmetic.Z.abs_sum_mul_le_card_mul (f := f) (g := g) (a := a) (b := b) (fun i => by exact_mod_cast hf i) fun i => by exact_mod_cast hg i
  rw [Fintype.card_fin] at this
  exact_mod_cast this

def CutOutInWeight2 (U : RationalSubspace n) (X : ℕ) : Prop := ∃ S : Set (Vec2 n ℤ), (∀ s ∈ S, ∀ i, |s i| ≤ X) ∧ ∀ x, x ∈ U ↔ ∀ s ∈ S, x ⬝ᵥ matrixCentralizer s = 0
theorem nsmul_eq_zero_of_mem_kernel (n : ℕ) : ∃ c, ∀ (W : RationalSubspace n) X, CutOutInWeight2 W X → SpannedByBounded W ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := ThetaMatrixArithmetic.Z.hOneLeZ2 (Fin n)
  refine ⟨c, fun W X ⟨S, b, e⟩ x hx => ?_⟩
  have t : ∀ (A : SquareMatrix n ℚ) s, (A * diagonal s).trace = A.diag ⬝ᵥ s := fun A s => by simp [trace, dotProduct]
  have := (H (Submodule.span ℚ ((fun s => diagonal (matrixCentralizer s)) '' S)) X X.cast_nonneg (Submodule.span_mono (by
    rintro _ ⟨s, m, rfl⟩
    refine ⟨Submodule.subset_span ⟨s, m, rfl⟩, diagonal s, (diagonal_map Int.cast_zero).symm, fun i j => ?_⟩
    rw [diagonal_apply]
    split_ifs
    · exact_mod_cast b s m i
    · simp))).1 (show diagonal x ∈ ThetaMatrixArithmetic.traceOrthogonal _ from fun _ => ThetaMatrixArithmetic.Z.trace_mul_eq_zero_of_mem_span (by
      rintro _ ⟨s, m, rfl⟩
      rw [t, diag_diagonal]
      exact (e x).1 hx s m))
  rw [← diag_diagonal x]
  refine Submodule.mem_comap.1 ((Submodule.span_le (p := Submodule.comap (diagLinearMap _ ℚ ℚ) _)).2 ?_ this)
  rintro _ ⟨m, z, rfl, b'⟩
  exact Submodule.subset_span ⟨(e _).2 fun s k => (t (queryKey z) (matrixCentralizer s)).symm.trans (m _ (Submodule.subset_span ⟨s, k, rfl⟩)), z.diag, rfl,
    fun i => by exact_mod_cast b' i i⟩
def ofReal_dotProduct (x : Vec2 n ℚ) : RationalSubspace n := LinearMap.ker (dotProductBilin ℚ ℚ x)
theorem cut2 (n : ℕ) : ∃ c, ∀ (V : RationalSubspace n) X, SpannedByBounded V X → CutOutInWeight2 V ((X + 2) ^ c) := by
  obtain ⟨c, H⟩ := nsmul_eq_zero_of_mem_kernel n
  refine ⟨c, fun V X h => ?_⟩
  have m : ∀ w, w ∈ ⨅ x ∈ V, ofReal_dotProduct x ↔ ∀ x ∈ V, x ⬝ᵥ w = 0 := fun w => by simp only [Submodule.mem_iInf]; rfl
  have := H _ X ⟨{a | matrixCentralizer a ∈ V ∧ ∀ i, |a i| ≤ X}, fun _ => And.right, fun w => (m w).trans
    ⟨fun k s q => (dotProduct_comm _ _).trans (k _ q.1), fun k x q => (dotProduct_comm _ _).trans
      (indicator2 (W := ofReal_dotProduct w) h (fun a p b => k a ⟨p, b⟩) q)⟩⟩
  refine ⟨{a | (matrixCentralizer a ∈ ⨅ x ∈ V, ofReal_dotProduct x) ∧ ∀ i, |a i| ≤ ((X + 2) ^ c : ℕ)}, fun _ => And.right,
    fun x => ⟨fun q s k => (m _).1 k.1 x q, fun k => by_contra fun q => ?_⟩⟩
  obtain ⟨f, f1, f2⟩ := Submodule.exists_dual_map_eq_bot_of_notMem q inferInstance
  have e : ∀ y, y ⬝ᵥ (fun i => f fun j => if i = j then 1 else 0) = f y := fun y => (f.pi_apply_eq_sum_univ y).symm
  exact f1 ((e x).symm.trans (indicator2 (W := ofReal_dotProduct x) this (fun a p b => k a ⟨p, b⟩)
    ((m _).2 fun y q => (e y).trans (f2.le (Submodule.mem_map_of_mem q)))))

variable {D : Datum2}
theorem ad_cast_int (a : Vec2 D.n ℤ) : ad D.L ℚ (matrixCentralizer a) = queryKey (ad D.L ℤ a) := by
  ext p q
  simp only [ad, matrixCentralizer, queryKey, Matrix.sum_apply, map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_id]
theorem mem_commutatorPreimage_iff {U V : RationalSubspace D.n} {z : Vec2 D.n ℚ} : z ∈ commutatorPreimage D U V ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z ∈ V := by
  simp only [commutatorPreimage, Submodule.mem_iInf]; rfl
theorem exists_ad_entry_bound (D : Datum2) : ∃ C : ℕ, ∀ (a : Vec2 D.n ℤ) (X : ℕ), (∀ i, |a i| ≤ X) → ∀ i j, |ad D.L ℤ a i j| ≤ (D.n * (X * C) : ℕ) := by
  obtain ⟨C, h⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => (D.L.c p.1 p.2.1 p.2.2).natAbs
  refine ⟨C, fun a X b i j => ?_⟩
  rw [ad, Matrix.sum_apply]
  exact rowSchedule b fun l => (Int.natCast_natAbs _).symm.trans_le (Int.ofNat_le.2 (h (l, i, j)))

theorem den (D : Datum2) : ∃ C c : ℕ, ∀ U X y, SpannedByBounded U X → D.TorsionMatrixCompatibility U y →
    ∃ N ≤ (D.n * (X * C) + 2) ^ c * (killingMatrix2 D.L ℤ).det.natAbs ^ 2, D.PrimePowerOrbitLocalSpec U N := by
  obtain ⟨C, hC⟩ := exists_ad_entry_bound D
  obtain ⟨c, H⟩ := ThetaMatrixArithmetic.Z.hOneLeZ2 (Fin D.n)
  refine ⟨C, c, fun U X y h o => ?_⟩
  obtain ⟨N, ⟨hNMem, d⟩, b⟩ := (H (U.map (adLinear D.L ℚ)) (D.n * (X * C) : ℕ) (Nat.cast_nonneg _) (Submodule.map_le_iff_le_comap.2
    (indicator2 h fun a m b => Submodule.subset_span ⟨⟨_, m, rfl⟩, _, ad_cast_int a, fun i j => by exact_mod_cast hC a X b i j⟩))).2 (by
      rintro _ ⟨w, m, rfl⟩ k
      rw [PrimeFiltrationFamily.trace_form_nondegenerate o m fun a q => (killing_eq_trace_ad_mul _ _).trans (k _ ⟨a, q, rfl⟩), map_zero])
  have hDetNeZero : ((killingMatrix2 D.L ℤ).det : ℚ) ≠ 0 := (Int.cast_det _).trans_ne (killing_det_ne_zero (R := ℚ) D.mem)
  refine ⟨N * _, Nat.mul_le_mul_right _ (by exact_mod_cast b),
    mul_pos hNMem (pow_pos (Int.natAbs_pos.2 (Int.cast_ne_zero.1 hDetNeZero)) 2), fun a => ?_⟩
  obtain ⟨B, ⟨w, m, e⟩, k⟩ := d (ad D.L ℤ a)
  have e1 : matrixCentralizer (fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) = queryKey (killingMatrix2 D.L ℤ) *ᵥ w := funext fun i => by
    have := killing_eq_trace_ad_mul (L := D.L) (matrixCentralizer (Pi.single i 1)) w
    rw [ad_cast_int, ad_eq_ad_linear w, e, ThetaMatrixArithmetic.Z.trace_mul_int_cast, show matrixCentralizer (Pi.single i 1) = Pi.single i 1 from funext fun j => by
      simp [matrixCentralizer, Pi.single_apply], single_one_dotProduct] at this
    exact this.symm
  have e2 : matrixCentralizer (((killingMatrix2 D.L ℤ).det • (killingMatrix2 D.L ℤ).adjugate) *ᵥ fun i => (ad D.L ℤ (Pi.single i 1) * B).trace) =
      ((killingMatrix2 D.L ℤ).det : ℚ) ^ 2 • w := by
    have := congrArg (Int.castRingHom ℚ).mapMatrix (smul_mul_assoc (killingMatrix2 D.L ℤ).det (killingMatrix2 D.L ℤ).adjugate (killingMatrix2 D.L ℤ))
    rw [adjugate_mul, map_mul, map_zsmul _ _ (_ • 1), map_zsmul _ _ 1, map_one] at this
    rw [int_cast_mulVec_rat, e1, mulVec_mulVec]
    refine (congrArg (· *ᵥ w) this).trans ?_
    simp only [smul_mulVec, one_mulVec, pow_two, mul_smul, Int.cast_smul_eq_zsmul]
  refine ⟨_, e2 ▸ U.smul_mem _ m, fun x q => ?_⟩
  have := k _ ⟨x, q, rfl⟩
  rw [← ad_cast_int, ← e, ad_eq_ad_linear, ← map_smul, ← map_sub, ← ad_eq_ad_linear, ← ad_eq_ad_linear, ← killing_eq_trace_ad_mul] at this
  rw [e2, Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, sq_abs, mul_comm, mul_smul, ← smul_sub, smul_dotProduct,
    this, smul_zero]

open Polynomial in
theorem scaleChain : BlockStatementFamily := fun D => by
  obtain ⟨a, ha⟩ := nsmul_eq_zero_of_mem_kernel D.n
  obtain ⟨b, hb⟩ := cut2 D.n
  obtain ⟨e, he⟩ := exists_ad_entry_bound D
  obtain ⟨f, g, hd⟩ := den D
  obtain ⟨c, H⟩ := exists_eval_le_pow ((C D.n * (Polynomial.X * C f) + 2) ^ g * C ((killingMatrix2 D.L ℤ).det.natAbs ^ 2) + ((Polynomial.X + 2) ^ b + 2) ^ a +
    (C D.n * ((Polynomial.X + 2) ^ b * (C D.n * (Polynomial.X * C e))) + 2) ^ a)
  simp only [eval_add, eval_mul, eval_pow, eval_C, eval_X, eval_ofNat] at H
  refine ⟨c, fun U X h => ⟨fun y o => (hd U X y h o).imp fun N k => ⟨by have := H X; omega, k.2⟩, fun V h' => ?_⟩⟩
  obtain ⟨S, s1, s2⟩ := hb U X h
  obtain ⟨T, t1, t2⟩ := hb V X h'
  refine ⟨mono (ha _ ((X + 2) ^ b) ⟨S ∪ T, fun s m => m.elim (s1 s) (t1 s), fun x => ?_⟩) (by have := H X; omega),
    mono (ha _ (D.n * ((X + 2) ^ b * (D.n * (X * e)))) ⟨Set.image2 (fun s a => s ᵥ* ad D.L ℤ a) T
      {a | matrixCentralizer a ∈ U ∧ ∀ i, |a i| ≤ X}, ?_, fun z => ?_⟩) (by have := H X; omega)⟩
  · rw [Submodule.mem_inf, s2, t2, Set.forall_mem_union]
  · rintro _ ⟨s, m, a, q, rfl⟩ i
    exact rowSchedule (t1 s m) fun l => he a X q.2 l i
  · have : ∀ s a, z ⬝ᵥ matrixCentralizer (s ᵥ* ad D.L ℤ a) = (ad D.L ℚ (matrixCentralizer a) *ᵥ z) ⬝ᵥ matrixCentralizer s := fun s a => by
      rw [← mulVec_transpose, int_cast_mulVec_rat, dotProduct_mulVec, ← mulVec_transpose, ad_cast_int]
      rfl
    simp only [mem_commutatorPreimage_iff, Set.forall_mem_image2, this]
    refine ⟨fun k s m a q => (t2 _).1 (k _ q.1) s m, fun k x q => ?_⟩
    rw [ad_mul_vec_antisymm]
    exact neg_mem (indicator2 (W := V.comap (ad D.L ℚ z).mulVecLin) h (fun a p r => by
      rw [Submodule.mem_comap, mulVecLin_apply, ad_mul_vec_antisymm]; exact neg_mem ((t2 _).2 fun s m => k s m a ⟨p, r⟩)) q)

end PureShimura2.LinearGroup.HeightBoundedSubspaces
