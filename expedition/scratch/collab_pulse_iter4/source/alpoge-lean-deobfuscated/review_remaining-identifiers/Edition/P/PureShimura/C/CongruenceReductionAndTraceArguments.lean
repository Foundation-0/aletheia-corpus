/- Reading edition
Relates integer matrices to their reductions modulo N, proves positivity of the trace of a
nonzero square of a form-symmetric matrix, and assembles Galois flatness results into
integer step and leaf-preservation statements.
-/

import P.PureShimura.K.KillingOrthogonalityReductions
import P.PureShimura.S.SpectralCalculusForQSymmetricMatrices

set_option autoImplicit false
noncomputable section
namespace PureShimura2.LinearGroup.CoordinateAgreement
open Matrix Module PureShimura2.L PureShimura2.Datum2
open Siegel2 (NonzeroScalarProportional)

section
variable {n : ℕ} {N : ℕ} {A B : SquareMatrix n ℤ}
def gatherAt (N : ℕ) : SquareMatrix n ℤ →+* SquareMatrix n (ZMod N) := (Int.castRingHom (ZMod N)).mapMatrix
theorem congr_iff_limMatrix_eq : sameValueAt N A B ↔ gatherAt N A = gatherAt N B := by
  rw [← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
  exact forall₂_congr fun i j => (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).symm
theorem eq_zero_of_forall_dvd2 {a : ℤ} (h : ∀ N : ℕ, 0 < N → (N : ℤ) ∣ a) : a = 0 :=
  Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h _ (Nat.succ_pos a.natAbs)) (Nat.lt_succ_self _)
theorem eq_of_forall_congr (h : ∀ N, 0 < N → sameValueAt N A B) : A = B :=
  sub_eq_zero.1 (Matrix.ext fun i j => eq_zero_of_forall_dvd2 fun N a => h N a i j)
theorem trace_reduction_eq_cast (A : SquareMatrix n ℤ) : (gatherAt N A).trace = (A.trace : ℤ) := by simp [gatherAt, trace]

theorem trace_sq_pos_of_symmetric {Q T : SquareMatrix n ℝ} (h : Q.PosDef) (s : Tᵀ * Q = Q * T) (z : T ≠ 0) : 0 < (T * T).trace := by
  obtain ⟨P, P', d, e, -, rfl⟩ := exists_simultaneous_diagonalization4 h s
  rw [mul_assoc, ← mul_assoc P', ← mul_assoc P', mul_eq_one_comm.1 e, one_mul, ← mul_assoc, trace_mul_comm, ← mul_assoc,
    ← mul_assoc, mul_eq_one_comm.1 e, one_mul, diagonal_mul_diagonal, trace_diagonal]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (show d ≠ 0 by rintro rfl; exact z (by simp))
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.2 hi⟩
end

variable {D : Datum2} {u u' : ℕ → SquareMatrix D.n ℤ} {y : Vec2 D.n ℝ}

theorem eq_of_mul_congr (w : LocalCompatibility2 D u u') {A B : SquareMatrix D.n ℤ} (h : ∀ N, 0 < N → gatherAt N A * gatherAt N (u N) = gatherAt N B * gatherAt N (u N)) : A = B :=
  eq_of_forall_congr fun N a => congr_iff_limMatrix_eq.2 (by
    have e := congr_iff_limMatrix_eq.1 (w.inv N a).2
    rw [map_mul, map_one] at e
    rw [← mul_one (gatherAt N A), ← e, ← mul_assoc, h N a, mul_assoc, e, mul_one])

theorem perm_apply_eq_of_fixes_torsion (hCombined3 : IntegralScalingHeightBound) (w : LocalCompatibility2 D u u') (hMemCover2 : sameValueAt 3 (u 3) 1) {Q : SquareMatrix D.n ℝ} (hQ : Q.PosDef) (S : Set (SquareMatrix D.n ℤ))
    (h : ∀ z ∈ S, (z.map Int.cast)ᵀ * Q = Q * z.map Int.cast ∧ ∃ z' ∈ S, ∀ M, 0 < M → sameValueAt M (u M * z) (z' * u M)) :
    ∀ z ∈ S, ∀ M, 0 < M → sameValueAt M (u M * z) (z * u M) := by
  let c : SquareMatrix D.n ℤ →+* SquareMatrix D.n ℝ := (Int.castRingHom ℝ).mapMatrix
  let A : AddSubgroup (ℕ → SquareMatrix D.n ℤ) :=
    { carrier := {z | ∀ j, (c (z j))ᵀ * Q = Q * c (z j) ∧
        ∀ M, 0 < M → gatherAt M (u M) * gatherAt M (z j) = gatherAt M (z (j + 1)) * gatherAt M (u M)}
      add_mem' := fun a b j => ⟨by rw [Pi.add_apply, map_add, transpose_add, add_mul, mul_add, (a j).1, (b j).1],
        fun M m => by rw [Pi.add_apply, Pi.add_apply, map_add, map_add, add_mul, mul_add, (a j).2 M m, (b j).2 M m]⟩
      zero_mem' := fun j => ⟨by simp, fun M m => by simp⟩
      neg_mem' := fun a j => ⟨by rw [Pi.neg_apply, map_neg, transpose_neg, neg_mul, mul_neg, (a j).1],
        fun M m => by rw [Pi.neg_apply, Pi.neg_apply, map_neg, map_neg, neg_mul, mul_neg, (a j).2 M m]⟩ }
  have key := hCombined3 A (AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun b => (a.1 0 * b.1 0).trace) fun b b' => by
      rw [← trace_add, ← mul_add]; rfl) fun a a' => AddMonoidHom.ext fun b =>
        show ((a.1 0 + a'.1 0) * b.1 0).trace = _ + _ by rw [add_mul, trace_add]; rfl)
    (fun a => ⟨fun j => a.1 (j + 1), fun j => a.2 (j + 1)⟩) (fun a b => trace_mul_comm (a.1 0) (b.1 0)) (fun a ne => by
      have z : c (a.1 0) ≠ 0 := fun e => ne (Subtype.ext (funext fun j => by
        induction j with
        | zero => exact Matrix.ext fun p q => Int.cast_eq_zero.1 (congrFun (congrFun e p) q)
        | succ j ih =>
          refine eq_of_mul_congr w fun M m => ?_
          rw [← (a.2 j).2 M m, show a.1 j = 0 from ih]
          simp))
      have := trace_sq_pos_of_symmetric hQ (a.2 0).1 z
      rw [← map_mul, show (c (a.1 0 * a.1 0)).trace = ((a.1 0 * a.1 0).trace : ℤ) by simp [c, trace, mul_apply]] at this
      exact_mod_cast this) (fun a b => sub_eq_zero.1 (eq_zero_of_forall_dvd2 fun M m => by
      have e := congr_iff_limMatrix_eq.1 (w.inv M m).2
      rw [map_mul, map_one] at e
      refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ M).1 ?_
      change (((a.1 1 * b.1 1).trace - (a.1 0 * b.1 0).trace : ℤ) : ZMod M) = 0
      rw [Int.cast_sub, ← trace_reduction_eq_cast, ← trace_reduction_eq_cast, map_mul, map_mul, ← mul_one (gatherAt M (b.1 1)), ← e, ← mul_assoc (gatherAt M (b.1 1)),
        ← (b.2 0).2 M m, ← mul_assoc, ← mul_assoc, ← (a.2 0).2 M m, trace_mul_comm, ← mul_assoc, ← mul_assoc,
        mul_eq_one_comm.1 e, one_mul, sub_self])) (fun a => by
      have e : ∀ j, sameValueAt 3 (a.1 (j + 1)) (a.1 j) := fun j => congr_iff_limMatrix_eq.2 (by
        have := (a.2 j).2 3 three_pos
        rw [congr_iff_limMatrix_eq.1 hMemCover2, map_one, one_mul, mul_one] at this
        exact this.symm)
      choose b hb using e
      obtain ⟨b, hb⟩ : ∃ b : ℕ → SquareMatrix D.n ℤ, ∀ j, a.1 (j + 1) - a.1 j = 3 • b j :=
        ⟨fun j => Matrix.of (b j), fun j => Matrix.ext fun p q => (hb j p q).trans (nsmul_eq_mul 3 _).symm⟩
      refine ⟨⟨b, fun j => ⟨?_, fun M m => ?_⟩⟩, Subtype.ext (funext hb)⟩
      · have hc : (3 : ℝ) • c (b j) = c (a.1 (j + 1)) - c (a.1 j) := by
          rw [← map_sub, hb, map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_ofNat]
        refine smul_right_injective _ (three_ne_zero (α := ℝ)) (show (3 : ℝ) • (_ * Q) = (3 : ℝ) • (Q * _) from ?_)
        rw [← smul_mul_assoc, ← transpose_smul, ← mul_smul_comm, hc, transpose_sub, sub_mul, mul_sub, (a.2 j).1, (a.2 (j + 1)).1]
      · have hMulPos := Nat.mul_pos three_pos m
        have e : sameValueAt (3 * M) (u (3 * M) * 3 • b j) (3 • b (j + 1) * u (3 * M)) := congr_iff_limMatrix_eq.2 (by
          rw [← hb, ← hb, map_mul, map_mul, map_sub, map_sub, mul_sub, sub_mul, (a.2 j).2 _ hMulPos, (a.2 (j + 1)).2 _ hMulPos])
        rw [congr_iff_limMatrix_eq.1 (w.action_entry_compatible M _ hMulPos (Dvd.intro_left 3 rfl)).1, ← map_mul, ← map_mul]
        refine congr_iff_limMatrix_eq.1 fun p q => (mul_dvd_mul_iff_left (three_ne_zero (α := ℤ))).1 ?_
        have := e p q
        rwa [mul_smul_comm, smul_mul_assoc, ← smul_sub, Nat.cast_mul, Matrix.smul_apply, nsmul_eq_mul] at this)
  choose! f f1 f2 using fun z a => (h z a).2
  intro z hz M m
  have s : ∀ j, f^[j] z ∈ S := fun j => Function.Iterate.rec (· ∈ S) hz f1 j
  have := congrFun (congrArg Subtype.val (key ⟨fun j => f^[j] z, fun j => ⟨(h _ (s j)).1, fun M m => by
    simp only [← map_mul, Function.iterate_succ_apply']
    exact congr_iff_limMatrix_eq.1 (f2 _ (s j) M m)⟩⟩)) 0
  have e := f2 z hz M m
  rwa [show f z = z from this] at e

theorem projection_commutes_twisted_killing {U : RationalSubspace D.n} {N : ℕ} {v : SquareMatrix D.n ℤ} (h : D.TorsionMatrixCompatibility U y) (p : D.IsCellProjection U N v) :
    (v.map Int.cast)ᵀ * D.twistedKillingForm y = D.twistedKillingForm y * v.map Int.cast := by
  have e : ((N : ℝ) • 1 - v.map Int.cast)ᵀ * D.twistedKillingForm y * v.map Int.cast = 0 := Matrix.ext fun i j => by
    have a := killing_cast_eq_zero_of_orth (p.2 (Pi.single i 1)).2 (PrimeFiltrationFamily.involution_mulVec_mem_real_span h (cast_mem_realSpan (p.2 (Pi.single j 1)).1))
    rw [bounded_generated_field_properties, ← neg_eq_zero, ← PrimeFiltrationFamily.twisted_killing_pairing_eq] at a
    rw [mul_assoc, Matrix.zero_apply, ← a, mul_apply, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    · simp [countable_algebraicClosure_rat, matrixCentralizer, one_apply, Pi.single_apply, apply_ite]
    · simp [countable_algebraicClosure_rat, matrixCentralizer, mul_apply, mulVec, dotProduct, Pi.single_apply]
  have s : (D.twistedKillingForm y)ᵀ = D.twistedKillingForm y := (PrimeFiltrationFamily.twisted_killing_posDef h.1).isHermitian
  have e' := congrArg transpose e
  rw [transpose_mul, transpose_mul, transpose_transpose, s, transpose_zero, mul_sub, mul_sub, sub_eq_zero] at e'
  rw [transpose_sub, sub_mul, sub_mul, sub_eq_zero, mul_assoc _ᵀ, mul_assoc _ᵀ, ← e'] at e
  refine smul_right_injective _ (Nat.cast_ne_zero.2 p.1.ne' : (N : ℝ) ≠ 0) ?_
  simpa using e.symm

theorem integer_steps_of_galois_flat (hCombined3 : IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (m0 : FrobeniusNorm) (k : K) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) {C : GaloisCorrespondence2 D} (c1 : LocalPowers C) {σ : ℂ ≃+* ℂ} {U : RationalSubspace D.n}
    (m : C.GaloisCompatibleData σ y y u) (hAdmissible56 : D.IsMinimalLie U y) : IsModularlyIntertwined u U U := by
  obtain ⟨u', w, -⟩ := (m0 D C σ y y u m).1
  have st : ∀ N U v, D.IsMinimalLie U y → D.IsCellProjection U N v → ∃ U' v', D.IsMinimalLie U' y ∧ D.IsCellProjection U' N v' ∧ IsModularlyIntertwined u U U' ∧
      ∀ M, 0 < M → sameValueAt M (u M * v) (v' * u M) := fun N U v t p => by
    obtain ⟨U', t', a1, a2, -⟩ := height_bound_of_offdiag D C σ y y u U c1 m t
    obtain ⟨N', d⟩ := (overflow_le_bucket_capacity D U' y t'.1).1
    obtain ⟨v', hvBound, hvCap⟩ := ((k D u u' w U U' a1).2.2.2.2 a2.le).2 N v N' p d
    exact ⟨U', v', t', hvBound, a1, hvCap⟩
  obtain ⟨N, d⟩ := (overflow_le_bucket_capacity D U y hAdmissible56.1).1
  obtain ⟨v, p⟩ := ((overflow_le_bucket_capacity D U y hAdmissible56.1).2.1 N).1 d
  have fx := perm_apply_eq_of_fixes_torsion hCombined3 w (C.wf _ _ _ _ m).2.2.1 (PrimeFiltrationFamily.twisted_killing_posDef hAdmissible56.1.1) {v | ∃ U, D.IsMinimalLie U y ∧ D.IsCellProjection U N v}
    (fun v ⟨U, t, p⟩ => ⟨projection_commutes_twisted_killing t.1 p, (st N U v t p).elim fun U' ⟨v', a⟩ => ⟨v', ⟨U', a.1, a.2.1⟩, a.2.2.2⟩⟩) v ⟨U, hAdmissible56, p⟩
  obtain ⟨U', v', t', p', a1, a2⟩ := st N U v hAdmissible56 p
  obtain rfl : v = v' := eq_of_mul_congr w fun M a => by
    rw [← map_mul, ← map_mul, ← congr_iff_limMatrix_eq.1 (fx M a), congr_iff_limMatrix_eq.1 (a2 M a)]
  refine fun M a x hx => (a1 M a x hx).imp fun b hb => ⟨?_, hb.2⟩
  have e := PrimeFiltrationFamily.trace_form_nondegenerate t'.1 (sub_mem (U'.smul_mem (N : ℚ) hb.1) (p'.2 b).1) (p'.2 b).2
  rw [← U.smul_mem_iff (Nat.cast_ne_zero.2 p.1.ne' : (N : ℚ) ≠ 0), sub_eq_zero.1 e]
  exact (p.2 b).1

theorem self_correspondence_preserves_leaves (hCombined3 : IntegralScalingHeightBound) (overflow_le_bucket_capacity : F.SpecialLieStructure) (m0 : FrobeniusNorm) (k : K) (c1 : PointMorphisms) (height_bound_of_offdiag : MinimalLieDomainGaloisTransport) : SelfCorrespondencePreservesLeafSpace :=
  fun D C _ _ _ _ m hAdmissible56 => integer_steps_of_galois_flat hCombined3 overflow_le_bucket_capacity m0 k height_bound_of_offdiag (c1 D C) m hAdmissible56

end PureShimura2.LinearGroup.CoordinateAgreement
