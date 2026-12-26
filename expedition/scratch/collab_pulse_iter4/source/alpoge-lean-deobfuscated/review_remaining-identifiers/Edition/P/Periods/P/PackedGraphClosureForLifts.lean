/- Reading edition
Shows translation by sixteen times a lattice point fixes half-integer theta
characteristics, and produces a packed graph closure for compatible lifts whose maps
preserve a scaled symplectic form.
-/

import P.Periods.D.DuplicationViaHalfProducts

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Matrix MvPolynomial

variable {g q k m m' d : ℕ} {C C' : Type} [AddCommGroup C] [AddCommGroup C'] {Γ : Subgroup (RingAut ℂ)}
  {Y : ThetaEmbeddedCover g q m C Γ} {Y' : ThetaEmbeddedCover g q m' C' Γ}

private theorem theta_char_translate_invariant {Ω : Matrix (Fin g) (Fin g) ℂ} (hPos22 : CellAssignment Ω) (β : LayeredIndex (Fin g) 2) (l) :
    translateWitt 1 (16 • localShiftPoint l) (translateWitt 1 (point2 β) (thetaChar Ω)) = translateWitt 1 (point2 β) (thetaChar Ω) := by
  funext x
  obtain ⟨w, hw⟩ := equivariant β
  have e : 16 • localShiftPoint l = localShiftPoint ((16 : ℤ) • l) := by
    rw [latticePoint_zsmul, ← Nat.cast_smul_eq_nsmul ℝ]
    norm_num
  rw [translateWitt, e, translateTheta_add_lattice hPos22, ← ex_intCast, ← ex_add, ← ex_add, ← mul_assoc, ← ex_add, ← sym_smul_left,
    show (2 : ℝ) • point2 β = localShiftPoint w from hw, sym_latticePoint]
  refine (congrArg (· * _) ((ex_eq_of_sub_even (128 * (l.1 ⬝ᵥ l.2) + 8 * (w.1 ⬝ᵥ l.2 - w.2 ⬝ᵥ l.1)) ?_).trans ex_zero)).trans
    (one_mul _)
  simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  push_cast
  ring

theorem ThetaEmbeddedCover.IsCompatibleLift2.exists_matches_of_symplectic_scaling {U W : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : Y.IsCompatibleLift2 Y' U)
    {Ω T : Matrix (Fin g) (Fin g) ℂ} (hPos22 : CellAssignment Ω) (linear : ∀ a, remaining_condition Ω (W a) = T *ᵥ remaining_condition Y.cover.Ω a)
    (integral : ∀ a, Y.cover.map a = 0 → ∃ l, W a = localShiftPoint l) {j : ℕ}
    (form : ∀ a b, sym (U a) (U b) + sym (W a) (W b) = 4 ^ j * sym a b) :
    ∃ G, Y.ValuesConjugate Y' (4 ^ j) (Y.correspondenceGraph Y' U) G := by
  obtain ⟨β, hβ⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero hPos22 even_two two_ne_zero 0)
  rw [theta_const_eq_translate hPos22] at hβ
  replace hβ : translateWitt 1 (point2 β) (thetaChar Ω) 0 ≠ 0 := by simpa using hβ
  obtain ⟨T', linear'⟩ := h.linear
  have two : (2 : ℝ) ^ j ≠ 0 := by positivity
  let r : ℝ := ((2 : ℝ) ^ j)⁻¹
  have hSymScale (a b) : sym (r • U a) (r • U b) + sym (r • W a) (r • W b) = sym a b := by
    simp only [sym_smul_left, sym_smul_right, ← mul_add, form, r]
    rw [show (4 : ℝ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]
    field_simp
  have scale (n : ℕ) (x : V (Fin g)) : r • ((n * 2 ^ j) • x) = n • x := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    simp only [r]
    push_cast
    field_simp
  have key (i) : ∃ Q : MvPolynomial (Fin m) ℂ, Q.IsHomogeneous (4 ^ j) ∧ ∀ x,
      Y'.ψ i (r • U (2 ^ j • x)) * translateWitt 1 (point2 β) (thetaChar Ω) (r • W (2 ^ j • x)) = eval (fun i => Y.ψ i x) Q := by
    refine Y.coverSpec.exists_homogeneous_poly_of_periodic j (F := fun x => Y'.ψ i (r • U x) * translateWitt 1 (point2 β) (thetaChar Ω) (r • W x)) ?_ fun l hl => ?_
    · have holomorphic := IsHolomorphicAtIdentity.abelianProd (k := 1) Y.cover.siegelProof (W := ![Y'.cover.Ω, Ω]) (l := fun _ => 1)
        (G := ![Y'.ψ i, translateWitt 1 (point2 β) (thetaChar Ω)]) (Fin.forall_fin_two.2 ⟨Y'.cover.siegelProof, hPos22⟩)
        (Fin.forall_fin_two.2 ⟨(Y'.coverSpec.isTheta i).1, hPos22.holomorphic.translateWitt hPos22 _⟩) ![r • U, r • W] ![r • T', r • T]
        (Fin.forall_fin_two.2 ⟨fun a => by simp [periodMap_smul, linear', smul_mulVec],
          fun a => by simp [periodMap_smul, linear, smul_mulVec]⟩)
        fun a b => by simpa using hSymScale a b
      simpa using holomorphic
    · funext x
      obtain ⟨l', e⟩ := integral l hl
      have p := congrFun ((Y'.coverSpec.isTheta i).2 _ (h.kernel l hl)) (r • U x)
      have p' := congrFun (theta_char_translate_invariant hPos22 β l') (r • W x)
      rw [← p, ← p', translateWitt, translateWitt.eq_1 1 (16 • U l), translateWitt.eq_1 1 (16 • localShiftPoint l'), ← hSymScale, map_add, map_add, smul_add, smul_add, map_nsmul, map_nsmul,
        scale, scale, e, Complex.ofReal_add, mul_add, ex_add]
      ring
  choose Q hQ value using key
  have value' (a i) : eval (Y.coord10 a) (Q i) = translateWitt 1 (point2 β) (thetaChar Ω) (W (16 • a)) * Y'.coord10 (U a) i := by
    have := value i (16 • a)
    rw [map_nsmul U, map_nsmul W, ← one_mul (2 ^ j), scale, scale, one_smul, one_smul, map_nsmul U, mul_comm] at this
    exact this.symm
  refine ⟨Q, hQ, ?_, ?_⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 (Y'.point_coordinates_ne_zero (U 0))
    exact ⟨i, by rw [value', smul_zero, map_zero W]; exact mul_ne_zero hβ hi⟩
  · rintro a a' ⟨b, hb⟩
    obtain ⟨c, hc⟩ := cover_eq_iff_proportional.1 (congrArg Prod.fst hb).symm
    obtain ⟨c', hc'⟩ := cover_eq_iff_proportional.1 (congrArg Prod.snd hb)
    refine ⟨c ^ 4 ^ j * (translateWitt 1 (point2 β) (thetaChar Ω) (W (16 • b)) * c'), fun i => ?_⟩
    rw [show Y.coord10 a = fun i => c * Y.coord10 b i from funext hc, eval_smul_of_isHomogeneous13 (hQ i),
      value', hc']
    ring

end PeriodLatticeRealization
