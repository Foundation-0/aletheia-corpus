/- Reading edition
Derives bihomogeneous addition identities from theta relations and constructs a level-four
projective torus parametrization with the prescribed period lattice.
-/

import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.T.TwistedThetaAdditionRelations
import P.AdditionalResults.T.ThetaNormRatioBound
import P.AdditionalResults.C.ComplexThetaAdditionIdentity
import P.AdditionalResults.P.ProjectiveTorusParametrizationAxioms
import P.AdditionalResults.T.ThetaDataAndBihomogeneousAddition

namespace ThetaArithmetic.T

open CategoryTheory AlgebraicGeometry Matrix AbelianVarietyArithmetic Transcendence.K Torsion5 Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : ComplexSubfield} {e : AlgNumbers →+* ℂ} {B : AbelianVariety3 M} {w : B.X ⟶ B.X}
  {j : V (Fin g) →+ Hypotheses.CoordinateFamily B (e.comp (algebraMap M AlgNumbers))} {σ : RingAut ℂ}
namespace LevelFourTheta

section
open MvPolynomial TwistedTheta

theorem addition_law_of_theta_relations {k : Type} [Field k] {r : ℕ} {e : ℚ → k} {θ : RatCharSpace (Fin g) → k} (h : AbstractTheta r e θ)
    (hr : 2 ≤ r) (h₀ : (r : k) ≠ 0) (hs : NonvanishingOnTorsionCosets r θ) : HasBihomogeneousAdditionLaw r (levelThetaCoord (r ^ 2) e θ) := by
  have hRNeZero : r ≠ 0 := by omega
  have m0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hRNeZero
  have hThetaEq : ∀ a (b : LayeredIndex (Fin g) (r ^ 2)), levelThetaCoord (r ^ 2) e θ a b = T e θ (r ^ 2 • a) (hpq2 b) :=
    fun _ _ => rfl
  have : NeZero (r ^ 2) := ⟨m0⟩
  have hDvdNeg : ∀ x : Fin (r ^ 2), ((r ^ 2 : ℕ) : ℤ) ∣ ((-x : Fin _) : ℕ) + (x : ℕ) := fun x => by
    rw [Fin.val_neg]
    split_ifs with q
    · simp [q]
    · rw [Nat.cast_sub x.2.le, sub_add_cancel]
  have hNegMem : ∀ b : LayeredIndex (Fin g) (r ^ 2), -hpq2 (-b) - hpq2 b ∈ intLattice (Fin g) := fun b => by
    choose f hf using hDvdNeg
    have m1 : ((r ^ 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 m0
    have k : ∀ x : Fin (r ^ 2), -(((-x : Fin _) : ℕ) / ((r ^ 2 : ℕ) : ℚ)) - (x : ℕ) / (r ^ 2 : ℕ) =
        ((-f x : ℤ) : ℚ) := fun x => by
      have := congrArg (Int.cast : ℤ → ℚ) (hf x)
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_natCast, Int.cast_natCast] at this
      rw [Int.cast_neg]
      field_simp
      linear_combination -this
    exact mem_int_lattice_iff.2 ⟨(fun i => -f (b.1 i), fun i => -f (b.2 i)),
      Prod.ext (funext fun i => k _) (funext fun i => k _)⟩
  choose u u0 hu using fun b => twisted_theta_shift_lattice h (hNegMem b)
  have hTNeg : ∀ a (b : LayeredIndex (Fin g) (r ^ 2)), T e θ (-(r ^ 2 • a)) (hpq2 b) =
      u (-b) * levelThetaCoord (r ^ 2) e θ a (-b) := fun a b => by
    rw [hThetaEq, ← hu, neg_neg, ← twisted_theta_neg h, neg_neg]
  obtain ⟨c, c1, c2⟩ := hs 0
  rw [zero_add] at c2
  have cd : Fintype.card (Unit ⊕ Unit ⊕ Fin r ⊕ Fin (r - 2)) = 2 * r := by simp; omega
  have hSubSmul : ∀ B : RatCharSpace (Fin g), (r - 2) • B = r • B - 2 • B := fun B => by
    rw [eq_sub_iff_add_eq, ← add_smul, Nat.sub_add_cancel hr]
  refine ⟨fun a q => ?_, fun i j l => ?_⟩
  · obtain ⟨b, hbTorsion, hNormSub3⟩ := hs (r ^ 2 • a)
    obtain ⟨z, hz⟩ := mem_int_lattice_iff.1 (sq_smul_mem_int_lattice hbTorsion)
    obtain ⟨i, h1, -⟩ := exists_torsion_rep_mod m0 hz
    obtain ⟨v, -, hVSpec⟩ := twisted_theta_shift_lattice h h1
    have := hVSpec (r ^ 2 • a)
    rw [← hThetaEq, q, Pi.zero_apply, mul_zero] at this
    exact mul_ne_zero (ne_zero3 h _) hNormSub3 this
  · obtain ⟨b, hbTorsion, hNormSub3⟩ := hs (hpq2 i - hpq2 j + ∑ s, hpq2 (l s))
    let o : Fin r := ⟨0, by omega⟩
    let γ : Fin r → RatCharSpace (Fin g) := Function.update (fun _ => c) o (hpq2 i - hpq2 j + ∑ s, hpq2 (l s) + b)
    have g1 : ∏ s, θ (γ s) ≠ 0 := Finset.prod_ne_zero_iff.2 fun s _ => by
      rcases eq_or_ne s o with rfl | q
      · simpa [γ] using hNormSub3
      · simpa [γ, q] using c2
    obtain ⟨κ, ι, H⟩ := exists_complex_compatible_form h hRNeZero h₀ cd
      (Sum.elim (fun _ => hpq2 j) (Sum.elim (fun _ => -hpq2 i) (Sum.elim γ fun s => -hpq2 (l s))))
      (by
        rintro (_ | _ | s | s)
        · exact nsmul_torsion_rep_mem m0 j
        · exact smul_neg (r ^ 2) (hpq2 i) ▸ neg_mem (nsmul_torsion_rep_mem m0 i)
        · rcases eq_or_ne s o with rfl | q
          · change r ^ 2 • γ o ∈ _
            rw [show γ o = _ from Function.update_self .., smul_add, smul_add, smul_sub,
              Finset.smul_sum]
            exact add_mem (add_mem (sub_mem (nsmul_torsion_rep_mem m0 i) (nsmul_torsion_rep_mem m0 j))
              (sum_mem fun s _ => nsmul_torsion_rep_mem m0 _)) (sq_smul_mem_int_lattice hbTorsion)
          · change r ^ 2 • γ s ∈ _
            rw [show γ s = c from Function.update_of_ne q ..]
            exact sq_smul_mem_int_lattice c1
        · exact smul_neg (r ^ 2) (hpq2 (l s)) ▸ neg_mem (nsmul_torsion_rep_mem m0 _))
      (by
        convert add_mem hbTorsion (nsmul_mem c1 (Finset.univ \ {o}).card) using 1
        simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, γ,
          Finset.sum_update_of_mem (Finset.mem_univ o), Finset.sum_const, Finset.sum_neg_distrib,
          Finset.card_univ, Fintype.card_unit]
        module)
    refine ⟨∑ b, C ((∏ s, θ (γ s))⁻¹ * κ b * u (-ι b (.inr (.inl ()))) *
      ∏ s, θ (hpq2 (ι b (.inr (.inr (.inr s)))))) * (X (.inl (ι b (.inl ()))) *
      X (.inl (-ι b (.inr (.inl ())))) * ∏ s, X (.inr (ι b (.inr (.inr (.inl s)))))), ?_,
      fun a b => ?_⟩
    · refine IsWeightedHomogeneous.sum _ _ _ fun b _ => IsWeightedHomogeneous.C_mul ?_ _
      rw [show ((2, r) : ℕ × ℕ) = (1, 0) + (1, 0) + ∑ _ : Fin r, (0, 1) by simp]
      exact ((isWeightedHomogeneous_X k _ _).mul (isWeightedHomogeneous_X k _ _)).mul
        (IsWeightedHomogeneous.prod _ _ (fun _ => ((0, 1) : ℕ × ℕ))
          fun s _ => isWeightedHomogeneous_X k _ _)
    · have := H (Sum.elim (fun _ => r ^ 2 • (a - b)) (Sum.elim (fun _ => -(r ^ 2 • (a + b)))
        (Sum.elim 0 fun _ => -(r ^ 2 • b)))) (-(r ^ 2 • b)) (by
          simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
          Finset.card_univ, Fintype.card_unit, Fintype.card_fin, Pi.zero_apply, hSubSmul]
          module)
      simp only [Fintype.prod_sum_type, Sum.elim_inl, Sum.elim_inr, Fintype.prod_unique, twisted_theta_neg h,
        Pi.zero_apply, twisted_theta_zero h, sub_self, zero_sub, neg_neg,
        show r ^ 2 • (a - b) - -(r ^ 2 • b) = r ^ 2 • a by module,
        show -(r ^ 2 • (a + b)) - -(r ^ 2 • b) = -(r ^ 2 • a) by module, hTNeg, ← hThetaEq] at this
      simp only [map_sum, map_mul, map_prod, eval_C, eval_X, Sum.elim_inl, Sum.elim_inr]
      refine mul_left_cancel₀ g1 (Eq.trans ?_ (this.symm.trans (by ring)))
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      field_simp

end

open PiIExponential

theorem rational_theta_coords_eq_complex (m : ℕ) (a : RatCharSpace (Fin g)) :
    levelThetaCoord m (fun t => ex t) (fun a => thetaChar Ω (withTensor a)) a = scaledTranslatedThetaChar m Ω (withTensor a) := by
  funext b
  simp only [levelThetaCoord, Transcendence.K.scaledTranslatedThetaChar, translateWitt]
  congr 2
  · simp [hyPolar, sym, hpq2, point2, withTensor, dotProduct]
  · ext <;> simp [withTensor, hpq2, point2]

theorem mem_lattice_iff_exists_shift {a : V (Fin g)} : a ∈ standardLattice2 g ↔ ∃ l, a = localShiftPoint l := by
  refine ⟨fun h => ?_, fun ⟨l, e⟩ => AddSubgroup.subset_closure ⟨l, e.symm⟩⟩
  induction h using AddSubgroup.closure_induction with
  | mem x hx => exact hx.imp fun _ => Eq.symm
  | zero => exact ⟨0, latticePoint_zero.symm⟩
  | add x y _ _ p q =>
    obtain ⟨l, rfl⟩ := p
    obtain ⟨l', rfl⟩ := q
    exact ⟨_, (latticePoint_add l l').symm⟩
  | neg x _ p =>
    obtain ⟨l, rfl⟩ := p
    exact ⟨-l, by ext <;> simp [localShiftPoint]⟩

theorem inj (h : CellAssignment Ω) {a a' : V (Fin g)} {c : ℂ} (k : scaledTranslatedThetaChar 4 Ω a = c • scaledTranslatedThetaChar 4 Ω a') :
    ∃ l, a = a' + localShiftPoint l := by
  have k₁ : ∀ x, translateWitt 1 ((4 : ℝ)⁻¹ • localShiftPoint x) (thetaChar Ω) ((4 : ℝ) • a) =
      c * translateWitt 1 ((4 : ℝ)⁻¹ • localShiftPoint x) (thetaChar Ω) ((4 : ℝ) • a') := fun x => by
    obtain ⟨r, hr⟩ := reduce2 (m := 4) x
    obtain ⟨l, hl⟩ := hr 0
    rw [show PiIExponential.up (0 : LayeredIndex (Fin g) 4) = 0 from rfl, zero_add, zero_add] at hl
    have e := translate_translate2 1 (point2 r) (localShiftPoint l) (thetaChar Ω)
    rw [h.translate_lattice_thetaChar, translate_smul, show point2 r + localShiftPoint l = (4 : ℝ)⁻¹ • localShiftPoint x by
      rw [hl, latticePoint_add, latticePoint_zsmul, smul_add, Int.cast_natCast, torsionPoint_eq_inv_smul]; simp [smul_smul]] at e
    have e1 := congrFun e ((4 : ℝ) • a)
    have e2 := congrFun e ((4 : ℝ) • a')
    have hScaleEq : translateWitt 1 (point2 r) (thetaChar Ω) ((4 : ℝ) • a) = c * translateWitt 1 (point2 r) (thetaChar Ω) ((4 : ℝ) • a') := congrFun k r
    simp only [Pi.smul_apply, smul_eq_mul] at e1 e2
    refine mul_left_cancel₀ (ex_ne_zero _) (e1.symm.trans ?_)
    rw [mul_left_comm, ← e2, hScaleEq, mul_left_comm]
  have k₂ : ∀ x a i, scaledTranslatedThetaChar 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • localShiftPoint x) i =
      ex (sym (point2 i) ((4 : ℝ)⁻¹ • localShiftPoint x) : ℝ) * ex (-sym (localShiftPoint x) a : ℝ) *
        translateWitt 1 ((4 : ℝ)⁻¹ • localShiftPoint (x + (2 : ℤ) • PiIExponential.up i)) (thetaChar Ω) ((4 : ℝ) • a) := fun x a i => by
    rw [Transcendence.K.scaledTranslatedThetaChar, translateWitt, translateWitt, torsionPoint_eq_inv_smul, latticePoint_add, latticePoint_zsmul, ← mul_assoc, ← ex_add, ← ex_add]
    congr 2
    · simp only [smul_add, smul_smul, sym_add_left, sym_add_right, sym_smul_left, sym_smul_right]
      push_cast
      ring
    · push_cast
      module
  have k₃ : ∀ x, ex (sym (localShiftPoint x) a : ℝ) • scaledTranslatedThetaChar 2 Ω ((2 : ℝ) • a + (8 : ℝ)⁻¹ • localShiftPoint x) =
      (c * ex (sym (localShiftPoint x) a' : ℝ)) • scaledTranslatedThetaChar 2 Ω ((2 : ℝ) • a' + (8 : ℝ)⁻¹ • localShiftPoint x) := fun x => by
    have z : ∀ t : ℝ, ex t * ex (-t : ℝ) = 1 := fun t => by rw [← ex_add]; simp [ex_zero]
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, k₂, k₁]
    linear_combination (ex (sym (point2 i) ((4 : ℝ)⁻¹ • localShiftPoint x) : ℝ) * c *
      translateWitt 1 ((4 : ℝ)⁻¹ • localShiftPoint (x + (2 : ℤ) • PiIExponential.up i)) (thetaChar Ω) ((4 : ℝ) • a')) *
        (z (sym (localShiftPoint x) a) - z (sym (localShiftPoint x) a'))
  obtain ⟨l, hl⟩ := h.exists_lattice_of_levelTwo_proportional ((eq_inv_smul_iff₀ (ex_ne_zero _)).2 (k₃ 0) |>.trans (smul_smul _ _ _))
  rw [latticePoint_zero, smul_zero, add_zero, add_zero] at hl
  obtain rfl : a = a' + (2 : ℝ)⁻¹ • localShiftPoint l := by
    rw [← inv_smul_smul₀ (two_ne_zero (α := ℝ)) a, hl]
    module
  have k₄ : ∀ x, ex (sym (localShiftPoint x) a' : ℝ) * ex (8 * sym a' (localShiftPoint l) : ℝ) *
      ex (sym (localShiftPoint x) (localShiftPoint l) : ℝ) = c * ex (sym (localShiftPoint x) a' : ℝ) := fun x => by
    have := k₃ x
    rw [hl, add_right_comm, h.thetaTorsion_add_lattice even_two, smul_smul] at this
    refine Eq.trans ?_ (smul_left_injective ℂ (h.thetaTorsion_ne_zero even_two two_ne_zero _) this)
    simp only [← ex_add, sym_add_left, sym_add_right, sym_smul_left, sym_smul_right]
    congr 1
    push_cast
    ring
  have hEven : ∀ x : (Fin g → ℤ) × (Fin g → ℤ), ∃ z : ℤ, x.1 ⬝ᵥ l.2 - x.2 ⬝ᵥ l.1 = 2 * z := fun x => by
    have e0 := k₄ 0
    have e1 := k₄ x
    simp only [latticePoint_zero, show ∀ y : V (Fin g), sym 0 y = 0 by simp [sym], Complex.ofReal_zero, ex_zero,
      mul_one, one_mul] at e0
    rw [← e0, mul_comm (ex _), mul_eq_left₀ (mul_ne_zero (ex_ne_zero _) (ex_ne_zero _))] at e1
    obtain ⟨z, hz⟩ := exists_int_of_ex_two_mul (r := sym (localShiftPoint x) (localShiftPoint l) / 2) (by rw [mul_div_cancel₀ _ two_ne_zero, e1])
    rw [sym_latticePoint, div_eq_iff two_ne_zero, mul_comm] at hz
    exact ⟨z, by exact_mod_cast hz⟩
  choose p hp using fun i => hEven (0, -Pi.single i 1)
  choose q hq using fun i => hEven (Pi.single i 1, 0)
  refine ⟨(p, q), congrArg _ ?_⟩
  simp only [zero_dotProduct, neg_dotProduct, single_dotProduct, one_mul, zero_sub, neg_neg,
    sub_zero] at hp hq
  ext i <;> simp [localShiftPoint, hp, hq]

end LevelFourTheta

open LevelFourTheta

theorem level_four_addition_law (h : CellAssignment Ω) : HasBihomogeneousAdditionLaw 2 (scaledTranslatedThetaChar 4 Ω) := by
  refine ⟨h.thetaTorsion_ne_zero (by decide) four_ne_zero, fun i i' l => ?_⟩
  obtain ⟨P, p1, p2⟩ := (addition_law_of_theta_relations (complex_theta_system h two_ne_zero) le_rfl two_ne_zero fun a => by
    obtain ⟨b, hb⟩ := Function.ne_iff.1 (h.thetaTorsion_ne_zero even_two two_ne_zero (withTensor ((2 : ℚ)⁻¹ • a)))
    rw [← rational_theta_coords_eq_complex, levelThetaCoord, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat, smul_inv_smul₀ two_ne_zero] at hb
    exact ⟨_, TwistedTheta.nsmul_torsion_rep_mem two_ne_zero b, right_ne_zero_of_mul hb⟩).law i i' l
  have c : ∀ b, Continuous fun a => scaledTranslatedThetaChar 4 Ω a b := fun b =>
    (h.holomorphic.translateWitt h _).continuous2.comp (continuous_const_smul _)
  refine ⟨P, p1, fun a b => (dense_isRat.prod dense_isRat).induction (P := fun x : V _ × V _ =>
    MvPolynomial.eval (Sum.elim (scaledTranslatedThetaChar 4 Ω x.1) (scaledTranslatedThetaChar 4 Ω x.2)) P =
      scaledTranslatedThetaChar 4 Ω (x.1 + x.2) i * scaledTranslatedThetaChar 4 Ω (x.1 - x.2) i' * ∏ t, scaledTranslatedThetaChar 4 Ω x.2 (l t)) ?_
    (isClosed_eq ((MvPolynomial.continuous_eval P).comp (continuous_pi ?_)) ?_) (a, b)⟩
  · rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨x, rfl⟩ := RationalLattice.exists_rational_preimage hx
    obtain ⟨y, rfl⟩ := RationalLattice.exists_rational_preimage hy
    have := p2 x y
    simp only [rational_theta_coords_eq_complex] at this
    rwa [show withTensor (x + y) = withTensor x + withTensor y by ext <;> simp [withTensor],
      show withTensor (x - y) = withTensor x - withTensor y by ext <;> simp [withTensor]] at this
  · rintro (s | s)
    exacts [(c s).comp continuous_fst, (c s).comp continuous_snd]
  · exact (((c i).comp (continuous_fst.add continuous_snd)).mul ((c i').comp
      (continuous_fst.sub continuous_snd))).mul (continuous_finsetProd _ fun t _ =>
        (c _).comp continuous_snd)

theorem exists_level_four_parametrization (h : CellAssignment Ω) : ∃ Λ, (∀ a, remaining_condition Ω a ∈ Λ ↔ a ∈ standardLattice2 g) ∧
    IsProjectiveTorusParametrization (RingHom.id ℂ) Λ (thetaLevel 4 Ω) := by
  obtain ⟨P, hP⟩ := h.exists_differential_equiv_rat
  obtain ⟨K, hKCompact, hKCover⟩ := exists_compact_fundamental_domain (n := Fin g)
  have hThetaDiff : ∀ m, Differentiable ℂ (thetaLevel m Ω) := fun m => differentiableOn_univ.1
    (analyticOnNhd_thetaLevel (Ω := fun _ => Ω) (z := fun z => z) isOpen_univ (fun _ _ => differentiableOn_const _)
      differentiableOn_id (fun _ _ => h) m).differentiableOn
  have mem : ∀ a, P a ∈ (standardLattice2 g).map (P : V (Fin g) →+ Fin g → ℂ) ↔ a ∈ standardLattice2 g := fun a =>
    AddSubgroup.mem_map_iff_mem (f := (P : V (Fin g) →+ Fin g → ℂ)) P.injective
  refine ⟨_, fun a => hP ▸ mem a, hThetaDiff 4, fun z => ?_, fun z w => ?_, fun z t c k => ?_,
    ⟨P '' K, hKCompact.image P.continuous, fun z => ?_⟩, fun z _ _ _ => ⟨1, _, (one_smul _ _).symm⟩⟩
  · obtain ⟨a, rfl⟩ := P.surjective z
    rw [hP, level_theta_eq_inv_ex_smul h]
    exact smul_ne_zero (inv_ne_zero (ex_ne_zero2 _)) (h.thetaTorsion_ne_zero (by decide) four_ne_zero a)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective w
    rw [← map_sub, mem, mem_lattice_iff_exists_shift, hP]
    refine ⟨fun ⟨c, k⟩ => ?_, fun ⟨l, k⟩ => ?_⟩
    · obtain ⟨l, rfl⟩ := inj h (a := a) (a' := b) (by
        rw [h.shifted_eq_exp_smul, k, level_theta_eq_inv_ex_smul h, smul_smul, smul_smul])
      exact ⟨l, add_sub_cancel_left _ _⟩
    · exact ⟨_, by rw [eq_add_of_sub_eq' k, level_theta_eq_inv_ex_smul h, h.thetaTorsion_add_lattice (by decide), h.shifted_eq_exp_smul, smul_smul,
        smul_smul]⟩
  · let d : Fin 2 → Fin 4 := ![0, 2]
    let D : LayeredIndex (Fin g) 2 → LayeredIndex (Fin g) 4 := fun b => (fun i => d (b.1 i), fun i => d (b.2 i))
    have e0 : ∀ x, ((d x : ℕ) : ℝ) / (4 : ℕ) = (x : ℕ) / (2 : ℕ) := fun x => by
      fin_cases x <;> norm_num [d]
    have e1 : ∀ b, point2 (D b) = point2 b := fun b => Prod.ext (funext fun i => e0 _) (funext fun i => e0 _)
    have e2 : ∀ z, thetaLevel 2 Ω ((2 : ℂ) • z) = fun b => thetaLevel 4 Ω z (D b) := fun z => funext fun b => by
      simp only [thetaLevel, e1, smul_smul]
      norm_num
    have d1 := ((hThetaDiff 2 ((2 : ℂ) • z)).hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul (2 : ℂ))).unique
      (funext e2 ▸ hasFDerivAt_pi.2 fun b => hasFDerivAt_pi'.1 (hThetaDiff 4 z).hasFDerivAt (D b) :
        HasFDerivAt (fun z => thetaLevel 2 Ω ((2 : ℂ) • z)) _ z)
    refine (smul_eq_zero.1 (h.eq_zero_of_fderiv_levelTwo_proportional (z := (2 : ℂ) • z) (t := (2 : ℂ) • t) (c := c)
      ((DFunLike.congr_fun d1 t).trans ?_))).resolve_left two_ne_zero
    rw [e2]
    exact funext fun b => congrFun k (D b)
  · obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨x, hx, l, rfl⟩ := hKCover a
    exact ⟨_, ⟨x, hx, rfl⟩, by rw [← map_sub, mem, add_sub_cancel_left]; exact mem_lattice_iff_exists_shift.2 ⟨l, rfl⟩⟩

end ThetaArithmetic.T
