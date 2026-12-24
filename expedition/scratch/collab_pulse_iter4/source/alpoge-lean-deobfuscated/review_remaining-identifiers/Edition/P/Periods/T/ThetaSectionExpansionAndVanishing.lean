/- Reading edition
Uses translation eigenvalues to expand lattice sections of even square level into
translated theta functions and prove vanishing from values on a finite grid.
-/

import P.Periods.R.RationalSymplecticLatticesAndLabelActions
import P.Periods.T.ThetaSectionGridNonvanishing

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 Matrix

variable {g k q q' r n : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {L : AddSubgroup (RatCharSpace (Fin g))} {F F' F'' G G' : V (Fin g) → ℂ}
  {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ τ : Γ} {a a' t t' : RatCharSpace (Fin g)}

def IsScaledDualVector (L : AddSubgroup (RatCharSpace (Fin g))) (q : ℕ) (t : RatCharSpace (Fin g)) : Prop := ∀ l ∈ L, ∃ z : ℤ, q * hyPolar t l = z

def latticeSectionSpace (Ω : Matrix (Fin g) (Fin g) ℂ) (L : AddSubgroup (RatCharSpace (Fin g))) (q : ℕ) : Submodule ℂ (V (Fin g) → ℂ) where
  carrier := {F | IsLatticeSection Ω L q F}
  add_mem' h h' := ⟨h.1.add h'.1, fun l hl => funext fun x =>
    (mul_add _ _ _).trans (congrArg₂ (· + ·) (congrFun (h.2 l hl) x) (congrFun (h'.2 l hl) x))⟩
  zero_mem' := ⟨⟨0, differentiable_const 0, fun _ => (mul_zero _).symm⟩, fun _ _ => funext fun _ => mul_zero _⟩
  smul_mem' c _ h := ⟨h.1.smul c, fun l hl => funext fun x =>
    (mul_left_comm _ _ _).trans (congrArg (c * ·) (congrFun (h.2 l hl) x))⟩

theorem IsLatticeSection.mul (h : IsLatticeSection Ω L q F) (h' : IsLatticeSection Ω L q' G) : IsLatticeSection Ω L (q + q') (F * G) := by
  obtain ⟨⟨f, hf, e⟩, p⟩ := h
  obtain ⟨⟨f', hf', e'⟩, p'⟩ := h'
  refine ⟨⟨f * f', hf.mul hf', fun x => ?_⟩, fun l hl => funext fun x => ?_⟩
  · simp only [Pi.mul_apply, e, e', Nat.cast_add, Complex.ofReal_add, add_mul, PiIExponential.ex_add]
    ring
  · rw [Pi.mul_apply, ← congrFun (p l hl) x, ← congrFun (p' l hl) x]
    simp only [translateWitt, Pi.mul_apply, Nat.cast_add, Complex.ofReal_add, add_mul, PiIExponential.ex_add]
    ring

theorem IsLatticeSection.val_translate (hPos22 : CellAssignment Ω) (h : IsLatticeSection Ω L q F) (ht : IsScaledDualVector L q t) :
    IsLatticeSection Ω L q (translateWitt q (withTensor t) F) := by
  refine ⟨h.1.translateWitt hPos22 _, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  conv_rhs => rw [← h.2 l hl]
  rw [translate_translate2, translate_translate2, add_comm, sym_withTensor_eq_ratSymp, sym_withTensor_eq_ratSymp, ratSymp_antisymm2 l]
  refine congrArg (· • _) (PiIExponential.ex_eq_of_sub_even z ?_)
  have : (q : ℂ) * (hyPolar t l : ℚ) = z := by exact_mod_cast hz
  push_cast
  linear_combination 2 * this

theorem eq_zero_of_vanish_on_rational_points (hPos22 : CellAssignment Ω) {c : ℝ} (h : IsHolomorphicAtIdentity Ω c F) (z : ∀ a, F (withTensor a) = 0) : F = 0 := by
  exact h.continuous2.ext_on dense_isRat continuous_zero fun x hx => (exists_rational_eq hx).elim fun a e => e ▸ z a

theorem scaled_theta_translate_ne_zero (hPos22 : CellAssignment Ω) (r₀ : r ≠ 0) (t : RatCharSpace (Fin g)) : scaledTranslatedTheta Ω r t ≠ 0 := by
  refine fun e => hPos22.thetaChar_ne_zero (funext fun x => ?_)
  have := congrFun e ((r : ℝ)⁻¹ • (x - withTensor t))
  rw [scaledTranslatedTheta, smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀), translateWitt, sub_add_cancel] at this
  exact (mul_eq_zero.1 this).resolve_left (ex_ne_zero2 _)

theorem holomorphic_of_scaled_argument {c : ℝ} (h : IsHolomorphicAtIdentity Ω c F) (s : ℝ) : IsHolomorphicAtIdentity Ω (s ^ 2 * c) fun x => F (s • x) := by
  obtain ⟨f, hf, e⟩ := h
  have cast (v : Fin g → ℝ) : hcLe2 (s • v) = (s : ℂ) • hcLe2 v := funext fun i => by simp [hcLe2]
  refine ⟨fun z => f ((s : ℂ) • z), by fun_prop, fun x => ?_⟩
  have p : remaining_condition Ω (s • x) = (s : ℂ) • remaining_condition Ω x := by simp only [remaining_condition, Prod.smul_fst, Prod.smul_snd, cast, mulVec_smul, smul_add]
  simp only [e, p, Prod.smul_fst, cast, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  congr 2
  push_cast
  ring

theorem translate_scaled_argument (c s : ℝ) (b : V (Fin g)) (F : V (Fin g) → ℂ) :
    (translateWitt (s ^ 2 * c) b fun x => F (s • x)) = fun x => translateWitt c (s • b) F (s • x) := by
  funext x
  rw [translateWitt, translateWitt, smul_add, PiIExponential.sym_smul_left, PiIExponential.sym_smul_right]
  congr 2
  push_cast
  ring

theorem translate_nat_scaled_argument (a : RatCharSpace (Fin g)) (G : V (Fin g) → ℂ) :
    (translateWitt (r ^ 2 : ℕ) (withTensor a) fun x => G ((r : ℝ) • x)) = fun x => translateWitt 1 (withTensor (r • a)) G ((r : ℝ) • x) := by
  rw [withTensor_nsmul2, ← translate_scaled_argument, mul_one, Nat.cast_pow]

theorem exists_level_one_rescaling (r₀ : r ≠ 0) (h : IsHolomorphicAtIdentity Ω (r ^ 2 : ℕ) F) : ∃ G, IsHolomorphicAtIdentity Ω 1 G ∧ F = fun x => G ((r : ℝ) • x) := by
  have z : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  refine ⟨fun x => F ((r : ℝ)⁻¹ • x), ?_, funext fun x => congrArg F (inv_smul_smul₀ z x).symm⟩
  simpa [z] using holomorphic_of_scaled_argument h (r : ℝ)⁻¹

theorem eq_of_scaled_arguments_eq (r₀ : r ≠ 0) (h : (fun x => F ((r : ℝ) • x)) = fun x => G ((r : ℝ) • x)) : F = G :=
  funext fun x => by simpa [smul_inv_smul₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)] using congrFun h ((r : ℝ)⁻¹ • x)

theorem translate_scaled_theta (a t : RatCharSpace (Fin g)) : translateWitt (r ^ 2 : ℕ) (withTensor a) (scaledTranslatedTheta Ω r t) =
    ex (hyPolar t (r • a) : ℚ) • scaledTranslatedTheta Ω r (r • a + t) := by
  refine (translate_nat_scaled_argument a _).trans (funext fun x => ?_)
  simp [translate_translate2, sym_withTensor_eq_ratSymp, scaledTranslatedTheta, withTensor_add2]

theorem eq_smul_theta_of_translation_law (hPos22 : CellAssignment Ω) (r₀ : r ≠ 0) (h : IsHolomorphicAtIdentity Ω (r ^ 2 : ℕ) F) (e : ∀ a, r • a ∈ intLattice _ →
    translateWitt (r ^ 2 : ℕ) (withTensor a) F = ex ((r • a).1 ⬝ᵥ (r • a).2 : ℚ) • F) : ∃ d : ℂ, F = d • scaledTranslatedTheta Ω r 0 := by
  obtain ⟨G, hG, rfl⟩ := exists_level_one_rescaling r₀ h
  refine (hPos22.uniqueness2 hG fun l => eq_of_scaled_arguments_eq r₀ ?_).imp fun d hd => funext fun x => by
    simp [hd, scaledTranslatedTheta, translateWitt, withTensor_zero, sym, ex]
  have := e ((r : ℚ)⁻¹ • ofIntPair2 l) ((nsmul_inv_smul r₀ _).symm ▸ ofIntPair_mem_intLattice l)
  rw [translate_nat_scaled_argument, nsmul_inv_smul r₀, withTensor_ofIntPair] at this
  rw [this, ← PiIExponential.ex_intCast]
  exact congrArg (ex · • _) (by simp [ofIntPair2, dotProduct])

theorem translate_theta_of_integral_multiple (hPos22 : CellAssignment Ω) (ha : r • a ∈ intLattice _) (t : RatCharSpace (Fin g)) : translateWitt (r ^ 2 : ℕ) (withTensor a) (scaledTranslatedTheta Ω r t) =
    ex ((r • a).1 ⬝ᵥ (r • a).2 + 2 * hyPolar t (r • a) : ℚ) • scaledTranslatedTheta Ω r t := by
  obtain ⟨l, hl⟩ := mem_intLattice_iff.1 ha
  have := translate_translate2 1 (withTensor t) (withTensor (ofIntPair2 l)) (thetaChar Ω)
  rw [withTensor_ofIntPair, hPos22.translate_lattice_thetaChar, ← withTensor_ofIntPair, PiIExponential.translate_smul, ← PiIExponential.ex_intCast, add_comm, ← withTensor_add2, sym_withTensor_eq_ratSymp, ratSymp_antisymm2] at this
  rw [translate_scaled_theta, hl]
  funext x
  have e := congrFun this ((r : ℝ) • x)
  simp only [Pi.smul_apply, smul_eq_mul, scaledTranslatedTheta] at e ⊢
  rw [Rat.cast_add, PiIExponential.ex_add, show (((ofIntPair2 l).1 ⬝ᵥ (ofIntPair2 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) by
    simp [ofIntPair2, dotProduct], mul_right_comm, e, mul_right_comm, ← PiIExponential.ex_add]
  congr 2
  push_cast
  ring

theorem translate_theta_of_even_scale (hPos22 : CellAssignment Ω) (hr : Even r) (ha : a ∈ intLattice _) (t : RatCharSpace (Fin g)) :
    translateWitt (r ^ 2 : ℕ) (withTensor a) (scaledTranslatedTheta Ω r t) = ex ((2 * (r * hyPolar t a : ℚ) : ℝ) : ℂ) • scaledTranslatedTheta Ω r t := by
  rw [translate_theta_of_integral_multiple hPos22 (nsmul_mem ha r), ratSymp_nsmul_right]
  obtain ⟨l, rfl⟩ := mem_intLattice_iff.1 ha
  obtain ⟨s, rfl⟩ := hr
  refine congrArg (· • _) (PiIExponential.ex_eq_of_sub_even (2 * s ^ 2 * (l.1 ⬝ᵥ l.2)) ?_)
  have : (((ofIntPair2 l).1 ⬝ᵥ (ofIntPair2 l).2 : ℚ) : ℂ) = (l.1 ⬝ᵥ l.2 : ℤ) := by simp [ofIntPair2, dotProduct]
  rw [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, dotProduct_smul, nsmul_eq_mul, nsmul_eq_mul, Int.cast_mul, ← this]
  push_cast
  ring

namespace ArithmeticThetaSystem

theorem scaled_theta_is_lattice_section (hr : Even r) (ht : IsScaledDualVector X.lattice r t) :
    IsLatticeSection X.Ω X.lattice (r ^ 2) (scaledTranslatedTheta X.Ω r t) := by
  have := holomorphic_of_scaled_argument (X.siegelProof.holomorphic.translateWitt X.siegelProof (withTensor t)) r
  rw [mul_one, ← Nat.cast_pow] at this
  refine ⟨this, fun l hl => ?_⟩
  obtain ⟨z, hz⟩ := ht l hl
  rw [translate_theta_of_even_scale X.siegelProof hr (X.le hl), hz, PiIExponential.ex_eq_of_sub_even (t := 0) z (by simp)]
  simp [ex]

theorem rescaled_section_periodicity (r₀ : r ≠ 0) (h : IsLatticeSection X.Ω X.lattice (r ^ 2) fun x => G ((r : ℝ) • x)) (l) :
    translateWitt 1 (((r * k : ℕ) : ℝ) • localShiftPoint l) G = G := eq_of_scaled_arguments_eq r₀ (by
  rw [← h.2 _ (X.exponent _ (ofIntPair_mem_intLattice l)), translate_nat_scaled_argument, smul_smul, withTensor_nsmul2, withTensor_ofIntPair])

theorem exists_coord_expansion (r₀ : r ≠ 0) (hr : Even r) (h : IsLatticeSection X.Ω X.lattice (r ^ 2) F) :
    ∃ c : LayeredIndex (Fin g) (r * k) → ℂ, (∀ b, ¬ IsScaledDualVector X.lattice r (hpq2 b) → c b = 0) ∧
      F = ∑ b, c b • scaledTranslatedTheta X.Ω r (hpq2 b) ∧ ∀ b, ∃ u : LayeredIndex (Fin g) (r * k) → ℚ, ((r * k) ^ (2 * g) : ℕ) • c b •
        scaledTranslatedTheta X.Ω r (hpq2 b) = ∑ l, ex (u l) • translateWitt (r ^ 2 : ℕ) (withTensor (k • hpq2 l)) F := by
  obtain ⟨G, hG, rfl⟩ := exists_level_one_rescaling r₀ h.1
  have := NeZero.mk (mul_ne_zero r₀ X.ne_zero)
  choose c hc using PiIExponential.projection_eq_smul_translate_theta X.siegelProof (hr.mul_right k) hG (rescaled_section_periodicity r₀ h)
  have card : Fintype.card (LayeredIndex (Fin g) (r * k)) = (r * k) ^ (2 * g) := by simp [two_mul, pow_add]
  have z : (((r * k) ^ (2 * g) : ℕ) : ℂ) ≠ 0 := NeZero.ne _
  have vector (l : LayeredIndex (Fin g) (r * k)) : r • k • hpq2 l = ofIntPair2 (PiIExponential.up l) := withTensor_injective (by
    rw [smul_smul, withTensor_nsmul2, withTensor_ratTorsionRep, PiIExponential.torsionPoint_eq_inv_smul, smul_inv_smul₀ (NeZero.ne _), withTensor_ofIntPair])
  have part (b) : ∃ u : LayeredIndex (Fin g) (r * k) → ℚ, c b • scaledTranslatedTheta X.Ω r (hpq2 b) =
      ∑ l, ex (u l) • translateWitt (r ^ 2 : ℕ) (withTensor (k • hpq2 l)) fun x => G ((r : ℝ) • x) := by
    refine ⟨fun l => -2 * hyPolar (hpq2 b) (ofIntPair2 (PiIExponential.up l)) + ((PiIExponential.up l).1 ⬝ᵥ (PiIExponential.up l).2 : ℤ), funext fun x =>
      (withTensor_ratTorsionRep b ▸ congrFun (hc b).symm ((r : ℝ) • x) :).trans ?_⟩
    simp only [PiIExponential.P, PiIExponential.S, translate_nat_scaled_argument, vector, ← withTensor_ofIntPair, ← withTensor_ratTorsionRep, sym_withTensor_eq_ratSymp, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Rat.cast_add, PiIExponential.ex_add, Rat.cast_intCast, PiIExponential.ex_intCast, mul_assoc]
    simp
  refine ⟨fun b => (((r * k) ^ (2 * g) : ℕ) : ℂ)⁻¹ * c b, fun b nd => mul_eq_zero_of_right _ (by_contra fun c₀ =>
    nd fun l hl => ?_), funext fun x => ?_, fun b => (part b).imp fun u e => ?_⟩
  · obtain ⟨u, e⟩ := part b
    have m : scaledTranslatedTheta X.Ω r (hpq2 b) ∈ latticeSectionSpace X.Ω X.lattice (r ^ 2) := (Submodule.smul_mem_iff _ c₀).1
      (e ▸ Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (h.val_translate X.siegelProof fun y hy => by
        obtain ⟨z, hz⟩ := PeriodLatticeRealization.exists_int_symp (ofIntPair_mem_intLattice (PiIExponential.up a)) (X.le hy)
        exact ⟨r * z, by rw [Int.cast_mul, ← hz, ← vector, ratSymp_nsmul_left r]; push_cast; ring⟩))
    obtain ⟨w, hw⟩ := exists_int_of_ex_two_mul (smul_left_injective ℂ (scaled_theta_translate_ne_zero X.siegelProof r₀ (hpq2 b))
      (((translate_theta_of_even_scale X.siegelProof hr (X.le hl) _).symm.trans (m.2 l hl)).trans (one_smul _ _).symm))
    exact ⟨w, by exact_mod_cast hw⟩
  · have := congrFun (PiIExponential.sum_projections_eq_card_smul (m := r * k) (F := G)) ((r : ℝ) • x)
    simp only [hc, card, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, scaledTranslatedTheta, withTensor_ratTorsionRep, mul_assoc, ← Finset.mul_sum, this,
      inv_mul_cancel_left₀ z]
  · rw [← e, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_inv_cancel_left₀ z]

theorem section_eq_zero_of_torsion_vanishing (r₀ : r ≠ 0) (hr : Even r) (h : IsLatticeSection X.Ω X.lattice (r ^ 2) F)
    (z : ∀ a, (r ^ 2 * k ^ 2) • a ∈ X.lattice → F (withTensor a) = 0) : F = 0 := by
  obtain ⟨G, hG, rfl⟩ := exists_level_one_rescaling r₀ h.1
  have m₀ := mul_ne_zero r₀ X.ne_zero
  obtain rfl : G = 0 := by_contra fun G₀ => by
    obtain ⟨l, hl⟩ := IsWeightedAutomorphic.exists_torsion_representation (k := 1) ⟨by simpa using hG, by simpa using rescaled_section_periodicity r₀ h⟩
      X.siegelProof (hr.mul_right k) m₀ (by simp) G₀
    have := z ((r : ℚ)⁻¹ • ((r * k : ℕ) : ℚ)⁻¹ • ofIntPair2 l) (by
      rw [show r ^ 2 * k ^ 2 = k * (r * k * r) by ring, mul_smul, mul_smul, nsmul_inv_smul r₀, nsmul_inv_smul m₀]
      exact X.exponent _ (ofIntPair_mem_intLattice l))
    beta_reduce at this
    rw [← withTensor_nsmul2, nsmul_inv_smul r₀, withTensor_smul, withTensor_ofIntPair, Rat.cast_inv, Rat.cast_natCast] at this
    exact hl this
  rfl

end ArithmeticThetaSystem

end PeriodLatticeRealization
