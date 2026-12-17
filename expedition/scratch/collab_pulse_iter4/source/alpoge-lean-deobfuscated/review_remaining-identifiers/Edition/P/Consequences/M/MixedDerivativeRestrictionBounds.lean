/- Reading edition
Combines divided derivative formulas, inverse parameter differences, and specialization of
inverse matrix entries to bound mixed coefficients in a pulled back asymptotic
restriction.
-/

module
public import P.Consequences.S.SpecializationPipelineStatements
public import P.Arithmetic.F.FormalTaylorAndKernelPartExpansions
public import P.Consequences.D.DirectionalTaylorAndHankelDeterminants

@[expose] public section

noncomputable section

namespace ArithmeticResults.Curves2

open NumberField Module Polynomial IntermediateField ArithmeticCore.V ArithmeticCore.V.Vojta StatementData ArithmeticResults.RelativeHeightBounds Finset
open ArithmeticCore.HankelDeterminantsAndCurves (copyTaylorCoeff inversePowerTaylorCoeff kernelCorrectionTaylorCoeff dualBasisKernel regularKernelCoeff)

namespace MixedDerivativeRestriction

section Leibniz

variable {k R : Type} [Field k] [Field R] [Algebra k R] (d : Derivation k R R)

private theorem deriv_signed_power_of_neg_sq {v : R} (hWitness : d v = -v ^ 2) (n : ℕ) :
    d ((-1) ^ n * v ^ (n + 1)) = -((n + 1 : ℕ) : R) * ((-1) ^ n * v ^ (n + 2)) := by
  rw [Derivation.leibniz, Derivation.leibniz_pow, hWitness, Derivation.leibniz_pow, Derivation.map_neg,
    Derivation.map_one_eq_zero]
  simp only [neg_zero, smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
  push_cast
  ring

private theorem divided_deriv_mul_inv [CharZero R] (f w : R) (hw : d w = 1) (j : ℕ) :
    ((j.factorial : ℚ)⁻¹) • (⇑d)^[j] (f * w⁻¹) = ∑ a ∈ range (j + 1),
      (((a.factorial : ℚ)⁻¹) • (⇑d)^[a] f) * ((-1) ^ (j - a) * w⁻¹ ^ (j - a + 1)) := by
  have hWitness : d w⁻¹ = -w⁻¹ ^ 2 := by rw [Derivation.leibniz_inv, hw, smul_eq_mul, mul_one]
  have hc : ∀ a : ℕ, d (((a.factorial : ℚ)⁻¹) • (⇑d)^[a] f) =
      ((a + 1 : ℕ) : R) * (((a + 1).factorial : ℚ)⁻¹ • (⇑d)^[a + 1] f) := by
    intro a
    rw [map_rat_smul, Function.iterate_succ_apply', Rat.smul_def, Rat.smul_def, ← mul_assoc]
    congr 1
    rw [Nat.factorial_succ]
    push_cast
    have : (a.factorial : R) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
    field_simp
  induction j with
  | zero => simp
  | succ j ih =>
    have hj : (⇑d)^[j] (f * w⁻¹) = ((j.factorial : ℚ)) • ∑ a ∈ range (j + 1),
        (((a.factorial : ℚ)⁻¹) • (⇑d)^[a] f) * ((-1) ^ (j - a) * w⁻¹ ^ (j - a + 1)) := by
      rw [← ih, smul_smul, mul_inv_cancel₀ (by exact_mod_cast j.factorial_ne_zero), one_smul]
    rw [Function.iterate_succ_apply', hj, map_rat_smul, smul_smul, Nat.factorial_succ, map_sum]
    have e1 : ∑ a ∈ range (j + 1), d ((((a.factorial : ℚ)⁻¹) • (⇑d)^[a] f) *
        ((-1) ^ (j - a) * w⁻¹ ^ (j - a + 1))) =
        ∑ b ∈ range (j + 1 + 1), ((b : R) + ((j + 1 - b : ℕ) : R)) *
          ((((b.factorial : ℚ)⁻¹) • (⇑d)^[b] f) *
            ((-1) ^ (j + 1 - b) * w⁻¹ ^ (j + 1 - b + 1))) := by
      simp only [add_mul, sum_add_distrib]
      rw [sum_range_succ' _ (j + 1), sum_range_succ (fun b => ((j + 1 - b : ℕ) : R) * _) (j + 1)]
      simp only [Nat.cast_zero, zero_mul, add_zero, Nat.sub_self, ← sum_add_distrib]
      refine sum_congr rfl fun a ha => ?_
      have ha := mem_range.1 ha
      rw [Derivation.leibniz, deriv_signed_power_of_neg_sq d hWitness, hc, smul_eq_mul, smul_eq_mul,
        show j + 1 - (a + 1) = j - a by omega, show j + 1 - a = j - a + 1 by omega]
      push_cast
      ring
    rw [e1, Finset.smul_sum]
    refine sum_congr rfl fun b hb => ?_
    have hs : (b : R) + ((j + 1 - b : ℕ) : R) = ((j + 1 : ℕ) : R) := by
      rw [Nat.cast_sub (by have := mem_range.1 hb; omega)]
      ring
    rw [hs, Rat.smul_def, ← mul_assoc]
    conv_rhs => rw [← one_mul ((((b.factorial : ℚ)⁻¹) • (⇑d)^[b] f) * _)]
    congr 1
    have h1 : (j.factorial : R) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
    have h2 : ((j + 1 : ℕ) : R) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    push_cast at h2 ⊢
    field_simp

private theorem iterate_deriv_sum_const_mul2 {ι : Type} (s : Finset ι) (c u : ι → R) (hc : ∀ l, d (c l) = 0)
    (r : ℕ) : (⇑d)^[r] (∑ l ∈ s, c l * u l) = ∑ l ∈ s, c l * (⇑d)^[r] (u l) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [Derivation.leibniz, hc, smul_zero, add_zero, smul_eq_mul, Function.iterate_succ_apply']

end Leibniz

section HelperLemmas2

variable {R F : Type} [Field R] [Field F] (z : RationalPoint2 R F)

private theorem val_eq_hom_of_mem6 {a : R} (h : a ∈ z.A) : z.val a = z.φ ⟨a, h⟩ := by
  simp [RationalPoint2.val, h]

private theorem val_add7 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_hom_of_mem6 z ha, val_eq_hom_of_mem6 z hb, val_eq_hom_of_mem6 z (z.A.add_mem ha hb), ← map_add]
  rfl

private theorem val_mul17 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_hom_of_mem6 z ha, val_eq_hom_of_mem6 z hb, val_eq_hom_of_mem6 z (z.A.mul_mem ha hb), ← map_mul]
  rfl

private theorem val_sub7 {a b : R} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a - b) = z.val a - z.val b := by
  rw [val_eq_hom_of_mem6 z ha, val_eq_hom_of_mem6 z hb, val_eq_hom_of_mem6 z (z.A.sub_mem ha hb), ← map_sub]
  rfl

private def sameValueAt (a b : R) : Prop := a ∈ z.A ∧ b ∈ z.A ∧ z.val a = z.val b

private theorem same_value_refl {a : R} (h : a ∈ z.A) : sameValueAt z a a := ⟨h, h, rfl⟩

private theorem same_value_add {a b a' b' : R} (h : sameValueAt z a a') (h' : sameValueAt z b b') :
    sameValueAt z (a + b) (a' + b') :=
  ⟨z.A.add_mem h.1 h'.1, z.A.add_mem h.2.1 h'.2.1, by
    rw [val_add7 z h.1 h'.1, val_add7 z h.2.1 h'.2.1, h.2.2, h'.2.2]⟩

private theorem same_value_mul {a b a' b' : R} (h : sameValueAt z a a') (h' : sameValueAt z b b') :
    sameValueAt z (a * b) (a' * b') :=
  ⟨z.A.mul_mem h.1 h'.1, z.A.mul_mem h.2.1 h'.2.1, by
    rw [val_mul17 z h.1 h'.1, val_mul17 z h.2.1 h'.2.1, h.2.2, h'.2.2]⟩

private theorem same_value_pow {a a' : R} (h : sameValueAt z a a') (n : ℕ) : sameValueAt z (a ^ n) (a' ^ n) := by
  induction n with
  | zero => simpa using same_value_refl z z.A.one_mem
  | succ n ih => simpa [pow_succ] using same_value_mul z ih h

private theorem same_value_sum {ι : Type} (s : Finset ι) (u u' : ι → R) (h : ∀ i ∈ s, sameValueAt z (u i) (u' i)) :
    sameValueAt z (∑ i ∈ s, u i) (∑ i ∈ s, u' i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using same_value_refl z z.A.zero_mem
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact same_value_add z (h i (mem_insert_self _ _)) (ih fun k hk => h k (mem_insert_of_mem hk))

private theorem val_inv9 {a : R} (ha : a ∈ z.A) (hi : a⁻¹ ∈ z.A) (h0 : z.val a ≠ 0) :
    z.val a⁻¹ = (z.val a)⁻¹ := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact h0 (by rw [val_eq_hom_of_mem6 z ha]; exact map_zero z.φ)
  have e := val_mul17 z ha hi
  rw [mul_inv_cancel₀ ha0, val_eq_hom_of_mem6 z z.A.one_mem] at e
  exact eq_inv_of_mul_eq_one_right ((map_one z.φ).symm.trans e).symm

end HelperLemmas2

section Pullback

variable {F R M : Type} [Field F] [CharZero F] [Field R] [CharZero R] [Algebra F R]

private def pull (z : RationalPoint2 R F)
    (hc : ∀ c : F, algebraMap F R c ∈ z.A ∧ z.val (algebraMap F R c) = c) {L : ℕ}
    (S : LeveledWeightedFiltration F M L) : LeveledWeightedFiltration R M L where
  V α ρ l := {a | a ∈ z.A ∧ z.val a ∈ S.V α ρ l}
  mono α ρ ρ' l l' hρ hl a ha := ⟨ha.1, S.mono α ρ ρ' l l' hρ hl ha.2⟩
  zero_mem α ρ l := ⟨z.A.zero_mem, by
    have e := (hc 0).2
    rw [map_zero] at e
    exact e ▸ S.zero_mem α ρ l⟩
  one_mem := ⟨z.A.one_mem, by
    have e := (hc 1).2
    rw [map_one] at e
    exact e ▸ S.one_mem⟩
  neg_mem α ρ l a ha := by
    refine ⟨z.A.neg_mem ha.1, ?_⟩
    have e := val_add7 z ha.1 (z.A.neg_mem ha.1)
    rw [add_neg_cancel, val_eq_hom_of_mem6 z z.A.zero_mem,
      show z.φ ⟨0, z.A.zero_mem⟩ = 0 from map_zero z.φ] at e
    rw [eq_neg_of_add_eq_zero_right e.symm]
    exact S.neg_mem α ρ l _ ha.2
  add_mem α ρ l a b ha hb :=
    ⟨z.A.add_mem ha.1 hb.1, val_add7 z ha.1 hb.1 ▸ S.add_mem α ρ l _ _ ha.2 hb.2⟩
  mul_mem α β ρ ρ' l l' a b ha hb :=
    ⟨z.A.mul_mem ha.1 hb.1, val_mul17 z ha.1 hb.1 ▸ S.mul_mem α β ρ ρ' l l' _ _ ha.2 hb.2⟩
  inv_mem j hj := by
    have e : algebraMap ℚ R (j : ℚ)⁻¹ = algebraMap F R ((j : ℚ)⁻¹ : F) := by simp
    refine ⟨e ▸ (hc _).1, ?_⟩
    rw [e, (hc _).2]
    simpa using S.inv_mem j hj

private theorem mem_pull_of_same_value {z : RationalPoint2 R F}
    {hc : ∀ c : F, algebraMap F R c ∈ z.A ∧ z.val (algebraMap F R c) = c} {L : ℕ}
    {S : LeveledWeightedFiltration F M L} {α : M → ℤ} {ρ : ℝ} {l : ℕ} {a b : R} (h : sameValueAt z a b)
    (hb : b ∈ (pull z hc S).V α ρ l) : a ∈ (pull z hc S).V α ρ l := ⟨h.1, h.2.2 ▸ hb.2⟩

end Pullback

section Specialization7

variable {R M : Type} [CommRing R] [Algebra ℚ R] {L : ℕ} (S : LeveledWeightedFiltration R M L)

private theorem mem_of_eq_and_bounds {a : R} {α α' : M → ℤ} {ρ ρ' : ℝ} {l l' : ℕ} (h : a ∈ S.V α ρ l)
    (hα : α = α') (hρ : ρ ≤ ρ') (hl : l ≤ l') : a ∈ S.V α' ρ' l' :=
  hα ▸ S.mono α ρ ρ' l l' hρ hl h

private theorem inv_factorial_mem2 {r : ℕ} (hr : r ≤ L) :
    algebraMap ℚ R ((r.factorial : ℚ)⁻¹) ∈ S.V 0 0 r := by
  induction r with
  | zero => simpa using S.one_mem
  | succ r ih =>
    have h := S.mul_mem 0 0 0 0 r 1 _ _ (ih (by omega)) (S.inv_mem (r + 1) hr)
    rw [← map_mul, ← mul_inv] at h
    have e : (((r + 1).factorial : ℕ) : ℚ) = (r.factorial : ℚ) * ((r + 1 : ℕ) : ℚ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    rw [e]
    simpa using h

private theorem inv_factorial_smul_mem {r : ℕ} (hr : r ≤ L) {a : R} {α : M → ℤ} {ρ : ℝ} {l : ℕ}
    (h : a ∈ S.V α ρ l) : ((r.factorial : ℚ)⁻¹) • a ∈ S.V α ρ (r + l) := by
  rw [Algebra.smul_def]
  exact mem_of_eq_and_bounds S (S.mul_mem _ _ _ _ _ _ _ _ (inv_factorial_mem2 S hr) h) (zero_add α)
    (by simp) le_rfl

private theorem pow_mem_smul_weight2 {a : R} {α : M → ℤ} (h : a ∈ S.V α 0 0) (n : ℕ) :
    a ^ n ∈ S.V ((n : ℤ) • α) 0 0 := by
  induction n with
  | zero => simpa using S.one_mem
  | succ n ih =>
    rw [pow_succ]
    exact mem_of_eq_and_bounds S (S.mul_mem _ _ _ _ _ _ _ _ ih h) (by push_cast; rw [add_smul, one_smul])
      (by simp) le_rfl

end Specialization7

section Values

variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {𝓑 : IntegralBasisData F K} {y : K}
  {H : ℝ} {q : 𝓑.Index2 → points2 F K} {Γ : Finset K} {M : Type} [DecidableEq M]
  {x : M → points2 F K} {L : ℕ} {S : LeveledWeightedFiltration F M L} {P : IndependentCurveCopies 𝓑.D (𝓑.Index2 ⊕ M)} {z : RationalPoint2 P.L F}

omit [NumberField F] in
private theorem iterate_partial_embedding (i : 𝓑.Index2 ⊕ M) (f : K) (r : ℕ) :
    (P.pd i)^[r] (P.x i f) = P.x i ((⇑𝓑.D)^[r] f) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [Function.iterate_succ_apply', ih, P.pdOnVars, ↓reduceIte]

omit [NumberField F] [DecidableEq M] in
private theorem iterate_deriv_mem_of_stable (hx : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) (i : M) {f : K}
    (hf : f ∈ (x i).1) (r : ℕ) : (⇑𝓑.D)^[r] f ∈ (x i).1 := by
  induction r with
  | zero => exact hf
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    exact hx i _ ih

private theorem divided_deriv_mem_pull (hx : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1)
    (hT : SpecializationRestrictions 𝓑 q x Γ S) (hz : CompatibleSpecialization P z (Sum.elim q x)) (i : M) {f : K} (hf : f ∈ Γ)
    {r : ℕ} (hr : r ≤ L) :
    copyTaylorCoeff P (.inr i) f r ∈ (pull z hz.const S).V (Pi.single i (r : ℤ)) 1 r := by
  obtain ⟨hA, hWitness⟩ := hz.mem (.inr i) _ (iterate_deriv_mem_of_stable hx i (hT.deriv i f hf).1 r)
  have h : P.x (.inr i) ((⇑𝓑.D)^[r] f) ∈ (pull z hz.const S).V (Pi.single i (r : ℤ)) 1 0 :=
    ⟨hA, hWitness ▸ (hT.deriv i f hf).2 r hr⟩
  rw [copyTaylorCoeff]
  exact mem_of_eq_and_bounds _ (inv_factorial_smul_mem _ hr h) rfl le_rfl (by omega)

private theorem one_mem_pull_single_weight (hx : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1) (hΓ : IsAdmissibleFunctionSet 𝓑 q Γ)
    (hT : SpecializationRestrictions 𝓑 q x Γ S) (hz : CompatibleSpecialization P z (Sum.elim q x)) (l : M) (hL : 1 ≤ L) :
    (1 : P.L) ∈ (pull z hz.const S).V (Pi.single l 1) 1 0 := by
  obtain ⟨hA, hWitness⟩ := hz.mem (.inr l) _ (iterate_deriv_mem_of_stable hx l (hT.deriv l _ hΓ.1).1 1)
  have h : P.x (.inr l) ((⇑𝓑.D)^[1] 𝓑.t) ∈
      (pull z hz.const S).V (Pi.single l ((1 : ℕ) : ℤ)) 1 0 :=
    ⟨hA, hWitness ▸ (hT.deriv l _ hΓ.1).2 1 hL⟩
  simpa [𝓑.hTrans4] using h

private theorem inv_parameter_diff_mem_pull (hΓ : IsAdmissibleFunctionSet 𝓑 q Γ) (hT : SpecializationRestrictions 𝓑 q x Γ S)
    (hz : CompatibleSpecialization P z (Sum.elim q x)) {i l : M} (hli : l ≠ i) :
    (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)⁻¹ ∈ (pull z hz.const S).V (Pi.single i 1) 0 0 := by
  obtain ⟨ht, htv⟩ := hz.mem (.inr i) 𝓑.t (hT.deriv i 𝓑.t hΓ.1).1
  obtain ⟨hl, hlv⟩ := hz.mem (.inr l) 𝓑.t (hT.deriv l 𝓑.t hΓ.1).1
  obtain ⟨hNonzero, hS⟩ := hT.diff i _ (Or.inl ⟨l, hli, rfl⟩)
  have hw := z.A.sub_mem ht hl
  have hwv : z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) =
      residueValue (x i) 𝓑.t - residueValue (x l) 𝓑.t := by
    rw [val_sub7 z ht hl, htv, hlv]
    rfl
  have h0 : z.val (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) ≠ 0 := by
    rw [hwv]
    exact sub_ne_zero.2 hNonzero
  refine ⟨hz.inv _ hw h0, ?_⟩
  rw [val_inv9 z hw (hz.inv _ hw h0) h0, hwv]
  exact hS

private theorem parameter_diff_term_mem_pull (hSumIntDet : SumIntDetClosure) (hΓ : IsAdmissibleFunctionSet 𝓑 q Γ)
    (hT : SpecializationRestrictions 𝓑 q x Γ S) (hz : CompatibleSpecialization P z (Sum.elim q x)) {i l : M} (hli : l ≠ i) (N b : ℕ) :
    inversePowerTaylorCoeff P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) N b ∈
      (pull z hz.const S).V (Pi.single l (N : ℤ) + Pi.single i (b : ℤ)) 0 (N + b) := by
  set S' := pull z hz.const S
  have hl : (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t)⁻¹ ∈ S'.V (Pi.single l 1) 0 0 := by
    have h := S'.neg_mem _ _ _ _ (inv_parameter_diff_mem_pull hΓ hT hz (Ne.symm hli))
    rwa [← inv_neg, neg_sub] at h
  have hp := S'.mul_mem _ _ _ _ _ _ _ _ (pow_mem_smul_weight2 S' hl N) (pow_mem_smul_weight2 S' (inv_parameter_diff_mem_pull hΓ hT hz hli) b)
  have hSignedChooseMem : ((((-1) ^ b * ((N + b - 1).choose b : ℤ)) : ℤ) : P.L) ∈ S'.V 0 0 (N + b) := by
    refine (hSumIntDet P.L M L S').2.1 _ _ ?_
    rw [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul,
      Int.natAbs_natCast]
    exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  have e : ((-1 : P.L) ^ b * ((N + b - 1).choose b : P.L)) =
      ((((-1) ^ b * ((N + b - 1).choose b : ℤ)) : ℤ) : P.L) := by push_cast; ring
  rw [inversePowerTaylorCoeff, pow_add, ← mul_assoc, e, mul_assoc]
  refine mem_of_eq_and_bounds S' (S'.mul_mem _ _ _ _ _ _ _ _ hSignedChooseMem hp) ?_ (by norm_num) (by omega)
  ext m
  simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  split_ifs <;> simp

omit [NumberField F] in
private theorem right_partial_zero_on_left_field (l : M) {a : P.L} (ha : a ∈ P.sub2 (Set.range Sum.inl)) :
    P.pd (.inr l) a = 0 := by
  induction ha using IntermediateField.adjoin_induction with
  | mem y hy =>
    simp only [Set.mem_iUnion, Set.mem_range] at hy
    obtain ⟨_, ⟨j, rfl⟩, f, rfl⟩ := hy
    rw [P.pdOnVars]
    simp
  | algebraMap c => exact Derivation.map_algebraMap _ c
  | add y w _ _ hy hw => rw [map_add, hy, hw, add_zero]
  | inv y _ h => rw [Derivation.leibniz_inv, h, smul_zero]
  | mul y w _ _ h₁ h₂ => rw [Derivation.leibniz, h₁, h₂, smul_zero, smul_zero, add_zero]

omit [NumberField F] in
private theorem algebra_map_rat_mem (hz : CompatibleSpecialization P z (Sum.elim q x)) (r : ℚ) : algebraMap ℚ P.L r ∈ z.A := by
  have e : algebraMap ℚ P.L r = algebraMap F P.L (r : F) := by simp
  exact e ▸ (hz.const _).1

private theorem inverse_entry_same_value (hPl : ∀ j, IsGoodPoint 𝓑 y H (q j)) (hN : IsAdmissiblePointFamily 𝓑 q)
    (hz : CompatibleSpecialization P z (Sum.elim q x)) (a j : 𝓑.Index2) : sameValueAt z ((Matrix.of fun j b =>
      coordinateValue P (.inl j) b)⁻¹ a j) (algebraMap F P.L (inverseEvaluationMatrix 𝓑 q a j)) := by
  have hs : ∀ j b, 𝓑.s b ∈ (q j).1 := fun j b => mul_mem (_root_.pow_mem
    ((hPl j).2.2 𝓑.t (Or.inl rfl)).1 _) ((hPl j).2.2 _ (Or.inr (Or.inr (Or.inr ⟨b.1, rfl⟩)))).1
  have hm : ∀ j b, coordinateValue P (.inl j) b ∈ z.A := fun j b => (hz.mem (.inl j) _ (hs j b)).1
  let N : Matrix 𝓑.Index2 𝓑.Index2 z.A := Matrix.of fun j b => ⟨coordinateValue P (.inl j) b, hm j b⟩
  have hN1 : (Matrix.of fun j b => coordinateValue P (.inl j) b) = z.A.subtype.mapMatrix N := by ext; rfl
  have hN2 : (Matrix.of fun j b => residueValue (q j) (𝓑.s b)) = z.φ.mapMatrix N := by
    ext j b
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, N]
    rw [← val_eq_hom_of_mem6 z (hm j b)]
    exact ((hz.mem (.inl j) _ (hs j b)).2).symm
  have hValDet : z.val (N.det : P.L) = (Matrix.of fun j b => residueValue (q j) (𝓑.s b)).det := by
    rw [hN2, ← RingHom.map_det, val_eq_hom_of_mem6 z N.det.2]
  have h0 : z.val (N.det : P.L) ≠ 0 := by rw [hValDet]; exact hN.2.2
  have hinv := hz.inv _ N.det.2 h0
  rw [hN1, Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']
  refine ⟨z.A.mul_mem hinv (N.adjugate a j).2, (hz.const _).1, ?_⟩
  rw [(hz.const _).2, Subring.coe_subtype, val_mul17 z hinv (N.adjugate a j).2,
    val_inv9 z N.det.2 hinv h0, hValDet, val_eq_hom_of_mem6 z (N.adjugate a j).2, inverseEvaluationMatrix, hN2,
    Matrix.inv_def, ← RingHom.map_det, ← RingHom.map_adjugate, Matrix.smul_apply,
    RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul, Ring.inverse_eq_inv']

private theorem weighted_sum_same_value_divided_deriv (hx : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1)
    (hPl : ∀ j, IsGoodPoint 𝓑 y H (q j)) (hN : IsAdmissiblePointFamily 𝓑 q) (hΓ : IsAdmissibleFunctionSet 𝓑 q Γ)
    (hT : SpecializationRestrictions 𝓑 q x Γ S) (hz : CompatibleSpecialization P z (Sum.elim q x)) (l : M) (n : ℕ) (j : 𝓑.Index2) :
    sameValueAt z (kernelCorrectionTaylorCoeff P l n j) (copyTaylorCoeff P (.inr l) (dualEvaluationElement 𝓑 q j) n) := by
  set C := (Matrix.of fun j b => coordinateValue P (.inl j) b)⁻¹
  have hCoeffEval : ∀ a, coordinateDerivation P a (P.x (.inl j) 𝓑.t) = C a j := by
    intro a
    simp only [coordinateDerivation, ← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
    simp [Derivation.coeFnAddMonoidHom_apply, P.pdOnVars, 𝓑.hTrans4, C]
  have hTaylorSum : kernelCorrectionTaylorCoeff P l n j =
      ((n.factorial : ℚ)⁻¹) • ∑ a, C a j * P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a)) := by
    rw [kernelCorrectionTaylorCoeff, kernelCorrectionCoeff]
    congr 1
    have e : ∑ a, coordinateValue P (.inr l) a * coordinateDerivation P a (P.x (.inl j) 𝓑.t) =
        ∑ a, C a j * P.x (.inr l) (𝓑.s a) :=
      sum_congr rfl fun a _ => by rw [hCoeffEval, mul_comm]; rfl
    rw [e, iterate_deriv_sum_const_mul2 _ _ _ _ fun a => right_partial_zero_on_left_field l (TaylorHomAndHankelProperties.inverse_eval_matrix_mem_left_sub P a j)]
    simp only [iterate_partial_embedding]
    rfl
  have htv : copyTaylorCoeff P (.inr l) (dualEvaluationElement 𝓑 q j) n = ((n.factorial : ℚ)⁻¹) •
      ∑ a, algebraMap F P.L (inverseEvaluationMatrix 𝓑 q a j) * P.x (.inr l) ((⇑𝓑.D)^[n] (𝓑.s a)) := by
    rw [copyTaylorCoeff, dualEvaluationElement, iterate_deriv_sum_const_mul2 𝓑.D _ _ _ (fun a => 𝓑.D.map_algebraMap _)]
    simp [map_sum, map_mul, AlgHom.commutes]
  rw [hTaylorSum, htv, Algebra.smul_def, Algebra.smul_def]
  refine same_value_mul z (same_value_refl z (algebra_map_rat_mem hz _)) (same_value_sum z _ _ _ fun a _ =>
    same_value_mul z (inverse_entry_same_value hPl hN hz a j) (same_value_refl z ?_))
  exact (hz.mem (.inr l) _ (iterate_deriv_mem_of_stable hx l (hT.deriv l _ (hΓ.2.2.1 a)).1 n)).1

private theorem partial_same_value_divided_deriv (hx : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1)
    (hPl : ∀ j, IsGoodPoint 𝓑 y H (q j)) (hΓ : IsAdmissibleFunctionSet 𝓑 q Γ) (hT : SpecializationRestrictions 𝓑 q x Γ S)
    (hz : CompatibleSpecialization P z (Sum.elim q x)) (i : M) (j' : 𝓑.Index2) (r : ℕ) :
    sameValueAt z (((r.factorial : ℚ)⁻¹) • (P.pd (.inr i))^[r] (dualBasisKernel P i j'))
      (copyTaylorCoeff P (.inr i) (polarBasisElement 𝓑 q j') r) := by
  set c := residueValue (q j') 𝓑.t
  have hdt : P.pd (.inr i) (P.x (.inr i) 𝓑.t) = 1 := by simp [P.pdOnVars, 𝓑.hTrans4]
  have hw₁ : P.pd (.inr i) (P.x (.inr i) 𝓑.t - P.x (.inl j') 𝓑.t) = 1 := by simp [P.pdOnVars, 𝓑.hTrans4]
  have hw₂ : P.pd (.inr i) (P.x (.inr i) 𝓑.t - algebraMap F P.L c) = 1 := by
    rw [map_sub, hdt, Derivation.map_algebraMap, sub_zero]
  have e₂ : copyTaylorCoeff P (.inr i) (polarBasisElement 𝓑 q j') r = ((r.factorial : ℚ)⁻¹) •
      (P.pd (.inr i))^[r] ((∑ l, algebraMap F P.L (residueValue (q j') (𝓑.dual l)) *
        P.x (.inr i) (𝓑.ω l)) * (P.x (.inr i) 𝓑.t - algebraMap F P.L c)⁻¹) := by
    rw [copyTaylorCoeff, ← iterate_partial_embedding]
    congr 2
    simp [polarBasisElement, map_sum, map_mul, AlgHom.commutes, map_sub, div_eq_mul_inv, c]
  have hInvSameValue : sameValueAt z (P.x (.inr i) 𝓑.t - P.x (.inl j') 𝓑.t)⁻¹
      (P.x (.inr i) 𝓑.t - algebraMap F P.L c)⁻¹ := by
    obtain ⟨ht, htv⟩ := hz.mem (.inr i) 𝓑.t (hT.deriv i 𝓑.t hΓ.1).1
    obtain ⟨hq, hqv⟩ := hz.mem (.inl j') 𝓑.t ((hPl j').2.2 𝓑.t (Or.inl rfl)).1
    obtain ⟨hc, hValConst⟩ := hz.const c
    have hNonzero := (hT.diff i c (Or.inr (Or.inl ⟨j', rfl⟩))).1
    have h₁ := z.A.sub_mem ht hq
    have h₂ := z.A.sub_mem ht hc
    have v₁ : z.val (P.x (.inr i) 𝓑.t - P.x (.inl j') 𝓑.t) = residueValue (x i) 𝓑.t - c := by
      rw [val_sub7 z ht hq, htv, hqv]
      rfl
    have v₂ : z.val (P.x (.inr i) 𝓑.t - algebraMap F P.L c) = residueValue (x i) 𝓑.t - c := by
      rw [val_sub7 z ht hc, htv, hValConst]
      rfl
    have n₁ : z.val (P.x (.inr i) 𝓑.t - P.x (.inl j') 𝓑.t) ≠ 0 := v₁ ▸ sub_ne_zero.2 hNonzero
    have n₂ : z.val (P.x (.inr i) 𝓑.t - algebraMap F P.L c) ≠ 0 := v₂ ▸ sub_ne_zero.2 hNonzero
    refine ⟨hz.inv _ h₁ n₁, hz.inv _ h₂ n₂, ?_⟩
    rw [val_inv9 z h₁ (hz.inv _ h₁ n₁) n₁, val_inv9 z h₂ (hz.inv _ h₂ n₂) n₂, v₁, v₂]
  rw [dualBasisKernel, div_eq_mul_inv, e₂, divided_deriv_mul_inv _ _ _ hw₁, divided_deriv_mul_inv _ _ _ hw₂]
  refine same_value_sum z _ _ _ fun a _ => same_value_mul z ?_ (same_value_mul z (same_value_refl z ?_) (same_value_pow z hInvSameValue _))
  · rw [iterate_deriv_sum_const_mul2 _ _ _ _ (fun l => by simp [P.pdOnVars]),
      iterate_deriv_sum_const_mul2 _ _ _ _ (fun l => Derivation.map_algebraMap _ _), Algebra.smul_def,
      Algebra.smul_def]
    refine same_value_mul z (same_value_refl z (algebra_map_rat_mem hz _)) (same_value_sum z _ _ _ fun l _ =>
      same_value_mul z ?_ (same_value_refl z ?_))
    · obtain ⟨h₁, v₁⟩ := hz.mem (.inl j') (𝓑.dual l)
        ((hPl j').2.2 _ (Or.inr (Or.inr (Or.inr ⟨l, rfl⟩)))).1
      exact ⟨h₁, (hz.const _).1, v₁.trans (hz.const _).2.symm⟩
    · rw [iterate_partial_embedding]
      exact (hz.mem (.inr i) _ (iterate_deriv_mem_of_stable hx i (hT.deriv i _ (hΓ.2.1 l).1).1 a)).1
  · exact z.A.pow_mem (z.A.neg_mem z.A.one_mem) _

private theorem mixed_coefficient_mem_pull (hSumIntDet : SumIntDetClosure) (hx : ∀ i, ∀ f ∈ (x i).1, 𝓑.D f ∈ (x i).1)
    (hPl : ∀ j, IsGoodPoint 𝓑 y H (q j)) (hN : IsAdmissiblePointFamily 𝓑 q) (hΓ : IsAdmissibleFunctionSet 𝓑 q Γ)
    (hT : SpecializationRestrictions 𝓑 q x Γ S) (hz : CompatibleSpecialization P z (Sum.elim q x)) (l : M) (n : ℕ) (i : M) (j : ℕ)
    (hL : n + j + 1 ≤ L) : regularKernelCoeff P l n i j ∈ (pull z hz.const S).V
      (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 6
      (16 * (𝓑.m + Fintype.card 𝓑.Index2 + n + j + 4)) := by
  set S' := pull z hz.const S
  have hS := hSumIntDet P.L M L S'
  have hm : (univ : Finset (Fin (𝓑.m + 1))).card ≤ 2 ^ 𝓑.m := by
    rw [card_univ, Fintype.card_fin]
    exact Nat.lt_two_pow_self
  have hr : ∀ k : ℕ, (range (k + 1)).card ≤ 2 ^ k := fun k => by
    rw [card_range]
    exact Nat.lt_two_pow_self
  have hI : (univ : Finset 𝓑.Index2).card ≤ 2 ^ Fintype.card 𝓑.Index2 := by
    rw [card_univ]
    exact Nat.lt_two_pow_self.le
  have hA : (if l = i then ∑ l', ∑ r ∈ range (n + 1), copyTaylorCoeff P (.inr l) (𝓑.dual l') r *
        copyTaylorCoeff P (.inr i) (𝓑.ω l') (j + n + 1 - r)
      else ∑ l', ∑ r ∈ range (n + 1), copyTaylorCoeff P (.inr l) (𝓑.dual l') r *
        ∑ a ∈ range (j + 1), copyTaylorCoeff P (.inr i) (𝓑.ω l') a *
          inversePowerTaylorCoeff P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) (n - r + 1) (j - a)) ∈
      S'.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 2 (𝓑.m + 2 * n + 2 * j + 1) := by
    split_ifs with hli
    · subst hli
      refine mem_of_eq_and_bounds S' (hS.1 _ univ _ _ 2 (2 * n + j + 1) 𝓑.m hm fun l' _ =>
        mem_of_eq_and_bounds S' (hS.1 _ (range (n + 1)) _ _ 2 (n + j + 1) n (hr n) fun r hr' => ?_) rfl
          le_rfl (by omega)) rfl le_rfl (by omega)
      have hr' := mem_range.1 hr'
      have h₁ := divided_deriv_mem_pull hx hT hz l (hΓ.2.1 l').2 (r := r) (by omega)
      have h₂ := divided_deriv_mem_pull hx hT hz l (hΓ.2.1 l').1 (r := j + n + 1 - r) (by omega)
      exact mem_of_eq_and_bounds S' (S'.mul_mem _ _ _ _ _ _ _ _ h₁ h₂)
        (by ext m; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega)
        (by norm_num) (by omega)
    · refine mem_of_eq_and_bounds S' (hS.1 _ univ _ _ 2 (2 * n + 2 * j + 1) 𝓑.m hm fun l' _ =>
        mem_of_eq_and_bounds S' (hS.1 _ (range (n + 1)) _ _ 2 (n + 2 * j + 1) n (hr n) fun r hr' => ?_)
          rfl le_rfl (by omega)) rfl le_rfl (by omega)
      have hr' := mem_range.1 hr'
      have h₁ := divided_deriv_mem_pull hx hT hz l (hΓ.2.1 l').2 (r := r) (by omega)
      have h₂ : ∑ a ∈ range (j + 1), copyTaylorCoeff P (.inr i) (𝓑.ω l') a *
          inversePowerTaylorCoeff P (P.x (.inr i) 𝓑.t - P.x (.inr l) 𝓑.t) (n - r + 1) (j - a) ∈
          S'.V (Pi.single l ((n - r + 1 : ℕ) : ℤ) + Pi.single i (j : ℤ)) 1 (n - r + 1 + j + j) := by
        refine hS.1 _ (range (j + 1)) _ _ 1 (n - r + 1 + j) j (hr j) fun a ha => ?_
        have ha := mem_range.1 ha
        have h₃ := divided_deriv_mem_pull hx hT hz i (hΓ.2.1 l').1 (r := a) (by omega)
        have h₄ := parameter_diff_term_mem_pull hSumIntDet hΓ hT hz hli (n - r + 1) (j - a)
        exact mem_of_eq_and_bounds S' (S'.mul_mem _ _ _ _ _ _ _ _ h₃ h₄)
          (by ext m; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega)
          (by norm_num) (by omega)
      exact mem_of_eq_and_bounds S' (S'.mul_mem _ _ _ _ _ _ _ _ h₁ h₂)
        (by ext m; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega)
        (by norm_num) (by omega)
  have hB : ∑ j', kernelCorrectionTaylorCoeff P l n j' *
      ((j.factorial : ℚ)⁻¹) • (P.pd (.inr i))^[j] (dualBasisKernel P i j') ∈
      S'.V (Pi.single l (n + 1 : ℤ) + Pi.single i (j : ℤ)) 3 (n + j + Fintype.card 𝓑.Index2) := by
    refine hS.1 _ univ _ _ 3 (n + j) _ hI fun j' _ => ?_
    have h₁ := mem_pull_of_same_value (weighted_sum_same_value_divided_deriv hx hPl hN hΓ hT hz l n j')
      (divided_deriv_mem_pull hx hT hz l (hΓ.2.2.2.1 j').1 (r := n) (by omega))
    have h₂ := mem_pull_of_same_value (partial_same_value_divided_deriv hx hPl hΓ hT hz i j' j)
      (divided_deriv_mem_pull hx hT hz i (hΓ.2.2.2.1 j').2 (r := j) (by omega))
    rw [← mul_one (kernelCorrectionTaylorCoeff P l n j' * _)]
    exact mem_of_eq_and_bounds S' (S'.mul_mem _ _ _ _ _ _ _ _ (S'.mul_mem _ _ _ _ _ _ _ _ h₁ h₂)
      (one_mem_pull_single_weight hx hΓ hT hz l (by omega)))
      (by ext m; simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> omega)
      (by norm_num) (by omega)
  rw [regularKernelCoeff, sub_eq_add_neg]
  have hA' := mem_of_eq_and_bounds S' hA rfl (by norm_num : (2 : ℝ) ≤ 6)
    (show _ ≤ 𝓑.m + Fintype.card 𝓑.Index2 + 2 * n + 2 * j + 1 by omega)
  have hB' := mem_of_eq_and_bounds S' (S'.neg_mem _ _ _ _ hB) rfl (by norm_num : (3 : ℝ) ≤ 6)
    (show _ ≤ 𝓑.m + Fintype.card 𝓑.Index2 + 2 * n + 2 * j + 1 by omega)
  exact mem_of_eq_and_bounds S' (S'.add_mem _ _ _ _ _ hA' hB') rfl le_rfl (by omega)

end Values

end MixedDerivativeRestriction

open MixedDerivativeRestriction in
theorem mixed_derivative_restriction_bound : MixedDerivativeRestriction := by
  intro _ hSumIntDet F K _ _ _ _ 𝓑 y H q Γ M _ _ x L S P z Y 𝒪 hPl hN hΓ hx hz hT l n i j hL
  rw [ArithmeticCore.HankelDeterminantsAndCurves.regular_kernel_part_coeff_spec F K 𝓑 M P Y 𝒪 l n i j]
  exact mixed_coefficient_mem_pull hSumIntDet hx hPl hN hΓ hT hz l n i j hL

end ArithmeticResults.Curves2
