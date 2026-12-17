/- Reading edition
Combines fixed class estimates, projection to smaller dimensions and torsion comparison to
obtain uniform torsion bounds computable from the supplied bound functions.
-/

import P.Periods.A.ArithmeticThetaSystemsAndFixedClasses
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup
import P.AdditionalResults.C.ComputableFunctionClosureRules

namespace PeriodLatticeRealization

open Transcendence.K Torsion5 AbelianVarietyGalois Computable2 CategoryTheory AlgebraicGeometry

variable {g k c : ℕ} {Γ : Subgroup (RingAut ℂ)}

private theorem encard_le_of_nsmul_maps_to (X : ArithmeticThetaSystem g k Γ) (c₀ : c ≠ 0) {S T : Set (RatCharSpace (Fin g) ⧸ X.lattice)}
    (h : ∀ y ∈ S, c • y ∈ T) : S.encard ≤ T.encard * ((c * k) ^ g * (c * k) ^ g : ℕ) := by
  have n₀ : (0 : ℤ) < (c * k : ℕ) := Nat.cast_pos.2 (mul_ne_zero c₀ X.ne_zero).bot_lt
  have hTorsionLift : ∀ y : RatCharSpace (Fin g) ⧸ X.lattice, c • y = 0 → ∃ b : LayeredIndex (Fin g) (c * k), y = (k • hpq2 b : RatCharSpace (Fin g)) := by
    intro y hy
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    obtain ⟨l, hl⟩ := RationalLattice.mem_int_lattice_iff.1 (X.le ((QuotientAddGroup.eq_zero_iff (c • a)).1 hy))
    let r (z : ℤ) : Fin (c * k) := ⟨(z % (c * k : ℕ)).toNat, (Int.toNat_lt (Int.emod_nonneg _ n₀.ne')).2
      (Int.emod_lt_of_pos _ n₀)⟩
    have hr : ∀ (x : ℚ) (z : ℤ), c • x = z →
        x - k • ((r z : ℕ) / (c * k : ℕ) : ℚ) = k • ((z / (c * k : ℕ) : ℤ) : ℚ) := fun x z e => by
      have e₁ : ((r z : ℕ) : ℚ) = z - (c * k : ℕ) * (z / (c * k : ℕ) : ℤ) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ n₀.ne'), Int.emod_def]
        push_cast
        rfl
      have c₁ : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.2 c₀
      have k₁ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 X.ne_zero
      rw [e₁, ← e, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_mul (α := ℚ)]
      field_simp
      ring
    refine ⟨(fun i => r (l.1 i), fun i => r (l.2 i)), QuotientAddGroup.eq_iff_sub_mem.2 ?_⟩
    convert X.exponent _ (RationalLattice.mem_int_lattice_iff.2 ⟨(fun i => l.1 i / (c * k : ℕ), fun i => l.2 i / (c * k : ℕ)), rfl⟩) using 1
    exact Prod.ext (funext fun i => hr _ _ (congrFun (congrArg Prod.fst hl) i))
      (funext fun i => hr _ _ (congrFun (congrArg Prod.snd hl) i))
  let f (x : (RatCharSpace (Fin g) ⧸ X.lattice) × LayeredIndex (Fin g) (c * k)) : RatCharSpace (Fin g) ⧸ X.lattice :=
    Function.invFun (c • ·) x.1 + (k • hpq2 x.2 : RatCharSpace (Fin g))
  refine (Set.encard_le_encard (t := f '' T ×ˢ Set.univ) fun y hy => ?_).trans ((Set.encard_image_le _ _).trans_eq ?_)
  · obtain ⟨b, hb⟩ := hTorsionLift (y - Function.invFun (c • ·) (c • y)) (by
      rw [smul_sub, show c • Function.invFun (c • ·) (c • y) = c • y from Function.invFun_eq ⟨y, rfl⟩, sub_self])
    exact ⟨(c • y, b), ⟨h y hy, trivial⟩, (sub_eq_iff_eq_add'.1 hb).symm⟩
  · simp [Set.encard_prod]

private def boundStep2 (c B : ℕ → ℕ) (G : ℕ) (x : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * x.1 * c (G + x.1), x.2 * (B (G + x.1) + (c (G + x.1) * x.1) ^ G * (c (G + x.1) * x.1) ^ G + 1))

private theorem snd_le_iterate_snd (c B : ℕ → ℕ) (G j : ℕ) (x : ℕ × ℕ) : x.2 ≤ ((boundStep2 c B G)^[j] x).2 := by
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (ih (boundStep2 c B G x))

private theorem computable_iterated_class_bound {c B : ℕ → ℕ} (hc : Computable c) (hB : Computable B) :
    Computable fun G => ((boundStep2 c B G)^[G + 1] (1, 1)).2 :=
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := tailComplementSum.toPaired .snd
  have a : Computable fun x : ℕ × ℕ × ℕ => c (x.1 + x.2.1) := hc.comp (tailComplementSum.add .fst k)
  have b : Computable fun x : ℕ × ℕ × ℕ => B (x.1 + x.2.1) := hB.comp (tailComplementSum.add .fst k)
  have p : Computable fun x : ℕ × ℕ × ℕ => (c (x.1 + x.2.1) * x.2.1) ^ x.1 := tailComplementSum.pow (tailComplementSum.mul a k) .fst
  tailComplementSum.snd (tailComplementSum.iterate (h := boundStep2 c B)
    ((tailComplementSum.mul (tailComplementSum.mul k k) a).pair (tailComplementSum.mul (tailComplementSum.snd .snd) (tailComplementSum.add (tailComplementSum.add b (tailComplementSum.mul p p)) (.const 1)))) .succ (.const _))

private theorem fixed_classes_le_iterated_bound (restrict : ProjectionDimensionReduction) {c B : ℕ → ℕ} (c₀ : ∀ t, c t ≠ 0)
    (h : ∀ t g k (X : ArithmeticThetaSystem g k ⊤), g + k ≤ t → X.fix_target_keys.encard ≤ B t ∨
      ∃ p, X.CompatibleProjection p (c t) ∧ ∀ y ∈ X.fix_target_keys, ∃ a, c t • y = (p a : RatCharSpace (Fin g)))
    (G j a : ℕ) (X : ArithmeticThetaSystem g k ⊤) (hG : g ≤ G) (hj : g < j) :
    a * X.fix_target_keys.encard ≤ ((boundStep2 c B G)^[j] (k, a)).2 := by
  induction j generalizing g k a with
  | zero => omega
  | succ j ih =>
    rcases h (G + k) g k X (by omega) with b | ⟨p, hp, inside⟩
    · refine (mul_le_mul_right b _).trans ?_
      rw [← Nat.cast_mul, Nat.cast_le]
      exact (Nat.mul_le_mul_left _ (le_add_right le_self_add)).trans (snd_le_iterate_snd c B G j (boundStep2 c B G (k, a)))
    obtain ⟨g', lt, Y, hY⟩ := restrict g k _ _ X p (c₀ _) hp
    refine le_trans ?_ (ih (boundStep2 c B G (k, a)).2 Y (by omega) (by omega))
    refine (mul_le_mul_right ((encard_le_of_nsmul_maps_to X (c₀ (G + k)) (T := {y ∈ X.fix_target_keys | ∃ a, y = (p a : RatCharSpace (Fin g))})
      fun y hy => ⟨fun σ => by rw [map_nsmul, hy σ], inside y hy⟩).trans (mul_le_mul_left hY _)) _).trans ?_
    rw [mul_comm Y.fix_target_keys.encard, ← mul_assoc, ← Nat.cast_mul]
    refine mul_le_mul_left (Nat.cast_le.2 (Nat.mul_le_mul_left _ (le_add_right (le_add_left ?_)))) _
    have := (mul_ne_zero (c₀ (G + k)) X.ne_zero).bot_lt
    gcongr

private theorem rational_torsion_le_fixed_torsion {K : ComplexSubfield} (A : AbelianVariety3 K) : {P : CoordinateFamily A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤
    {P : GeometricPoint2 A | IsOfFinAddOrder P ∧ ∀ s : absoluteGaloisGroup K, s • P = P}.encard := by
  refine Set.encard_le_encard_of_injOn (f := CoordinateFamily.map A (algebraMap K AlgNumbers) rfl)
    (fun P hP => ⟨AddMonoidHom.isOfFinAddOrder _ hP, fun s => CoordinateFamily.ext ?_⟩) fun P _ Q _ e => CoordinateFamily.ext ?_
  · change specMap2 (s.1 : AlgNumbers →+* AlgNumbers) ≫ specMap2 (algebraMap K AlgNumbers) ≫ P.schemeHom = specMap2 (algebraMap K AlgNumbers) ≫ P.schemeHom
    rw [← Category.assoc, specMap2, specMap2, ← Spec.map_comp, ← CommRingCat.ofHom_comp, galois_comp_algebra_map]
  · have : Flat (specMap2 (algebraMap K AlgNumbers)) :=
      Flat.SpecMap_iff.2 (RingHom.flat_algebraMap_iff.2 inferInstance)
    have : Surjective (specMap2 (algebraMap K AlgNumbers)) := ⟨Function.surjective_to_subsingleton _⟩
    have := Flat.epi_of_flat_of_surjective (specMap2 (algebraMap K AlgNumbers))
    exact (cancel_epi (specMap2 (algebraMap K AlgNumbers))).1 (congrArg CoordinateFamily.schemeHom e)

theorem exists_uniform_torsion_bound (start : TorsionReductionToThetaSystems) (induced : FullGroupFixedClassReduction) (zero : IsogenyTorsionBound)
    (restrict : ProjectionDimensionReduction) {r B : ℕ → ℕ} (dense : ∀ t, r t ≠ 0 ∧ Even (r t) ∧
      ∀ g k (X : ArithmeticThetaSystem g k ⊤), g + k ≤ t → X.VanishingOnFixedImpliesZero (r t) → X.fix_target_keys.encard ≤ B t) :
    ∃ t : ℕ → ℕ → ℕ, (Computable r ∧ Computable B → Computable₂ t) ∧ ∀ g d, TorsionCardinalityBound g d (t g d) := by
  obtain ⟨D, hD, start⟩ := start
  obtain ⟨H, hH, zero⟩ := zero
  obtain ⟨T, hT, bound⟩ : ∃ T : ℕ → ℕ, (Computable r ∧ Computable B → Computable T) ∧
      ∀ G g (X : ArithmeticThetaSystem g 1 ⊤), g ≤ G → X.fix_target_keys.encard ≤ T G := by
    refine ⟨_, fun hc => computable_iterated_class_bound (c := fun t => (H (t + r t)).factorial)
      (tailComplementSum.factorial2 (hH.comp (tailComplementSum.add .id hc.1))) hc.2, fun G g X hg => ?_⟩
    refine le_trans (by simp) (fixed_classes_le_iterated_bound restrict (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => ?_)
      G (G + 1) 1 X hg (by omega))
    exact (em _).imp ((dense t).2.2 g k X ht) (zero g k _ _ _ X (by omega) (dense t).1 (dense t).2.1)
  refine ⟨fun g d => T (8 * g * D (g + d)), fun hc => (hT hc).comp
    (tailComplementSum.mul (tailComplementSum.mul (.const 8) .fst) (hD.comp (tailComplementSum.add .fst .snd))), fun g d K _ A hK hA => ?_⟩
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := start (g + d) K A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := induced _ Γ X i₀
  have k := hX.trans (hY.trans (bound (8 * g * D (g + d)) _ Y (by gcongr)))
  exact ⟨(rational_torsion_le_fixed_torsion A).trans k, k⟩

theorem conditional_uniform_torsion_bounds (start : TorsionReductionToThetaSystems) (induced : FullGroupFixedClassReduction) (zero : IsogenyTorsionBound)
    (restrict : ProjectionDimensionReduction) (dense : SeparatedFixedClassBound) : ConditionalUniformTorsionBounds := by
  refine ⟨fun ⟨e, C, h⟩ g d => ?_, fun ⟨e, C, he, hC, h⟩ => ?_⟩ <;> obtain ⟨r, B, hc, dense⟩ := dense e C h <;>
    obtain ⟨t, ht, k⟩ := exists_uniform_torsion_bound start induced zero restrict dense
  exacts [⟨_, k g d⟩, ⟨t, ht (hc he hC), k⟩]

end PeriodLatticeRealization
