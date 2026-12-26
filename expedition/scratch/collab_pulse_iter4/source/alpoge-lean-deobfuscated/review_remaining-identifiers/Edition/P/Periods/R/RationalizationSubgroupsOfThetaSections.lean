/- Reading edition
Defines subgroups of shifts preserving common vanishing of lattice sections, compares
rational and real versions, and proves stability under negation, rescaling, translated
products and the Galois action on rational points.
-/

import P.Periods.S.SemilinearGaloisActionOnThetaSections
import P.Periods.S.SymplecticProjectionsAndThetaZeroSets
import P.AdditionalResults.R.RationalLatticeAndPadicValueGroup

namespace PeriodLatticeRealization

open Transcendence.K Transcendence.K.PiIExponential Torsion5 Matrix

def vanishingShiftSubgroup {E : Type} [AddCommGroup E] {S : Set (E → ℂ)} (neg : ∀ F ∈ S, (fun a => F (-a)) ∈ S) (M : AddSubgroup E) :
    AddSubgroup E where
  carrier := {y | ∀ F ∈ S, ∀ x, (∀ m ∈ M, F (x + m) = 0) → F (x + y) = 0}
  zero_mem' _ _ _ h := h 0 M.zero_mem
  add_mem' {y y'} hy hy' F hF x h := by
    rw [← add_assoc]
    refine hy' F hF _ fun m hm => ?_
    rw [add_right_comm]
    exact hy F hF _ fun m' hm' => (add_assoc x m m').symm ▸ h _ (M.add_mem hm hm')
  neg_mem' {y} hy F hF x h := by
    simpa [add_comm] using hy _ (neg F hF) (-x) fun m hm => by simpa [add_comm] using h _ (M.neg_mem hm)

variable {g k q r N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {F F' G : V (Fin g) → ℂ}

theorem IsWeightedAutomorphic.scale_transfer_props (h : IsWeightedAutomorphic N Ω (r ^ 2) F) (r₀ : r ≠ 0) :
    IsWeightedAutomorphic (r * N) Ω 1 fun a => F ((r : ℝ)⁻¹ • a) := by
  have r₁ : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  obtain ⟨f, f₁, f₂⟩ := h.holomorphic
  refine ⟨⟨fun z => f ((r : ℂ)⁻¹ • z), f₁.comp (by fun_prop), fun a => ?_⟩, fun l => funext fun a => ?_⟩
  · simp only [f₂, periodMap_smul, Prod.smul_fst, complexify_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    push_cast
    congr 2
    field_simp
  · rw [← congrFun (h.period l) _]
    simp only [translateWitt, smul_add, sym_smul_left, sym_smul_right, smul_smul, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.2 r₀ : (r : ℝ) ≠ 0)]
    push_cast
    congr 2
    field_simp

theorem IsWeightedAutomorphic.shift_mul_neg_shift (h : CellAssignment Ω) (hF : IsWeightedAutomorphic N Ω q F) (hG : IsWeightedAutomorphic N Ω q G) (x : V (Fin g)) :
    IsWeightedAutomorphic N Ω (q + q) fun a => F (x + a) * G (-x + a) := by
  have zero {F} (hF : IsHolomorphicAtIdentity Ω q F) : IsWeightedAutomorphic 0 Ω q F := ⟨hF, fun l => funext fun a => by simp [translateWitt, sym, ex]⟩
  refine ⟨?_, fun l => funext fun a => ?_⟩
  · convert ((zero (hF.holomorphic.translateWitt h x)).mul (zero (hG.holomorphic.translateWitt h (-x)))).holomorphic using 2 with a
    simp only [Pi.mul_apply, translateWitt, add_comm a]
    rw [mul_mul_mul_comm, ← ex_add, sym_neg_left]
    simp [ex_zero]
  · rw [← congrFun (hF.period l) _, ← congrFun (hG.period l) _]
    simp only [translateWitt, add_assoc]
    rw [mul_mul_mul_comm, ← ex_add, sym_add_right, sym_add_right, sym_antisymm _ (-x), sym_neg_left, sym_antisymm x]
    push_cast
    congr 2
    ring

theorem IsWeightedAutomorphic.exists_halfShift_section (h : CellAssignment Ω) (hN : Even N) (N₀ : N ≠ 0) (hF : IsWeightedAutomorphic N Ω 1 F) (x y : V (Fin g)) :
    ∃ u : V (Fin g) → ℂ, u y ≠ 0 ∧ IsWeightedAutomorphic (2 * N) Ω 1 fun a => F (x + (2 : ℝ)⁻¹ • a) * u a := by
  obtain ⟨b, hb⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h hN N₀ (-x + (2 : ℝ)⁻¹ • y))
  obtain ⟨c, hc⟩ := Function.ne_iff.1 (trivialAbelianVariety_ne_zero h hN N₀ ((2 : ℝ)⁻¹ • y))
  refine ⟨fun a => trivialAbelianVariety N Ω (-x + (2 : ℝ)⁻¹ • a) b * trivialAbelianVariety N Ω ((2 : ℝ)⁻¹ • a) c ^ 2,
    mul_ne_zero hb (pow_ne_zero 2 hc), ?_⟩
  simpa [mul_assoc] using IsWeightedAutomorphic.scale_transfer_props (r := 2)
    ((hF.shift_mul_neg_shift h (isSection_theta_const h hN b) x).mul ((isSection_theta_const h hN c).pow 2)) two_ne_zero

def ratToRealLinear : RatCharSpace (Fin g) →ₗ[ℚ] V (Fin g) where
  toFun := withTensor
  map_add' a b := by ext <;> simp [withTensor]
  map_smul' t a := by ext <;> simp [withTensor, Rat.smul_def]

theorem exists_rat_linear_of_rat_on_lattice {e : V (Fin g) →ₗ[ℝ] V (Fin g)} (h : ∀ l, IsRat (e (localShiftPoint l))) :
    ∃ p : RatCharSpace (Fin g) →ₗ[ℚ] RatCharSpace (Fin g), ∀ a, withTensor (p a) = e (withTensor a) := by
  have key (a) : (e.restrictScalars ℚ ∘ₗ ratToRealLinear) a ∈ LinearMap.range ratToRealLinear := by
    obtain ⟨m, m₀, hm⟩ := RationalLattice.exists_int_matrix_multiple a
    obtain ⟨l, hl⟩ := RationalLattice.mem_lattice_iff_eq_shift_point.1 hm
    obtain ⟨b, hb⟩ := RationalLattice.exists_rational_preimage (h l)
    rw [← Submodule.smul_mem_iff _ (Nat.cast_ne_zero.2 m₀ : (m : ℚ) ≠ 0), ← map_smul, Nat.cast_smul_eq_nsmul]
    exact ⟨b, hb.trans (congrArg e hl.symm)⟩
  exact ⟨(LinearEquiv.ofInjective ratToRealLinear RationalLattice.rational_to_real_injective).symm.toLinearMap ∘ₗ LinearMap.codRestrict _ _ key,
    fun a => LinearEquiv.ofInjective_symm_apply (f := ratToRealLinear) (h := RationalLattice.rational_to_real_injective) _⟩

variable {L : AddSubgroup (RatCharSpace (Fin g))}

theorem IsLatticeSection.comp_neg2 (h : IsLatticeSection Ω L q F) : IsLatticeSection Ω L q fun a => F (-a) := by
  obtain ⟨f, f₁, f₂⟩ := h.1
  refine ⟨⟨fun z => f (-z), f₁.comp differentiable_id.neg, fun a => ?_⟩, fun l hl => funext fun a => ?_⟩
  · simp only [f₂, periodMap_neg, Prod.fst_neg, complexify_neg, neg_dotProduct, dotProduct_neg, neg_neg]
  · rw [← congrFun (h.2 _ (neg_mem hl)) _, show withTensor (-l) = -withTensor l from map_neg ratToRealLinear l]
    simp only [translateWitt, neg_add, sym_neg_left, sym_antisymm _ (-a), ← sym_antisymm]

namespace ArithmeticThetaSystem

variable {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ : Γ} {a a' : RatCharSpace (Fin g)}

theorem conj_eq_zero_iff (h' : IsLatticeSection X.Ω X.lattice q F') (c : ConjugateOnRationalClasses σ.1 (X.action σ) F F')
    (e : X.action σ a = a') : F' (withTensor a') = 0 ↔ F (withTensor a) = 0 := by
  obtain ⟨n, n₀, hn⟩ := c a
  obtain ⟨b, hb⟩ := X.exists_labelSymmetry σ n₀ a
  have hl : -b + a' ∈ X.lattice :=
    QuotientAddGroup.eq.1 (by simpa [HasLabelSymmetry, e, eq_comm] using HasLabelSymmetry.of_dvd3 n₀ (one_dvd n) hb)
  rw [← σ.1.map_eq_zero_iff (x := F _), hn b hb, ← congrFun (h'.2 _ hl) (withTensor b), translateWitt, mul_eq_zero, or_iff_right (ex_ne_zero _),
    ← show withTensor _ = withTensor _ + withTensor _ from map_add ratToRealLinear _ _, add_neg_cancel_left]

variable (X) in
def fixedRationalPoints : AddSubgroup (RatCharSpace (Fin g)) where
  carrier := {a | (a : RatCharSpace (Fin g) ⧸ X.lattice) ∈ X.fix_target_keys}
  zero_mem' σ := map_zero (X.action σ)
  add_mem' ha hb σ := (map_add (X.action σ) _ _).trans (congrArg₂ _ (ha σ) (hb σ))
  neg_mem' ha σ := (map_neg (X.action σ) _).trans (congrArg _ (ha σ))

variable (X q) in
def vanishingSubgroup2 : AddSubgroup (RatCharSpace (Fin g)) :=
  vanishingShiftSubgroup (S := (· ∘ withTensor) '' {F | IsLatticeSection X.Ω X.lattice q F})
    (fun _ ⟨F, h, e⟩ => ⟨_, h.comp_neg2, funext fun a => e ▸ congrArg F (map_neg ratToRealLinear a).symm⟩) X.fixedRationalPoints

variable (X q) in
noncomputable def realVanishingSubgroup : AddSubgroup (V (Fin g)) :=
  vanishingShiftSubgroup (S := {F | IsLatticeSection X.Ω X.lattice q F}) (fun _ h => h.comp_neg2)
    ((X.vanishingSubgroup2 q).map ratToRealLinear.toAddMonoidHom)

theorem mem_real_vanishing_iff : withTensor a ∈ X.realVanishingSubgroup q ↔ a ∈ X.vanishingSubgroup2 q := by
  refine ⟨?_, fun h F _ x z => z _ ⟨a, h, rfl⟩⟩
  rintro h _ ⟨F, hF, rfl⟩ x z
  refine (congrArg F (map_add ratToRealLinear x a)).trans (h F hF _ ?_)
  rintro _ ⟨m, hm, rfl⟩
  exact (congrArg F (map_add ratToRealLinear x m)).symm.trans (hm _ ⟨F, hF, rfl⟩ x z)

theorem action_mem_rationalization (r₀ : r ≠ 0) (hr : Even r) (h : a ∈ X.vanishingSubgroup2 (r ^ 2)) (e : X.action σ a = a') :
    a' ∈ X.vanishingSubgroup2 (r ^ 2) := by
  obtain ⟨ρ, c, -⟩ := X.exists_galois_action r₀ hr
  rintro _ ⟨F, hF, rfl⟩ x' z
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (X.action σ⁻¹ x')
  have key {b b' : RatCharSpace (Fin g)} (e : X.action σ⁻¹ b' = b) := conj_eq_zero_iff (ρ σ⁻¹ ⟨F, hF⟩).2 (c σ⁻¹ ⟨F, hF⟩)
    (a := x' + b') (a' := x + b) (by rw [QuotientAddGroup.mk_add, map_add, ← hx, e, QuotientAddGroup.mk_add])
  refine (key ?_).1 (h _ ⟨_, (ρ σ⁻¹ ⟨F, hF⟩).2, rfl⟩ x fun m hm => (key (hm _)).2 (z m hm))
  rw [← e]
  change (X.action σ⁻¹ * X.action σ) _ = _
  rw [← map_mul, inv_mul_cancel, map_one, AddMonoid.End.one_apply]

theorem isSection2 (h : IsLatticeSection X.Ω X.lattice q F) : IsWeightedAutomorphic k X.Ω q F := ⟨h.1, fun l => by
  obtain ⟨a, ha⟩ := RationalLattice.exists_rational_preimage (isRat_latticePoint l)
  have e := h.2 _ (X.exponent a (RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, ha⟩))
  rwa [show withTensor (k • a) = k • withTensor a from map_nsmul ratToRealLinear k a, ha, ← Nat.cast_smul_eq_nsmul ℝ] at e⟩

end ArithmeticThetaSystem

theorem exists_separating_projection_bound (cut : ThetaZeroSubgroupProjectionBound) : IsogenyTorsionBound := by
  refine ⟨fun t => relationDegree2 t (2 * (t * t)) ^ 2, by unfold relationDegree2; fun_prop,
    fun g k r t Γ X ht r₀ hr h => ?_⟩
  have r₁ : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r₀
  have N₀ := mul_ne_zero r₀ X.ne_zero
  let H := (X.realVanishingSubgroup (r ^ 2)).comap (DistribSMul.toAddMonoidHom _ ((r : ℝ)⁻¹ * 2⁻¹))
  have mem (a) : (2 * r : ℝ) • a ∈ H ↔ a ∈ X.realVanishingSubgroup (r ^ 2) := by
    change ((r : ℝ)⁻¹ * 2⁻¹) • (2 * r : ℝ) • a ∈ X.realVanishingSubgroup (r ^ 2) ↔ _
    rw [← _root_.mul_inv_rev, inv_smul_smul₀ (mul_ne_zero two_ne_zero r₁)]
  obtain ⟨e, he, range, index⟩ := cut g (2 * (r * k)) X.Ω H {G | IsWeightedAutomorphic _ X.Ω 1 G ∧ ∀ x ∈ H, G x = 0} X.siegelProof
    (even_two_mul _) (mul_ne_zero two_ne_zero N₀) (fun _ => And.left) fun y => ⟨fun hy G hG => hG.2 y hy,
      fun hy F hF x z => by
        obtain ⟨u, u₀, hu⟩ := ((X.isSection2 hF).scale_transfer_props r₀).exists_halfShift_section X.siegelProof (hr.mul_right k) N₀ ((r : ℝ) • x) y
        simp only [smul_add, inv_smul_smul₀ r₁, smul_smul (r : ℝ)⁻¹ 2⁻¹] at hu
        exact eq_zero_of_ne_zero_of_mul_right_eq_zero u₀ (hy _ ⟨hu, fun a ha => mul_eq_zero_of_left (ha F hF x z) _⟩)⟩
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (show relationDegree2 g (2 * (r * k)) ^ 2 ≤
      relationDegree2 t (2 * (t * t)) ^ 2 by
    have : t ≠ 0 := by omega
    unfold relationDegree2
    gcongr <;> first | omega | exact Nat.one_le_iff_ne_zero.2 (by positivity))
  have c₀ := (relationDegree2 t (2 * (t * t)) ^ 2).factorial_ne_zero
  generalize (relationDegree2 t _ ^ 2).factorial = c at hd c₀ ⊢
  have low {a} (ha : a ∈ X.fixedRationalPoints) : a ∈ X.vanishingSubgroup2 (r ^ 2) := fun _ _ _ z => z a ha
  have period {a} (ha : a ∈ X.lattice) : a ∈ X.vanishingSubgroup2 (r ^ 2) := low fun σ => by
    rw [(QuotientAddGroup.eq_zero_iff a).2 ha, map_zero]
  replace index {a} (ha : a ∈ X.vanishingSubgroup2 (r ^ 2)) : ∃ l, (c : ℝ) • (withTensor a - e (withTensor a)) = (k : ℝ) • localShiftPoint l := by
    obtain ⟨l, hl⟩ := index _ ((mem _).2 (X.mem_real_vanishing_iff.2 ha))
    refine ⟨(d : ℤ) • l, smul_right_injective _ (mul_ne_zero two_ne_zero r₁) ?_⟩
    rw [← Nat.cast_smul_eq_nsmul ℝ, map_smul] at hl
    simp only [hd, latticePoint_zsmul, Nat.cast_mul, Nat.cast_ofNat, Int.cast_natCast] at hl ⊢
    linear_combination (norm := module) (d : ℝ) • hl
  obtain ⟨p, hp⟩ := exists_rat_linear_of_rat_on_lattice (e := e) fun l => by
    obtain ⟨a, ha⟩ := RationalLattice.exists_rational_preimage (isRat_latticePoint l)
    obtain ⟨l', hl'⟩ := index (period (X.exponent a (RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, ha⟩)))
    rw [show withTensor (k • a) = k • withTensor a from map_nsmul ratToRealLinear k a, ha, ← Nat.cast_smul_eq_nsmul ℝ, map_smul, ← smul_sub,
      smul_comm] at hl'
    refine ⟨c, (c : ℤ) • l + (-1 : ℤ) • l', c₀, ?_⟩
    rw [latticePoint_add, latticePoint_zsmul, latticePoint_zsmul, ← smul_right_injective _ (Nat.cast_ne_zero.2 X.ne_zero) hl']
    simp [smul_sub]
  replace index {a} (ha : a ∈ X.vanishingSubgroup2 (r ^ 2)) : c • a - p (c • a) ∈ X.lattice := by
    obtain ⟨l, hl⟩ := index ha
    obtain ⟨b, hb⟩ := RationalLattice.exists_rational_preimage (isRat_latticePoint l)
    convert X.exponent b (RationalLattice.mem_lattice_iff_eq_shift_point.2 ⟨l, hb⟩) using 1
    refine RationalLattice.rational_to_real_injective ?_
    rw [← hp, ← hb, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul] at hl
    rw [map_nsmul, ← smul_sub]
    exact (map_nsmul ratToRealLinear c _).trans (((congrArg _ (map_sub ratToRealLinear _ _)).trans hl).trans
      (map_nsmul ratToRealLinear k b).symm)
  replace range (a) : p a ∈ X.vanishingSubgroup2 (r ^ 2) := by
    rw [← X.mem_real_vanishing_iff, ← mem, hp, ← map_smul]
    exact range _
  have hSymTensor (a b : RatCharSpace (Fin g)) : sym (withTensor a) (withTensor b) = hyPolar a b := by simp [sym, hyPolar, withTensor, dotProduct]
  refine ⟨p, ⟨he.linear.imp fun A hA a => by rw [hp, hA], fun a b => ?_, fun a => RationalLattice.rational_to_real_injective ?_, ?_, fun l hl => ?_,
    fun σ a => ?_⟩, fun y hy => ?_⟩
  · exact Rat.cast_injective (α := ℝ) (by rw [← hSymTensor, ← hSymTensor, hp, hp, he.adjoint])
  · rw [hp, hp, he.idempotent]
  · rintro rfl
    refine h fun F hF z => eq_zero_of_vanish_on_rational_points X.siegelProof hF.1 fun a => ?_
    simpa using range a _ ⟨F, hF, rfl⟩ 0 fun m hm => by simpa using z m hm
  · simpa only [sub_sub_cancel, map_nsmul] using sub_mem (nsmul_mem hl c) (index (period hl))
  · obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective (X.action σ (p ((c : ℚ)⁻¹ • a)))
    refine ⟨c • b, .trans ?_ (QuotientAddGroup.eq_iff_sub_mem.2 (index (X.action_mem_rationalization r₀ hr (range _) hb.symm)))⟩
    rw [QuotientAddGroup.mk_nsmul, hb, ← map_nsmul, ← QuotientAddGroup.mk_nsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (Nat.cast_ne_zero.2 c₀)]
  · obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨c • a, QuotientAddGroup.eq_iff_sub_mem.2 (index (low hy))⟩

end PeriodLatticeRealization
