/- Reading edition
Defines dual polynomials from finitely supported vectors, relates their translations and D
operators to multiplication, and restricts D operators to truncated weight spaces to
obtain a Witt representation.
-/

module
public import P.CoordinateModels.I.IntegralStructureConstantsOfDOperators
public import P.CoordinateModels.W.WittDualWeightsAndLiftConditionsPart2

@[expose] public section

noncomputable section
namespace AuxiliaryTheory.CoordinateModels.WittPolynomials.residueLifting
open MvPolynomial

variable {p : ℕ} [Fact p.Prime] {ι : Type} {dep : ι → ℕ} {K : Type} [Field K]

omit [Fact p.Prime] in
theorem eq_of_ev_eq_infinite [Infinite K] {P Q : CoordPolynomial K dep} (h : ∀ y : CoordinateFamily p ι K, ev K dep y P = ev K dep y Q) :
    P = Q := by
  refine MvPolynomial.funext fun x => ?_
  let y : CoordinateFamily p ι K := fun l => WittVector.mk p fun j => if hj : j < dep l then x ⟨(l, j), hj⟩ else 0
  have hx : (fun v : CoordIndex dep => (y v.1.1).coeff v.1.2) = x := funext fun v => by
    simp only [y, WittVector.coeff_mk, v.2, dite_true]
    rfl
  have hy := h y
  rw [ev, hx] at hy
  exact hy

section rep
variable {E : Type} [Ring E] [Algebra K E] {t : WittMultiIndex dep →₀ E}

def dualPoly (t : WittMultiIndex dep →₀ E) (φ : Module.Dual K E) : CoordPolynomial K dep := ∑ I ∈ t.support, monomial I (φ (t I))

theorem dualPoly_coeff (φ : Module.Dual K E) (I : WittMultiIndex dep) : (dualPoly t φ).coeff I = φ (t I) := by
  classical
  rw [dualPoly, coeff_sum, Finset.sum_eq_single I (fun J _ hIndexJ => by rw [coeff_monomial, if_neg hIndexJ])
    fun hI => by rw [coeff_monomial, if_pos rfl, Finsupp.notMem_support_iff.mp hI, map_zero],
    coeff_monomial, if_pos rfl]

theorem dualPoly_support_subset (φ : Module.Dual K E) : (dualPoly t φ).support ⊆ t.support := fun I hI => by
  by_contra h
  rw [mem_support_iff, dualPoly_coeff, Finsupp.notMem_support_iff.mp h, map_zero] at hI
  exact hI rfl

omit [Fact p.Prime] in
theorem ev_dualPoly (φ : Module.Dual K E) (y : CoordinateFamily p ι K) : ev K dep y (dualPoly t φ) = φ (val t y) := by
  rw [dualPoly, map_sum, val, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hm : monomial I (φ (t I)) = φ (t I) • monomial I (1 : K) := by
    rw [smul_monomial, smul_eq_mul, mul_one]
  rw [hm, map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_comm]

theorem map_algebraMap_self (y : CoordinateFamily p ι K) : CoordinateFamily.map (algebraMap K K) y = y := by
  funext l
  simp only [CoordinateFamily.map, Algebra.algebraMap_self, WittVector.map_id, RingHom.id_apply]

theorem nonempty_lift_int {A : Type} [CommRing A] (t : WittMultiIndex dep →₀ E) (f : A →+* E)
    (hf : Function.Injective f) (h : ∀ I, ∃ a, f a = t I) :
    ∃ T : CoordPolynomial A dep, T.support ⊆ t.support ∧ ∀ I, f (T.coeff I) = t I := by
  classical
  choose a ha using h
  refine ⟨∑ L ∈ t.support, monomial L (a L), support_sum.trans (Finset.biUnion_subset.mpr
    fun L hL => support_monomial_subset.trans (Finset.singleton_subset_iff.mpr hL)), fun I => ?_⟩
  rw [coeff_sum, Finset.sum_eq_single I (fun J _ hIndexJ => by rw [coeff_monomial, if_neg hIndexJ])
    fun hI => by rw [coeff_monomial, if_pos rfl]; exact hf (by
      rw [ha, map_zero, Finsupp.notMem_support_iff.mp hI]), coeff_monomial, if_pos rfl, ha]

variable [Infinite K]

theorem translate_dualPoly (h : IsWittRepresentation p K t) (φ : Module.Dual K E) (y : CoordinateFamily p ι K) :
    translateWitt dep K y (dualPoly t φ) = dualPoly t (φ ∘ₗ LinearMap.mulLeft K (val t y)) :=
  eq_of_ev_eq_infinite (p := p) fun x => by
    simp only [ev_translate_witt, map_algebraMap_self, ev_dualPoly, h.add, LinearMap.comp_apply,
      LinearMap.mulLeft_apply]

theorem D_dualPoly (h : IsWittRepresentation p K t) (φ : Module.Dual K E) (J : WittMultiIndex dep) :
    D p K J (dualPoly t φ) = dualPoly t (φ ∘ₗ LinearMap.mulRight K (t J)) :=
  eq_of_ev_eq_infinite (p := p) fun y => by
    simp only [← coeff_translate_witt, translate_dualPoly h, dualPoly_coeff, ev_dualPoly, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

theorem mul_eq_sum_proj_mul (h : IsWittRepresentation p K t) (I J : WittMultiIndex dep) :
    t I * t J = ∑ L ∈ t.support, degree_scaleCols_le p I J L • t L := by
  refine sub_eq_zero.mp ((Module.forall_dual_apply_eq_zero_iff K _).mp fun φ => ?_)
  have hc := coeff_D_eq_sum (p := p) I J (dualPoly t φ) (dualPoly_support_subset φ)
  simp only [D_dualPoly h, dualPoly_coeff, LinearMap.comp_apply, LinearMap.mulRight_apply] at hc
  rw [map_sub, hc, map_sum, sub_eq_zero]
  exact Finset.sum_congr rfl fun L _ => (map_zsmul φ _ _).symm

end rep

section regular
variable [Fintype ι] [DecidableEq ι]

theorem D_mem_weightBelow {γ : ℝ} {Q : CoordPolynomial K dep} (I : WittMultiIndex dep) (h : Q ∈ weightBelow p dep K 1 γ) :
    D p K I Q ∈ weightBelow p dep K 1 (γ - indexWeight p 1 I) := mem_weight_lt_iff.mpr fun a ha => by
  obtain ⟨b, hb, hw⟩ := slot_degree_of_mem_diff_support ha
  have hd : indexWeight p 1 b = indexWeight p 1 a + indexWeight p 1 I := by
    rw [indexWeight_eq_sum, indexWeight_eq_sum, indexWeight_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hw, Pi.add_apply, Nat.cast_add]
    ring
  linarith [mem_weight_lt_iff.mp h b hb]

theorem D_mem_truncatedSpace {N : ℝ} (I : WittMultiIndex dep) (Q : CoordPolynomial K dep) (h : Q ∈ truncatedSpace p dep K N) :
    D p K I Q ∈ truncatedSpace p dep K N := mem_weight_lt_iff.mpr fun a ha =>
  (mem_weight_lt_iff.mp (D_mem_weightBelow I h) a ha).trans_le (sub_le_self _ (indexWeight_nonneg (fun _ => zero_le_one) I))

theorem D_eq_zero_of_high_weight {N : ℝ} {I : WittMultiIndex dep} (hI : N < indexWeight p 1 I) {Q : CoordPolynomial K dep}
    (h : Q ∈ truncatedSpace p dep K N) : D p K I Q = 0 := by
  by_contra hNonzero
  obtain ⟨a, ha⟩ := ne_zero_iff.mp hNonzero
  have h1 := mem_weight_lt_iff.mp (D_mem_weightBelow I h) a (mem_support_iff.mpr ha)
  linarith [indexWeight_nonneg (p := p) (ω := 1) (fun _ => zero_le_one) a]

variable (p dep K) in
def reg2 (N : ℝ) : WittMultiIndex dep →₀ Module.End K (truncatedSpace p dep K N) :=
  Finsupp.ofSupportFinite (fun I => (D p K I).restrict (D_mem_truncatedSpace I)) <|
    (finite_index_weight_le (p := p) N).subset fun I hI => not_lt.mp fun hlt =>
      hI (LinearMap.ext fun Q => Subtype.ext (D_eq_zero_of_high_weight hlt Q.2))

theorem reg_apply {N : ℝ} (I : WittMultiIndex dep) (Q : truncatedSpace p dep K N) :
    (reg2 p dep K N I Q : CoordPolynomial K dep) = D p K I Q := rfl

theorem reg_pow_apply {N : ℝ} (I : WittMultiIndex dep) (k : ℕ) (Q : truncatedSpace p dep K N) :
    ((reg2 p dep K N I ^ k) Q : CoordPolynomial K dep) = (D p K I ^ k) Q := by
  induction k generalizing Q with
  | zero => rfl
  | succ k ih => rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, reg_apply]

theorem val_reg_apply {N : ℝ} (y : CoordinateFamily p ι K) (Q : truncatedSpace p dep K N) :
    (val (reg2 p dep K N) y Q : CoordPolynomial K dep) = translateWitt dep K y Q := by
  have hs : (wittAdditionPullback p dep K (Q : CoordPolynomial K dep)).support ⊆ (reg2 p dep K N).support := fun I hI =>
    Finsupp.mem_support_iff.mpr fun h0 => mem_support_iff.mp hI (by
      rw [← diff_eq_coeff_addition_pullback, ← reg_apply, h0]
      rfl)
  rw [translateWitt, add_comm, ev_add_taylor _ _ _ hs, val, Finsupp.sum, LinearMap.sum_apply, Submodule.coe_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [LinearMap.smul_apply, Submodule.coe_smul, reg_apply, Algebra.smul_def, ev_witt_variables,
    ← algebraMap_eq, ev_map_monomial, mul_comm]

theorem reg_isRepresentation (N : ℝ) : IsWittRepresentation p K (reg2 p dep K N) where
  zero := LinearMap.ext fun Q => Subtype.ext ((reg_apply 0 Q).trans (by rw [D_zero]; rfl))
  add y y' := LinearMap.ext fun Q => Subtype.ext (by
    simp only [Module.End.mul_apply, val_reg_apply, translate_witt_add])

omit [Fintype ι] [DecidableEq ι] [Fact p.Prime] in
theorem exists_truncatedSpace_mem (Q : CoordPolynomial K dep) : ∃ N : ℝ, Q ∈ truncatedSpace p dep K N := by
  exact ⟨∑ a ∈ Q.support, |indexWeight p 1 a| + 1, fun a ha => show indexWeight p 1 a < _ by
    linarith [Finset.single_le_sum (s := Q.support) (f := (|indexWeight p 1 ·|))
      (fun b _ => abs_nonneg _) ha, le_abs_self (indexWeight p 1 a)]⟩

end regular

end AuxiliaryTheory.CoordinateModels.WittPolynomials.residueLifting
