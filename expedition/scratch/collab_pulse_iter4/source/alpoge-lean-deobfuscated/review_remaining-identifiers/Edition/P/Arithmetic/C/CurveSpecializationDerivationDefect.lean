/- Reading edition
Analyzes the derivation-compatibility defect on elements regular with their derivative,
proves a chain rule for polynomials with flat coefficients, represents curve-model
elements as bivariate rational functions, and establishes the specialization derivation
property.
-/

module
public import P.Arithmetic.R.RegularDifferentialSpecialization
public import P.Arithmetic.S.SingularFibreResultantBound

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial IntermediateField ArithmeticResults.Curves2 ArithmeticCore.V

namespace CurveSpecializationDerivation

section Val
variable {K F : Type} [Field K] [Field F] (z : RationalPoint2 K F)

theorem val_eq_phi_of_mem24 {g : K} (h : g ∈ z.A) : z.val g = z.φ ⟨g, h⟩ := by
  simp only [RationalPoint2.val, h, ↓reduceDIte]

theorem val_zero2 : z.val 0 = 0 := by
  rw [val_eq_phi_of_mem24 z (zero_mem _)]
  exact map_zero z.φ

theorem val_one2 : z.val 1 = 1 := by
  rw [val_eq_phi_of_mem24 z (one_mem _)]
  exact map_one z.φ

theorem val_natCast2 (n : ℕ) : z.val (n : K) = n := by
  rw [val_eq_phi_of_mem24 z (natCast_mem _ n)]
  exact map_natCast z.φ n

theorem mem_and_val_add {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a + b) = z.val a + z.val b := by
  rw [val_eq_phi_of_mem24 z (add_mem ha hb), val_eq_phi_of_mem24 z ha, val_eq_phi_of_mem24 z hb]
  exact map_add z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem mem_and_val_mul {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) : z.val (a * b) = z.val a * z.val b := by
  rw [val_eq_phi_of_mem24 z (mul_mem ha hb), val_eq_phi_of_mem24 z ha, val_eq_phi_of_mem24 z hb]
  exact map_mul z.φ ⟨a, ha⟩ ⟨b, hb⟩

theorem val_pow2 {a : K} (ha : a ∈ z.A) (n : ℕ) : z.val (a ^ n) = z.val a ^ n := by
  rw [val_eq_phi_of_mem24 z (pow_mem ha n), val_eq_phi_of_mem24 z ha]
  exact map_pow z.φ ⟨a, ha⟩ n

theorem val_ne_zero10 {g : K} (hg : g ∈ z.A) (hi : g⁻¹ ∈ z.A) (h0 : g ≠ 0) : z.val g ≠ 0 := by
  intro h
  have := mem_and_val_mul z hg hi
  rw [mul_inv_cancel₀ h0, val_one2, h, zero_mul] at this
  exact one_ne_zero this

theorem eval_mem2 {S : Subsemiring K} {x : K} (hx : x ∈ S) (p : K[X]) (hp : ∀ i, p.coeff i ∈ S) : p.eval x ∈ S := by
  rw [eval_eq_sum_range]
  exact sum_mem fun i _ => mul_mem (hp i) (pow_mem hx i)

end Val

section DerivationIterate
variable {k K F : Type} [Field k] [Field K] [Algebra k K] [Field F] (D : Derivation k K K)
  (D' : Derivation ℤ F F) (z : RationalPoint2 K F) (s : F)

def sectionMassDefect (g : K) : F := D' (z.val g) - z.val (D g) * s

def diffRegularSubsemiring : Subsemiring K where
  carrier := {g | g ∈ z.A ∧ D g ∈ z.A}
  zero_mem' := ⟨zero_mem _, by rw [map_zero]; exact zero_mem _⟩
  one_mem' := ⟨one_mem _, by rw [Derivation.map_one_eq_zero]; exact zero_mem _⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [map_add]; exact add_mem ha.2 hb.2⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2)⟩

variable {D D' z s}

theorem vectorJet_defect_zero_le : sectionMassDefect D D' z s 0 = 0 := by
  simp only [sectionMassDefect, map_zero, val_zero2, zero_mul, sub_zero]

theorem vectorJet_defect_one_eq_zero_index : sectionMassDefect D D' z s 1 = 0 := by
  simp only [sectionMassDefect, Derivation.map_one_eq_zero, val_one2, val_zero2, zero_mul, sub_zero]

theorem section_mass_defect_add {a b : K} (ha : a ∈ diffRegularSubsemiring D z) (hb : b ∈ diffRegularSubsemiring D z) :
    sectionMassDefect D D' z s (a + b) = sectionMassDefect D D' z s a + sectionMassDefect D D' z s b := by
  simp only [sectionMassDefect]
  rw [mem_and_val_add z ha.1 hb.1, map_add, map_add, mem_and_val_add z ha.2 hb.2]
  ring

theorem section_mass_defect_mul {a b : K} (ha : a ∈ diffRegularSubsemiring D z) (hb : b ∈ diffRegularSubsemiring D z) :
    sectionMassDefect D D' z s (a * b) = z.val a * sectionMassDefect D D' z s b + z.val b * sectionMassDefect D D' z s a := by
  simp only [sectionMassDefect]
  rw [mem_and_val_mul z ha.1 hb.1]
  simp only [Derivation.leibniz, smul_eq_mul]
  rw [mem_and_val_add z (mul_mem ha.1 hb.2) (mul_mem hb.1 ha.2), mem_and_val_mul z ha.1 hb.2, mem_and_val_mul z hb.1 ha.2]
  ring

variable (D D' z s) in
def flat : Subsemiring K where
  carrier := {g | g ∈ diffRegularSubsemiring D z ∧ sectionMassDefect D D' z s g = 0}
  zero_mem' := ⟨zero_mem _, vectorJet_defect_zero_le⟩
  one_mem' := ⟨one_mem _, vectorJet_defect_one_eq_zero_index⟩
  add_mem' := fun ha hb => ⟨add_mem ha.1 hb.1, by rw [section_mass_defect_add ha.1 hb.1, ha.2, hb.2, add_zero]⟩
  mul_mem' := fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [section_mass_defect_mul ha.1 hb.1, ha.2, hb.2, mul_zero, mul_zero, add_zero]⟩

theorem section_mass_defect_pow_succ {y : K} (hy : y ∈ diffRegularSubsemiring D z) (n : ℕ) :
    sectionMassDefect D D' z s (y ^ (n + 1)) = (n + 1) * z.val y ^ n * sectionMassDefect D D' z s y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, section_mass_defect_mul (pow_mem hy _) hy, ih, val_pow2 z hy.1]
    push_cast
    ring

theorem defect_eval_of_flat_coeffs {y : K} (hy : y ∈ diffRegularSubsemiring D z) (p : K[X]) (hp : ∀ i, p.coeff i ∈ flat D D' z s) :
    p.eval y ∈ diffRegularSubsemiring D z ∧ (derivative p).eval y ∈ z.A ∧
      sectionMassDefect D D' z s (p.eval y) = z.val ((derivative p).eval y) * sectionMassDefect D D' z s y := by
  rw [p.as_sum_support_C_mul_X_pow]
  refine Finset.sum_induction _ (fun q : K[X] => q.eval y ∈ diffRegularSubsemiring D z ∧ (derivative q).eval y ∈ z.A ∧
      sectionMassDefect D D' z s (q.eval y) = z.val ((derivative q).eval y) * sectionMassDefect D D' z s y) ?_ ?_ ?_
  · rintro q r ⟨hq, hq', hQDeriv⟩ ⟨hr, hr', hrd⟩
    simp only [eval_add, derivative_add]
    refine ⟨add_mem hq hr, add_mem hq' hr', ?_⟩
    rw [section_mass_defect_add hq hr, hQDeriv, hrd, mem_and_val_add z hq' hr', add_mul]
  · refine ⟨by rw [eval_zero]; exact zero_mem _, by rw [derivative_zero, eval_zero]; exact zero_mem _, ?_⟩
    rw [eval_zero, derivative_zero, eval_zero, vectorJet_defect_zero_le, val_zero2, zero_mul]
  · intro i _
    have ha := hp i
    simp only [eval_mul, eval_C, eval_pow, eval_X, derivative_C_mul_X_pow]
    refine ⟨mul_mem ha.1 (pow_mem hy i), mul_mem (mul_mem ha.1.1 (natCast_mem _ i)) (pow_mem hy.1 _), ?_⟩
    rw [section_mass_defect_mul ha.1 (pow_mem hy i), ha.2, mul_zero, add_zero]
    cases i with
    | zero => simp [vectorJet_defect_one_eq_zero_index, val_zero2]
    | succ m =>
      rw [section_mass_defect_pow_succ hy m, mem_and_val_mul z (mul_mem ha.1.1 (natCast_mem _ _)) (pow_mem hy.1 _),
        mem_and_val_mul z ha.1.1 (natCast_mem _ _), val_natCast2, val_pow2 z hy.1, Nat.add_sub_cancel]
      push_cast
      ring

end DerivationIterate

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K]

def evalAtPoint2 (t y : K) : k[X][X] →+* K := eval₂RingHom (aeval t).toRingHom y

theorem eval_params_vars_eq_eval_map2 (t y : K) (P : k[X][X]) : evalAtPoint2 t y P = (P.map (aeval t).toRingHom).eval y := by
  rw [eval_map]
  rfl

theorem eval_model_derivative_ne_zero [CharZero k] {G : k[X][X]} {t y : K} (hM : ArithmeticResults.Curves2.importedIsModel G t y) :
    evalAtPoint2 t y (derivative G) ≠ 0 := by
  have key : ∀ P : k[X][X], aeval y (P.map (aeval (AdjoinSimple.gen k t)).toRingHom) = evalAtPoint2 t y P := by
    intro P
    rw [aeval_def, eval₂_map]
    exact congrArg (fun f => P.eval₂ f y) (RingHom.ext fun p => SingularFibreBound.algebraMap_aeval_gen t p)
  have h := (SingularFibreBound.model_separable hM).aeval_derivative_ne_zero (x := y) (by rw [key]; exact hM.root)
  rwa [derivative_map, key] at h

def quotientBound (t y : K) : IntermediateField k K where
  carrier := {g | ∃ P Q : k[X][X], evalAtPoint2 t y Q ≠ 0 ∧ g = evalAtPoint2 t y P / evalAtPoint2 t y Q}
  mul_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    exact ⟨P * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', by rw [map_mul, map_mul, div_mul_div_comm]⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨P, Q, hQ, rfl⟩ ⟨P', Q', hQ', rfl⟩
    refine ⟨P * Q' + Q * P', Q * Q', by rw [map_mul]; exact mul_ne_zero hQ hQ', ?_⟩
    rw [div_add_div _ _ hQ hQ', map_add, map_mul, map_mul, map_mul]
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' c := ⟨C (C c), 1, by simp, by simp [evalAtPoint2]⟩
  inv_mem' := by
    rintro _ ⟨P, Q, hQ, rfl⟩
    by_cases hP : evalAtPoint2 t y P = 0
    · exact ⟨0, 1, by simp, by simp [hP]⟩
    · exact ⟨Q, P, hP, inv_div _ _⟩

theorem exists_eq_div3 {G : k[X][X]} {t y : K} (hM : ArithmeticResults.Curves2.importedIsModel G t y) (g : K) :
    ∃ P Q : k[X][X], evalAtPoint2 t y Q ≠ 0 ∧ g = evalAtPoint2 t y P / evalAtPoint2 t y Q := by
  have hle : k⟮t, y⟯ ≤ quotientBound t y := by
    rw [adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ⟨C X, 1, by simp, by simp [evalAtPoint2]⟩
    · exact ⟨X, 1, by simp, by simp [evalAtPoint2]⟩
  have hg : g ∈ k⟮t, y⟯ := by
    rw [hM.adjoin_eq]
    trivial
  exact hle hg

open Classical in
def bivariateCoeffs (P : k[X][X]) : Finset k := P.support.biUnion fun i => (P.coeff i).coeffs

open Classical in
theorem coeff_mem_bivariate_coeffs (P : k[X][X]) (i j : ℕ) (h : (P.coeff i).coeff j ≠ 0) :
    (P.coeff i).coeff j ∈ bivariateCoeffs P := by
  refine Finset.mem_biUnion.mpr ⟨i, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

end Model

end CurveSpecializationDerivation

open CurveSpecializationDerivation in
theorem curve_specialization_derivation_spec : CurveSpecializationDerivation := by
  intro hP k K _ _ _ _ G t y D hM Γ
  classical
  choose P Q hQ hPQ using exists_eq_div3 hM
  obtain ⟨Γ', hGammaDef⟩ : ∃ Γ' : Finset K, Γ' = ({t, y, D y, (evalAtPoint2 t y (derivative G))⁻¹} : Finset K) ∪ Γ ∪
      Γ.image (fun g => (evalAtPoint2 t y (Q g))⁻¹) ∪ Γ.image (fun g => D (evalAtPoint2 t y (Q g))⁻¹) := ⟨_, rfl⟩
  obtain ⟨blockCoords, hBlockDef⟩ : ∃ blockCoords : Finset k, blockCoords = bivariateCoeffs G ∪ Γ.biUnion (fun g => bivariateCoeffs (P g) ∪ bivariateCoeffs (Q g)) :=
    ⟨_, rfl⟩
  obtain ⟨Γ₀, B, hsub, hB, hBc, hBProp⟩ := hP k K G t y hM Γ' blockCoords
  refine ⟨Γ₀, B, hB, hBc, fun F _ z₀ hz₀ t' y' hG hBt => ?_⟩
  obtain ⟨z, hz, hZProp, ht, hy⟩ := hBProp F z₀ hz₀ t' y' hG hBt
  have hA : ∀ x ∈ Γ', x ∈ z.A := hz.1
  have hGenMem : ∀ x ∈ ({t, y, D y, (evalAtPoint2 t y (derivative G))⁻¹} : Finset K), x ∈ z.A := fun x hx =>
    hA x (by rw [hGammaDef]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ hx)))
  have hGammaMem : ∀ g ∈ Γ, g ∈ z.A := fun g hg =>
    hA g (by rw [hGammaDef]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hg)))
  refine ⟨z, ⟨hGammaMem, hz.2⟩, hZProp, ht, hy, fun D' hDFlat hD' g hg => ?_⟩
  have hconst : ∀ c ∈ blockCoords, algebraMap k K c ∈ flat D D' z (D' t') := by
    intro c hc
    obtain ⟨hcMem, hcSpec⟩ := hZProp c (hz₀.1 c (hsub hc))
    refine ⟨⟨hcMem, by rw [Derivation.map_algebraMap]; exact zero_mem _⟩, ?_⟩
    simp only [sectionMassDefect, Derivation.map_algebraMap, val_zero2, zero_mul, sub_zero, hcSpec, hD']
  have hcoeff : ∀ R : k[X][X], bivariateCoeffs R ⊆ blockCoords → ∀ i j,
      algebraMap k K ((R.coeff i).coeff j) ∈ flat D D' z (D' t') := by
    intro R hR i j
    by_cases h0 : (R.coeff i).coeff j = 0
    · rw [h0, map_zero]
      exact zero_mem _
    · exact hconst _ (hR (coeff_mem_bivariate_coeffs R i j h0))
  have htf : t ∈ flat D D' z (D' t') := by
    refine ⟨⟨hGenMem t (by simp), by rw [hDFlat]; exact one_mem _⟩, ?_⟩
    simp only [sectionMassDefect, hDFlat, val_one2, one_mul, ht, sub_self]
  have hcf : ∀ R : k[X][X], bivariateCoeffs R ⊆ blockCoords → ∀ i, aeval t (R.coeff i) ∈ flat D D' z (D' t') := by
    intro R hR i
    rw [aeval_def, ← eval_map]
    exact eval_mem2 htf _ fun j => by rw [coeff_map]; exact hcoeff R hR i j
  have hGCoeffSub : bivariateCoeffs G ⊆ blockCoords := by
    rw [hBlockDef]
    exact Finset.subset_union_left
  have hyw : y ∈ diffRegularSubsemiring D z := ⟨hGenMem y (by simp), hGenMem (D y) (by simp)⟩
  obtain ⟨-, hGFlat, hGEval⟩ := defect_eval_of_flat_coeffs hyw (G.map (aeval t).toRingHom)
    (fun i => by rw [coeff_map]; exact hcf G hGCoeffSub i)
  rw [derivative_map, ← eval_params_vars_eq_eval_map2] at hGFlat hGEval
  rw [← eval_params_vars_eq_eval_map2, show evalAtPoint2 t y G = 0 from hM.root, vectorJet_defect_zero_le] at hGEval
  have hFlatApply := val_ne_zero10 z hGFlat (hGenMem _ (by simp)) (eval_model_derivative_ne_zero hM)
  have hyf : y ∈ flat D D' z (D' t') := ⟨hyw, (mul_eq_zero.mp hGEval.symm).resolve_left hFlatApply⟩
  have hEvalFlat : ∀ R : k[X][X], bivariateCoeffs R ⊆ blockCoords → evalAtPoint2 t y R ∈ flat D D' z (D' t') := by
    intro R hR
    rw [eval_params_vars_eq_eval_map2]
    exact eval_mem2 hyf _ fun i => by rw [coeff_map]; exact hcf R hR i
  have hPc : bivariateCoeffs (P g) ⊆ blockCoords := fun c hc => by
    rw [hBlockDef]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_left _ hc⟩)
  have hQCoeffSub : bivariateCoeffs (Q g) ⊆ blockCoords := fun c hc => by
    rw [hBlockDef]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, hg, Finset.mem_union_right _ hc⟩)
  have hQf := hEvalFlat _ hQCoeffSub
  have hinv : (evalAtPoint2 t y (Q g))⁻¹ ∈ diffRegularSubsemiring D z := by
    refine ⟨hA _ ?_, hA _ ?_⟩ <;> rw [hGammaDef]
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg)
  have hFlatEq := section_mass_defect_mul (D' := D') (s := D' t') hQf.1 hinv
  rw [mul_inv_cancel₀ (hQ g), vectorJet_defect_one_eq_zero_index, hQf.2, mul_zero, add_zero] at hFlatEq
  have hFlatAux : (evalAtPoint2 t y (Q g))⁻¹ ∈ flat D D' z (D' t') :=
    ⟨hinv, (mul_eq_zero.mp hFlatEq.symm).resolve_left (val_ne_zero10 z hQf.1.1 hinv.1 (hQ g))⟩
  have hgf : g ∈ flat D D' z (D' t') := by
    rw [hPQ g, div_eq_mul_inv]
    exact mul_mem (hEvalFlat _ hPc) hFlatAux
  exact sub_eq_zero.mp hgf.2

end ArithmeticCore.HankelDeterminantsAndCurves
