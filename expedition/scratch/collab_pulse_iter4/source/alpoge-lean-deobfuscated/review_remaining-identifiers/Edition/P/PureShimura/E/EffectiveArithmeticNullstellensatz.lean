/- Reading edition
Defines an arithmetic Nullstellensatz with a denominator bound 2^(Y^c). Polynomials
without common complex zeros force N = 0 at common zeros in any field. Proves it for every
n by induction on variables.
-/

import P.PureShimura.S.SmallPrimeLevelGaloisStructures
import P.Siegel.T.TranscendenceInputAssembly

set_option autoImplicit false
noncomputable section
namespace PureShimura2.H.EffectiveNullstellensatz4
open Polynomial Siegel2.FrobeniusProjectiveFiltration

theorem exists_bounded_coeffs_det_ne_zero {κ : Type} [Fintype κ] {w : κ → ℕ} (hw : Function.Injective w) {Y : ℕ} (hY : ∀ i, w i ≤ Y) (s : Finset (κ → ℂ))
    (hs : s.card ≤ Y) : ∃ a : Fin (Y * Y + 1), ∀ v ∈ s, ∑ i, ((a : ℕ) : ℂ) ^ w i * v i = 0 → v = 0 := by
  classical
  by_contra! h
  let q := fun v : κ → ℂ => ∑ i, monomial (w i) (v i)
  have h1 : ∀ v i, (q v).coeff (w i) = v i := fun v i => by simp [q, coeff_monomial, hw.eq_iff]
  have h2 : (∏ v ∈ s.erase 0, q v).natDegree ≤ Y * Y := (natDegree_prod_le _ _).trans ((Finset.sum_le_card_nsmul _ _ Y fun v _ =>
    natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (hY i)).trans
      (Nat.mul_le_mul_right Y (Finset.card_erase_le.trans hs)))
  have h3 : ∏ v ∈ s.erase 0, q v = 0 := eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (f := fun a : Fin (Y * Y + 1) => ((a : ℕ) : ℂ))
    (Nat.cast_injective.comp Fin.val_injective) (fun a => by
      obtain ⟨v, v1, v2, v3⟩ := h a
      rw [eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨v3, v1⟩) (by simpa [q, eval_finset_sum, mul_comm] using v2)) (by simpa using Nat.lt_succ_of_le h2)
  obtain ⟨v, v1, v2⟩ := Finset.prod_eq_zero_iff.1 h3
  exact (Finset.mem_erase.1 v1).1 (funext fun i => (h1 v i).symm.trans (by rw [v2, coeff_zero]; rfl))
theorem add_two_le_two_pow2 {Y : ℕ} (h : 2 ≤ Y) : (Y : ℝ) + 2 ≤ 2 ^ Y := by
  induction Y, h using Nat.le_induction with
  | base => norm_num
  | succ n _ ih => rw [pow_succ]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
theorem pow_le_two_pow_bounds {Y m j : ℕ} (h : 2 ≤ Y) (a : Fin (Y * Y + 1)) (hj : j ≤ Y) (hm : m ≤ Y) :
    ((a : ℕ) : ℝ) ^ j ≤ (2 ^ Y) ^ (2 * Y) ∧ (m : ℝ) * ((2 ^ Y) ^ (2 * Y) * 2 ^ Y) ≤ (2 ^ Y) ^ (2 * Y + 2) := by
  have h1 := add_two_le_two_pow2 h
  have h2 : ((a : ℕ) : ℝ) ≤ Y * Y := by exact_mod_cast Nat.le_of_lt_succ a.2
  have h3 : (m : ℝ) ≤ Y := by exact_mod_cast hm
  have h4 : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  generalize (2 : ℝ) ^ Y = u at h1
  refine ⟨(pow_le_pow_left₀ (by positivity) (show _ ≤ u ^ 2 by nlinarith) j).trans ?_, ?_⟩
  · rw [← pow_mul]
    exact pow_le_pow_right₀ (by linarith) (by omega)
  · rw [pow_succ' u (2 * Y + 1), pow_succ]
    exact mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (pow_nonneg (by linarith) _) (by linarith))
theorem multiset_prod_le_pow_card2 {s : Multiset ℝ} {V : ℝ} {Y : ℕ} (h : ∀ x ∈ s, 0 ≤ x ∧ x ≤ V) (hs : s.card ≤ Y) (hV : 1 ≤ V) : s.prod ≤ V ^ Y := by
  refine le_trans ?_ (pow_le_pow_right₀ hV hs)
  simpa using Multiset.prod_map_le_prod_map₀ (s := s) id (fun _ => V) (fun x hx => (h x hx).1) fun x hx => (h x hx).2
def NullstellensatzDenominatorBound (n c : ℕ) : Prop := ∀ (κ : Type) [Fintype κ] (P : κ → MvPolynomial (Fin n) ℤ) (Y : ℕ), 2 ≤ Y → Fintype.card κ ≤ Y →
  (∀ i, HasPermutationExpansion (P i) Y (2 ^ Y)) → (∀ t : Fin n → ℂ, ∃ i, MvPolynomial.aeval t (P i) ≠ 0) → ∃ N : ℕ, 0 < N ∧ N ≤ 2 ^ Y ^ c ∧
    ∀ (F : Type) [Field F] (t : Fin n → F), (∀ i, MvPolynomial.aeval t (P i) = 0) → (N : F) = 0
theorem base_proof : NullstellensatzDenominatorBound 0 1 := fun κ _ P Y _ _ h1 h2 => by
  obtain ⟨i, hi⟩ := h2 0
  obtain ⟨m, hm⟩ := MvPolynomial.C_surjective (Fin 0) (P i)
  have := h1 i 0 1 le_rfl (by simp)
  rw [← hm] at hi this
  refine ⟨m.natAbs, Int.natAbs_pos.2 (by simpa using hi), ?_, fun F _ t h => ?_⟩
  · rw [pow_one, ← Nat.cast_le (α := ℝ), Nat.cast_natAbs]
    simpa using this
  · have := h i
    rw [← hm] at this
    rw [Nat.cast_natAbs]
    rcases abs_choice m with e | e <;> simpa [e] using this
theorem nullstellensatzDenominatorBound_succ {n c : ℕ} (ih : NullstellensatzDenominatorBound n c) : NullstellensatzDenominatorBound (n + 1) (7 * c + 2) := fun κ _ P Y hY hκ h1 h2 => by
  classical
  obtain ⟨i₀, hi⟩ := h2 0
  obtain ⟨e, N, hESpec, e1, hPolynomialSpec, hShiftAux, hShiftCoeffBound⟩ := everyAtom.shear_to_monic_leading_term _ (P i₀) fun h => hi (by rw [h, map_zero])
  have dg : ∀ {G : MvPolynomial (Fin (n + 1)) ℤ} {B}, HasPermutationExpansion G Y B → G.totalDegree ≤ Y := fun h => (PolynomialCoefficientEstimates.weight_polynomial_matrix_bound _ _ _ _ h).1
  have u1 := add_two_le_two_pow2 hY
  have hYNonneg : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have hWidthBound : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let G := fun a : Fin (Y * Y + 1) => ∑ i, MvPolynomial.C ((a : ℕ) ^ w i : ℤ) * P i
  have hGExpansion : ∀ a, HasPermutationExpansion (G a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (HasPermutationExpansion.sum2 _ fun i _ => ((HasPermutationExpansion.C _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (pow_le_two_pow_bounds hY a (hWidthBound i) hκ).1) (by positivity))).mono le_rfl (pow_le_two_pow_bounds hY a le_rfl hκ).2
  let sh : MvPolynomial (Fin (n + 1)) ℤ →ₐ[ℤ] (MvPolynomial (Fin (n + 1)) ℤ)[X] :=
    MvPolynomial.aeval fun i => C (.X i) + C (.C (e i : ℤ)) * X
  have s1 : ∀ (F : Type) [Field F] (x : Fin (n + 1) → F) (r : F) g, ((sh g).map (intPolyEval x)).eval r =
      MvPolynomial.aeval (fun i => x i + e i * r) g := fun F _ x r => DFunLike.congr_fun (MvPolynomial.ringHom_ext
    (f := ((evalRingHom r).comp (mapRingHom (intPolyEval x))).comp sh.toRingHom) (g := intPolyEval fun i => x i + e i * r) (by simp) (by simp [sh, intPolyEval]))
  have s2 : ∀ x : Fin (n + 1) → ℂ, ∀ g, ((sh g).map (intPolyEval x)).natDegree ≤ g.totalDegree := fun x g => by
    have : (sh g).map (intPolyEval x) = MvPolynomial.aeval (fun i => C (e i : ℂ) * X + C (x i)) (g.map (Int.castRingHom ℂ)) :=
      Polynomial.funext fun r => by
        rw [s1, ← coe_aeval_eq_eval, MvPolynomial.comp_aeval_apply, ← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
        simp [add_comm]
    rw [this]
    exact (MvPolynomial.aeval_natDegree_le _ (Finset.sup_mono (MvPolynomial.support_map_subset _ g)) _
      fun i => natDegree_linear_le).trans_eq (mul_one _)
  let R := fun a => MvPolynomial.aeval (R := ℤ) (Fin.cons 0 MvPolynomial.X : Fin (n + 1) → MvPolynomial (Fin n) ℤ)
    (resultant (sh (P i₀)) (sh (G a)) (P i₀).totalDegree Y)
  have hEvalR : ∀ (F : Type) [Field F] (x : Fin n → F) a, MvPolynomial.aeval x (R a) =
      intPolyEval (Fin.cons 0 x) (resultant (sh (P i₀)) (sh (G a)) (P i₀).totalDegree Y) := fun F _ x a => by
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun y => MvPolynomial.aeval y _) (funext (Fin.cases (by simp) fun i => by simp))
  have f1 : ∀ x : Fin (n + 1) → ℂ, ((sh (P i₀)).map (intPolyEval x)).coeff (P i₀).totalDegree = N := fun x => by
    rw [coeff_map, hShiftAux]; simp [intPolyEval]
  have f2 : ∀ x : Fin (n + 1) → ℂ, ((sh (P i₀)).map (intPolyEval x)).natDegree = (P i₀).totalDegree := fun x =>
    natDegree_eq_of_le_of_coeff_ne_zero (s2 x _) (by rw [f1]; exact_mod_cast hESpec)
  have hRootsCardLe : ∀ x : Fin (n + 1) → ℂ, ((sh (P i₀)).map (intPolyEval x)).roots.card ≤ Y := fun x =>
    (card_roots' _).trans ((f2 x).trans_le (dg (h1 i₀)))
  have hEvalRRoots : ∀ (x : Fin n → ℂ) a, MvPolynomial.aeval x (R a) = N ^ Y * (((sh (P i₀)).map (intPolyEval (Fin.cons 0 x))).roots.map
      fun r => MvPolynomial.aeval (fun i => (Fin.cons 0 x : Fin (n + 1) → ℂ) i + e i * r) (G a)).prod := fun x a => by
    rw [hEvalR, ← resultant_map_map, ← f2 (Fin.cons 0 x), resultant_eq_prod_eval _ _ _ ((s2 _ _).trans (dg (hGExpansion a)))
      (IsAlgClosed.splits _), leadingCoeff, f2, f1]
    simp only [← s1]
  have hShiftCoeffExpansion : ∀ k, HasPermutationExpansion ((sh (P i₀)).coeff k) Y ((2 ^ Y) ^ (Y + 1)) := fun k => (hShiftCoeffBound _ _ (h1 i₀) k).mono le_rfl (by
    rw [pow_succ]; gcongr)
  have hRExpansion : ∀ a, HasPermutationExpansion (R a) (Y ^ 7) (2 ^ Y ^ 7) := fun a x ρ r1 r2 => by
    have x1 : ∀ i, ‖(Fin.cons 0 x : Fin (n + 1) → ℂ) i‖ ≤ ρ := Fin.cases (by simpa using zero_le_one.trans r1) r2
    have n1 : ‖(N : ℂ)‖ ≤ (2 ^ Y) ^ (Y + 1) := by
      have := hShiftCoeffExpansion (P i₀).totalDegree 0 1 le_rfl (by simp)
      rw [hShiftAux] at this
      simpa using this
    have neg_one_zpow_mul_self3 : 1 ≤ ‖(N : ℂ)‖ := by rw [Complex.norm_intCast]; exact_mod_cast Int.one_le_abs hESpec
    have hRhoLePow : ρ ≤ ρ ^ Y := le_self_pow₀ r1 (by omega)
    have hOneLePow : ∀ j, (1 : ℝ) ≤ (2 ^ Y) ^ j := fun j => one_le_pow₀ (by linarith)
    have v1 : (1 : ℝ) ≤ (2 ^ Y) ^ (Y + 3) * ρ ^ Y := one_le_mul_of_one_le_of_one_le (hOneLePow _) (r1.trans hRhoLePow)
    rw [hEvalRRoots, norm_mul, norm_pow]
    generalize (Fin.cons 0 x : Fin (n + 1) → ℂ) = y at x1
    have hRootNormLe : ∀ r ∈ ((sh (P i₀)).map (intPolyEval y)).roots, ‖r‖ ≤ (2 ^ Y) ^ (Y + 2) * ρ ^ Y := fun r hr => by
      have e0 := (isRoot_of_mem_roots hr).eq_zero
      rw [eval_eq_sum_range, f2, Finset.sum_range_succ, f1] at e0
      refine (norm_root_le7 (c := fun k => ((sh (P i₀)).map (intPolyEval y)).coeff k / N) (n := (P i₀).totalDegree) (hOneLePow (Y + 1)) (r1.trans hRhoLePow) ?_
        fun k hk => ?_).trans ?_
      · have : (N : ℂ) ≠ 0 := by exact_mod_cast hESpec
        simp only [div_mul_eq_mul_div, ← Finset.sum_div]
        rw [div_add' _ _ _ this, mul_comm, e0, zero_div]
      · rw [norm_div, coeff_map]
        exact (div_le_self (norm_nonneg _) neg_one_zpow_mul_self3).trans ((hShiftCoeffExpansion k y ρ r1 x1).trans
          (mul_le_mul_of_nonneg_left (le_self_pow₀ (r1.trans hRhoLePow) (by omega)) (by positivity)))
      · have : ((P i₀).totalDegree : ℝ) ≤ Y := by exact_mod_cast dg (h1 i₀)
        rw [pow_succ' _ (Y + 1)]
        gcongr
        linarith
    have pt : ∀ r ∈ ((sh (P i₀)).map (intPolyEval y)).roots, ∀ i, ‖y i + e i * r‖ ≤ (2 ^ Y) ^ (Y + 3) * ρ ^ Y := fun r hr i => by
      have a1 : (e i : ℝ) ≤ Y + 1 := by exact_mod_cast (e1 i).2.trans (Nat.succ_le_succ (dg (h1 i₀)))
      have a2 := ((x1 i).trans hRhoLePow).trans (le_mul_of_one_le_left (by positivity) (hOneLePow (Y + 2)))
      have a3 := mul_le_mul a1 (hRootNormLe r hr) (norm_nonneg _) (by positivity)
      have hMulLe := mul_le_mul_of_nonneg_right u1 ((norm_nonneg _).trans a2)
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_natCast, pow_succ' _ (Y + 2), mul_assoc]
      linarith
    refine bound_mono8 (B := 2 ^ (Y * ((Y + 1) * Y + (2 * Y + 2) * Y + (Y + 3) * Y * Y))) (D := Y * Y * Y) (by positivity)
      ((mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) n1 Y) (((show ‖_‖ = _ from map_multiset_prod (normHom (α := ℂ)) _).le.trans
        (multiset_prod_le_pow_card2 (V := (2 ^ Y) ^ (2 * Y + 2) * ((2 ^ Y) ^ (Y + 3) * ρ ^ Y) ^ Y) (Y := Y) ?_
          (by simpa using hRootsCardLe y) (one_le_mul_of_one_le_of_one_le (hOneLePow _) (one_le_pow₀ v1)))))
        (norm_nonneg _) (by positivity)).trans_eq (by ring)) r1 ?_ (pow_le_pow_right₀ one_le_two ?_)
    · simp only [Multiset.forall_mem_map_iff, normHom_apply]
      exact fun r hr => ⟨norm_nonneg _, hGExpansion a _ _ v1 (pt r hr)⟩
    · exact (pow_three' Y).ge.trans (Nat.pow_le_pow_right (by omega) (by norm_num))
    · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
      ring_nf
      omega
  obtain ⟨N', n1, neg_one_zpow_mul_self3, hBound42⟩ := ih _ R (Y ^ 7) (hY.trans (Nat.le_self_pow (by norm_num) Y)) (by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    rw [Fintype.card_fin]
    ring_nf
    omega) hRExpansion fun x => by
      obtain ⟨a, ha⟩ := exists_bounded_coeffs_det_ne_zero (Fin.val_injective.comp (Fintype.equivFin κ).injective) hWidthBound
        (((sh (P i₀)).map (intPolyEval (Fin.cons 0 x))).roots.toFinset.image fun r j =>
          MvPolynomial.aeval (fun i => (Fin.cons 0 x : Fin (n + 1) → ℂ) i + e i * r) (P j))
        (Finset.card_image_le.trans ((Multiset.toFinset_card_le _).trans (hRootsCardLe _)))
      refine ⟨a, ?_⟩
      rw [hEvalRRoots]
      refine mul_ne_zero (pow_ne_zero _ (by exact_mod_cast hESpec)) (Multiset.prod_ne_zero fun h => ?_)
      obtain ⟨r, hr, h⟩ := Multiset.mem_map.1 h
      obtain ⟨j, hj⟩ := h2 fun i => (Fin.cons 0 x : Fin (n + 1) → ℂ) i + e i * r
      exact hj (congrFun (ha _ (Finset.mem_image_of_mem _ (Multiset.mem_toFinset.2 hr)) (by simpa [G] using h)) j)
  refine ⟨e 0 * N', Nat.mul_pos (e1 0).1 n1, ?_, fun F _ t ht => ?_⟩
  · have a1 : e 0 ≤ 2 ^ Y := (e1 0).2.trans ((Nat.succ_le_succ (dg (h1 i₀))).trans Nat.lt_two_pow_self)
    refine (Nat.mul_le_mul a1 neg_one_zpow_mul_self3).trans ((pow_add _ _ _).ge.trans (Nat.pow_le_pow_right two_pos ?_))
    have := Nat.one_le_pow (7 * c) Y (by omega)
    rw [← pow_mul, pow_add]
    nlinarith [Nat.mul_le_mul this hY, Nat.mul_le_mul (Nat.mul_le_mul this hY) hY]
  · rw [Nat.cast_mul, mul_eq_zero, or_iff_not_imp_left]
    refine fun e0 => hBound42 F (fun i => t i.succ - e i.succ * (t 0 / e 0)) fun a => ?_
    have hShiftGDegreeLe : (sh (G a)).natDegree ≤ Y := natDegree_le_iff_coeff_eq_zero.2 fun k hk =>
      MvPolynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective (MvPolynomial.funext fun x => by
        have := coeff_eq_zero_of_natDegree_lt (((s2 x _).trans (dg (hGExpansion a))).trans_lt hk)
        rw [coeff_map] at this
        rw [map_zero, map_zero, MvPolynomial.eval_map, ← this]
        rfl)
    obtain ⟨p, q, -, -, h⟩ := exists_mul_add_mul_eq_C_resultant (sh (P i₀)) (sh (G a)) hPolynomialSpec.le hShiftGDegreeLe (Or.inr (by omega))
    have := congrArg (fun f => (f.map (intPolyEval (Fin.cons 0 fun i => t i.succ - e i.succ * (t 0 / e 0)))).eval (t 0 / e 0)) h
    have e2 : (fun i => (Fin.cons 0 fun i => t i.succ - e i.succ * (t 0 / e 0) : Fin (n + 1) → F) i + e i * (t 0 / e 0)) = t :=
      funext (Fin.cases (by simp [mul_div_cancel₀ _ e0]) fun i => by simp)
    simp only [Polynomial.map_add, Polynomial.map_mul, eval_add, eval_mul, s1, e2, map_C, eval_C] at this
    rw [hEvalR, ← this]
    simp [G, ht]
theorem exists_nullstellensatz_constant (n : ℕ) : ∃ c, NullstellensatzDenominatorBound n c := Nat.rec ⟨1, base_proof⟩ (fun _ ⟨_, h⟩ => ⟨_, nullstellensatzDenominatorBound_succ h⟩) n

theorem bound_of_combined_polynomial_families : PolynomialGrowthBound2 := fun n => (exists_nullstellensatz_constant n).elim fun c h => ⟨5 * c, fun L _ _ _ T κ _ x Y hT hY hκ h1 h2 h3 => by
  classical
  haveI : Algebra.IsAlgebraic (baseKernel T) L := hT.isAlgebraic_field
  let E := IntermediateField.adjoin (baseKernel T) (Set.range x)
  haveI : FiniteDimensional (baseKernel T) E := IntermediateField.finiteDimensional_adjoin fun _ _ => Algebra.IsIntegral.isIntegral _
  have hxMem : ∀ i, x i ∈ E := fun i => IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let w := fun i => (Fintype.equivFin κ i : ℕ)
  have hWidthBound : ∀ i, w i ≤ Y := fun i => (Fintype.equivFin κ i).2.le.trans hκ
  let y := fun a : Fin (Y * Y + 1) => ∑ i, (((a : ℕ) ^ w i : ℕ) : L) * x i
  have hYBound : ∀ a, diagonalEqualizer T (y a) Y ((2 ^ Y) ^ (2 * Y + 2)) := fun a => (diagonalEqualizer.sum2 _ fun i _ => ((diagonalEqualizer.natCast _).mul (h1 i)).mono (zero_add _).le
    (mul_le_mul_of_nonneg_right (by simpa using (pow_le_two_pow_bounds hY a (hWidthBound i) hκ).1) (by positivity))).mono le_rfl (pow_le_two_pow_bounds hY a le_rfl hκ).2
  have y2 : ∀ a, indexWeight T (y a) ≤ Y := fun a => by
    haveI : Module.Free (baseKernel T) E := Module.Free.of_divisionRing _ _
    have : y a ∈ E := sum_mem fun i _ => mul_mem (natCast_mem _ _) (hxMem i)
    exact ((congrArg natDegree (IntermediateField.minpoly_eq (⟨y a, this⟩ : E))).ge.trans (minpoly.natDegree_le _)).trans h2
  have hValLinear : ∀ (F : Type) [Field F] (A : Subring L) (φ : A →+* F) (v : κ → L), (∀ i, v i ∈ A) → ∀ a : ℕ,
      val φ (∑ i, ((a ^ w i : ℕ) : L) * v i) = ∑ i, (a : F) ^ w i * val φ (v i) := fun F _ A φ v hVal a => by
    rw [val_sum12 φ _ fun i _ => mul_mem (natCast_mem _ _) (hVal i)]
    exact Finset.sum_congr rfl fun i _ => by rw [val_mul52 φ (natCast_mem _ _) (hVal i), val_natCast2, Nat.cast_pow]
  choose p p1 p2 hStep16 hCoeffBound34 using fun a => everyAtom.monic_relation_bound _ L T hT (y a) (hYBound a).1
  have c1 : Y * Y + 1 ≤ Y ^ 5 ∧ (Y * (2 * Y + 2) + 1) * Y ≤ Y ^ 5 := by
    obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le' hY
    ring_nf
    omega
  have c2 : ∀ a, HasPermutationExpansion ((p a).coeff 0) (Y ^ 5) (2 ^ Y ^ 5) := fun a => (hCoeffBound34 a _ _ (one_le_pow₀ (one_le_pow₀ one_le_two)) (hYBound a) 0).mono
    ((Nat.mul_le_mul_right Y (y2 a)).trans (Nat.le_of_succ_le c1.1)) (by
      rw [← pow_mul, ← pow_succ', ← pow_mul]
      exact pow_le_pow_right₀ one_le_two ((Nat.mul_le_mul_left _ (y2 a)).trans c1.2))
  have hCoeffNonzero : ∀ t : Fin n → ℂ, ∃ a, MvPolynomial.aeval t ((p a).coeff 0) ≠ 0 := fun t => by
    obtain ⟨φ, hφ⟩ := (BoxAuxIndex.projective_height_properties _ L T hT ℂ).1 t
    obtain ⟨a, ha⟩ := exists_bounded_coeffs_det_ne_zero (Fin.val_injective.comp (Fintype.equivFin κ).injective) hWidthBound
      (Finset.univ.image fun (ι : E →ₐ[baseKernel T] L) i => val φ (ι ⟨x i, hxMem i⟩))
      (Finset.card_image_le.trans ((AlgHom.card (baseKernel T) E L).trans_le h2))
    refine ⟨a, fun e => ?_⟩
    obtain ⟨r, -, r1, r2⟩ := (BoxAuxIndex.projective_height_properties _ L T hT ℂ).2 φ ((p a).map (intPolyEval T)) 0 ((p1 a).map _)
      (fun k => by rw [coeff_map]; exact aeval_mem _ (var_mem_rational_hull T) _) (by
        rw [Finset.sum_range_succ', coeff_map, show val φ (intPolyEval T _) = _ from val_aeval6 φ (var_mem_rational_hull T) _, funext hφ, e]
        simp)
    obtain ⟨s, -, s1, s2⟩ := minpoly_map_eq_prod_conjugates (K := baseKernel T) (y a)
    rw [hStep16, s1] at r1
    obtain ⟨g, rfl⟩ := s2 r (roots_multiset_prod_X_sub_C s ▸ (mem_roots (monic_multiset_prod_of_monic _ _
      fun _ _ => monic_X_sub_C _).ne_zero).2 r1)
    have g1 := fun b (hb : b ∈ integralClosureSubring T) => rational_hull_map (g : L →+* L) (alg_equiv_fixes_var g) hb
    obtain ⟨i, hi⟩ := h3 (φ.comp ((g : L →+* L).restrict _ _ g1))
    refine hi (((val_of_cleared_denominator _ (h1 i).mem_adjoin).trans (val_of_cleared_denominator φ (g1 _ (h1 i).mem_adjoin)).symm).trans
      (congrFun (ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ (g.toAlgHom.comp E.val))) ?_) i))
    simp only [y, map_sum, map_mul, map_natCast] at r2
    exact (hValLinear ℂ _ φ _ (fun i => g1 _ (h1 i).mem_adjoin) a).symm.trans r2
  obtain ⟨N, n1, neg_one_zpow_mul_self3, hBound42⟩ := h _ _ (Y ^ 5) (hY.trans (Nat.le_self_pow (by norm_num) Y)) ((Fintype.card_fin _).trans_le c1.1) c2 hCoeffNonzero
  refine ⟨N, n1, pow_mul Y 5 c ▸ neg_one_zpow_mul_self3, fun 𝔪 hIdeal hx => ?_⟩
  let ψ := (algebraMap _ (FractionRing (integralHull T ⧸ 𝔪))).comp (Ideal.Quotient.mk 𝔪)
  have hPsiZeroIffMem : ∀ b, ψ b = 0 ↔ b ∈ 𝔪 := fun b => (map_eq_zero_iff _ (IsFractionRing.injective (integralHull T ⧸ 𝔪) _)).trans
    Ideal.Quotient.eq_zero_iff_mem
  refine (hPsiZeroIffMem _).1 ((map_natCast ψ N).trans (hBound42 _ (fun i => val ψ (T i)) fun a => ?_))
  have e1 : (p a).eval₂ (intPolyEval T) (y a) = 0 := by rw [← eval_map, hStep16, eval_map_algebraMap, minpoly.aeval]
  have e2 : ∀ k, intPolyEval T ((p a).coeff k) ∈ integralHull T := fun k => aeval_mem _ (var_mem_integral_hull T) _
  have hValPsiYZero : val ψ (y a) = 0 := (hValLinear _ _ ψ x (fun i => (h1 i).1) a).trans (Finset.sum_eq_zero fun i _ => by
    rw [val_of_cleared_denominator ψ (h1 i).1, (hPsiZeroIffMem _).2 (hx i _), mul_zero])
  have hValPsiEq := congrArg (val ψ) e1
  rw [eval₂_eq_sum_range, val_sum12 ψ _ fun k _ => mul_mem (e2 k) (pow_mem (hYBound a).1 k), Finset.sum_range_succ'] at hValPsiEq
  simp only [val_mul52 ψ (e2 _) (pow_mem (hYBound a).1 _), valuation_pow2 ψ (hYBound a).1, hValPsiYZero] at hValPsiEq
  rw [← val_aeval6 ψ (var_mem_integral_hull T)]
  simpa using hValPsiEq⟩

end PureShimura2.H.EffectiveNullstellensatz4
