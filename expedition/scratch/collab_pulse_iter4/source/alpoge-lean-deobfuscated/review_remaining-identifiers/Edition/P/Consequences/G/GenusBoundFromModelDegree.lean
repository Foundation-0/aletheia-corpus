/- Reading edition
Bounds the genus of a curve model with degree bound n by n(2n²+1), and combines this with
growth-function lift bounds to obtain the packaged genus and degree estimates.
-/

module
public import P.Consequences.C.CurvesProofDependencyStatements
import P.Arithmetic.G.GenusBoundFromModelDegree
import P.Arithmetic.S.SmoothPointGivesPlace
import P.Arithmetic.S.SingularFibreResultantBound
import P.Arithmetic.P.PlaneCorollaryAssembly

@[expose] public section

noncomputable section
namespace ArithmeticResults.Curves2
open Polynomial IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

open ArithmeticCore.HankelDeterminantsAndCurves ArithmeticCore.HankelDeterminantsAndCurves.GenusBoundByDegree in
private theorem genus_le_of_degree_bound {F K : Type} [Field F] [CharZero F] [Field K] [Algebra F K]
    {G : F[X][X]} {t y : K} {n : ℕ} (hC : IsCurveFunctionField F K) (hM : ArithmeticResults.Curves2.importedIsModel G t y)
    (hIndexWeightEq : DegreeLe2 G n) : genus2 F K ≤ n * (2 * n ^ 2 + 1) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have ht : Transcendental F t := hM.transcendental
  have : FiniteDimensional F⟮t⟯ K := finiteDimensional_of_model2 hM
  have : Algebra.IsSeparable F⟮t⟯ K := Algebra.IsSeparable.of_integral _ _
  have hK : IsOneVarFunctionField F K := isFunctionField_of_model hC hM
  have hTNe : t ≠ 0 := fun h ↦ ht (h ▸ isAlgebraic_zero)
  have hAevalInjective := transcendental_iff_injective.1 ht
  have hGNe : G ≠ 0 := ne_zero_of_natDegree_gt hM.natDegree_pos
  have hLeadNe13 : G.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 hGNe
  have hmem : ∀ p : F[X], aeval t p ∈ F⟮t⟯ := fun p ↦
    IntermediateField.algebra_adjoin_le_adjoin F _
      (Polynomial.aeval_mem_adjoin_singleton F (x := t) (p := p))
  have hLeadingCoeffEvalNeZero : aeval t G.leadingCoeff ≠ 0 := fun h ↦ hLeadNe13 (hAevalInjective (h.trans (map_zero _).symm))
  set z := aeval t G.leadingCoeff * y with hz
  have hzint : IsIntegral (Algebra.adjoin F ({t} : Set K)) z := isIntegral_leadingCoeff_mul ht G hM.root
  have hgen : IntermediateField.adjoin F⟮t⟯ ({z} : Set K) = ⊤ :=
    adjoin_mul_eq_top (hmem _) hLeadingCoeffEvalNeZero (adjoin_model_gen_eq_top hM)
  set δ := aeval z (derivative (minpoly F⟮t⟯ z)) with hδ
  have hDeltaNeZero : δ ≠ 0 :=
    (Algebra.IsSeparable.isSeparable F⟮t⟯ z).aeval_derivative_ne_zero (minpoly.aeval F⟮t⟯ z)
  have hMinpolyDegreeEq : (minpoly F⟮t⟯ z).natDegree = G.natDegree := by
    rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral z), hgen,
      IntermediateField.finrank_top', hM.natDegree_eq]
  obtain ⟨lt, hLtSpec, hlt⟩ := exists_lp_coordinate_of_cells hK ht
  have hDeltaSqCoordIntegral : ∀ w ∈ ArithmeticResults.Curves2.regularDifferentials F K, δ ^ 2 * lt w ∈ finiteIntegralRing F K t :=
    fun w hw O hO htNotMem4 ↦ discriminant_sq_mul_regular_mem ht hzint hgen lt hLtSpec hw hO htNotMem4
  have hu : Transcendental F t⁻¹ := fun h ↦ ht (by simpa using h.inv)
  have heq : F⟮t⁻¹⟯ = F⟮t⟯ := le_antisymm
    (IntermediateField.adjoin_simple_le_iff.2
      (inv_mem (IntermediateField.mem_adjoin_simple_self F t)))
    (IntermediateField.adjoin_simple_le_iff.2
      (by simpa using inv_mem (IntermediateField.mem_adjoin_simple_self F t⁻¹)))
  have : FiniteDimensional F⟮t⁻¹⟯ K := by rw [heq]; infer_instance
  obtain ⟨invCoord, hInvCoordSpec, -⟩ := exists_lp_coordinate_of_cells hK hu
  have hInvCoordDt : invCoord (KaehlerDifferential.D F K t) = -t ^ 2 := by
    have h0 : (0 : Ω[K⁄F]) =
        t • KaehlerDifferential.D F K t⁻¹ + t⁻¹ • KaehlerDifferential.D F K t := by
      rw [← Derivation.leibniz, mul_inv_cancel₀ hTNe, Derivation.map_one_eq_zero]
    have h1 := congrArg invCoord h0
    rw [map_zero, map_add, map_smul, map_smul, hInvCoordSpec, smul_eq_mul, smul_eq_mul] at h1
    have h2 : t⁻¹ * invCoord (KaehlerDifferential.D F K t) = -t := by linear_combination -h1
    calc invCoord (KaehlerDifferential.D F K t)
        = t * (t⁻¹ * invCoord (KaehlerDifferential.D F K t)) := by field_simp
      _ = -t ^ 2 := by rw [h2]; ring
  have hlu : ∀ w, invCoord w = -t ^ 2 * lt w := by
    intro w
    conv_lhs => rw [hlt w]
    rw [map_smul, hInvCoordDt, smul_eq_mul, mul_comm]
  have hGenNeZero : IntermediateField.AdjoinSimple.gen F t ≠ 0 := fun h ↦
    hTNe (by simpa using congrArg ((↑) : F⟮t⟯ → K) h)
  set c : F⟮t⟯ := (IntermediateField.AdjoinSimple.gen F t ^ n)⁻¹ with hc
  have hCoeC : (c : K) = (t ^ n)⁻¹ := by simp [c]
  have hc0 : c ≠ 0 := inv_ne_zero (pow_ne_zero _ hGenNeZero)
  set θ := c • z with hθ
  have hThetaEq : θ = (t ^ n)⁻¹ * z := by rw [hθ, Algebra.smul_def, ← hCoeC]; rfl
  have hThetaIntegral : IsIntegral (Algebra.adjoin F ({t⁻¹} : Set K)) θ := by
    have h := isIntegral_leadingCoeff_mul hu (reflectCoeffs n G)
      (by rw [eval_reflectCoeffs hTNe hIndexWeightEq.2, hM.root, zero_div])
    rw [leadingCoeff_reflectCoeffs hGNe,
      aeval_reflect_inv (p := G.leadingCoeff) hTNe (hIndexWeightEq.2 G.natDegree)] at h
    rw [hThetaEq, hz]
    convert h using 1
    field_simp
  have hThetaGenerates : IntermediateField.adjoin F⟮t⟯ ({θ} : Set K) = ⊤ := by
    rw [hThetaEq]
    exact adjoin_mul_eq_top (inv_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F t) n))
      (inv_ne_zero (pow_ne_zero _ hTNe)) hgen
  set δ' := aeval θ (derivative (minpoly F⟮t⟯ θ)) with hDiffPos
  have hrel : δ = (t ^ n) ^ (G.natDegree - 1) * δ' := by
    have h1 : minpoly F⟮t⟯ θ = (minpoly F⟮t⟯ z).scaleRoots c :=
      IsIntegrallyClosed.minpoly_smul hc0 (Algebra.IsIntegral.isIntegral z)
    have h2 := derivative_scaleRoots_aeval (minpoly F⟮t⟯ z) c z
    rw [← h1, hMinpolyDegreeEq] at h2
    simp only [Algebra.smul_def, map_pow] at h2
    change (c : K) * δ' = (c : K) ^ G.natDegree * δ at h2
    rw [hCoeC] at h2
    obtain ⟨e, he⟩ : ∃ e, G.natDegree = e + 1 :=
      ⟨_, (Nat.succ_pred_eq_of_pos hM.natDegree_pos).symm⟩
    rw [he, pow_succ] at h2
    rw [he, Nat.add_sub_cancel]
    have hT : t ^ n ≠ 0 := pow_ne_zero _ hTNe
    have h3 : δ' = ((t ^ n)⁻¹) ^ e * δ := mul_left_cancel₀ (inv_ne_zero hT) (by rw [h2]; ring)
    rw [h3, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hT, one_pow, one_mul]
  set M := 2 * n ^ 2 with hM2
  have hinf : ∀ w ∈ ArithmeticResults.Curves2.regularDifferentials F K, δ ^ 2 * lt w * (t ^ M)⁻¹ ∈ infiniteIntegralRing F K t := by
    intro w hw O hO htNotMem4
    have hInvTMemO : t⁻¹ ∈ O := (O.mem_or_inv_mem t).resolve_left htNotMem4
    have h := discriminant_sq_mul_regular_mem_of_eq hu heq hThetaIntegral hThetaGenerates invCoord hInvCoordSpec hw hO hInvTMemO
    have hle : 2 * n * (G.natDegree - 1) ≤ M := by
      calc 2 * n * (G.natDegree - 1) ≤ 2 * n * n := Nat.mul_le_mul_left _ (by have := hIndexWeightEq.1; omega)
        _ = M := by rw [hM2]; ring
    obtain ⟨j, hj⟩ : ∃ j, 2 * n * (G.natDegree - 1) + j = M + 2 :=
      ⟨M + 2 - 2 * n * (G.natDegree - 1), by omega⟩
    have hPowFactorization : t ^ M * t ^ 2 = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j := by
      rw [← pow_add, ← hj, pow_add, ← pow_mul, ← pow_mul]
      congr 2
      ring
    have hinv : ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹ = t ^ 2 * (t ^ j)⁻¹ := by
      calc ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹
          = ((t ^ n) ^ (G.natDegree - 1)) ^ 2 * t ^ j * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by field_simp
        _ = t ^ M * t ^ 2 * (t ^ j)⁻¹ * (t ^ M)⁻¹ := by rw [hPowFactorization]
        _ = t ^ 2 * (t ^ j)⁻¹ := by field_simp
    have key : δ ^ 2 * lt w * (t ^ M)⁻¹ = δ' ^ 2 * invCoord w * -(t⁻¹ ^ j) := by
      rw [hlu, hrel, inv_pow]
      calc ((t ^ n) ^ (G.natDegree - 1) * δ') ^ 2 * lt w * (t ^ M)⁻¹
          = δ' ^ 2 * lt w * (((t ^ n) ^ (G.natDegree - 1)) ^ 2 * (t ^ M)⁻¹) := by ring
        _ = δ' ^ 2 * (-t ^ 2 * lt w) * -(t ^ j)⁻¹ := by rw [hinv]; ring
    rw [key]
    exact mul_mem h (neg_mem (pow_mem hInvTMemO j))
  obtain ⟨m₁, e, he1, hEBasis, hEIntegral⟩ := finite_integral_basis_exists F K hK t ht
  obtain ⟨m₂, f, hf1, hf2, hFIntegral⟩ := establish_integral_closure_at_infinity F K hK t ht
  have hm₁ : Module.finrank F⟮t⟯ K = m₁ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk he1 hEBasis.ge), Fintype.card_fin]
  have hm₂ : Module.finrank F⟮t⟯ K = m₂ := by
    rw [Module.finrank_eq_card_basis (Module.Basis.mk hf1 hf2.ge), Fintype.card_fin]
  obtain rfl : m₂ = m₁ := hm₂.symm.trans hm₁
  obtain ⟨ω, d, hOmegaSpec⟩ := transfer_rational_lattice_bases ratFunc_matrix_factorization F K hK t ht m₂ e f he1 hEBasis hEIntegral hf1 hf2 hFIntegral
  obtain ⟨ω', d', l₀, hnb⟩ := normalize_two_lattice_basis constants_of_mem_all_valuations F K hK t ht m₂ ω d hOmegaSpec
  let b : Module.Basis (Fin m₂) F⟮t⟯ K := Module.Basis.mk hnb.indep hnb.span.ge
  have hb : ∀ l, b l = ω' l := fun l ↦ Module.Basis.mk_apply _ _ _
  have hd' : ∀ l, 0 ≤ d' l := fun l ↦ by
    by_cases h : l = l₀
    · rw [h, hnb.zero]
    · exact (hnb.pos l h).le
  set g := IntermediateField.AdjoinSimple.gen F t with hg
  have hCoeGen : (g : K) = t := IntermediateField.AdjoinSimple.coe_gen F t
  have hcoe : ∀ q : F[X], ((aeval g q : F⟮t⟯) : K) = aeval t q := fun q ↦ by
    rw [← IntermediateField.algebraMap_apply, ← aeval_algebraMap_apply,
      IntermediateField.algebraMap_apply, hCoeGen]
  have hIntersectionBound : ∀ x ∈ finiteIntegralRing F K t, x * (t ^ M)⁻¹ ∈ infiniteIntegralRing F K t →
      ∀ l, ∃ q ∈ Polynomial.degreeLT F (M + 1), aeval g q = b.repr x l := by
    intro x hx hx' l
    obtain ⟨p, hp⟩ := (hnb.fin x).1 hx
    obtain ⟨a, b', hbNe19, hab, hCoordEq⟩ := (hnb.inf _).1 hx'
    have hNegPowEqInv : ∀ l, t ^ (-d' l) = (t ^ (d' l).toNat)⁻¹ := fun l ↦ by
      rw [zpow_neg, ← zpow_natCast, Int.toNat_of_nonneg (hd' l)]
    simp only [hNegPowEqInv] at hCoordEq
    have hReprEqEval : b.repr x l = aeval g (p l) := by
      have : x = ∑ l, aeval g (p l) • b l := by
        rw [hp]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [hb, Algebra.smul_def, IntermediateField.algebraMap_apply, hcoe]
      rw [this, b.repr_sum_self]
    have hsum : ∑ l, (aeval g (p l) * (g ^ M)⁻¹ - aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) •
        ω' l = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib]
      rw [sub_eq_zero]
      have e1 : ∑ l, (aeval g (p l) * (g ^ M)⁻¹) • ω' l = x * (t ^ M)⁻¹ := by
        rw [hp, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hCoeGen]
        ring
      have e2 : ∑ l, (aeval g (a l) / aeval g (b' l) * (g ^ (d' l).toNat)⁻¹) • ω' l =
          x * (t ^ M)⁻¹ := by
        rw [hCoordEq]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Algebra.smul_def, IntermediateField.algebraMap_apply]
        push_cast
        rw [hcoe, hcoe, hCoeGen]
        ring
      rw [e1, e2]
    have hCoeCoordEq := congrArg ((↑) : F⟮t⟯ → K) (Fintype.linearIndependent_iff.1 hnb.indep _ hsum l)
    push_cast at hCoeCoordEq
    rw [hcoe, hcoe, hcoe, hCoeGen] at hCoeCoordEq
    have hbt : aeval t (b' l) ≠ 0 := fun h ↦ hbNe19 l (hAevalInjective (h.trans (map_zero _).symm))
    have hPolyIdentity : p l * b' l * X ^ (d' l).toNat = a l * X ^ M := by
      apply hAevalInjective
      simp only [map_mul, map_pow, aeval_X]
      field_simp at hCoeCoordEq
      linear_combination hCoeCoordEq
    suffices hle : (p l).natDegree ≤ M from ⟨p l, Polynomial.mem_degreeLT.2 ((degree_le_natDegree).trans_lt
      (by exact_mod_cast Nat.lt_succ_of_le hle)), hReprEqEval.symm⟩
    by_cases hp0 : p l = 0
    · rw [hp0, natDegree_zero]; exact Nat.zero_le _
    have ha0 : a l ≠ 0 := by
      rintro h
      rw [h, zero_mul] at hPolyIdentity
      exact mul_ne_zero (mul_ne_zero hp0 (hbNe19 l)) (pow_ne_zero _ X_ne_zero) hPolyIdentity
    have h1 := congrArg natDegree hPolyIdentity
    rw [natDegree_mul (mul_ne_zero hp0 (hbNe19 l)) (pow_ne_zero _ X_ne_zero), natDegree_mul hp0 (hbNe19 l),
      natDegree_mul ha0 (pow_ne_zero _ X_ne_zero), natDegree_X_pow, natDegree_X_pow] at h1
    have := hab l
    omega
  have : Module.Finite F (Polynomial.degreeLT F (M + 1)) :=
    Module.Finite.equiv (Polynomial.degreeLTEquiv F (M + 1)).symm
  let V : Submodule F (Fin m₂ → F⟮t⟯) := LinearMap.range (LinearMap.pi fun l : Fin m₂ ↦
    ((aeval g).toLinearMap.comp (Polynomial.degreeLT F (M + 1)).subtype).comp (LinearMap.proj l))
  have hFinrankLe : Module.finrank F V ≤ m₂ * (M + 1) := by
    refine (LinearMap.finrank_range_le _).trans_eq ?_
    rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      (Polynomial.degreeLTEquiv F (M + 1)).finrank_eq, Module.finrank_fin_fun]
  let Ψ : Ω[K⁄F] →ₗ[F] (Fin m₂ → F⟮t⟯) :=
    { toFun := fun w l ↦ b.repr (δ ^ 2 * lt w) l
      map_add' := fun w w' ↦ by funext l; simp [mul_add]
      map_smul' := fun r w ↦ by
        funext l
        simp only [LinearMap.map_smul_of_tower, RingHom.id_apply, Pi.smul_apply, mul_smul_comm]
        rw [← algebraMap_smul (A := F⟮t⟯) r (δ ^ 2 * lt w), map_smul, Finsupp.smul_apply,
          algebraMap_smul] }
  have hΨ : Function.Injective Ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    have h1 : b.repr (δ ^ 2 * lt w) = 0 := Finsupp.ext fun l ↦ congrFun hw l
    rw [LinearEquiv.map_eq_zero_iff, mul_eq_zero] at h1
    rw [hlt w, h1.resolve_left (pow_ne_zero _ hDeltaNeZero), zero_smul]
  have hrange : ∀ w ∈ ArithmeticResults.Curves2.regularDifferentials F K, Ψ w ∈ V := by
    intro w hw
    choose q hq hq' using hIntersectionBound _ (hDeltaSqCoordIntegral w hw) (hinf w hw)
    exact ⟨fun l ↦ ⟨q l, hq l⟩, funext fun l ↦ hq' l⟩
  let Φ : ArithmeticResults.Curves2.regularDifferentials F K →ₗ[F] V :=
    (Ψ.domRestrict _).codRestrict V fun w ↦ hrange w w.2
  have hΦ : Function.Injective Φ := fun w w' h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))
  calc ArithmeticResults.Curves2.genus2 F K = Module.finrank F (ArithmeticResults.Curves2.regularDifferentials F K) := rfl
    _ ≤ Module.finrank F V := LinearMap.finrank_le_finrank_of_injective hΦ
    _ ≤ m₂ * (M + 1) := hFinrankLe
    _ ≤ n * (2 * n ^ 2 + 1) := by
      refine Nat.mul_le_mul_right _ ?_
      rw [← hm₁, ← hM.natDegree_eq]
      exact hIndexWeightEq.1

private theorem cubic_bound_le_tower (n : ℕ) : n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> norm_num
  · calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ 4 := by
          nlinarith [Nat.zero_le (n ^ 4), Nat.zero_le (n ^ 3)]
      _ ≤ (n + 2) ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)

private theorem cubic_le_of_lift {G G' : ℕ → ℕ} (hL : ArithmeticCore.V.Vojta.Lift G G') (n : ℕ) :
    n ^ 2 * (2 * n - 1) ≤ G' n ∧ n * (2 * n ^ 2 + 1) ≤ G' n := by
  have hIdLe : id ≤ G := fun x =>
    calc x ≤ x + 2 := Nat.le_add_right x 2
      _ ≤ (x + 2) ^ (x + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G x := hL.1.2 x
  have hG : n * (2 * n ^ 2 + 1) ≤ G' n :=
    calc n * (2 * n ^ 2 + 1) ≤ (n + 2) ^ (n + 2) := cubic_bound_le_tower n
      _ ≤ G n := hL.1.2 n
      _ ≤ G^[98] (G n) := Function.id_le_iterate_of_id_le hIdLe 98 (G n)
      _ = G^[99] n := (Function.iterate_succ_apply G 98 n).symm
      _ ≤ G' n := hL.2 n
  refine ⟨le_trans ?_ hG, hG⟩
  calc n ^ 2 * (2 * n - 1) ≤ n ^ 2 * (2 * n) := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    _ = n * (2 * n ^ 2) := by ring
    _ ≤ n * (2 * n ^ 2 + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

theorem genus_bounds_of_lift : PointCountFromTraceDual := by
  intro _ G G' hL k K _ _ _ _ P t y n hC hM hD
  obtain ⟨hLSpec, hgen⟩ := cubic_le_of_lift hL n
  refine ⟨fun hP => ?_, (genus_le_of_degree_bound hC hM hD).trans hgen⟩
  calc {p : k × k | P.evalEval p.1 p.2 = 0}.encard
      ≤ ({p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 ≠ 0} ∪
          {p : k × k | P.evalEval p.1 p.2 = 0 ∧ (derivative P).evalEval p.1 p.2 = 0}).encard := by
        refine Set.encard_le_encard fun p hp => ?_
        by_cases h : (derivative P).evalEval p.1 p.2 = 0
        · exact Or.inr ⟨hp, h⟩
        · exact Or.inl ⟨hp, h⟩
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (points2 k K).encard + ((n ^ 2 * (2 * n - 1) : ℕ) : ℕ∞) :=
        add_le_add
          (ArithmeticCore.HankelDeterminantsAndCurves.PlaneCorollaryOfDegreePointBound.smooth_points_card_le_places
            ArithmeticCore.HankelDeterminantsAndCurves.smooth_point_gives_place hC hM hP)
          (by push_cast; exact ArithmeticCore.HankelDeterminantsAndCurves.singular_fibres_bounded k K P t y n hM hD hP)
    _ ≤ _ := add_le_add le_rfl (Nat.cast_le.2 hLSpec)

end ArithmeticResults.Curves2
