/- Reading edition
Descends polynomial relations and linear systems to valuation rings, then establishes
smoothness and étaleness of localizations defined by coordinate monomials and Jacobian
factors.
-/

import P.SpecialPoints.E.EffectiveModelAndReductionSpecs
import P.SpecialPoints.J.JacobianCriteriaForEtaleCharts
import P.SpecialPoints.D.DoubleAckermannScaleAndPolynomialBounds
import P.PureShimura.S.SpreadingSmoothnessOverValuations

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.ValuationRingEtaleCharts
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.importedConstantZero PureShimura2.DerivationTools MvPolynomial Set Function PureShimuraBounds2.K AlgebraicHeight
open Algebra (adjoin subset_adjoin)
open Fintype (card)
open scoped Classical
section
variable {k E κ : Type} [Field k] [CommRing E] [Algebra k E] [Fintype κ] {O : Subring k} {b : ℕ} {z : κ → E}
omit [Fintype κ] in
theorem exists_int_lift_of_reduction {P : MvPolynomial κ k} (h : ∀ a, P.coeff a ∈ O) : ∃ Q, map O.subtype Q = P :=
  mem_range_map_iff_coeffs_subset.2 fun _ u => let ⟨a, _, e⟩ := mem_coeffs_iff.1 u; ⟨⟨_, h a⟩, e.symm⟩
theorem exists_finite_bounded_generators (p : MvPolynomial κ k → Prop) : ∃ (ν : Type) (_ : Fintype ν) (g : ν → MvPolynomial κ k), card ν ≤ (b + 1) ^ card κ ∧
    (∀ l, productCoeff b (g l) ∧ p (g l)) ∧ Ideal.span {P | productCoeff b P ∧ p P} = Ideal.span (range g) := by
  obtain ⟨t, a, e, i⟩ := exists_linearIndependent k {P | productCoeff b P ∧ p P}
  have s : range (Subtype.val : t → _) ≤ Submodule.span k (range fun m : polynomialGrowthLiftSubring κ b => monomial (normExponent m) (1 : k)) := by
    rintro _ ⟨P, rfl⟩
    rw [← polynomial_of_coeffs_eq_self2 (a P.2).1.1]
    exact Submodule.sum_mem _ fun m _ => by
      simpa [smul_monomial] using Submodule.smul_mem _ (P.1.coeff (normExponent m)) (Submodule.subset_span (R := k) (mem_range_self
        (f := fun m : polynomialGrowthLiftSubring κ b => monomial (normExponent m) (1 : k)) m))
  have := i.finite_of_le_span_finite _ _ s
  have := Fintype.ofFinite t
  refine ⟨t, this, _, ((linearIndependent_le_span_aux' _ i _ s).trans (Fintype.card_range_le _)).trans_eq (by simp), fun l => a l.2, ?_⟩
  rw [Subtype.range_coe]
  exact le_antisymm (Ideal.span_le.2 fun P u => Submodule.span_subset_span k _ t (e.ge (Submodule.subset_span u))) (Ideal.span_mono a)
variable (b O) in
structure withinBounds : Prop where
  al : ∀ c, flagWeightsSatisfy b c → c ∈ O
  flt : ∀ (σ μ ν : Type) [Fintype σ] [Fintype ν] (M : μ → ν → MvPolynomial σ O), card σ ≤ b → card ν ≤ b →
    (∀ i l, productCoeff b (map O.subtype (M i l))) → ∀ (x : ν → MvPolynomial σ k) (c : μ → MvPolynomial σ O),
      (∀ i, ∑ l, map O.subtype (M i l) * x l = map O.subtype (c i)) → ∃ y : ν → _, ∀ i, ∑ l, M i l * y l = c i
variable {ν : Type} [Fintype ν] {g : ν → MvPolynomial κ O} (o : withinBounds O b) (n : card κ ≤ b) (p : ∀ l, productCoeff b (map O.subtype (g l)))
  (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l)))
include e
omit [Fintype κ] [Fintype ν] in
theorem aeval_generator_eq_zero (l : ν) : aeval z (g l) = 0 := (aeval_map_subtype2 O z _).symm.trans (e.ge (Ideal.subset_span ⟨l, rfl⟩))
include o n p
theorem withinBounds.nsmul_eq_zero_of_mem_kernel (c : card ν ≤ b) {q : MvPolynomial κ O} (h : aeval z q = 0) : q ∈ Ideal.span (range g) := by
  obtain ⟨x, u⟩ := Ideal.mem_span_range_iff_exists_fun.1 (e.le ((aeval_map_subtype2 O z q).trans h))
  obtain ⟨y, v⟩ := o.flt κ Unit ν (fun _ => g) n c (fun _ => p) x (fun _ => q) fun _ => by simpa only [mul_comm] using u
  exact Ideal.mem_span_range_iff_exists_fun.2 ⟨y, by simpa only [mul_comm] using v ()⟩
theorem withinBounds.ratio_scalar_descends {μ ρ : Type} [Fintype μ] [Fintype ρ] (M : μ → ρ → MvPolynomial κ O) (c : card ρ + card μ * card ν ≤ b) (exists_injective_family_of_distinct_fibers : 1 ≤ b)
    (q : ∀ i l, productCoeff b (map O.subtype (M i l))) {x : ρ → E} (hx : ∀ l, x l ∈ adjoin k (range z))
    (h : ∀ i, ∑ l, aeval z (M i l) * x l ∈ adjoin O (range z)) :
    ∃ y : ρ → E, (∀ l, y l ∈ adjoin O (range z)) ∧ ∀ i, ∑ l, aeval z (M i l) * y l = ∑ l, aeval z (M i l) * x l := by
  choose x' u using fun l => mem_adjoin_range_iff2.1 (hx l)
  choose c' v using fun i => mem_adjoin_range_iff2.1 (h i)
  choose w t using fun i => Ideal.mem_span_range_iff_exists_fun.1 (e.le (show map O.subtype (c' i) - ∑ l, map O.subtype (M i l) * x' l ∈ _ by
    simp only [RingHom.mem_ker, map_sub, map_sum, map_mul, aeval_map_subtype2, u, v, sub_self]))
  obtain ⟨y, s⟩ := o.flt κ μ (ρ ⊕ μ × ν) (fun i => Sum.elim (M i) fun j => if i = j.1 then g j.2 else 0) n (by simpa using c)
    (fun i => Sum.rec (q i) fun j => by
      rw [Sum.elim_inr]
      split_ifs
      exacts [p _, by rw [map_zero, ← C_0]; exact boundedPoly_C (bounded_zero3 exists_injective_family_of_distinct_fibers)]) (Sum.elim x' fun j => w j.1 j.2) c' fun i => by
      rw [sub_eq_iff_eq_add'.1 (t i).symm, Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_eq_single i
        (fun j _ d => by simp [d.symm]) (by simp)]
      simp [mul_comm]
  refine ⟨fun l => aeval z (y (.inl l)), fun l => mem_adjoin_range_iff2.2 ⟨_, rfl⟩, fun i => ?_⟩
  rw [← v, ← s, Fintype.sum_sum_type, map_add, map_sum, map_sum, Finset.sum_eq_zero (s := Finset.univ (α := μ × ν)) fun j _ => by
    rw [Sum.elim_inr, map_mul]
    split_ifs <;> simp only [aeval_generator_eq_zero e, map_zero, zero_mul], add_zero]
  simp only [map_mul, Sum.elim_inl]
end
section
variable {C E κ : Type} [CommRing C] [CommRing E] [Algebra C E] {z : κ → E} {A : Subring E} (h : ∀ f, f ∈ A ↔ f ∈ adjoin C (range z))
def codRestrictHom : C →+* A := (algebraMap C E).codRestrict A fun c => (h _).2 (Subalgebra.algebraMap_mem _ c)
def traceOrthogonalCenter (i : κ) : A := ⟨z i, (h _).2 (subset_adjoin ⟨i, rfl⟩)⟩
theorem coe_eval_hom_eq_aeval {σ : Type} (y : σ → A) (q : MvPolynomial σ C) : (eval₂Hom (codRestrictHom h) y q).1 = aeval (fun i => (y i).1) q :=
  map_eval₂Hom (codRestrictHom h) y A.subtype q
theorem coe_generator_eval_eq_aeval (q : MvPolynomial κ C) : (eval₂Hom (codRestrictHom h) (traceOrthogonalCenter h) q).1 = aeval z q := coe_eval_hom_eq_aeval h _ q
theorem tensor2 {q : MvPolynomial κ C} : eval₂Hom (codRestrictHom h) (traceOrthogonalCenter h) q = 0 ↔ aeval z q = 0 := Subtype.ext_iff.trans (coe_generator_eval_eq_aeval h q ▸ Iff.rfl)
theorem generator_eval_surjective : Surjective (eval₂Hom (codRestrictHom h) (traceOrthogonalCenter h)) := fun f => (mem_adjoin_range_iff2.1 ((h _).1 f.2)).imp fun q u => Subtype.ext ((coe_generator_eval_eq_aeval h q).trans u)
theorem hFactor7 {σ : Type} {S : Subring E} (l : S ≤ A) (α : S →+* C) (u : ∀ c, algebraMap C E (α c) = c) (y : σ → A) :
    eval₂Hom (Subring.inclusion l) y = (eval₂Hom (codRestrictHom h) y).comp (map α) :=
  ringHom_ext (fun c => by simpa using Subtype.ext (u c).symm) fun i => by simp
end
theorem etaOfScale {k E κ ν P : Type} [Field k] [CommRing E] [IsDomain E] [Algebra k E] [Fintype κ] [Fintype ν] [CommRing P] {O : Subring k}
    [ValuationRing O] {b R d : ℕ} {z : κ → E} {g : ν → MvPolynomial κ O} (o : withinBounds O b) (n : card κ ≤ b) (r2 : 2 ≤ R) (hIterLe18 : scale2^[4] R ≤ b)
    (rb' : R ≤ b) (p : ∀ l, productCoeff R (map O.subtype (g l)))
    (e : RingHom.ker (aeval z : _ →ₐ[k] E) = Ideal.span (range fun l => map O.subtype (g l))) (c : card ν + d + card κ * card ν ≤ b)
    {A A₀ : Subring E} (cl : ∀ f, f ∈ A ↔ f ∈ adjoin O (range z)) (top : ∀ f, f ∈ A₀ ↔ f ∈ adjoin k (range z)) {I : Fin d → κ}
    (i : AlgebraicIndependent k fun b => z (I b)) {a : A} (h : a ≠ 0) {a₀ : A₀} (hBaseEq9 : a₀.1 = a.1) {f : P →+* A₀}
    (u₀ : ((algebraMap A₀ (Localization.Away a₀)).comp f).Etale) (hPolyRep : ∀ p, ∃ q, f p = eval₂Hom (codRestrictHom top) (traceOrthogonalCenter top ∘ I) q) (L : Type)
    [CommRing L] [Algebra A L] [IsLocalization.Away a L] : ((algebraMap A L).comp (eval₂Hom (codRestrictHom cl) (traceOrthogonalCenter cl ∘ I))).Etale := by
  have p' := fun l => permutation_expansion_mono (p l) rb'
  let r : ν ⊕ Fin d → _ := Sum.elim g fun b => X (I b)
  have pr : ∀ l, productCoeff R (map O.subtype (r l)) := Sum.rec p fun b => (map_X O.subtype (I b)).symm ▸ poly_bound_X (by omega) _
  have j₀ : JacobianSurjective (codRestrictHom top) (traceOrthogonalCenter top) (fun l => map O.subtype (r l)) a₀ := jacobian_condition_of_unramified (I := I) (generator_eval_surjective top)
    ((RingHom.etale_iff_formallyUnramified_and_smooth _).1 u₀).1 (IsLocalization.injective _
      (powers_le_nonZeroDivisors_of_noZeroDivisors fun u => h (Subtype.ext (hBaseEq9.symm.trans (congrArg Subtype.val u))))) hPolyRep
    (fun q u => Ideal.span_mono (range_subset_iff.2 fun l => by
      exact ⟨⟨.inl l, rfl⟩, (tensor2 top).2 (e.ge (Ideal.subset_span ⟨l, rfl⟩))⟩) (e.le ((tensor2 top).1 u))) fun b => ⟨.inr b, map_X _ _⟩
  have j₁ : JacobianSurjective (codRestrictHom cl) (traceOrthogonalCenter cl) r a := fun j => by
    obtain ⟨N, x, u⟩ := j₀ j
    have v : ∀ i, ∑ l, aeval z (pderiv i (r l)) * (x l).1 = (a ^ N * (Pi.single j 1 : κ → A) i).1 := fun i => by
      have := congrArg Subtype.val (u i)
      simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, coe_generator_eval_eq_aeval, pderiv_map, aeval_map_subtype2] at this
      refine this.trans ?_
      by_cases t : i = j <;> simp [t, hBaseEq9]
    obtain ⟨w, hwDescend, hwRatio⟩ := o.ratio_scalar_descends n p' e (fun i l => pderiv i (r l)) (by simpa using c) (by omega) (fun i l => by
      rw [← pderiv_map]
      exact permutation_expansion_mono (FieldClosureComparison.bounded_derivative_coeff (pr l) r2 i) hIterLe18) (fun l => (top _).1 (x l).2) fun i => (v i).symm ▸ (cl _).1 (Subtype.prop _)
    refine ⟨N, fun l => ⟨w l, (cl _).2 (hwDescend l)⟩, fun i => Subtype.ext (.trans ?_ ((hwRatio i).trans (v i)))⟩
    simp only [AddSubmonoidClass.coe_finset_sum, MulMemClass.coe_mul, coe_generator_eval_eq_aeval]
  have nz := powers_le_nonZeroDivisors_of_noZeroDivisors h
  have := IsLocalization.isDomain_of_le_nonZeroDivisors L nz
  have := norm2 O d
  have u := j₁.exists_poly_derivation_extends (B := L) (I := I) (generator_eval_surjective cl) (Sum.rec (fun l => .inl ((tensor2 cl).2 (aeval_generator_eq_zero e l))) fun b => .inr ⟨b, rfl⟩)
  have u' := finitePresentation_of_fg_kernel (B := L) (I := I) (generator_eval_surjective cl) a ⟨Finset.univ.image g, by
    rw [Finset.coe_image, Finset.coe_univ, image_univ]
    exact le_antisymm (Ideal.span_le.2 (range_subset_iff.2 fun l => (tensor2 cl).2 (aeval_generator_eq_zero e l))) fun q t => o.nsmul_eq_zero_of_mem_kernel n p' e (by omega) ((tensor2 cl).1 t)⟩
  let := ((algebraMap A L).comp (eval₂Hom (codRestrictHom cl) (traceOrthogonalCenter cl ∘ I))).toAlgebra
  have : FaithfulSMul (MvPolynomial (Fin d) O) L := (faithfulSMul_iff_algebraMap_injective _ _).2
    ((IsLocalization.injective L nz).comp fun q q' t => map_injective _ O.subtype_injective (i (((aeval_map_subtype2 _ _ q).trans
      ((coe_eval_hom_eq_aeval cl _ q).symm.trans ((congrArg Subtype.val t).trans (coe_eval_hom_eq_aeval cl _ q')))).trans (aeval_map_subtype2 _ _ q').symm)))
  exact @etale_of_formallyUnramified _ _ _ _ _ _ _ _ _ u' u
variable {F : ℕ → ℕ} {b R : ℕ} {T : AuxiliaryBounds} {m : T.termModel} {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ}
theorem bounded_descent_of_flatness (flt : IntegralLinearSolvability F) (o : ScaleAtLeast65536 b) (l : b ≤ F b) : Ab (F b) fun _ V => ∀ L, boundedAlgField b ≤ L → withinBounds (coefficientRing2 V L) b := fun p hp t V v L u =>
  ⟨fun c h => have := P.height_bound_map (algebraMap AlgNumbers ℂ) h
    ⟨(everyAtom.algebraic_height_properties b _ this).2.2.2.2.2.1 p hp (l.trans_lt t) V v, u (IntermediateField.subset_adjoin _ _ this)⟩,
  fun σ μ ν _ _ M n n' q x c e => by
    have d : ∀ y i, (Matrix.of fun i l => map (coefficientRing2 V L).subtype (M i l)).mulVec y i = ∑ l, map (coefficientRing2 V L).subtype (M i l) * y l :=
      fun _ _ => rfl
    obtain ⟨y, s, w⟩ := flt σ μ ν b (Matrix.of fun i l => map (coefficientRing2 V L).subtype (M i l)) o n n' q p hp t V v L u x fun i a => by
      rw [d, e, coeff_map]
      exact ⟨((c i).coeff a).2.1, ((c i).coeff a).2.2⟩
    choose y' s' using fun j => exists_int_lift_of_reduction (O := coefficientRing2 V L) (P := y j) fun a => ⟨(w j a).1, (w j a).2⟩
    exact ⟨y', fun i => map_injective _ (coefficientRing2 V L).subtype_injective (by
      simp only [map_sum, map_mul, s']
      rw [← d, s, d, e])⟩⟩
theorem val : ValuationRing (coefficientRing2 V K) where
  cond' a c := by
    by_cases u : a.1 = 0
    · exact ⟨0, .inr (Subtype.ext (by simp [u]))⟩
    by_cases v : c.1 = 0
    · exact ⟨0, .inl (Subtype.ext (by simp [v]))⟩
    rcases V.mem_or_inv_mem (c.1 / a.1 : AlgNumbers) with h | h
    · exact ⟨⟨_, h, K.div_mem c.2.2 a.2.2⟩, .inl (Subtype.ext (mul_div_cancel₀ _ u))⟩
    · exact ⟨⟨(c.1 / a.1)⁻¹, h, K.inv_mem (K.div_mem c.2.2 a.2.2)⟩, .inr (Subtype.ext ((congrArg (c.1 * ·) (inv_div _ _)).trans
        (mul_div_cancel₀ _ v)))⟩
theorem top (f : T.R) : f ∈ m.A ⊤ ⊤ ↔ f ∈ adjoin AlgNumbers (range m.z) := (extended_group_law_consequences _ f).trans ⟨mem_adjoin_of_mem_adjoin_subring, fun u => (mem_adjoin_range_iff2.1 u).elim fun P e =>
  (exists_int_lift_of_reduction (O := coefficientRing2 ⊤ ⊤) (P := P) fun _ => ⟨trivial, trivial⟩).elim fun Q t => mem_adjoin_range_iff2.2 ⟨Q, by rw [← aeval_map_subtype2, t, e]⟩⟩
def constantLiftEquiv (T : AuxiliaryBounds) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) : T.constantLift V K ≃+* coefficientRing2 V K :=
  ((coefficientRing2 V K).equivMapOfInjective _ (algebraMap AlgNumbers T.R).injective).symm
theorem algebra_map_constant_equiv (c : T.constantLift V K) : algebraMap AlgNumbers T.R (constantLiftEquiv T V K c) = c := congrArg Subtype.val ((constantLiftEquiv T V K).symm_apply_apply c)
theorem intervalProjection2 {ν : Type} [Fintype ν] {g : ν → MvPolynomial m.κ (coefficientRing2 V K)} (o : withinBounds (coefficientRing2 V K) b) (n : card m.κ ≤ b) (r2 : 2 ≤ R)
    (hIterLe18 : scale2^[4] R ≤ b) (rb' : R ≤ b) (p : ∀ l, productCoeff R (map (coefficientRing2 V K).subtype (g l)))
    (e : RingHom.ker (aeval m.z : _ →ₐ[AlgNumbers] T.R) = Ideal.span (range fun l => map (coefficientRing2 V K).subtype (g l)))
    (c : card ν + (T.n + 1) + card m.κ * card ν ≤ b) {f : T.R} (hf : f ∈ adjoin AlgNumbers (range m.z)) (I) (a : m.A V K) (l : T.constantLift V K ≤ m.A V K)
    (y : Fin (T.n + 1) → m.A V K) (hBaseEq9 : a.1 = f * (m.z (I 0) * m.J I)) (hY8 : ∀ b, (y b).1 = m.z (I b)) (L : Type) [CommRing L]
    [Algebra (m.A V K) L] [IsLocalization.Away a L] : ((algebraMap (m.A V K) L).comp (eval₂Hom (Subring.inclusion l) y)).Etale := by
  by_cases h : a = 0
  · have := IsLocalization.subsingleton (M := .powers a) (S := L) ⟨1, (pow_one a).trans h⟩
    exact triv _
  have cl : ∀ f, f ∈ m.A V K ↔ f ∈ adjoin (coefficientRing2 V K) (range m.z) := extended_group_law_consequences _
  obtain rfl : y = traceOrthogonalCenter cl ∘ I := funext fun b => Subtype.ext (hY8 b)
  have l₀ : T.constantLift ⊤ ⊤ ≤ m.A ⊤ ⊤ := fun _ u => Subring.subset_closure (.inl u)
  obtain ⟨K₀, -, k, -⟩ := exists_field_of_eventually (eventually_etale_localization m I hf)
  obtain ⟨D, d1, d2, -⟩ := chart2 m I (right_ne_zero_of_mul fun u => h (Subtype.ext (hBaseEq9.trans u)))
  have i : AlgebraicIndependent AlgNumbers fun b => m.z (I b) := .of_comp (IsScalarTower.toAlgHom AlgNumbers T.R T.Ω)
    (algebraicIndependent_of_no_relations D (fun b => (d1 b).topPath) fun b => (d1 b).modularAction (derivation_algebraMap_eq_zero3 (d1 b)) _ fun j => (d2 b j).trans (by
      simp only [pderiv_X, Pi.single_apply]
      split_ifs <;> simp))
  have := val (V := V) (K := K)
  have u := k ⊤ le_top ⊤ ⊤ rfl ⟨a.1, (top _).2 (mem_adjoin_of_mem_adjoin_subring ((cl _).1 a.2))⟩ l₀ (traceOrthogonalCenter top ∘ I) hBaseEq9 (fun _ => rfl)
    (Localization.Away (⟨a.1, (top _).2 (mem_adjoin_of_mem_adjoin_subring ((cl _).1 a.2))⟩ : m.A ⊤ ⊤))
  rw [hFactor7 cl l (constantLiftEquiv T V K).toRingHom algebra_map_constant_equiv, ← RingHom.comp_assoc]
  exact RingHom.Etale.stableUnderComposition _ _ (.of_bijective (mapEquiv _ (constantLiftEquiv T V K)).bijective) (etaOfScale o n r2 hIterLe18 rb' p e c cl top i h rfl u
    (fun q => ⟨_, DFunLike.congr_fun (hFactor7 top l₀ ((coefficientRing2 ⊤ ⊤).subtype.comp (constantLiftEquiv T ⊤ ⊤).toRingHom) algebra_map_constant_equiv _) q⟩) L)
theorem curve_point_gives_solution (G : MonotoneWithAckermannLowerBound F) (noether_normalization2 : PrimeAvoidanceFiniteness F) (flt : IntegralLinearSolvability F) (h : HasBoundedModelData m R) : Ab (F^[3] R) fun _ V => ∀ K, boundedAlgField (F^[2] R) ≤ K →
    (∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ (a : m.A V K') (l : T.constantLift V K' ≤ m.A V K'), a.1 = m.generatorMonomial c →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (Subring.inclusion l)).Smooth) ∧
    ((∀ I, m.J I ∈ m.A V K) ∧ ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.generatorMonomial c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I)) ∧
    ∀ K', K ≤ K' → ∀ c ∈ m.χ, ∀ I (a : m.A V K') (l : T.constantLift V K' ≤ m.A V K') (y : Fin (T.n + 1) → m.A V K'),
      a.1 = m.generatorMonomial c * (m.z (I 0) * m.J I) → (∀ b, (y b).1 = m.z (I b)) →
      ((algebraMap (m.A V K') (Localization.Away a)).comp (eval₂Hom (Subring.inclusion l) y)).Etale := fun p hp t V v => by
  have l1 : ∀ x, A 1 x ≤ F x := fun x => (Function.id_le_iterate_of_id_le (fun n => (lt_ack_right 6 n).le) 8 _).trans (G.le x)
  have hLeF : ∀ x, x ≤ F x := fun x => (lt_ack_right 6 x).le.trans (l1 x)
  obtain ⟨⟨o, n, -, n', -⟩, hRest⟩ := id h
  have o₁ : ScaleAtLeast65536 (F R) := o.trans (hLeF R)
  have r2 : 2 ≤ F R := le_trans (by norm_num) o₁
  replace n := n.trans (hLeF R)
  obtain ⟨ν, _, g, c, q, e⟩ := exists_finite_bounded_generators (b := F R) fun P : MvPolynomial m.κ AlgNumbers => aeval m.z P = 0
  rw [← (noether_normalization2 T m R h.1).1] at e
  have : levelPowerOperator (hFrame7 o₁) (card m.κ) 0 := ⟨n⟩
  have : levelPowerOperator (hFrame7 o₁) T.n 0 := ⟨n'.trans (hLeF R)⟩
  have : levelPowerOperator (hFrame7 o₁) (card ν) 2 := ⟨c.trans (le_affineLineGrading_of_le (hFrame7 o₁) _ _)⟩
  have c1 := (le_ack_six_of_scale_bound o₁ (card ν + (T.n + 1) + card m.κ * card ν)).trans (l1 _)
  have c2 := (le_ack_six_of_scale_bound o₁ (card (Fin (T.n + 1) → m.κ) + card Unit * card ν)).trans (l1 _)
  choose J hFirstCond hSum8 using hRest
  have H := fun K (u : boundedAlgField (F (F R)) ≤ K) => bounded_descent_of_flatness flt (o₁.trans (hLeF _)) (hLeF _) p hp t V v K u
  choose g' e' using fun K u l => exists_int_lift_of_reduction fun a => (H K u).al _ (alg_bound_mono ((q l).1.2 a) (hLeF _))
  choose J' e'' using fun K u I => exists_int_lift_of_reduction fun a => (H K u).al _ (alg_bound_mono ((hFirstCond I).2 a) ((hLeF _).trans (hLeF _)))
  have E := fun K u c => intervalProjection2 (H K u) (n.trans (hLeF _)) r2 ((iterate_le_A_one_of_large o₁).trans (l1 _)) (hLeF _) (fun l => (e' K u l).symm ▸ (q l).1)
    ((funext (e' K u)).symm ▸ e) c1 (mem_adjoin_range_iff2.2 ⟨_, aeval_monomial2 m c⟩)
  have hAevalJ : ∀ K u I, aeval m.z (J' K u I) = m.J I := fun K u I => by rw [← aeval_map_subtype2, e'', hSum8]
  have g1 : ∀ K, boundedAlgField (F (F R)) ≤ K → ∀ I, m.J I ∈ m.A V K := fun K u I => (extended_group_law_consequences _ _).2 (mem_adjoin_range_iff2.2 ⟨_, hAevalJ K u I⟩)
  have g2 : ∀ K, boundedAlgField (F (F R)) ≤ K → ∀ c ∈ m.χ, ∃ (N : ℕ) (a : (Fin (T.n + 1) → m.κ) → m.A V K),
      m.generatorMonomial c ^ N = ∑ I, (a I).1 * (m.z (I 0) * m.J I) := fun K u c w => by
    obtain ⟨N, a, a1, a2⟩ := exists_pow_mul_eq_sum m (mul_mem_adjoin m) (one_mem _) (fun x z => (m.theta_tangent_eq_zero_of_proportional x).elim fun I v => (v.1 (z I)).elim) w
    have s : ∑ I : Fin (T.n + 1) → m.κ, aeval m.z (X (I 0) * J' K u I) * a I = m.generatorMonomial c ^ N := by simp only [map_mul, aeval_X, hAevalJ, mul_comm _ (a _), ← a2, mul_one]
    obtain ⟨y, hyFirst, y2⟩ := (H K u).ratio_scalar_descends (n.trans (hLeF _)) (fun l => (e' K u l).symm ▸ permutation_expansion_mono (q l).1 (hLeF _)) ((funext (e' K u)).symm ▸ e)
      (fun (_ : Unit) (I : Fin (T.n + 1) → m.κ) => X (I 0) * J' K u I) c2 (one_le_two.trans (r2.trans (hLeF _))) (fun _ I => by
        rw [map_mul, map_X, e'']
        exact permutation_expansion_mono (boundedPoly_mul n (poly_bound_X (by omega) _) (permutation_expansion_mono (hFirstCond I) (hLeF R)) r2) ((iterate_le_A_one_of_large o₁).trans (l1 _))) a1 fun _ => by
      rw [s]
      exact pow_mem (mem_adjoin_range_iff2.2 ⟨monomial c 1, by simp [aeval_monomial, termModel.generatorMonomial]⟩) N
    exact ⟨N, fun I => ⟨_, (extended_group_law_consequences _ _).2 (hyFirst I)⟩, by simpa only [map_mul, aeval_X, hAevalJ, mul_comm _ (y _)] using ((y2 ()).trans s).symm⟩
  exact fun K u => ⟨fun K' l c w => smooth_localization m (fun I => mul_mem (Subring.subset_closure (.inr ⟨_, rfl⟩)) (g1 K' (u.trans l) I))
    (g2 K' (u.trans l) c w) (E K' (u.trans l) c), ⟨g1 K u, g2 K u⟩, fun K' l c _ I a l' y s s' => E K' (u.trans l) c I a l' y s s' _⟩

end PureShimuraBounds2.M.ValuationRingEtaleCharts
