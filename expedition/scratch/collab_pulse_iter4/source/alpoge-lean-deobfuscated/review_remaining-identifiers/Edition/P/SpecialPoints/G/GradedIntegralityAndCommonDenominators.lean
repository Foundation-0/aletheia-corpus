/- Reading edition
Constructs homogeneous denominators for integral elements after specialization and finds a
subgroup fixing a finite family whose relative index divides a power of a factorial.
-/

import P.SpecialPoints.I.IrreduciblePolynomialSpecialization
import P.SpecialPoints.B.BoundedInvariantAndVanishingStatements
import P.SpecialPoints.B.BoundedNoetherProjectionStatements
import P.SpecialPoints.V.ValuationRingDescentAndEtaleCharts
import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.PureShimura.I.IntegralDenominatorsForReductions

set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace PureShimuraBounds2.M.GradedIntegrality
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds PureShimura2.MatrixGroup.importedConstantZero PureShimura2.DerivationTools PureShimura2.ModPFrobenius MvPolynomial Set Function Matrix AlgebraicHeight
open Algebra (adjoin subset_adjoin adjoin_le)
open Fintype (card)
variable {T : AuxiliaryBounds} (m : T.termModel) {V : ValuationSubring ℂ} {K : IntermediateField ℚ ℂ} {B b : ℕ}

theorem hom (t : Finset (m.κ →₀ ℕ)) (c : (m.κ →₀ ℕ) → AlgNumbers) (n : ℕ) (h : ∑ d ∈ t, c d • d.prod (fun i n => m.z i ^ n) = 0) :
    ∑ d ∈ t with d.degree = n, c d • d.prod (fun i n => m.z i ^ n) = 0 := by
  have g : ∀ d : m.κ →₀ ℕ, T.extendedDegree d.degree (d.prod fun i n => m.z i ^ n) := fun d s x => by
    have : ∀ i, T.ev (s • x) (m.z i) = s.1 ^ 1 * T.ev x (m.z i) := fun i => m.hOneLeZ2 i s x
    simp only [Finsupp.prod, map_prod, map_pow, this, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, pow_one]
    rfl
  have := congrArg (fun f => (T.indicatorWeight f).coeff n) h
  simp only [map_sum, map_smul, fun d => torusCoaction_homogeneous (g d), Polynomial.finsetSum_coeff, Polynomial.coeff_smul,
    Polynomial.coeff_monomial, map_zero, Polynomial.coeff_zero, smul_ite, smul_zero] at this
  rwa [Finset.sum_filter]
theorem kerFixedField : IsField (coefficientRing2 ⊤ K) := ⟨exists_pair_ne _, mul_comm, fun {b} n => ⟨⟨b.1⁻¹, trivial, K.inv_mem b.2.2⟩,
  Subtype.ext (mul_inv_cancel₀ fun z => n (Subtype.ext z))⟩⟩
theorem logDetDefect (h : IsDirectSumDecomposition (coefficientRing2 ⊤ K) m.z) (f : FiniteDimensional ℚ K) : m.IsLinearlyDisjoint K := ⟨f, fun _ u => h.indicator2 kerFixedField fun f v => (extended_group_law_consequences _ f).1 (u v)⟩
theorem mem_or_inv_mem2 (a : AlgNumbers) (u : a ∈ coefficientRing2 ⊤ K) : a ∈ coefficientRing2 V K ∨ a⁻¹ ∈ coefficientRing2 V K :=
  (V.mem_or_inv_mem a).imp (fun h => ⟨h, u.2⟩) fun h => ⟨h, K.inv_mem u.2⟩
theorem survives (h : IsDirectSumDecomposition (coefficientRing2 ⊤ K) m.z) : ∃ S, LinearIndepOn AlgNumbers id S ∧ ∀ K', K ≤ K' → ∀ f, f ∈ m.A V K' ↔ f ∈ Submodule.span (T.constantLift V K') S :=
  (theta_congruence_up_to_sign (O := coefficientRing2 V ⊤) (fun a => mem_or_inv_mem2 a ⟨trivial, trivial⟩) h kerFixedField (hom m)).imp fun S u => ⟨u.1, fun K' l f =>
    (extended_group_law_consequences _ f).trans ((u.2 (coefficientRing2 V K') (fun _ a => ⟨a.1.1, l a.2.2⟩) f).trans (height_bound_of_growth_and_placement _ S f).symm)⟩
theorem int_matrix_mul_vec_eq_sum_smul {r : ℕ} (π : Matrix (Fin r) m.κ ℤ) (a : Fin r) : (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) a = ∑ i, π a i • m.z i :=
  Finset.sum_congr rfl fun _ _ => (zsmul_eq_mul _ _).symm
theorem coeff_succ_X_add_C {S : Type} [CommRing S] (a : S) (i : ℕ) :
    (Polynomial.X + Polynomial.C a).coeff (i + 1) = ((if i = 0 then 1 else 0 : ℤ) : S) := by
  rcases i <;> simp [Polynomial.coeff_X]
theorem bounded_integral_of_add_eq_zero {a : ℕ} (l : 1 ≤ a) {f f' : T.R} (p : SubFamily m a f') (e : f + f' = 0) : IsBoundedIntegral m a f := by
  refine ⟨Polynomial.X + Polynomial.C f', Polynomial.monic_X_add_C _, (Polynomial.natDegree_X_add_C _).trans_le l, fun i => ?_,
    by rwa [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]⟩
  rcases i with _ | i
  · rwa [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
  · have : flagWeightsSatisfy a ((if i = 0 then 1 else 0 : ℤ) : AlgNumbers) := of_int_cast_abs_le (by rw [abs_le]; split_ifs <;> omega) l
    exact ⟨C _, subFamily_C (σ := m.κ) this, by rw [coeff_succ_X_add_C, aeval_C, map_intCast]⟩
theorem bounded_integral_int_linear_comb (o : ScaleAtLeast65536 B) (n : card m.κ ≤ B) {c : m.κ → ℤ} (h : ∀ i, |c i| ≤ B) : IsBoundedIntegral m (A 1 B) (∑ i, c i • m.z i) :=
  bounded_integral_of_add_eq_zero m (Setup6.constantLift o (by omega)) (exists_bounded_linear_comb_polynomial (k := AlgNumbers) o n m.z (c := fun i => -c i) fun i => (abs_neg _).trans_le (h i))
    (Finset.sum_add_distrib.symm.trans (Finset.sum_eq_zero fun i _ => by rw [neg_smul, add_neg_cancel]))

theorem hRelation3 (val : ∀ K, ValuationRing (coefficientRing2 V K)) {r : ℕ} {x : Fin r → T.R} {y : T.R} (o : ScaleAtLeast65536 B) (n : card m.κ ≤ B) (n' : r ≤ B)
    (w0 : ∀ o : Option _, ∃ c : m.κ → ℤ, (∀ i, |c i| ≤ B) ∧ o.elim y x = ∑ i, c i • m.z i) (scaled_C_zero_add_beta_le_C_zero_aux : AlgebraicIndependent AlgNumbers x)
    (hs : ∀ i, Polynomial.aeval y (minpoly (adjoin AlgNumbers (range x)) y).derivative * m.z i ∈ adjoin (adjoin AlgNumbers (range x)) {y})
    (q : Option m.κ → Polynomial (MvPolynomial (Fin r) AlgNumbers)) (hq : ∀ o, (q o).Monic ∧ Irreducible (q o) ∧ (q o).natDegree ≤ B ∧
      (∀ i, productCoeff B ((q o).coeff i)) ∧ (q o).eval₂ (aeval x : _ →ₐ[AlgNumbers] T.R) (o.elim y m.z) = 0)
    (iteratedDerivation4 : IsDirectSumDecomposition (coefficientRing2 ⊤ K) m.z) (l : A 9 B ≤ b) (al : ∀ c, flagWeightsSatisfy b c → c ∈ coefficientRing2 V K) (row : IntegralLinearDescent (coefficientRing2 V ⊤) b)
    (lin : ∀ P : MvPolynomial m.κ (coefficientRing2 V ⊤), productCoeff b (map (coefficientRing2 V ⊤).subtype P) → ∀ c ∈ adjoin AlgNumbers (range m.z),
      aeval m.z P * c ∈ adjoin (coefficientRing2 V ⊤) (range m.z) → ∃ c' ∈ adjoin (coefficientRing2 V ⊤) (range m.z), aeval m.z P * c' = aeval m.z P * c)
    {x₀ : T.X} (ratIndicator : m.CoordinateFamily V x₀) : (m.toFamily2 V ⊤).IsPrime ∧
      let A₀ := Subring.closure ((T.constantLift V K : Set T.R) ∪ range x)
      (∀ i, IsIntegral A₀ (m.z i)) ∧ ∀ D : m.A V ⊤, D.1 = Polynomial.aeval y (minpoly A₀ y).derivative →
        D ∉ m.toFamily2 V ⊤ ∧ ∀ i, D.1 * m.z i ∈ adjoin A₀ {y} := by
  generalize hD : Polynomial.aeval y (minpoly (adjoin AlgNumbers (range x)) y).derivative = D at hs
  obtain ⟨cartanForm_map_one, hNoneSpec, hNoneAux, qs, theta_structure_properties⟩ := hq none
  obtain ⟨hMinpoly4, hk, D1, hD2, e2⟩ := squareZeroMap scaled_C_zero_add_beta_le_C_zero_aux cartanForm_map_one hNoneSpec theta_structure_properties hD.symm
  have hCardLe : card (Fin r) ≤ B := (Fintype.card_fin r).trans_le n'
  have no : card (Option (Fin r)) ≤ A 1 B := Fintype.card_option.trans_le (Setup6.ad (j := 0) o hCardLe (Setup6.constantLift o (by omega)))
  have p1 := bounded_option_equiv_left_symm (Setup6.hundred_le_lam (j := 1) o) (Setup6.standardProductBasis (Polynomial.natDegree_derivative_le _ |>.trans (Nat.sub_le _ _) |>.trans hNoneAux)) (bounded_derivative_coeff o hCardLe hNoneAux qs)
  rw [Setup6.A_comp_eq_add] at p1
  have hMemAdjoin : ∀ (O : Subring AlgNumbers) (o : Option _), o.elim y x ∈ adjoin O (range m.z) := fun O o => (w0 o).elim fun c u =>
    u.2 ▸ sum_mem fun i _ => zsmul_mem (subset_adjoin (mem_range_self i)) _
  have D2 : ∀ O, coefficientRing2 V K ≤ O → D ∈ adjoin O (range fun o : Option _ => o.elim y x) := fun O u =>
    D1 ▸ aeval_mem_adjoin3 _ fun d => u (al _ (alg_bound_mono (p1.2 d) ((Setup6.up le_rfl).trans l)))
  obtain ⟨n1, hGenPoint, hGenSpec⟩ := noether_normalization2 (O := coefficientRing2 V K) scaled_C_zero_add_beta_le_C_zero_aux q (fun o => (hq o).1)
    (fun o i d => al _ (alg_bound_mono (((hq o).2.2.2.1 i).2 d) ((Setup6.standardProductBasis le_rfl).trans l))) (fun o => (hq o).2.2.2.2) hMinpoly4 hD.symm hD2 mem_or_inv_mem2
    (fun i => iteratedDerivation4.dropUnit kerFixedField (hMemAdjoin _) (mul_mem (adjoin_le (range_subset_iff.2 (hMemAdjoin _)) (D2 _ fun _ a => ⟨trivial, a.2⟩))
      (subset_adjoin (mem_range_self i))) (e2 _ (hs i))) _ (extended_group_law_consequences _)
  have hMemTop : ∀ c, flagWeightsSatisfy b c → c ∈ coefficientRing2 V ⊤ := fun c u => ⟨(al c u).1, trivial⟩
  obtain ⟨ν, v1, v2, v3⟩ := exists_universally_irreducible_lift (Setup6.hundred_le_lam (j := 1) o) no (bounded_option_equiv_left_symm o hNoneAux qs) ((MulEquiv.irreducible_iff (optionEquivLeft AlgNumbers (Fin r)).symm).2 hNoneSpec)
    (fun c u => hMemTop c (alg_bound_mono u ((Setup6.up le_rfl).trans l))) (Setup6.A_comp_eq_add.trans_le l) row
  choose c c1 c2 using w0
  choose P hMulBound6 BinaryPolynomial2 using fun a => exists_bounded_linear_comb_polynomial (k := AlgNumbers) o n m.z (c1 a)
  have p2 := permutation_expansion_mono (boundedPoly_bind (Setup6.standardProductBasis n) (Setup6.up no) (Setup6.constantLift o (by omega)) (fun a => permutation_expansion_mono (hMulBound6 a) (Setup6.up le_rfl)) p1) ((Setup6.up (tensorPow_iterate_A_le o 2)).trans l)
  obtain ⟨Q, hQ⟩ := lift fun d => hMemTop _ (p2.2 d)
  have hAevalEq : aeval m.z Q = D := by
    rw [← aeval_map_subtype2, hQ, aeval_bind₁, ← D1]
    exact congrArg (aeval · _) (funext fun a => ((c2 a).trans (BinaryPolynomial2 a)).symm)
  have hLin := reg2 (𝔪 := hMax2 V) hD2 (hAevalEq ▸ lin Q (hQ ▸ p2))
  have n0 : (1 : T.R) ∉ hMax2 V • (adjoin (coefficientRing2 V ⊤) (range m.z)).toSubmodule := fun t => by
    obtain ⟨c, u, f, v, e⟩ := one2 t
    have a : T.ev x₀ f ∈ V := (Subring.closure_le (t := V.toSubring.comap (T.ev x₀ : T.R →+* ℂ))).2 (by
      rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
      exacts [(congrArg (· ∈ V) ((T.ev x₀).commutes c)).mpr u.1, ratIndicator.1 i]) ((extended_group_law_consequences _ f).2 v)
    have := congrArg (fun f => V.valuation (T.ev x₀ f)) (show 1 = c.1 • f from e)
    simp only [map_one, Algebra.smul_def, map_mul, AlgHom.commutes] at this
    exact (mul_lt_one_of_nonneg_of_lt_one_left zero_le (mem_maxIdeal_iff_valuation_lt_one.1 u) ((V.valuation_le_one_iff _).2 a)).ne' this
  refine ⟨⟨fun t => n0 ((mem_iff5 m (a := 1)).1 (t.ge trivial)), fun {a a'} u => (paired_common_condition_proof _ (fun f => ⟨fun e => v3 f ((hk _).1
    ((aeval_map_subtype2 _ _ f).trans e)), fun e => (aeval_map_subtype2 _ _ f).symm.trans ((hk _).2 (v1 ▸ map_dvd _ e))⟩) maxIdeal_isMaximal v2 hLin
    (D2 _ fun _ a => ⟨a.1, trivial⟩) (hMemAdjoin _) (fun i => ?_) ((extended_group_law_consequences _ _).1 a.2) ((extended_group_law_consequences _ _).1 a'.2) ((mem_iff5 m).1 u)).imp
      (mem_iff5 m).2 (mem_iff5 m).2⟩, n1, fun D' d => ?_⟩
  · have u := hGenSpec i
    generalize D * m.z i = f at u
    induction u using Algebra.adjoin_induction with
    | mem _ u => exact subset_adjoin ⟨none, u.symm⟩
    | algebraMap a =>
      exact (Subring.closure_le (t := (adjoin (coefficientRing2 V ⊤) _).toSubring)).2 (by
        rintro _ (⟨c, u, rfl⟩ | ⟨i, rfl⟩)
        exacts [(adjoin (coefficientRing2 V ⊤) _).algebraMap_mem ⟨c, u.1, trivial⟩, subset_adjoin (R := coefficientRing2 V ⊤) ⟨some i, rfl⟩]) a.2
    | add _ _ _ _ u v => exact add_mem u v
    | mul _ _ _ _ u v => exact mul_mem u v
  · rw [← hGenPoint] at d
    exact ⟨fun t => n0 (hLin 1 (one_mem _) (by rw [mul_one, ← d]; exact (mem_iff5 m).1 t)), d ▸ hGenSpec⟩

theorem exists_homogeneous_common_denominator {π : Matrix (Fin (T.n + 1)) m.κ ℤ} {s : m.κ → ℤ} {x : Fin (T.n + 1) → T.R} (hx : x = π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (arithmeticAction_inv_apply2 : AlgebraicIndependent AlgNumbers x) (cubic_constant_bound_le_n : ∀ i, IsIntegral (adjoin AlgNumbers (range x)) (m.z i)) : ∃ D,
      T.extendedDegree ((minpoly (adjoin AlgNumbers (range x)) (∑ i, s i • m.z i)).natDegree - 1) D ∧ ∀ K V p, m.Good V K π s p →
      ∀ (κ : Type) [Field κ] (r : m.A V ⊤ →+* κ), ModPFrobenius.LevelFunction r → ∃ D' : m.A V ⊤, D'.1 = D ∧ r D' ≠ 0 ∧ ∀ j b, iteratedPderiv4 r j b → r.IsIntegralElem b →
        ∃ a : m.A V ⊤, T.extendedDegree ((minpoly (adjoin AlgNumbers (range x)) (∑ i, s i • m.z i)).natDegree - 1 + j) a.1 ∧ r D' * b = r a := by
  subst hx
  have := IsIntegrallyClosed.of_equiv arithmeticAction_inv_apply2.aevalEquiv.toRingEquiv
  have hD := GateVarIndex.hom (π.map (Int.cast : ℤ → T.R) *ᵥ m.z) (fun i => GateVarIndex.degree_sum2 _ _ fun j _ => GateVarIndex.homogeneous_one_int_smul (π i j) (m.hOneLeZ2 j)) (∑ i, s i • m.z i)
    (GateVarIndex.degree_sum2 _ _ fun j _ => zsmul_eq_mul (m.z j) (s j) ▸ GateVarIndex.homogeneous_one_int_smul (s j) (m.hOneLeZ2 j)) (IsIntegral.sum _ fun i _ => (cubic_constant_bound_le_n i).zsmul _)
  refine ⟨_, hD, fun K V p g κ _ r hr => ?_⟩
  obtain ⟨D', a, a', c⟩ := GateVarIndex.eval2 (π.map (Int.cast : ℤ → T.R) *ᵥ m.z)
    (fun i => sum_mem fun j _ => mul_mem (intCast_mem _ (π i j)) (m.z_mem2 V j))
    ⟨_, sum_mem fun i _ => zsmul_mem (m.z_mem2 V i) (s i)⟩ arithmeticAction_inv_apply2 _ (fun S c z => Subring.closure_le.2 (by
      rintro _ (⟨b, a, rfl⟩ | ⟨i, rfl⟩); exacts [c b a.1, z i])) g.noether_normalization2.2.1 (IsIntegral.sum _ fun i _ => (g.noether_normalization2.2.1 i).zsmul _)
    g.noether_normalization2.2.2 r hr
  exact ⟨D', a, a', fun j b u v => (c b v).elim (exists_homogeneous_numerator2 m V r hr _ D' (a ▸ hD) j b u)⟩

theorem exists_common_fixing_subgroup (R : ℕ) (E : Finset T.R) (h : ∀ f ∈ E, IsBoundedIntegral m R f) :
    ∃ A, Lattice3.logT m A ∧ (∀ f ∈ E, f ∈ T.fixedPoints A) ∧ A.relIndex m.Γ ∣ R.factorial ^ E.card := by
  classical
  choose Q cartanForm_map_one complement_mul_add theta_structure_properties hMinpoly4 using fun f : E => h f f.2
  have r : ∀ f a, a ∈ (Q f).roots.toFinset ↔ (Q f).eval a = 0 := fun f a =>
    Multiset.mem_toFinset.trans (Polynomial.mem_roots (cartanForm_map_one f).ne_zero)
  have fx : ∀ f (g : m.Γ) a, (Q f).eval a = 0 → (Q f).eval (T.ρ g a) = 0 := fun f g a u => by
    have e : (Q f).map (T.ρ g : T.R →+* T.R) = Q f := Polynomial.ext fun i => (Polynomial.coeff_map _ i).trans
      ((m.full _).2 ((theta_structure_properties f i).elim fun P u => mem_adjoin_range_iff2.2 ⟨P, u.2.symm⟩) g g.2)
    have := Polynomial.eval₂_at_apply (p := Q f) (T.ρ g : T.R →+* T.R) a
    rwa [← Polynomial.eval_map, e, u, map_zero] at this
  let act : ∀ f, MulAction m.Γ (Q f).roots.toFinset := fun f =>
    { smul g a := ⟨T.ρ g a, (r f _).2 (fx f g _ ((r f _).1 a.2))⟩
      one_smul a := Subtype.ext (DFunLike.congr_fun (map_one T.ρ) a.1)
      mul_smul g g' a := Subtype.ext (rho_mul_apply g.1 g'.1 a.1) }
  let φ := Pi.monoidHom fun f => MulAction.toPermHom m.Γ (Q f).roots.toFinset
  have k : (φ.ker.map m.Γ.subtype).subgroupOf m.Γ = φ.ker := Subgroup.comap_map_eq_self_of_injective Subtype.val_injective _
  obtain ⟨C, c1, c2, finiteness_branch_of_auxiliary_results⟩ : ∃ C ∈ T.Op, C ≤ m.Γ ∧ ∀ a ∈ Finset.univ.biUnion fun f => (Q f).roots.toFinset, a ∈ T.fixedPoints C := by
    generalize (Finset.univ.biUnion fun f => (Q f).roots.toFinset) = s
    induction s using Finset.induction_on with
    | empty => exact ⟨_, m.op.1, le_rfl, by simp⟩
    | insert a s _ ih =>
      obtain ⟨C, c1, c2, finiteness_branch_of_auxiliary_results⟩ := ih
      obtain ⟨C', d1, d2⟩ := T.exists_finite_valuation_conditions a
      exact ⟨C ⊓ C', (T.up C c1).2.1 _ d1, inf_le_left.trans c2, (Finset.forall_mem_insert _ _ _).2
        ⟨fun g u => d2 g u.2, fun a v g u => finiteness_branch_of_auxiliary_results a v g u.1⟩⟩
  refine ⟨φ.ker.map m.Γ.subtype, ⟨(T.up C c1).1 _ fun g u => ⟨⟨g, c2 u⟩, funext fun f => Equiv.ext fun a => Subtype.ext
    (finiteness_branch_of_auxiliary_results a.1 (Finset.mem_biUnion.2 ⟨f, Finset.mem_univ f, a.2⟩) g u), rfl⟩, Subgroup.map_subtype_le _, k.symm ▸ inferInstance⟩, ?_, ?_⟩
  · rintro f u _ ⟨g, v, rfl⟩
    exact congrArg Subtype.val (DFunLike.congr_fun (congrFun v ⟨f, u⟩) ⟨f, (r ⟨f, u⟩ f).2 (hMinpoly4 ⟨f, u⟩)⟩)
  · rw [Subgroup.relIndex, k, Subgroup.index_ker, ← Fintype.card_coe E, ← Finset.card_univ, ← Finset.prod_const]
    refine (Subgroup.card_subgroup_dvd_card _).trans (Nat.card_pi.dvd.trans (Finset.prod_dvd_prod_of_dvd _ _ fun f _ => ?_))
    rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_coe]
    exact Nat.factorial_dvd_factorial ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (complement_mul_add f)))

theorem level2 : IntegralFamilyStabilizerIndexBound := fun _ m => exists_common_fixing_subgroup m

theorem integrality_bound_of_normalization {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) (noether_normalization2 : PrimeAvoidanceFiniteness F) (hPrimElem : BoundedNoetherProjectionAndPrimitiveElement F) (hGrowthInput4 : BoundedIntegralEquation F) (flt : IntegralLinearSolvability F) (hUnramSplit : UnramifiedAndSplitPrimeBound F) : ReductionDenominatorBound (hxPolar F) := by
  classical
  intro T m R ms
  obtain ⟨π, x, s, ⟨x0, hx, scaled_C_zero_add_beta_le_C_zero_aux, cubic_constant_bound_le_n⟩, hs⟩ := hPrimElem T m R ms.1
  obtain ⟨framework, -, ⟨x₀, r₀⟩, -⟩ := noether_normalization2 T m R ms.1
  obtain ⟨o, n, -, n', -⟩ := id ms.1
  have ch := g.selectCoordinateBlock o
  have hMonoBound : ∀ {a}, R ≤ a → ScaleAtLeast65536 a := fun l => o.trans l
  replace n' : T.n + 1 ≤ F R := (Setup6.ad (j := 0) o n' (Setup6.constantLift o (by omega))).trans g.iter_le_of_le_nine
  have sf : ∀ {c : m.κ → ℤ}, (∀ i, |c i| ≤ F R) → IsBoundedIntegral m (F (F R)) (∑ i, c i • m.z i) := fun h =>
    (bounded_integral_int_linear_comb m (hMonoBound ch.2.1) (by omega) h).up g.iter_le_of_le_nine
  choose q hq using fun a : Option m.κ => hGrowthInput4 T m (F (F R)) ms.1.up x (a.elim (∑ i, s i • m.z i) m.z)
    (fun b => by rw [hx, int_matrix_mul_vec_eq_sum_smul]; exact sf (x0 b)) scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n (by
      rcases a with _ | i
      · exact sf fun i => (hs i).1
      · simpa [Pi.single_apply] using sf (c := Pi.single i 1) fun j => by
          rw [Pi.single_apply, abs_le]
          split_ifs <;> omega)
  obtain ⟨D, d1, d2⟩ := exists_homogeneous_common_denominator m (s := s) hx scaled_C_zero_add_beta_le_C_zero_aux cubic_constant_bound_le_n
  refine ⟨π, s, _, D, ?_, d1, fun b l => ?_⟩
  · have := (hq none).2.2.1
    have := (congrArg Polynomial.natDegree (squareZeroMap (y := ∑ i, s i • m.z i) scaled_C_zero_add_beta_le_C_zero_aux (hq none).1 (hq none).2.1 (hq none).2.2.2.2 rfl).1).ge.trans
      Polynomial.natDegree_map_le
    omega
  have iteratedDerivation4 : IsDirectSumDecomposition (coefficientRing2 ⊤ (boundedAlgField b)) m.z := of_ideal_generators framework fun P u d => ⟨trivial, mem_boundedField (PureShimuraBounds2.K.P.height_bound_map (algebraMap AlgNumbers ℂ) (u.1.2 d))⟩
  refine ⟨logDetDefect m iteratedDerivation4 inferInstance, fun p hp t V v => ?_⟩
  have t' : F b < p := (g.hMax2 1).trans_lt t
  have := g.le_apply_self b
  suffices G : m.Good V (boundedAlgField b) π s p from ⟨G, d2 _ V p G⟩
  obtain ⟨scaleChain, gen, hScaleSpec⟩ := ValuationRingEtaleCharts.curve_point_gives_solution g noether_normalization2 flt ms p hp (show F (F (F R)) < p by omega) V v (boundedAlgField b) (boundedField_mono (show F (F R) ≤ b by omega))
  have ok := ValuationRingEtaleCharts.bounded_descent_of_flatness flt (b := F (F (F (F R)))) (hMonoBound (by omega)) (g.le_apply_self _) p hp (by omega) V v
  obtain ⟨ν, _, γ, c, u, e⟩ := ValuationRingEtaleCharts.exists_finite_bounded_generators (b := F R) fun P : MvPolynomial m.κ AlgNumbers => aeval m.z P = 0
  rw [← framework] at e
  replace c : 1 + card ν ≤ F (F R) := (Setup6.ad (hMonoBound ch.2.1) (Setup6.constantLift (hMonoBound ch.2.1) (by omega)) (c.trans (Setup6.scale2 (hMonoBound ch.2.1)
    (Setup6.ad (j := 0) (hMonoBound ch.2.1) le_rfl (Setup6.constantLift (hMonoBound ch.2.1) (by omega))) (Setup6.standardProductBasis (by omega))))).trans g.iter_le_of_le_nine
  choose γ' e' using fun l => lift fun a => (ok ⊤ le_top).al _ (alg_bound_mono ((u l).1.2 a) (by omega))
  have ratIndicator := r₀.point2 p hp (by omega) V v
  have z : ((F R : ℕ) : ℤ) ≤ F (F (F R)) := by omega
  obtain ⟨p1, p2⟩ := hRelation3 m (fun _ => ValuationRingEtaleCharts.val) (B := F (F (F R))) (hMonoBound (by omega)) (by omega) (by omega)
    (Option.rec ⟨s, fun i => (hs i).1.trans z, rfl⟩ fun a => ⟨π a, fun i => (x0 a i).trans z, (congrFun hx a).trans (int_matrix_mul_vec_eq_sum_smul m π a)⟩)
    scaled_C_zero_add_beta_le_C_zero_aux (fun i => (hs i).2) q hq iteratedDerivation4 (g.le _) (ok _ boundedField_mono).al
    (fun σ ν _ _ M a b c x d e => ((ok ⊤ le_top).flt σ Unit ν (fun _ => M) a b (fun _ => c) x (fun _ => d) fun _ => e).imp
      fun _ h => h ())
    (fun P u' c' a w => by
      obtain ⟨y, hYBound, y2⟩ := (ok ⊤ le_top).ratio_scalar_descends (by omega) (fun l => (e' l).symm ▸ permutation_expansion_mono (u l).1 (by omega)) ((funext e').symm ▸ e)
        (μ := Unit) (ρ := Unit) (fun _ _ => P) (by rw [Fintype.card_unit, one_mul]; omega) (by omega) (fun _ _ => u')
        (x := fun _ => c') (fun _ => a) fun _ => by simpa using w
      exact ⟨y (), hYBound (), by simpa using y2 ()⟩) ratIndicator
  subst hx
  exact ⟨⟨v, ((hUnramSplit b (hMonoBound (by omega))).1 p hp t' V v v).1⟩, p1, scaleChain, gen, ⟨x₀, ratIndicator⟩, hScaleSpec, survives m iteratedDerivation4, scaled_C_zero_add_beta_le_C_zero_aux, p2⟩
end PureShimuraBounds2.M.GradedIntegrality
