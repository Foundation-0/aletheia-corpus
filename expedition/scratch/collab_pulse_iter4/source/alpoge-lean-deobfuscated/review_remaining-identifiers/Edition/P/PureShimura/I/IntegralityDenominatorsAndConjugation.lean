/- Reading edition
Clears denominators of algebraic matrices, combines coprime integrality witnesses,
controls valuations of scaled vectors, and transports torus data through integral
conjugation while preserving minimal polynomials and dimensions.
-/

import P.PureShimura.C.CommutationBaseChangeAndLogBounds
import P.PureShimura.L.LocalChartRetractionCompat
import P.PureShimura.P.PadicLogarithmOfAutomorphisms

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
open Matrix NumberField Module L PadicLevelBounds.AdelicCongruence B Filter Topology
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel DiscriminantBoundOfDefinition PolynomialBoundOfLogDescent)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open GeometricPointStabilizers.R (supported_on_mono integralSize_mono2 forwardStep_mono span_le_of_real_mem conj_mem_degreeBlock bracket_mem_complexSpan mem_degreeBlock2 complexMatrix_mulVec_ratToComplex map_mulVec2 complexMatrix_map_ringEquiv)
open PadicLevelBounds (Val RationalPeriodMap Place2 padicVal)
open PureShimura2.LT (hLowBound3 ad_ratToComplex ratToComplex_ad_mulVec)
open SubdataAndModularForms (hMem8)
open scoped IntermediateField
open PadicLevelBounds (IsIntegralWithDenom productCoeff Condition)
section
variable {n n' : ℕ} {a b : Type}
theorem exists_nat_smul_integral {ι : Type} [Fintype ι] {z : ι → ℂ} (h : ∀ i, IsAlgebraic ℚ (z i)) : ∃ N : ℕ, 0 < N ∧ AllIntegral ((N : ℂ) • z) := by
  choose d d0 d1 using fun i => ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 (h i)).exists_integral_multiple
  refine ⟨(∏ i, d i).natAbs, Int.natAbs_pos.2 (Finset.prod_ne_zero_iff.2 fun p _ => d0 p), fun i => ?_⟩
  obtain ⟨c, hc⟩ := Int.dvd_natAbs.2 (Finset.dvd_prod_of_mem d (Finset.mem_univ i))
  have := (d1 i).smul c
  rw [smul_smul, mul_comm, ← hc] at this
  simpa using this
theorem isAlgebraic_of_isIntegral_mul {N : ℕ} {z : ℂ} (o : 0 < N) (h : IsIntegral ℤ (N * z)) : IsAlgebraic ℚ z :=
  (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 (.of_mul (mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 o.ne')) (isAlgebraic_natCast N) h.isAlgebraic)
theorem isIntegral_of_coprime_multiples {M N : ℕ} {z : ℂ} (c : M.Coprime N) (p : IsIntegral ℤ (M * z)) (q : IsIntegral ℤ (N * z)) : IsIntegral ℤ z := by
  obtain ⟨u, w, e⟩ := Nat.isCoprime_iff_coprime.2 c
  convert (p.smul u).add (q.smul w) using 1
  have := congrArg (Int.cast : ℤ → ℂ) e
  push_cast at this
  rw [zsmul_eq_mul, zsmul_eq_mul, ← mul_assoc, ← mul_assoc, ← add_mul, this, one_mul]
theorem integral_smul_mulVec [Fintype b] {M N : ℕ} {A : Matrix a b ℂ} {x : b → ℂ} (p : IsIntegralWithDenom M A) (q : AllIntegral ((N : ℂ) • x)) :
    AllIntegral (((M * N : ℕ) : ℂ) • A *ᵥ x) := fun i => by
  rw [Nat.cast_mul, mul_smul, ← mulVec_smul, ← smul_mulVec]
  exact IsIntegral.sum _ fun j _ => (p i j).mul (q j)
theorem integral_complexMatrix_intMatrix (A : SquareMatrix n ℤ) : IsIntegralWithDenom 1 (hMem8 (queryKey A)) := fun i j => by simpa [hMem8, queryKey] using isIntegral_intCast (R := ℤ) (B := ℂ) (A i j)
theorem valuation_bound_of_integral_smul2 (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) (v : Val ℂ) {M N : ℕ} {x : a → ℂ} (p : AllIntegral ((M : ℂ) • x)) (d : M ∣ N) (o : 0 < N) : PadicLevelBounds.logT v (v.ν N)⁻¹ x := fun i => by
  obtain ⟨c, rfl⟩ := d
  rw [← mul_one (_)⁻¹, le_inv_mul_iff₀ (v.ν.pos (Nat.cast_ne_zero.2 o.ne')), ← map_mul, Nat.cast_mul, mul_right_comm]
  exact (projectiveNumerator 3).2.1 v _ ((p i).mul (isIntegral_natCast c))
open Polynomial in
theorem gradedProjector {δ : SquareMatrix n ℚ} (s : (minpoly ℚ δ).Separable) : ∃ N : ℕ, 0 < N ∧ ∀ π ∈ Algebra.adjoin ℂ {hMem8 δ}, π * π = π → IsIntegralWithDenom N π := by
  classical
  have hMinMonic := minpoly.monic (Matrix.isIntegral (hMem8 δ))
  have hMinDvd : minpoly ℂ (hMem8 δ) ∣ (minpoly ℚ δ).map (algebraMap ℚ ℂ) := minpoly.dvd _ _ (by
    rw [aeval_map_algebraMap]
    exact (aeval_algHom_apply (Algebra.ofId ℚ ℂ).mapMatrix δ _).trans (by rw [minpoly.aeval, map_zero]))
  generalize hT : (minpoly ℂ (hMem8 δ)).roots.toFinset = T
  have hRootsVanish : ∀ z ∈ T, ∀ {P}, minpoly ℂ (hMem8 δ) ∣ P → P.eval z = 0 := fun z m P d =>
    (isRoot_of_mem_roots (Multiset.mem_toFinset.1 (hT ▸ m))).dvd d
  let 𝔸 := algebraicClosure ℚ ℂ
  have al : ∀ z ∈ T, z ∈ 𝔸 := fun z m => mem_algebraicClosure_iff.2 ⟨_, s.ne_zero, (eval_map_algebraMap _ z).symm.trans (hRootsVanish z m hMinDvd)⟩
  let 𝓜 := 𝔸.toSubfield.toSubring.matrix.comap (aeval (hMem8 δ) : ℂ[X] →ₐ[ℂ] _).toRingHom
  have c : ∀ z ∈ 𝔸, C z ∈ 𝓜 := fun z m i j => by
    show aeval (hMem8 δ) (C z) i j ∈ 𝔸
    rw [aeval_C, algebraMap_matrix_apply]
    split_ifs
    exacts [m, zero_mem _]
  obtain ⟨N, o, h⟩ := exists_nat_smul_integral (z := fun i : T × _ × _ => aeval (hMem8 δ) (Lagrange.basis T id i.1) i.2.1 i.2.2) fun i =>
    mem_algebraicClosure_iff.1 (𝓜.prod_mem (fun z m => have := al z (Finset.mem_of_mem_erase m)
      mul_mem (c _ (inv_mem (sub_mem (al _ i.1.2) this))) (sub_mem (fun a b => Set.mem_of_eq_of_mem (congrFun₂ (aeval_X (R := ℂ) (hMem8 δ)) a b)
        (SubfieldClass.ratCast_mem 𝔸 _)) (c _ this))) _ _)
  refine ⟨N, o, fun π m e i j => ?_⟩
  rw [Algebra.adjoin_singleton_eq_range_aeval] at m
  obtain ⟨P, rfl⟩ := m
  change aeval _ P * aeval _ P = aeval _ P at e
  change IsIntegral ℤ (N * aeval (hMem8 δ) P i j)
  rw [← aeval_modByMonic_eq_self_of_root (p := P) (minpoly.aeval ℂ (hMem8 δ))] at e ⊢
  rw [Lagrange.eq_interpolate (s := T) (v := id) (f := P %ₘ _) (Set.injOn_id _) ((degree_modByMonic_lt _ hMinMonic).trans_eq (by
    rw [← hT, Multiset.toFinset_card_of_nodup (nodup_roots (s.map.of_dvd hMinDvd)), IsAlgClosed.card_roots_eq_natDegree, degree_eq_natDegree hMinMonic.ne_zero])),
    Lagrange.interpolate_apply, map_sum, Matrix.sum_apply, Finset.mul_sum]
  refine IsIntegral.sum _ fun z m => ?_
  have := hRootsVanish z m (minpoly.dvd _ _ ((map_sub _ _ _).trans (sub_eq_zero.2 ((map_mul _ _ _).trans e))))
  rw [eval_sub, eval_mul, sub_eq_zero] at this
  rw [map_mul, aeval_C, ← Algebra.smul_def, Matrix.smul_apply, smul_eq_mul, mul_left_comm]
  exact IsIntegral.mul ((IsIdempotentElem.iff_eq_zero_or_one.1 this).elim (· ▸ isIntegral_zero) (· ▸ isIntegral_one)) (h (⟨z, m⟩, i, j))
variable {ψ : Matrix (Fin n') (Fin n) ℂ} {e : SquareMatrix n ℂ}
theorem exists_integral_factorization (h : ∀ a, ψ *ᵥ a = 0 → e *ᵥ a = 0) (p : ∀ i j, IsAlgebraic ℚ (ψ i j)) (q : ∀ i j, IsAlgebraic ℚ (e i j)) :
    ∃ (X : Matrix (Fin n) (Fin n') ℂ) (N : ℕ), X * ψ = e ∧ 0 < N ∧ IsIntegralWithDenom N X := by
  obtain ⟨f, hf⟩ := ψ.mulVecLin.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨g, rfl⟩ := f.exists_extend
  have k : e * LinearMap.toMatrix' g * ψ = e := ext_iff_mulVec.2 fun a => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub, LinearMap.toMatrix'_mulVec]
    exact h _ ((mulVec_sub _ _ _).trans (sub_eq_zero.2 (congrArg Subtype.val (LinearMap.congr_fun hf ⟨_, a, rfl⟩))))
  generalize e * LinearMap.toMatrix' g = X at k
  let 𝔸 := algebraicClosure ℚ ℂ
  obtain ⟨φ, u⟩ := (Algebra.linearMap 𝔸 ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Subtype.val_injective)
  obtain ⟨N, o, z⟩ := exists_nat_smul_integral (z := fun i : _ × _ => φ (X i.1 i.2)) fun i => mem_algebraicClosure_iff.1 (φ _).2
  refine ⟨X.map fun x => φ x, N, Matrix.ext fun i j => ?_, o, fun i j => z (i, j)⟩
  refine Eq.trans ?_ (congrArg Subtype.val (LinearMap.congr_fun u ⟨_, mem_algebraicClosure_iff.2 (q i j)⟩))
  show _ = (φ (e i j) : ℂ)
  rw [← k, mul_apply, mul_apply, map_sum, IntermediateField.coe_sum]
  exact Finset.sum_congr rfl fun x _ => by
    rw [mul_comm, mul_comm (X i x)]
    exact (congrArg Subtype.val (φ.map_smul ⟨_, mem_algebraicClosure_iff.2 (p x j)⟩ (X i x))).symm
theorem norm_natCast_eq_one_of_not_dvd4 (v : Val ℂ) (N : ℕ) : v.ν N ≤ 1 := v.add7.apply_natCast_le_one (by simp) (by simp)
theorem exists_scheme_bound_of_orthogonality {v : Val ℂ} {W G π : SquareMatrix n ℂ} {π' : SquareMatrix n' ℂ} {u} {d : ℕ} {r s : ℝ} (h : ψ * W * π = π' * (ψ * W)) (s1 : 1 ≤ s) (hrZeroCond : 0 ≤ r)
    (o : s * (r * (s * s)) ≤ 1) (a : RationalPeriodMap v s ψ) (b : RationalPeriodMap v s π) (c : RationalPeriodMap v r (W - G)) (f : RationalPeriodMap v 1 ((d : ℂ) • π')) (p : PadicLevelBounds.logT v s u)
    (q : PadicLevelBounds.logT v 1 (ψ *ᵥ G *ᵥ u)) : PadicLevelBounds.logT v 1 ((d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u) := by
  have s0 := one_pos.le.trans s1
  have t : ∀ {u}, PadicLevelBounds.logT v (s * s) u → PadicLevelBounds.logT v 1 (ψ *ᵥ (W - G) *ᵥ u) := fun p i =>
    (a.mul_vec_eq_of_cm_fixed_torsion (c.mul_vec_eq_of_cm_fixed_torsion p hrZeroCond (by positivity)) s0 (by positivity) i).trans o
  have k : ψ *ᵥ W *ᵥ π *ᵥ u = π' *ᵥ ψ *ᵥ W *ᵥ u := by simp only [mulVec_mulVec, ← Matrix.mul_assoc, h]
  rw [show (d : ℂ) • ψ *ᵥ G *ᵥ π *ᵥ u = ((d : ℂ) • π') *ᵥ (ψ *ᵥ G *ᵥ u + ψ *ᵥ (W - G) *ᵥ u) + -(d : ℂ) • ψ *ᵥ (W - G) *ᵥ π *ᵥ u by
    rw [sub_mulVec, sub_mulVec, mulVec_sub, mulVec_sub, add_sub_cancel, smul_mulVec, k]; module]
  refine PadicLevelBounds.logT.add (one_mul (1 : ℝ) ▸ f.mul_vec_eq_of_cm_fixed_torsion (q.add (t fun i => (p i).trans (le_mul_of_one_le_left s0 s1))) one_pos.le one_pos.le) fun i => ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul, v.ν.map_neg]
  exact (mul_le_of_le_one_left (v.ν.nonneg _) (norm_natCast_eq_one_of_not_dvd4 v d)).trans (t (b.mul_vec_eq_of_cm_fixed_torsion p s0 s0) i)
variable {l : ℕ} [Fact l.Prime] {L : LieLattice2 n} {L' : LieLattice2 n'}
theorem commute_limit_of_commute (κ : ℚ_[l] →+* ℂ) {p : ℕ} {w W} (h : HasBoundedProjectiveCoords p w W) (o : ∀ j, logT p (3 * l ^ j))
    (c : ∀ M, logT p M → Commute (hMem8 (queryKey (w M).1)) e) : Commute (W.map κ) e := by
  have t : ∀ {A B : SquareMatrix n ℂ}, Commute A e → (∀ i j, B i j = A i j) → Commute B e := fun a b => Matrix.ext b ▸ a
  let V : Submodule ℚ_[l] (SquareMatrix n ℚ_[l]) := ⟨⟨⟨{A | Commute (A.map κ) e}, fun a b => t (a.add_left b) fun _ _ => map_add κ _ _⟩,
    t (.zero_left e) fun _ _ => map_zero κ⟩, fun c A a => t (a.smul_left (κ c)) fun _ _ => map_mul κ _ _⟩
  refine V.closed_of_finiteDimensional.mem_of_tendsto (x := W) (b := atTop) (f := fun j => toPadicSquareMatrix (queryKey (w (3 * l ^ j)).1)) (tendsto_pi_nhds.2 fun a =>
    tendsto_pi_nhds.2 fun b => tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_)
      (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) (Padic.norm_p_lt_one (p := l))))) (.of_forall fun j => t (c _ (o j)) fun _ _ => map_ratCast κ _)
  simpa [norm_sub_rev] using (h _ (o j) a b).trans (padic_norm_natCast_anti_dvd (dvd_mul_left _ _))
theorem exists_logs_intertwining {g : SquareMatrix n ℚ_[l]} {g' : SquareMatrix n' ℚ_[l]} (p : ∃ A, BoxInputIndex L g A) (q : ∃ A, BoxInputIndex L' g' A) {m : ℕ} (o : 0 < m) :
    ∃ A A', BoxInputIndex L g A ∧ BoxInputIndex L' g' A' ∧ ∀ (β : Matrix _ _ ℚ_[l]) a, (∀ j, g' ^ (m * j) *ᵥ β *ᵥ a = β *ᵥ g ^ (m * j) *ᵥ a) →
      ad L' ℚ_[l] A' *ᵥ β *ᵥ a = β *ᵥ ad L ℚ_[l] A *ᵥ a := by
  obtain ⟨⟨A, i, i0, p⟩, A', j, hj0, q⟩ := And.intro p q
  have p := log_limit_scaled (h := g ^ i) (by simpa only [← pow_mul] using p) (m * j)
  have q := log_limit_scaled (h := g' ^ j) (by simpa only [← pow_mul] using q) (m * i)
  simp only [← pow_mul, ← mul_assoc, ← ad_smul] at p q
  refine ⟨_, _, ⟨_, by positivity, p⟩, ⟨_, by positivity, q⟩, fun β a h => tendsto_nhds_unique
    (((continuous_id.matrix_mulVec continuous_const).tendsto _).comp q) (Tendsto.congr (fun k => ?_)
      (((continuous_const.matrix_mulVec (continuous_id.matrix_mulVec continuous_const)).tendsto _).comp p))⟩
  simp only [Function.comp, id, smul_mulVec, mulVec_smul, sub_mulVec, mulVec_sub, one_mulVec]
  rw [show j * m * i * l ^ k = m * (i * j * l ^ k) by ring, h, show i * m * j * l ^ k = m * (i * j * l ^ k) by ring]
end
open PadicLevelBounds.exponentialTransportMatrix (inj normalize_permutation_endpoints compatibility_holds)
open GeometricPointStabilizers.R (semisimple_commutantSpan exists_transfer_level)
section
variable {D : Datum2} {U 𝔱 : RationalSubspace D.n} {y x : Vec2 D.n ℝ}
theorem idealizer_antitone_of_le (minLie : F.MinimalLieDomainProperties) (t : D.IsMinimalLie U y) (u : U ≤ D.partner y) : lieNormalizer D.L (D.partner y) ≤ lieNormalizer D.L U := fun a p => by
  have b : D.partner y ≤ lieNormalizer D.L U := sInf_le ⟨fun x p x' q => mem_normalizer_iff4.2 fun b r => by
    rw [ad_bracket_eq_commutator, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
    exact sub_mem (mem_normalizer_iff4.1 p _ (mem_normalizer_iff4.1 q b r)) (mem_normalizer_iff4.1 q _ (mem_normalizer_iff4.1 p b r)), mem_real_span_iff_rho_add_central.2 fun φ => mem_normalizer_iff4.2
      ((GeometricPointStabilizers.R.compat_iff.1 t.1).2.2 φ)⟩
  refine mem_normalizer_iff4.2 (((minLie D U y).2 t).2.1.ge.trans (Submodule.span_le (p := U.comap (mulVecLin _)).2 ?_))
  rintro _ ⟨x, q, x', r, rfl⟩
  have := add_mem (mem_normalizer_iff4.1 (b (mem_normalizer_iff4.1 p x (u q))) x' r) (neg_mem (mem_normalizer_iff4.1 (b (mem_normalizer_iff4.1 p x' (u r))) x q))
  rwa [← ad_mul_vec_antisymm, ← base_scale_input] at this
theorem hom_mul {α β : SquareMatrix D.n ℚ} (p : D.Hom D α) (q : D.Hom D β) : D.Hom D (α * β) := ⟨harm.mul p.1 q.1, fun y h =>
  Set.mem_of_eq_of_mem ((congrArg (· *ᵥ y) (ratMatrixToReal_mul α β)).trans (mulVec_mulVec _ _ _).symm) (p.2 _ (q.2 y h))⟩
theorem conjugate_torus_data {A A' : SquareMatrix D.n ℤ} {δ : SquareMatrix D.n ℚ} {N : ℕ} (h : D.Hom D (queryKey A)) (h' : D.Hom D (queryKey A')) (e : queryKey A * queryKey A' = 1)
    (t : D.IsAdmissibleExtension 𝔱 x ∧ D.lieCenter 𝔱 = 𝔱 ∧ ∀ a, a ∈ 𝔱 ↔ δ *ᵥ a = a) (d : Lower2 N δ) {tPrime δ'} (p : 𝔱.map (queryKey A).mulVecLin = tPrime)
    (q : queryKey A * δ * queryKey A' = δ') : minpoly ℚ δ' = minpoly ℚ δ ∧ (D.IsAdmissibleExtension tPrime (realMatrix (queryKey A) *ᵥ x) ∧ D.lieCenter tPrime = tPrime ∧ ∀ a, a ∈ tPrime ↔ δ' *ᵥ a = a) ∧
      Lower2 N δ' ∧ finrank ℚ 𝔱 = finrank ℚ tPrime := by
  subst p q
  obtain ⟨hDetFirst, d0, P, Q, hP, hQ⟩ := d
  have z : ∀ X, queryKey (A * X * A') = queryKey A * queryKey X * queryKey A' := fun X => (PadicLevelBounds.HasTaggedMatrixLimit.intMatrix_cast_mul ℚ _ _).trans (congrArg (· * _) (PadicLevelBounds.HasTaggedMatrixLimit.intMatrix_cast_mul ℚ _ _))
  generalize queryKey A = g, queryKey A' = g' at *
  have e' := mul_eq_one_comm.1 e
  have v : ∀ b, g *ᵥ g' *ᵥ b = b := fun b => by rw [mulVec_mulVec, e, one_mulVec]
  have v' : ∀ b, g' *ᵥ g *ᵥ b = b := fun b => by rw [mulVec_mulVec, e', one_mulVec]
  have m : ∀ b, b ∈ 𝔱.map g.mulVecLin ↔ g' *ᵥ b ∈ 𝔱 := fun b => ⟨fun ⟨c, u, f⟩ => f ▸ Set.mem_of_eq_of_mem (v' c) u, fun u => ⟨_, u, v b⟩⟩
  have j : Function.Injective g.mulVec := Function.LeftInverse.injective v'
  refine ⟨minpoly.algEquiv_eq (MulSemiringAction.toAlgEquiv ℚ _ (ConjAct.toConjAct (⟨g, g', e, e'⟩ : (SquareMatrix _ ℚ)ˣ))) δ,
    ⟨⟨h.2 x t.1.1, fun a u b w => (m _).2 (harm.monoElt h'.1 a b ▸ t.1.2.1 _ ((m a).1 u) _ ((m b).1 w)), (map_real_span_mem g).ge ⟨x, t.1.2.2, rfl⟩⟩,
    Submodule.ext fun b => ⟨fun u => (m b).2 (t.2.1.le (mem_centralizer_iff2.2 fun z w => j ?_)), fun u => mem_centralizer_iff2.2 fun z w => ?_⟩, fun b => ?_⟩,
    ⟨hDetFirst, by rwa [det_mul, det_mul, mul_right_comm, ← det_mul, e, det_one, one_mul], _, _, (z P).trans ?_, (z Q).trans ?_⟩,
    (Submodule.equivMapOfInjective g.mulVecLin j 𝔱).finrank_eq⟩
  · rw [harm.monoElt h.1, v, mulVec_zero]; exact mem_centralizer_iff2.1 u _ ⟨z, w, rfl⟩
  · rw [← v (_ *ᵥ b), harm.monoElt h'.1, mem_centralizer_iff2.1 (t.2.1.ge ((m b).1 u)) _ ((m z).1 w), mulVec_zero]
  · rw [m, t.2.2, ← j.eq_iff, v, mulVec_mulVec, mulVec_mulVec]
  · rw [hP, mul_smul_comm, smul_mul_assoc]
  · rw [hQ, mul_smul_comm, smul_mul_assoc, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eq_right_inv e, inv_eq_right_inv e', mul_assoc]
theorem mem_spectrum_iff_exists_eigenvector {n : ℕ} {A : SquareMatrix n ℂ} {z} : z ∈ spectrum ℂ A ↔ ∃ b ≠ 0, z • b = A *ᵥ b := by
  simp only [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, ← exists_mulVec_eq_zero_iff, sub_mulVec,
    Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec, sub_eq_zero]
theorem isAnalyticallyIrreducible_map_mulVecLin (wf : WellFormed) {e K} (s : PadicLevelBounds.Condition D.L e) (c : eligible D.L e (intervalProjection2 e 𝔱)) (f : GaloisCompatibility D.L e (intervalProjection2 e 𝔱) K) {g : SquareMatrix D.n ℚ} (h : harm D.L g)
    (o : IsUnit (hMem8 g)) (k : Commute (hMem8 g) e) : IsAnalyticallyIrreducible D K e (𝔱.map g.mulVecLin) := fun ν m₀ e1 hE2 sp a u₀ => by
  have on := (span_le_of_real_mem (W := 𝔱.map g.mulVecLin) (S := (degreeBlock 𝔱).map (hMem8 g).mulVecLin)).2 fun _ ⟨a, u, e⟩ => e ▸ ⟨_, mem_degreeBlock2 u, complexMatrix_mulVec_ratToComplex g a⟩
  have j := mulVec_injective_iff_isUnit.2 o
  obtain ⟨⟨ν, m, rfl⟩, a, u, rfl⟩ := And.intro (on m₀) (on u₀)
  have t : ∀ b, e *ᵥ hMem8 g *ᵥ b = hMem8 g *ᵥ e *ᵥ b := fun b => by rw [mulVec_mulVec, mulVec_mulVec, k.eq]
  replace e1 : e *ᵥ ν = ν := j ((t ν).symm.trans e1)
  have n : ν ∈ exists_lattice_matrix_factorization D.L e (intervalProjection2 e 𝔱) := ⟨⟨ν, m, e1⟩, fun z hz => by
    obtain ⟨b, hbMem, q⟩ := mem_spectrum_iff_exists_eigenvector.1 hz
    by_cases w : e *ᵥ b = 0
    · rw [← mulVec_mulVec, w, mulVec_zero] at q
      exact ⟨0, ((smul_eq_zero.1 q).resolve_right hbMem).trans Rat.cast_zero.symm⟩
    refine sp z (mem_spectrum_iff_exists_eigenvector.2 ⟨hMem8 g *ᵥ e *ᵥ b, fun r => w (j (r.trans (mulVec_zero _).symm)),
      Eq.trans ?_ ((isHom_intMatrixToReal (Rat.castHom ℂ) h).monoElt _ _)⟩)
    rw [← mulVec_smul, ← mulVec_smul, q, mulVec_mulVec b, ← mul_assoc, ← s.2.2.1 ν e1, mul_assoc, s.1, ← mulVec_mulVec]; rfl⟩
  obtain ⟨_, w⟩ := wf D.n
  refine Set.mem_of_eq_of_mem (t a) (Submodule.mem_comap (f := (hMem8 g).mulVecLin).1 (Submodule.span_le.2 ?_
    ((w D.L e _ (killing_det_ne_zero D.mem) s c).2.1 ν n.1 (fun r => hE2 (r.symm ▸ map_zero _)) ⟨a, u, rfl⟩)))
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨τ, t1, -, t2⟩ := f ω hω
  have := t2 ν n
  rw [one_mulVec, one_mulVec] at this
  exact Submodule.subset_span ⟨τ, mem_fixing_subgroup_iff2.1 t1, ((map_mulVec2 τ _ ν).trans (by rw [complexMatrix_map_ringEquiv, this]; rfl)).symm⟩
end
theorem outputMatrix {S : Scheme2} (lv : F.CanonicalHeights2) (minLie : F.MinimalLieDomainProperties) (estimates_of_bounded_fibers : UnitOrbitFiniteness) (val : DiscreteValueAndLogHeightBounds) (main_step_holds : LocalAlignmentMatrices) (log : LogarithmExistence) (wf : WellFormed) (ta : FixesCombinedOffsets) (exists_iterated_contraction : BoundedSymplecticDiagonalization) (main_statement_of_component_inputs : BoundedDiagonalTorsion)
    (gen : PrimeToPTorsionGeneration) (projectiveNumerator : PadicLevelBounds.BoundedSplitPrimeForPairs) : UniformPeriodBoundReduction S := fun hAux ty D' D => by
  refine ⟨1, ?_⟩
  rintro k y R U t B - gp y' R' U' β e e' ψ F p v σ E d m x w 𝔱 δ ex slotDegree ev ⟨hFrame, r₀, γ, c, f, δ₁, mk, hIgnore, -, sixteenSymplecticForm, hStepLog, -⟩ coordinateTransforms secondFactor m0 H M hMValid
  rw [ev] at mk
  rw [pow_one]
  have htU := gp.map9.1.1
  obtain ⟨hFac, ae, ce, -, hAeExtra, ge⟩ := (main_statement_of_component_inputs D U y htU).2.2 e slotDegree.fac.1
  obtain ⟨_, hGen⟩ := gen D
  obtain ⟨g1, -, g2, hgSpec⟩ := hGen y U t B gp (ty D U y gp.map9.1).1
  have hTorusFixed : D.lieCenter 𝔱 = 𝔱 := Submodule.ext fun b => mem_centralizer_iff2.trans (hIgnore.tor.2.1 b).symm
  obtain ⟨N, hRegN, hReg⟩ := hIgnore.reg.2
  obtain ⟨_, tt⟩ := ta D
  obtain ⟨_, _, _, T⟩ := tt 𝔱 x δ N hIgnore.tor.1 hTorusFixed hIgnore.reg.1 hReg hIgnore.tor.2.2
  obtain ⟨⟨hInst⟩, hReach, -⟩ := exists_iterated_contraction D U y e 𝔱 _ _ _ _ htU slotDegree.fac.1 T (sixteenSymplecticForm.trans (sup_le_sup_left inf_le_left _))
  clear hGen tt T
  have hSlotApply := compatibility_holds slotDegree htU.1.2.1 (semisimple_commutantSpan minLie htU) (semisimple_commutantSpan minLie ex.1)
  have hw : ∀ γ ∈ D.level2 3, D.Hom D (queryKey γ.1) := fun γ u => ((lv D 3).2 γ (((lv D 3).1 γ).1 u).1).2.2
  have hCommute : ∀ M, logT p M → Commute (hMem8 (queryKey (w M).1)) e := fun M u => ge _ (hIgnore.action_entry_compatible M u).1 fun a h => g2.le
    (Submodule.span_le (p := (D.shiftDerivation _).comap (queryKey (w M).1).mulVecLin).2 (by
      rintro _ ⟨a, u1, b, hbU, rfl⟩
      exact Submodule.subset_span ⟨_, (hStepLog M u).2 a u1, _, (hStepLog M u).2 b hbU, harm.monoElt (hw _ (hIgnore.action_entry_compatible M u).1).1 a b⟩) (g2.ge h))
  have cp : ∀ l : ℕ, [Fact l.Prime] → l ≠ p → l.Coprime p := fun l _ => (Nat.coprime_primes Fact.out v.hp.1).2
  have loc : ∀ (l : ℕ) [Fact l.Prime] (u : Place2 l), l ≠ p → ∃ W : SquareMatrix D.n ℂ, IsUnit W ∧ Commute W e ∧
      (∀ M, logT p M → RationalPeriodMap u.toVal (u.ν M) (W - hMem8 (queryKey (w M).1))) ∧ ∀ π ∈ Algebra.adjoin ℂ {hMem8 δ}, π * π = π →
        ∃ π' : SquareMatrix D'.n ℂ, RationalPeriodMap u.toVal 1 ((d : ℂ) • π') ∧ ψ * W * π = π' * (ψ * W) := fun l _ u lp => by
    obtain ⟨W, ap, kw, -, -, fx⟩ := main_step_holds D _ k y R σ p v r₀ γ c E f x w 𝔱 δ δ₁ hFrame mk hIgnore l lp
    have hLog := log _ _ l _ ⟨_, D.mem⟩ (haAux7 R l σ)
    obtain ⟨A, A', a1, a2, a3⟩ := exists_logs_intertwining hLog.1 (log _ _ l _ ⟨_, D'.mem⟩ (haAux7 R' l σ)).1 m0
    obtain ⟨id, hIdApply⟩ := secondFactor.2 l u A' lp a2
    replace hIdApply := hIdApply U' ex
    have cm := commute_limit_of_commute u.κ ap (fun j => ⟨mul_pos three_pos (pow_pos (Fact.out : l.Prime).pos j), dvd_mul_right _ _,
      (cp 3 hFrame.ne).mul_left ((cp l lp).pow_left j)⟩) hCommute
    have hm := isHom_intMatrixToReal u.κ kw.1.2
    have un : IsUnit (W.map u.κ) := kw.1.1.map u.κ.mapMatrix
    have n0 : ∀ {V}, lieNormalizer D.L (D.partner y) ≤ lieNormalizer D.L V → u.κ ∘ A ∈ lieNormalizer D.L (degreeBlock V) := fun h => mem_normalizer_complexify_iff.2 (Submodule.span_mono (Set.image_mono h)
      (mem_normalizer_complexify_iff.1 (mem_normalizer_iff4.2 (ad_map_ringHom u.κ A ▸ mulVec_mem_of_mem_adjoin2 (restrictedStabilizer (matchesActivity_rho R mk) (hAux D _ y γ _ mk (admissible_minimal_subspace htU.1.1)) u.κ) (map_mem_adjoin u.κ (hLog.2 A a1).1)))))
    have hIntertwine : ∀ a ∈ degreeBlock U, ad D'.L ℂ (u.κ ∘ A') *ᵥ hMem8 β *ᵥ a = hMem8 β *ᵥ ad D.L ℂ (u.κ ∘ A) *ᵥ a :=
      (span_le_of_real_mem (S := ((ad D'.L ℂ _).mulVecLin ∘ₗ (hMem8 β).mulVecLin).eqLocus ((hMem8 β).mulVecLin ∘ₗ (ad D.L ℂ _).mulVecLin))).2 fun a h => by
        have := congrArg (u.κ ∘ ·) (a3 (toPadicMatrix β) (indexMap2 a) fun j => (congrArg (_ *ᵥ ·) (PadicLevelBounds.AdelicCongruence.comp_mulVec_eq_map_mulVec2 (Rat.castHom ℚ_[l]) β a)).symm.trans (H l j a h))
        simp only [PadicLevelBounds.AdelicCongruence.comp_mulVec_eq_map_mulVec2, ad_map_ringHom, embed_comp_ratVec, show (toPadicMatrix β).map u.κ = hMem8 β from Matrix.ext fun _ _ => map_ratCast u.κ _] at this
        exact this
    have hKerMap : ∀ z, ad D.L ℂ (u.κ ∘ A) *ᵥ z = 0 → ad D'.L ℂ (u.κ ∘ A') *ᵥ ψ *ᵥ z = 0 := fun z h0 => by
      obtain ⟨a, h, q : e *ᵥ a = e *ᵥ z⟩ := hAeExtra.ge ⟨z, rfl⟩
      have neg_one_zpow_mul_self3 := ce _ (n0 (normalizer_partner_le_normalizer minLie htU gp.map9.1.2.1))
      rw [← normalize_permutation_endpoints slotDegree.psi.1 q, slotDegree.psi.2 a h, mulVec_mulVec, ((main_statement_of_component_inputs D' U' y' ex.1).2.2 e' slotDegree.fac.2).2.2.1 _ hIdApply.1, ← mulVec_mulVec, hIntertwine a h,
        ← slotDegree.psi.2 _ (mem_normalizer_iff4.1 (n0 (idealizer_antitone_of_le minLie htU gp.map9.1.2.1)) a h), ← mulVec_zero ψ, ← h0]
      exact normalize_permutation_endpoints slotDegree.psi.1 (by rw [mulVec_mulVec, mulVec_mulVec, ← neg_one_zpow_mul_self3, ← mulVec_mulVec, ← mulVec_mulVec, q])
    refine ⟨W.map u.κ, un, cm, fun M h i j => ?_, fun π hπ e2 => (estimates_of_bounded_fibers _ _ D.L D'.L _ hInst e e' (ψ * W.map u.κ) (hMem8 δ) _ (killing_det_ne_zero D.mem)
      ⟨hFac, hSlotApply.2.1, ?_, ?_, fun a => ?_⟩ (fun s hs => ⟨ce _ (mem_normalizer_iff4.2 (bracket_mem_complexSpan (fun a u b v => g2.le (Submodule.subset_span
        ⟨a, sixteenSymplecticForm u, b, le_sup_left (a := toFamily2 D U) v, rfl⟩)) s hs)), (span_le_of_real_mem (S := (mulVecLin _).eqLocus LinearMap.id)).2 (fun a h =>
          (complexMatrix_mulVec_ratToComplex δ a).trans (congrArg _ ((hIgnore.tor.2.2 a).1 h))) hs, hIdApply.2.2 _ (slotDegree.fac.2.2.2.prop.2.1 (hSlotApply.2.2.2.1.le ⟨_, mulVec_mulVec s ψ _⟩)) ?_⟩)
      (isHom_intMatrixToReal (Rat.castHom ℂ) hIgnore.reg.1.1) π hπ e2).imp fun π' q => ⟨id π' q.1 q.2.1, q.2.2⟩⟩
    · rw [← padic_cast_map_eq_complex u.κ, ← map_natCast u.κ, u.nm, Matrix.sub_apply, map_apply, map_apply, ← map_sub, u.nm]
      exact ap M h i j
    · rw [Matrix.mul_assoc, cm.eq, ← Matrix.mul_assoc, slotDegree.psi.1]
    · rw [mulVecLin_mul, LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.2 (mulVec_surjective_iff_isUnit.2 un)), hSlotApply.2.2.2.1]
    · rw [Matrix.mul_assoc, hm, mulVec_mulVec, cm.eq, ← mulVec_mulVec, ← Matrix.mul_assoc, hSlotApply.2.2.2.2, mulVec_mulVec, Matrix.mul_assoc]
    rw [← mulVec_mulVec]
    refine hKerMap _ ((mulVec_mulVec _ _ _).trans (conj_mem_degreeBlock (V := ⊥) (fun a h => ?_) s hs))
    rw [← mulVec_mulVec, ← embed_comp_ratVec u.κ, ← PadicLevelBounds.AdelicCongruence.comp_mulVec_eq_map_mulVec2]
    exact (ad_embed_eq_zero_iff _).2 (ad_mulVec_eq_zero_of_fixed a1 (fx a h))
  obtain ⟨N₁, n1, hSep⟩ := gradedProjector hIgnore.sep.1
  obtain ⟨N₂, neg_one_zpow_mul_self3, _, topGram⟩ := exists_transfer_level minLie htU ex.1 slotDegree 1
  rw [one_pow, mul_one] at topGram
  obtain ⟨X, N₃, hX, hXSpec, hXSpec2⟩ := exists_integral_factorization (inj hSlotApply) (fun i j => isAlgebraic_of_isIntegral_mul neg_one_zpow_mul_self3 (topGram i j)) ae
  obtain ⟨n, hn⟩ : ∃ n, n = N₂ * (1 * (N₁ * (1 * (N₃ * 1)))) := ⟨_, rfl⟩
  have n0 : 0 < n := hn ▸ by positivity
  obtain ⟨j, M₁, pM, hMEq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (pow_pos n0 3).ne' p (by omega)
  have hCoprime := (v.hp.1.coprime_iff_not_dvd.2 pM).symm
  have hMMValid : logT p (M * M₁) := ⟨mul_pos hMValid.1 (Nat.pos_of_ne_zero fun h => pM (h ▸ dvd_zero p)), hMValid.2.1.mul_right _, hMValid.2.2.mul_left hCoprime⟩
  obtain ⟨hg, cg, st, hStepLog, lc⟩ := And.intro (hIgnore.action_entry_compatible _ hMMValid).1 (And.intro (hCommute _ hMMValid) (And.intro (hIgnore.step _ hMMValid) (And.intro (hStepLog _ hMMValid).2
    fun (l : ℕ) [Fact l.Prime] u a => (loc l u a).imp fun _ => And.imp_right (And.imp_right (And.imp_left (· _ hMMValid))))))
  clear loc hCommute
  generalize w (M * M₁) = g at *
  have e1 : queryKey g.1 * queryKey g⁻¹.1 = 1 := (cast_integral_matrix_inv_products g).1
  have mm : ∀ A B : SquareMatrix D.n ℚ, hMem8 (A * B) = hMem8 A * hMem8 B := fun _ _ => Matrix.map_mul (f := Rat.castHom ℂ)
  have hMulInv : hMem8 (queryKey g.1) * hMem8 (queryKey g⁻¹.1) = 1 := by rw [← mm, e1]; exact Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have hUnit := IsUnit.of_mul_eq_one _ hMulInv
  obtain ⟨mp, t1, t2, hMapEq⟩ := conjugate_torus_data (hw _ hg) (hw _ (inv_mem hg)) e1 ⟨hIgnore.tor.1, hTorusFixed, hIgnore.tor.2.2⟩ hReg rfl rfl
  have hMapLe : 𝔱.map (queryKey g.1).mulVecLin ≤ toFamily2 D U ⊔ hScaledBound D U t := Submodule.map_le_iff_le_comap.2 fun a h => hStepLog a (sixteenSymplecticForm h)
  rw [← PrimeFiltrationFamily.realMatrix_evalPolynomial_eq_cast] at st
  refine ⟨_, _, _, mp, ⟨t1, ⟨hom_mul (hom_mul (hw _ hg) hIgnore.reg.1) (hw _ (inv_mem hg)), ⟨N, by omega, t2⟩, mp ▸ hMapEq ▸ hIgnore.sep⟩,
    hgSpec _ ⟨t1.1.1, g1.1.2.1, realSpan_le_realSpan_iff.2 hMapLe t1.1.2.2⟩, hMapLe⟩, ⟨d, by omega, secondFactor.1, j, fun π hπ e2 a hA i => ?_⟩,
    isAnalyticallyIrreducible_map_mulVecLin wf hFac hReach coordinateTransforms (hw _ hg).1 hUnit cg, forwardStep_mono st.2 (by omega) (dvd_mul_right _ _), forwardStep_mono st.1 (by omega) (dvd_mul_right _ _)⟩
  obtain ⟨π₀, h0, sc⟩ := semiconj_adjoin (W := hMem8 (queryKey g.1)) (𝒜 := Algebra.adjoin ℂ {hMem8 δ}) (fun _ h => ⟨_, Algebra.self_mem_adjoin_singleton _ _, by
    rw [h, SemiconjBy, mm, mm, mul_assoc, mul_eq_one_comm.1 hMulInv, mul_one]⟩) π hπ
  have e0 : π₀ * π₀ = π₀ := hUnit.mul_left_cancel (by rw [(sc.mul_right sc).eq, e2, sc.eq])
  have hInvApply := integral_smul_mulVec (integral_complexMatrix_intMatrix g⁻¹.1) (integral_smul_mulVec (N := 1) hXSpec2 (by rwa [Nat.cast_one, one_smul]))
  have hApply := hn ▸ integral_smul_mulVec topGram (integral_smul_mulVec (integral_complexMatrix_intMatrix g.1) (integral_smul_mulVec (hSep π₀ h0 e0) hInvApply)) i
  have hMulVecEq : hMem8 (queryKey g.1) *ᵥ hMem8 (queryKey g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = e *ᵥ a := by rw [mulVec_mulVec, hMulInv, one_mulVec, mulVec_mulVec, hX]
  generalize hMem8 (queryKey g⁻¹.1) *ᵥ X *ᵥ ψ *ᵥ a = b, hMem8 (queryKey g.1) = G at hInvApply hApply hMulVecEq sc hUnit cg lc
  have hVecEq : ψ *ᵥ π *ᵥ a = ψ *ᵥ G *ᵥ π₀ *ᵥ b := by
    obtain ⟨u⟩ := (projectiveNumerator 3).1
    obtain ⟨W, un, cm, -, q⟩ := lc 3 u hFrame.ne
    obtain ⟨π', -, q⟩ := q π₀ h0 e0
    have r : e * W * π₀ = X * (π' * (ψ * W)) := by rw [← q, ← hX]; simp only [Matrix.mul_assoc]
    have r : e * π₀ * e = e * π₀ := un.mul_left_cancel (by
      rw [← mul_assoc, ← mul_assoc, cm.eq, r]
      simp only [Matrix.mul_assoc]
      rw [cm.eq, ← Matrix.mul_assoc ψ, slotDegree.psi.1])
    have r : e * π * e = e * π := hUnit.mul_right_cancel (by
      rw [mul_assoc, ← cg.eq, ← mul_assoc, mul_assoc e, ← sc.eq, ← mul_assoc, ← cg.eq, mul_assoc G, mul_assoc G, r])
    exact normalize_permutation_endpoints slotDegree.psi.1 (by rw [mulVec_mulVec b, sc.eq, ← mulVec_mulVec, hMulVecEq, mulVec_mulVec, mulVec_mulVec, mulVec_mulVec, r])
  obtain ⟨j', hVal⟩ := val p (((d : ℂ) • ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) v.hp.1 ((isAlgebraic_natCast d).mul (isAlgebraic_of_isIntegral_mul n0 hApply)) fun l _ u lp => by
    obtain ⟨W, -, -, hW, q⟩ := lc l u lp
    obtain ⟨π', a1, q⟩ := q π₀ h0 e0
    have s0 := u.ν.pos (Nat.cast_ne_zero.2 n0.ne')
    have s1 : u.ν (M * M₁ : ℕ) ≤ u.ν n ^ 3 := by
      rw [← map_pow, ← Nat.cast_pow, hMEq, Nat.cast_mul, Nat.cast_mul, map_mul, map_mul, ← map_natCast u.κ (p ^ j), u.nm,
        Padic.norm_natCast_eq_one_iff.2 ((cp l lp).pow_right j)]
      exact mul_le_mul_of_nonneg_right (norm_natCast_eq_one_of_not_dvd4 u.toVal _) (u.ν.nonneg _)
    refine exists_scheme_bound_of_orthogonality q ((one_le_inv₀ s0).2 (norm_natCast_eq_one_of_not_dvd4 u.toVal _)) (u.ν.nonneg _) ?_ (fun i => valuation_bound_of_integral_smul2 projectiveNumerator _ (topGram i) ⟨_, hn⟩ n0)
      (fun i => valuation_bound_of_integral_smul2 projectiveNumerator _ (hSep π₀ h0 e0 i) ⟨N₂ * N₃, hn.trans (by ring)⟩ n0) hW a1 (valuation_bound_of_integral_smul2 projectiveNumerator _ hInvApply ⟨N₂ * N₁, hn.trans (by ring)⟩ n0)
      (fun i => (projectiveNumerator 3).2.1 _ _ (by rw [hMulVecEq, mulVec_mulVec, slotDegree.psi.1]; exact hA i)) i
    field_simp
    exact s1
  rw [hVecEq]
  simp only [Pi.smul_apply, smul_eq_mul] at hApply hVal ⊢
  refine isIntegral_of_coprime_multiples (hCoprime.pow_right j') ?_ ?_
  · convert (isIntegral_natCast (d * n ^ 2)).mul hApply using 1
    have := congrArg (Nat.cast : ℕ → ℂ) hMEq
    push_cast at this ⊢
    linear_combination (-d * (ψ *ᵥ G *ᵥ π₀ *ᵥ b) i) * this
  · convert (isIntegral_natCast (p ^ j)).mul hVal using 1
    push_cast
    ring
end PureShimura2.EffectiveLieBound.SubstitutionDerivativeSystem
