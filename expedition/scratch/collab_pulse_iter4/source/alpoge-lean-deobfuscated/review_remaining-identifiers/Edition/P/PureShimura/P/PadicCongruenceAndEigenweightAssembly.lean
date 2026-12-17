/- Reading edition
Collects eigenvector, Galois-conjugate polynomial, p-adic congruence and sign-weight
lemmas for rational matrices, and combines them to assemble the main special-point
statement from the listed hypotheses.
-/

import Mathlib
import P.PureShimura.F.FrobeniusWeightHypothesisStatements
import P.PureShimura.G.GaloisRestrictionAndFrobeniusRoots

set_option autoImplicit false
noncomputable section
namespace PureShimura2.hasTranslationInvariantSize
open Matrix Polynomial Datum2
open Transfer4 (RulePiece queryKey Eqv logT coordWeight)
open Top.RealRootApproximation
open Top (TriBits)
open LatticeModel (isAdmissibleTorusPoint isFixedTorusConjugate)


theorem aeval_mulVec_eigen_complex {m : ℕ} {A : SquareMatrix m ℂ} {z : Vec2 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) (Q : ℚ[X]) :
    aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem valuation_pow_sub_lt_one {p : ℕ} (v : RulePiece p) {t s : ℂ} (ht : v.ν t ≤ 1) (hs : v.ν s ≤ 1) (h : v.ν (t - s) < 1) (m : ℕ) :
    v.ν (t ^ m - s ^ m) < 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have e : t ^ (m + 1) - s ^ (m + 1) = t * (t ^ m - s ^ m) + (t - s) * s ^ m := by ring
    rw [e]
    refine add_lt_of_lt_of_lt v.add7 ?_ ?_
    · rw [map_mul]; exact (mul_le_of_le_one_left (v.ν.nonneg _) ht).trans_lt ih
    · rw [map_mul, map_pow]; exact (mul_le_of_le_one_right (v.ν.nonneg _) (pow_le_one₀ (v.ν.nonneg _) hs)).trans_lt h

theorem frobenius_pow_congr {p : ℕ} (v : RulePiece p) (f : ℕ) (a : ℂ) (ha : v.ν a ≤ 1) :
    v.ν ((v.σ ^ f) a - a ^ p ^ f) < 1 ∧ v.ν ((v.σ ^ f) a) = v.ν a := by
  induction f with
  | zero => exact ⟨by simp, rfl⟩
  | succ f ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : (v.σ ^ (f + 1)) a = v.σ ((v.σ ^ f) a) := by rw [pow_succ']; rfl
    have t1 : v.ν ((v.σ ^ f) a) ≤ 1 := h2 ▸ ha
    have s1 : v.ν (a ^ p ^ f) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ (v.ν.nonneg _) ha
    refine ⟨?_, by rw [e, (v.fr _).1, h2]⟩
    have e2 : (v.σ ^ (f + 1)) a - a ^ p ^ (f + 1) =
        (v.σ ((v.σ ^ f) a) - ((v.σ ^ f) a) ^ p) + (((v.σ ^ f) a) ^ p - (a ^ p ^ f) ^ p) := by
      rw [e, pow_succ, pow_mul]; ring
    rw [e2]
    exact add_lt_of_lt_of_lt v.add7 ((v.fr _).2 t1) (valuation_pow_sub_lt_one v t1 s1 h1 p)

theorem isFrobeniusLike_pow {p : ℕ} (v : RulePiece p) {f : ℕ} (hAtZero3 : 0 < f) : IsFrobeniusLike v f (v.σ ^ f) :=
  ⟨hAtZero3, fun a _ ha => (frobenius_pow_congr v f a ha).1⟩


theorem aeval_mulVec_eigen_field {K : Type} [Field K] [Algebra K ℂ] {m : ℕ} {A : SquareMatrix m ℂ} {z : Vec2 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z)
    (Q : K[X]) : aeval A Q *ᵥ z = aeval b Q • z := by
  refine Polynomial.induction_on Q (fun c => ?_) (fun P Q hP hQ => ?_) (fun k c ih => ?_)
  · rw [aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
    rw [Matrix.smul_mulVec, one_mulVec, algebraMap_smul]
  · rw [map_add, map_add, add_mulVec, add_smul, hP, hQ]
  · have e : C c * Polynomial.X ^ (k + 1) = (C c * Polynomial.X ^ k) * Polynomial.X := by ring
    rw [e, map_mul, map_mul (aeval b), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, mul_comm]

theorem complexMap_aeval {m : ℕ} (M : SquareMatrix m ℚ) (Q : ℚ[X]) : normProduct.ratMatrixToComplex (aeval M Q) = aeval (normProduct.ratMatrixToComplex M) Q := by
  have h : ∀ N : SquareMatrix m ℚ, normProduct.ratMatrixToComplex N = (Algebra.ofId ℚ ℂ).mapMatrix N := fun N => by
    ext i j; exact (eq_ratCast (algebraMap ℚ ℂ) (N i j)).symm
  rw [h, h, aeval_algHom_apply]

theorem exists_eigenvector_of_root {m : ℕ} (δ₀ : SquareMatrix m ℚ) {b : ℂ} (hb : b ∈ minpolyRootSet δ₀) : ∃ z : Vec2 m ℂ, z ≠ 0 ∧ normProduct.ratMatrixToComplex δ₀ *ᵥ z = b • z := by
  have hm : aeval b (minpoly ℚ δ₀) = 0 := (mem_rootSet.1 hb).2
  have hc : aeval b (charpoly δ₀) = 0 := by
    obtain ⟨r, hr⟩ := Matrix.minpoly_dvd_charpoly δ₀
    rw [hr, map_mul, hm, zero_mul]
  have e1 : δ₀.map (algebraMap ℚ ℂ) = normProduct.ratMatrixToComplex δ₀ := Matrix.ext fun i j => eq_ratCast (algebraMap ℚ ℂ) (δ₀ i j)
  have : (scalar (Fin m) b - normProduct.ratMatrixToComplex δ₀).det = 0 := by
    rw [← eval_charpoly, ← e1, Matrix.charpoly_map, ← hc, aeval_def, eval_map]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  refine ⟨z, hz, ?_⟩
  rw [sub_mulVec, sub_eq_zero] at e
  rw [← e]
  ext i
  simp [Matrix.scalar_apply, Matrix.mulVec_diagonal]

theorem ad_smul3 {n : ℕ} (L : LieLattice2 n) {R : Type} [CommRing R] (r : R) (v : Vec2 n R) :
    ad L R (r • v) = r • ad L R v := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem ad_complexify_eq_map (D : Datum2) (x : Vec2 D.n ℝ) : ad D.L ℂ (permutationTags x) = (ad D.L ℝ x).map Complex.ofReal := by
  ext i j
  simp [ad, permutationTags, Matrix.sum_apply, Matrix.map_apply]

theorem realMap_fixes_of_fixes_torus (D : Datum2) {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ} (hx : x ∈ project2 𝔱) {δ : SquareMatrix D.n ℚ} (h : ∀ a ∈ 𝔱, δ *ᵥ a = a) :
    realMatrix δ *ᵥ x = x := by
  have e : ∀ a, realMatrix δ *ᵥ countable_algebraicClosure_rat a = countable_algebraicClosure_rat (δ *ᵥ a) := fun a =>
    funext fun i => (RingHom.map_mulVec (Rat.castHom ℝ) δ a i).symm
  have : Submodule.span ℝ (countable_algebraicClosure_rat '' (𝔱 : Set (Vec2 D.n ℚ))) ≤ LinearMap.eqLocus (realMatrix δ).mulVecLin LinearMap.id :=
    Submodule.span_le.2 (by
      rintro _ ⟨a, ha, rfl⟩
      exact LinearMap.mem_eqLocus.2 ((e a).trans (congrArg countable_algebraicClosure_rat (h a ha))))
  exact LinearMap.mem_eqLocus.1 (this hx)

theorem isSpecialPoint_of_admissible (D : Datum2) {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ} (h : LatticeModel.isAdmissibleTorusPoint D 𝔱 x) : D.IsSpecialPoint x := by
  have le : D.partner x ≤ 𝔱 := sInf_le ⟨h.1.2.1, h.1.2.2⟩
  refine ⟨h.1.1, Submodule.span_eq_bot.2 ?_⟩
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact (h.2 b).1 (le hb) a (le ha)

def fixedField2 (τ : IsIntegralAutomorph) : IntermediateField ℚ ℂ where
  carrier := {a | τ a = a}
  mul_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_mul, ha, hb]
  add_mem' {a b} ha hb := by simp only [Set.mem_ofPred_eq] at *; rw [map_add, ha, hb]
  algebraMap_mem' r := (asRatAlgebraEnd τ).commutes r
  inv_mem' a ha := by simp only [Set.mem_ofPred_eq] at *; rw [map_inv₀, ha]

theorem fixedBy_iff_le_fixedField {k : TriBits} {τ : IsIntegralAutomorph} : Invariant2 k τ ↔ k ≤ fixedField2 τ := ⟨fun h _ m => h _ m, fun h a m => h m⟩

theorem card_roots_le {m : ℕ} (δ₀ : SquareMatrix m ℚ) : ((minpoly ℚ δ₀).aroots ℂ).toFinset.card ≤ m :=
  (Multiset.toFinset_card_le _).trans ((card_roots' _).trans (by
    rw [natDegree_map]
    exact (natDegree_le_of_dvd (Matrix.minpoly_dvd_charpoly δ₀) (Matrix.charpoly_monic δ₀).ne_zero).trans
      ((Matrix.charpoly_natDegree_eq_dim δ₀).trans (Fintype.card_fin m)).le))

theorem factorial_pow_fixes_root_field {m : ℕ} (δ₀ : SquareMatrix m ℚ) (σ : IsIntegralAutomorph) : Invariant2 (IntermediateField.adjoin ℚ (minpolyRootSet δ₀)) (σ ^ m.factorial) := by
  refine fixedBy_iff_le_fixedField.2 (IntermediateField.adjoin_le_iff.2 fun b hb => ?_)
  have hS : ∀ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset, σ a ∈ ((minpoly ℚ δ₀).aroots ℂ).toFinset := fun a ha => by
    have h1 : a ∈ (minpoly ℚ δ₀).rootSet ℂ := by rw [rootSet_def]; exact_mod_cast ha
    have := mem_rootSet_of_galois σ h1
    rw [rootSet_def] at this; exact_mod_cast this
  have hb' : b ∈ (minpoly ℚ δ₀).rootSet ℂ := hb
  rw [rootSet_def] at hb'
  exact remaining_condition (card_roots_le δ₀) hS (by exact_mod_cast hb')


abbrev rootFinset {m : ℕ} (δ₀ : SquareMatrix m ℚ) : Finset ℂ := ((minpoly ℚ δ₀).aroots ℂ).toFinset

theorem mem_rootFinset_iff {m : ℕ} {δ₀ : SquareMatrix m ℚ} {b : ℂ} : b ∈ rootFinset δ₀ ↔ b ∈ minpolyRootSet δ₀ := by
  show _ ↔ b ∈ (minpoly ℚ δ₀).rootSet ℂ
  rw [rootSet_def]; exact_mod_cast Iff.rfl

def conjugatePoly {m : ℕ} (δ₀ : SquareMatrix m ℚ) (Q : ℚ[X]) : ℂ[X] := ∏ b ∈ rootFinset δ₀, (Polynomial.X - C (aeval b Q))

theorem aeval_conjugatePoly_eq_zero {m : ℕ} (δ₀ : SquareMatrix m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X]) :
    aeval (normProduct.ratMatrixToComplex (aeval δ₀ Q)) (conjugatePoly δ₀ Q) = 0 := by
  set A := normProduct.ratMatrixToComplex δ₀
  set minpolyC := (minpoly ℚ δ₀).map (algebraMap ℚ ℂ)
  have hA : aeval A minpolyC = 0 := by
    rw [aeval_map_algebraMap, ← complexMap_aeval, minpoly.aeval]; exact Matrix.map_zero _ Rat.cast_zero
  have mon : minpolyC.Monic := (minpoly.monic (Matrix.isIntegral δ₀)).map _
  have nd : minpolyC.roots.Nodup := nodup_roots (hs.map)
  have e : minpolyC = ∏ b ∈ rootFinset δ₀, (Polynomial.X - C b) := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.2 nd]
    exact (IsAlgClosed.splits minpolyC).eq_prod_roots_of_monic mon
  have coordWeight : minpolyC ∣ (conjugatePoly δ₀ Q).comp (Q.map (algebraMap ℚ ℂ)) := by
    rw [e]
    refine Finset.prod_dvd_of_coprime ((pairwise_coprime_X_sub_C (s := id) Function.injective_id).set_pairwise _)
      fun b hb => dvd_iff_isRoot.2 ?_
    rw [IsRoot, eval_comp, conjugatePoly, eval_prod]
    refine Finset.prod_eq_zero hb ?_
    rw [eval_sub, eval_X, eval_C, eval_map_algebraMap, sub_self]
  obtain ⟨r, hr⟩ := coordWeight
  rw [complexMap_aeval, ← aeval_map_algebraMap ℂ (normProduct.ratMatrixToComplex δ₀) Q, ← aeval_comp, hr, map_mul, hA, zero_mul]

theorem det_aeval_ne_zero {m : ℕ} (δ₀ : SquareMatrix m ℚ) (hs : (minpoly ℚ δ₀).Separable) (P : ℚ[X])
    (h : ∀ b ∈ minpolyRootSet δ₀, aeval b P ≠ 0) : (aeval δ₀ P).det ≠ 0 := by
  intro hd
  have : (normProduct.ratMatrixToComplex (aeval δ₀ P)).det = 0 := by
    rw [show normProduct.ratMatrixToComplex (aeval δ₀ P) = (Rat.castHom ℂ).mapMatrix (aeval δ₀ P) from rfl, ← RingHom.map_det, hd, map_zero]
  obtain ⟨z, hz, e⟩ := exists_mulVec_eq_zero_iff.2 this
  have e2 := aeval_mulVec_eigen_field (K := ℂ) (show normProduct.ratMatrixToComplex (aeval δ₀ P) *ᵥ z = (0 : ℂ) • z by rw [e, zero_smul]) (conjugatePoly δ₀ P)
  rw [aeval_conjugatePoly_eq_zero δ₀ hs P, zero_mulVec] at e2
  have e3 : aeval (0 : ℂ) (conjugatePoly δ₀ P) = 0 := by
    by_contra ne
    exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))
  rw [coe_aeval_eq_eval, conjugatePoly, eval_prod, Finset.prod_eq_zero_iff] at e3
  obtain ⟨b, hb, hEval46⟩ := e3
  rw [eval_sub, eval_X, eval_C, zero_sub, neg_eq_zero] at hEval46
  exact h b (mem_rootFinset_iff.1 hb) hEval46


theorem conjugatePoly_galois_invariant {m : ℕ} (δ₀ : SquareMatrix m ℚ) (Q : ℚ[X]) (σ : IsIntegralAutomorph) : (conjugatePoly δ₀ Q).map (σ : ℂ →+* ℂ) = conjugatePoly δ₀ Q := by
  rw [conjugatePoly, Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  refine Finset.prod_bij' (fun b _ => σ b) (fun b _ => σ.symm b) (fun b hb => ?_) (fun b hb => ?_)
    (fun b _ => σ.symm_apply_apply b) (fun b _ => σ.apply_symm_apply b) (fun b _ => ?_)
  · exact mem_rootFinset_iff.2 (mem_rootSet_of_galois σ (mem_rootFinset_iff.1 hb))
  · exact mem_rootFinset_iff.2 (mem_rootSet_of_galois σ.symm (mem_rootFinset_iff.1 hb))
  · show Polynomial.X - C (σ (aeval b Q)) = Polynomial.X - C (aeval (σ b) Q)
    rw [map_aeval_eq_aeval]

theorem int_of_rat_integral {c : ℂ} (h1 : ∃ r : ℚ, (r : ℂ) = c) (h2 : IsIntegral ℤ c) : ∃ y : ℤ, (y : ℂ) = c := by
  obtain ⟨r, rfl⟩ := h1
  have : IsIntegral ℤ r := (isIntegral_algHom_iff (Rat.castHom ℂ).toIntAlgHom (Rat.cast_injective)).1 h2
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
  exact ⟨y, by rw [← hy]; simp⟩

theorem isIntegral_aeval_of_roots {m : ℕ} (δ₀ : SquareMatrix m ℚ) (hs : (minpoly ℚ δ₀).Separable) (Q : ℚ[X])
    (h : ∀ b ∈ minpolyRootSet δ₀, IsIntegral ℤ (aeval b Q)) : IsIntegral ℤ (aeval δ₀ Q) := by
  set G := conjugatePoly δ₀ Q
  have mon : G.Monic := monic_prod_of_monic _ _ fun b _ => monic_X_sub_C _
  have hCoeffIntegral : ∀ n, IsIntegral ℤ (G.coeff n) := by
    have : G ∈ Polynomial.liftsRing (integralClosure ℤ ℂ).toSubring.subtype := by
      refine Subring.prod_mem _ fun b hb => Subring.sub_mem _ ?_ ?_
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (X_mem_lifts _)
      · exact (Polynomial.lifts_iff_liftsRing _ _).1 (C_mem_lifts (integralClosure ℤ ℂ).toSubring.subtype (⟨aeval b Q, h b (mem_rootFinset_iff.1 hb)⟩ : (integralClosure ℤ ℂ).toSubring))
    intro n
    obtain ⟨y, hy⟩ := (lifts_iff_coeff_lifts _).1 ((Polynomial.lifts_iff_liftsRing _ _).2 this) n
    rw [← hy]; exact y.2
  have effective_siegel_of_explicit_bound : ∀ n, ∃ r : ℚ, (r : ℂ) = G.coeff n := fun n => by
    have := mem_of_fixed_by_stabilizer ⊥ (a := G.coeff n) fun σ _ => by
      have e := congrArg (coeff · n) (conjugatePoly_galois_invariant δ₀ Q σ)
      simp only [coeff_map] at e
      exact e
    obtain ⟨r, hr⟩ := IntermediateField.mem_bot.1 this
    exact ⟨r, (eq_ratCast (algebraMap ℚ ℂ) r).symm.trans hr⟩
  have hGLiftsInt : G ∈ Polynomial.lifts (Int.castRingHom ℂ) := (lifts_iff_coeff_lifts _).2 fun n => by
    obtain ⟨y, hy⟩ := int_of_rat_integral (effective_siegel_of_explicit_bound n) (hCoeffIntegral n)
    exact ⟨y, by simpa using hy⟩
  obtain ⟨H, hH, -, hHMonic⟩ := lifts_and_natDegree_eq_and_monic hGLiftsInt mon
  refine ⟨H, hHMonic, ?_⟩
  rw [← aeval_def]
  have inj : Function.Injective (normProduct.ratMatrixToComplex : SquareMatrix m ℚ → SquareMatrix m ℂ) := Matrix.map_injective Rat.cast_injective
  refine inj ?_
  calc normProduct.ratMatrixToComplex (aeval (aeval δ₀ Q) H) = normProduct.ratMatrixToComplex (aeval (aeval δ₀ Q) (H.map (algebraMap ℤ ℚ))) :=
        congrArg normProduct.ratMatrixToComplex (aeval_map_algebraMap ℚ (aeval δ₀ Q) H).symm
    _ = aeval (normProduct.ratMatrixToComplex (aeval δ₀ Q)) ((H.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ)) :=
        (complexMap_aeval _ _).trans (aeval_map_algebraMap ℂ _ _).symm
    _ = aeval (normProduct.ratMatrixToComplex (aeval δ₀ Q)) G := by
        rw [Polynomial.map_map, ← hH, show (algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ) = Int.castRingHom ℂ from RingHom.ext_int _ _]
    _ = normProduct.ratMatrixToComplex 0 := by rw [aeval_conjugatePoly_eq_zero δ₀ hs Q]; exact (Matrix.map_zero _ Rat.cast_zero).symm


theorem eq_zero_of_coprime_divisibility {p : ℕ} (hp : p.Prime) {r : ℚ}
    (h : ∀ M : ℕ, 0 < M → M.Coprime p → ∃ j : ℕ, ∃ a : ℤ, (p : ℚ) ^ j * r = (M : ℚ) * a) : r = 0 := by
  obtain ⟨j, a0, h0⟩ := h 1 one_pos (Nat.coprime_one_left p)
  obtain ⟨M, hM1, hM⟩ := Nat.exists_infinite_primes (a0.natAbs + p + 1)
  have hMCoprimeP : M.Coprime p := (Nat.coprime_primes hM hp).2 (by omega)
  obtain ⟨i, a, h1⟩ := h M hM.pos hMCoprimeP
  have hA0Factor : (a0 : ℚ) = (p : ℚ) ^ j * r := by rw [h0]; push_cast; ring
  have e : (p : ℤ) ^ i * a0 = M * ((p : ℤ) ^ j * a) := by
    have : ((p : ℚ) ^ i * a0 : ℚ) = M * ((p : ℚ) ^ j * a) := by
      calc (p : ℚ) ^ i * a0 = (p : ℚ) ^ j * ((p : ℚ) ^ i * r) := by rw [hA0Factor]; ring
        _ = M * ((p : ℚ) ^ j * a) := by rw [h1]; ring
    exact_mod_cast this
  have coordWeight : (M : ℤ) ∣ a0 := by
    have c : IsCoprime (M : ℤ) ((p : ℤ) ^ i) := by
      have := Nat.isCoprime_iff_coprime.2 (hMCoprimeP.pow_right i); push_cast at this; exact this
    exact c.dvd_of_dvd_mul_left ⟨_, e⟩
  have hA0Zero : a0 = 0 := by
    by_contra ne
    have := Int.natAbs_le_of_dvd_ne_zero coordWeight ne
    simp at this; omega
  rw [hA0Zero, Int.cast_zero] at hA0Factor
  exact (mul_eq_zero.1 hA0Factor.symm).resolve_left (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.ne_zero))

theorem eq_zero_of_all_coprime_congr {n p : ℕ} (hp : p.Prime) {X : SquareMatrix n ℚ} (h : ∀ M, 0 < M → M.Coprime p → Eqv p M X 0) : X = 0 := by
  ext i k
  refine eq_zero_of_coprime_divisibility hp fun M M0 hMDvd2 => ?_
  obtain ⟨j, A, e⟩ := h M M0 hMDvd2
  refine ⟨j, A i k, ?_⟩
  have := congrFun (congrFun e i) k
  simpa [queryKey] using this

theorem congr_add2 {n p M : ℕ} {X Y : SquareMatrix n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X + Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, B, eB⟩ := hY
  refine ⟨i + j, (p : ℤ) ^ j • A + (p : ℤ) ^ i • B, ?_⟩
  rw [sub_zero] at eA eB ⊢
  simp only [queryKey] at *
  ext a b
  have e1 := congrFun (congrFun eA a) b
  have e2 := congrFun (congrFun eB a) b
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.map_apply, smul_eq_mul] at e1 e2 ⊢
  push_cast
  rw [pow_add]
  linear_combination (p : ℚ) ^ j * e1 + (p : ℚ) ^ i * e2

def isPIntegral {n : ℕ} (p : ℕ) (Y : SquareMatrix n ℚ) : Prop := ∃ j : ℕ, ∃ Z : SquareMatrix n ℤ, (p : ℚ) ^ j • Y = queryKey Z

theorem congr_mul_pIntegral {n p M : ℕ} {X Y : SquareMatrix n ℚ} (hX : Eqv p M X 0) (hY : isPIntegral p Y) :
    Eqv p M (Y * X) 0 ∧ Eqv p M (X * Y) 0 := by
  obtain ⟨i, A, eA⟩ := hX
  obtain ⟨j, Z, eZ⟩ := hY
  rw [sub_zero] at eA
  have hz : ∀ B C : SquareMatrix n ℤ, queryKey (B * C) = queryKey B * queryKey C := fun B C => (Int.castRingHom ℚ).mapMatrix.map_mul B C
  refine ⟨⟨j + i, Z * A, ?_⟩, ⟨i + j, A * Z, ?_⟩⟩
  · calc (p : ℚ) ^ (j + i) • (Y * X - 0) = ((p : ℚ) ^ j • Y) * ((p : ℚ) ^ i • X) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = queryKey Z * ((M : ℚ) • queryKey A) := by rw [eZ, eA]
      _ = (M : ℚ) • queryKey (Z * A) := by rw [hz, mul_smul_comm]
  · calc (p : ℚ) ^ (i + j) • (X * Y - 0) = ((p : ℚ) ^ i • X) * ((p : ℚ) ^ j • Y) := by
          rw [sub_zero, smul_mul_smul_comm, pow_add]
      _ = ((M : ℚ) • queryKey A) * queryKey Z := by rw [eA, eZ]
      _ = (M : ℚ) • queryKey (A * Z) := by rw [hz, smul_mul_assoc]


theorem ad_add7 {n : ℕ} (L : LieLattice2 n) {R : Type} [CommRing R] (v w : Vec2 n R) :
    ad L R (v + w) = ad L R v + ad L R w := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem ad_ratCast_int {n : ℕ} (L : LieLattice2 n) (b : Vec2 n ℤ) : ad L ℚ (matrixCentralizer b) = queryKey (ad L ℤ b) := by
  ext i j
  simp only [ad, matrixCentralizer, queryKey, Matrix.map_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul,
    Int.cast_id]

theorem castInt_mulVec {n : ℕ} (U : SquareMatrix n ℤ) (b : Vec2 n ℤ) : queryKey U *ᵥ matrixCentralizer b = matrixCentralizer (U *ᵥ b) :=
  funext fun i => (RingHom.map_mulVec (Int.castRingHom ℚ) U b i).symm

theorem castInt_mul {n : ℕ} (B C : SquareMatrix n ℤ) : queryKey (B * C) = queryKey B * queryKey C := (Int.castRingHom ℚ).mapMatrix.map_mul B C

theorem exists_integral_multiple7 {n : ℕ} (a : Vec2 n ℚ) : ∃ N : ℕ, 0 < N ∧ ∃ a' : Vec2 n ℤ, matrixCentralizer a' = (N : ℚ) • a := by
  refine ⟨∏ i, (a i).den, Finset.prod_pos fun i _ => (a i).den_pos,
    fun i => (((∏ i, (a i).den) / (a i).den : ℕ) : ℤ) * (a i).num, funext fun i => ?_⟩
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem (fun i => (a i).den) (Finset.mem_univ i)
  simp only [matrixCentralizer, Pi.smul_apply, smul_eq_mul]
  rw [hk, Nat.mul_div_cancel_left _ (a i).den_pos]
  push_cast
  rw [← Rat.mul_den_eq_num (a i)]
  ring

theorem congr_cast_sub {n p M : ℕ} {A B : SquareMatrix n ℤ} (h : sameValueAt M A B) : Eqv p M (queryKey A - queryKey B) 0 := by
  choose c hc using fun i j => h i j
  refine ⟨0, Matrix.of c, ?_⟩
  ext i j
  have := hc i j
  simp only [Matrix.sub_apply] at this
  simp [queryKey, Matrix.sub_apply]
  exact_mod_cast this

theorem congr_neg {n p M : ℕ} {X : SquareMatrix n ℚ} (h : Eqv p M X 0) : Eqv p M (-X) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, -A, ?_⟩
  rw [sub_zero] at e ⊢
  rw [smul_neg, e]
  ext i k
  simp [queryKey]

theorem congr_sub {n p M : ℕ} {X Y : SquareMatrix n ℚ} (hX : Eqv p M X 0) (hY : Eqv p M Y 0) : Eqv p M (X - Y) 0 := by
  rw [sub_eq_add_neg]; exact congr_add2 hX (congr_neg hY)

theorem isPIntegral_cast {n p : ℕ} (U : SquareMatrix n ℤ) : isPIntegral p (queryKey U) := ⟨0, U, by rw [pow_zero, one_smul]⟩

theorem isPIntegral_of_congr_one {n p : ℕ} {δ : SquareMatrix n ℚ} {U : SquareMatrix n ℤ} (h : Eqv p 1 δ (queryKey U)) : isPIntegral p δ := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, A + Matrix.of fun i k => (p : ℤ) ^ j * U i k, ?_⟩
  rw [Nat.cast_one, one_smul, smul_sub, sub_eq_iff_eq_add] at e
  rw [e]
  ext i k
  simp [queryKey]

theorem congr_ad_mulVec {n : ℕ} (L : LieLattice2 n) {p M : ℕ} {E : SquareMatrix n ℚ} (h : Eqv p M E 0) (b : Vec2 n ℤ) :
    Eqv p M (ad L ℚ (E *ᵥ matrixCentralizer b)) 0 := by
  obtain ⟨j, A, e⟩ := h
  refine ⟨j, ad L ℤ (A *ᵥ b), ?_⟩
  rw [sub_zero] at e ⊢
  rw [← ad_smul3, ← Matrix.smul_mulVec, e, Matrix.smul_mulVec, ad_smul3, castInt_mulVec, ad_ratCast_int]

theorem ad_equivariance_of_congruences {n p : ℕ} (hp : p.Prime) (L : LieLattice2 n) {δ : SquareMatrix n ℚ} {u : ℕ → SquareMatrix n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (queryKey (u M)))
    (hu : ∀ M, 0 < M → ∀ a : Vec2 n ℤ, sameValueAt M (u M * ad L ℤ a) (ad L ℤ (u M *ᵥ a) * u M)) :
    ∀ a, δ * ad L ℚ a = ad L ℚ (δ *ᵥ a) * δ := by
  have hPDelta : isPIntegral p δ := isPIntegral_of_congr_one (he 1 one_pos (Nat.coprime_one_left p))
  have hb : ∀ b : Vec2 n ℤ, δ * ad L ℚ (matrixCentralizer b) - ad L ℚ (δ *ᵥ matrixCentralizer b) * δ = 0 := fun b => eq_zero_of_all_coprime_congr hp fun M M0 hMDvd2 => by
    have hE : Eqv p M (δ - queryKey (u M)) 0 := by
      obtain ⟨j, A, e⟩ := he M M0 hMDvd2; exact ⟨j, A, by rw [sub_zero]; exact e⟩
    have split : ad L ℚ (δ *ᵥ matrixCentralizer b) = ad L ℚ ((δ - queryKey (u M)) *ᵥ matrixCentralizer b) + ad L ℚ (queryKey (u M) *ᵥ matrixCentralizer b) := by
      rw [← ad_add7, sub_mulVec, sub_add_cancel]
    have key : δ * ad L ℚ (matrixCentralizer b) - ad L ℚ (δ *ᵥ matrixCentralizer b) * δ =
        (queryKey (u M) * ad L ℚ (matrixCentralizer b) - ad L ℚ (queryKey (u M) *ᵥ matrixCentralizer b) * queryKey (u M)) + (δ - queryKey (u M)) * ad L ℚ (matrixCentralizer b)
          - ad L ℚ (queryKey (u M) *ᵥ matrixCentralizer b) * (δ - queryKey (u M)) - ad L ℚ ((δ - queryKey (u M)) *ᵥ matrixCentralizer b) * δ := by
      rw [split]; noncomm_ring
    rw [key]
    have t1 : Eqv p M (queryKey (u M) * ad L ℚ (matrixCentralizer b) - ad L ℚ (queryKey (u M) *ᵥ matrixCentralizer b) * queryKey (u M)) 0 := by
      rw [ad_ratCast_int, castInt_mulVec, ad_ratCast_int, ← castInt_mul, ← castInt_mul]
      exact congr_cast_sub (hu M M0 b)
    refine congr_sub (congr_sub (congr_add2 t1 (congr_mul_pIntegral hE ?_).2) (congr_mul_pIntegral hE ?_).1)
      (congr_mul_pIntegral (congr_ad_mulVec L hE b) hPDelta).2
    · rw [ad_ratCast_int]; exact isPIntegral_cast _
    · rw [castInt_mulVec, ad_ratCast_int]; exact isPIntegral_cast _
  intro a
  obtain ⟨N, hPos13, a', ha'⟩ := exists_integral_multiple7 a
  have := hb a'
  rw [ha', ad_smul3, mulVec_smul, ad_smul3, mul_smul_comm, smul_mul_assoc, ← smul_sub, smul_eq_zero] at this
  exact sub_eq_zero.1 (this.resolve_left (Nat.cast_ne_zero.2 hPos13.ne'))

theorem fixes_int_vector_of_congruences {n p : ℕ} (hp : p.Prime) {δ : SquareMatrix n ℚ} {u : ℕ → SquareMatrix n ℤ}
    (he : ∀ M, 0 < M → M.Coprime p → Eqv p M δ (queryKey (u M))) (b : Vec2 n ℤ)
    (hu : ∀ (M : ℕ) i, 0 < M → (M : ℤ) ∣ (u M *ᵥ b - b) i) : δ *ᵥ matrixCentralizer b = matrixCentralizer b := by
  funext i
  refine sub_eq_zero.1 (eq_zero_of_coprime_divisibility hp fun M M0 hMDvd2 => ?_)
  obtain ⟨j, A, e⟩ := he M M0 hMDvd2
  obtain ⟨w, hw⟩ := hu M i M0
  refine ⟨j, (A *ᵥ b) i + (p : ℤ) ^ j * w, ?_⟩
  have e2 := congrFun (congrArg (· *ᵥ matrixCentralizer b) e) i
  simp only [Matrix.smul_mulVec, sub_mulVec, castInt_mulVec, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at e2
  have hw' : ((u M *ᵥ b) i : ℚ) - b i = M * w := by exact_mod_cast hw
  simp only [matrixCentralizer] at e2 hw' ⊢
  push_cast
  linear_combination e2 + (p : ℚ) ^ j * hw'


theorem ad_kills_torus (D : Datum2) {𝔱 : RationalSubspace D.n} {x : Vec2 D.n ℝ} (h : isAdmissibleTorusPoint D 𝔱 x) {t : Vec2 D.n ℚ} (ht : t ∈ 𝔱) :
    ad D.L ℝ x *ᵥ countable_algebraicClosure_rat t = 0 := by
  let f : Vec2 D.n ℝ →ₗ[ℝ] Vec2 D.n ℝ :=
    { toFun := fun y => ad D.L ℝ y *ᵥ countable_algebraicClosure_rat t
      map_add' := fun y y' => by simp only [ad_add7, add_mulVec]
      map_smul' := fun r y => by simp only [ad_smul3, Matrix.smul_mulVec, RingHom.id_apply] }
  have hq : ∀ s : Vec2 D.n ℚ, ad D.L ℝ (countable_algebraicClosure_rat s) = (ad D.L ℚ s).map (Rat.cast : ℚ → ℝ) := fun s => by
    ext i j; simp [ad, countable_algebraicClosure_rat, Matrix.sum_apply]
  have : Submodule.span ℝ (countable_algebraicClosure_rat '' (𝔱 : Set (Vec2 D.n ℚ))) ≤ LinearMap.ker f := Submodule.span_le.2 (by
    rintro _ ⟨s, hs, rfl⟩
    show ad D.L ℝ (countable_algebraicClosure_rat s) *ᵥ countable_algebraicClosure_rat t = 0
    rw [hq]
    funext i
    exact (RingHom.map_mulVec (Rat.castHom ℝ) (ad D.L ℚ s) t i).symm.trans (by rw [(h.2 t).1 ht s hs]; simp))
  exact this h.1.2.2

theorem ad_cube_eq_neg2 (D : Datum2) {x : Vec2 D.n ℝ} (hx : x ∈ D.X) : ad D.L ℂ (permutationTags x) ^ 3 = -ad D.L ℂ (permutationTags x) := by
  have h := (connectedComponentIn_subset _ _ hx).1
  rw [ad_complexify_eq_map, show (ad D.L ℝ x).map Complex.ofReal = Complex.ofRealHom.mapMatrix (ad D.L ℝ x) from rfl, ← map_pow, h,
    map_neg]

def signOfUnit (s : ℂ) : ℤ := if s = 1 then 1 else if s = -1 then -1 else 0

theorem signOfUnit_int (k : ℤ) (hk : |k| ≤ 1) : signOfUnit (k : ℂ) = k ∧ signOfUnit (-(k : ℂ)) = -k := by
  have := abs_le.1 hk
  have : k = -1 ∨ k = 0 ∨ k = 1 := by omega
  rcases this with rfl | rfl | rfl <;> norm_num [signOfUnit]

theorem abs_signOfUnit_le_one (s : ℂ) : |signOfUnit s| ≤ 1 := by
  unfold signOfUnit; split_ifs <;> norm_num

theorem exists_int_of_cube_eq_neg {t : ℂ} (h : t ^ 3 = -t) : ∃ k : ℤ, |k| ≤ 1 ∧ (k : ℂ) = Complex.I * t ∧ starRingEnd ℂ t = -t := by
  have : t * (t - Complex.I) * (t + Complex.I) = 0 := by linear_combination h - t * Complex.I_sq
  rcases mul_eq_zero.1 this with h1 | h1
  · rcases mul_eq_zero.1 h1 with h2 | h2
    · exact ⟨0, by norm_num, by simp [h2], by simp [h2]⟩
    · rw [sub_eq_zero.1 h2]; exact ⟨-1, by norm_num, by simp, by simp⟩
  · rw [eq_neg_of_add_eq_zero_left h1]; exact ⟨1, by norm_num, by simp, by simp⟩

theorem conj_eigenvector {m : ℕ} {A : SquareMatrix m ℂ} (hA : A.map (starRingEnd ℂ) = A) {z : Vec2 m ℂ} {b : ℂ} (h : A *ᵥ z = b • z) :
    A *ᵥ (fun i => starRingEnd ℂ (z i)) = starRingEnd ℂ b • (fun i => starRingEnd ℂ (z i)) := by
  funext i
  have := RingHom.map_mulVec (starRingEnd ℂ) A z i
  rw [hA, h] at this
  exact this.symm.trans (by simp)

theorem complexMap_conj {m : ℕ} (δ : SquareMatrix m ℚ) : (normProduct.ratMatrixToComplex δ).map (starRingEnd ℂ) = normProduct.ratMatrixToComplex δ := by
  ext i j; simp [normProduct.ratMatrixToComplex]

theorem ad_complexify_conj (D : Datum2) (x : Vec2 D.n ℝ) : (ad D.L ℂ (permutationTags x)).map (starRingEnd ℂ) = ad D.L ℂ (permutationTags x) := by
  rw [ad_complexify_eq_map]; ext i j; simp

theorem inv_eq_conj_of_norm_one {b : ℂ} (h : ‖b‖ = 1) : b⁻¹ = starRingEnd ℂ b := by
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, h]; simp

theorem ad_eigen_weight_of_polynomial (D : Datum2) {x : Vec2 D.n ℝ} (hx : x ∈ D.X) {δ₀ : SquareMatrix D.n ℚ} {charPoly2 : ℂ[X]}
    (hP : D.complexAdjoint x = aeval (normProduct.ratMatrixToComplex δ₀) charPoly2) {z : Vec2 D.n ℂ} {b : ℂ} (hz : z ≠ 0) (h : normProduct.ratMatrixToComplex δ₀ *ᵥ z = b • z) :
    ad D.L ℂ (Complex.I • permutationTags x) *ᵥ z = (signOfUnit (Complex.I * eval b charPoly2) : ℂ) • z ∧
      signOfUnit (Complex.I * eval (starRingEnd ℂ b) charPoly2) = -signOfUnit (Complex.I * eval b charPoly2) := by
  have ev : ∀ {w : Vec2 D.n ℂ} {c : ℂ}, normProduct.ratMatrixToComplex δ₀ *ᵥ w = c • w → ad D.L ℂ (permutationTags x) *ᵥ w = eval c charPoly2 • w := fun {w c} hw => by
    have := aeval_mulVec_eigen_field (K := ℂ) hw charPoly2
    rw [← hP, coe_aeval_eq_eval] at this
    exact this
  have e1 := ev h
  have e3 : (eval b charPoly2) ^ 3 = -eval b charPoly2 := by
    have := aeval_mulVec_eigen_field (K := ℂ) e1 (Polynomial.X ^ 3)
    simp only [map_pow, aeval_X, ad_cube_eq_neg2 D hx, neg_mulVec, e1] at this
    exact smul_left_injective ℂ hz (this.symm.trans (neg_smul _ _).symm)
  obtain ⟨k, hk, hPairBound, hc⟩ := exists_int_of_cube_eq_neg e3
  have hConjNeZero : (fun i => starRingEnd ℂ (z i)) ≠ 0 := fun e => hz (funext fun i => by simpa using congrFun e i)
  have hEval46 := ev (conj_eigenvector (complexMap_conj δ₀) h)
  have hEvalRel := conj_eigenvector (ad_complexify_conj D x) e1
  have hEvalConjNeg : eval (starRingEnd ℂ b) charPoly2 = -eval b charPoly2 := by
    rw [← hc]; exact smul_left_injective ℂ hConjNeZero (hEval46.symm.trans hEvalRel)
  refine ⟨?_, ?_⟩
  · rw [ad_smul3, Matrix.smul_mulVec, e1, smul_smul, ← hPairBound, (signOfUnit_int k hk).1]
  · rw [hEvalConjNeg, mul_neg, ← hPairBound, (signOfUnit_int k hk).1, (signOfUnit_int k hk).2]


theorem aeval_eigen_and_root {m : ℕ} {δ₀ ψ : SquareMatrix m ℚ} {P : ℚ[X]} (hψ : ψ = aeval δ₀ P) {z : Vec2 m ℂ} {b : ℂ} (hz : z ≠ 0)
    (h : normProduct.ratMatrixToComplex δ₀ *ᵥ z = b • z) : normProduct.ratMatrixToComplex ψ *ᵥ z = aeval b P • z ∧ aeval b P ∈ minpolyRootSet ψ := by
  have e1 : normProduct.ratMatrixToComplex ψ *ᵥ z = aeval b P • z := by rw [hψ, complexMap_aeval]; exact aeval_mulVec_eigen_field h P
  refine ⟨e1, mem_rootSet.2 ⟨minpoly.ne_zero (Matrix.isIntegral ψ), ?_⟩⟩
  have e2 := aeval_mulVec_eigen_field e1 (minpoly ℚ ψ)
  rw [← complexMap_aeval, minpoly.aeval, show normProduct.ratMatrixToComplex (0 : SquareMatrix m ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero, zero_mulVec] at e2
  by_contra ne
  exact hz (smul_right_injective _ ne (e2.symm.trans (smul_zero _).symm))

theorem main_assembly_holds2 : GeneralFrobReductionAssembly := by
  classical
  intro _ hOrthogonal hAux sep hTranslation fin good hPolyExists S ord D hData
  obtain ⟨k, instK, hOrderSpec⟩ := ord D hData
  haveI := instK
  obtain ⟨iteratedBound, hIteratedBoundPos, hNLeK⟩ := exists_pow_fixedByStabilizer k
  refine ⟨iteratedBound * D.n.factorial, (S.C D).ζ 3, mul_pos hIteratedBoundPos (Nat.factorial_pos _), ((S.C D).base 3 (by norm_num) dvd_rfl).2,
    fun p v x 𝔱 f u _ hζ cf hPoint hAuxBound => ?_⟩
  have hp : p.Prime := v.hp.1
  obtain ⟨pointIndex, hIn, hkx⟩ := (good D (S.C D)).2 x (isSpecialPoint_of_admissible D hPoint)
  haveI : FiniteDimensional ℚ pointIndex := hIn.2.1
  have hWellFormed := (S.C D).wf _ x x u hAuxBound
  rcases Nat.eq_zero_or_pos f with rfl | hAtZero3
  · refine ⟨1, ⟨⟨fun a => by rw [one_mul, one_mulVec, mul_one], fun y hy => by
      rw [Matrix.map_one _ Rat.cast_zero Rat.cast_one, one_mulVec]; exact hy⟩, by simp, fun a _ => one_mulVec a⟩,
      by rw [pow_zero, one_smul]; exact isIntegral_one, fun M hM => ?_⟩
    have m1 : (S.C D).GaloisCompatibleData (RingEquiv.refl ℂ) x x fun _ => 1 :=
      ((S.C D).one x hPoint.1.1 x _).2 ⟨1, Subgroup.one_mem _, by simp [act2], fun N _ i j => by simp⟩
    have hReflRelation : (S.C D).GaloisCompatibleData (RingEquiv.refl ℂ) x x u := by rw [pow_zero] at hAuxBound; exact hAuxBound
    obtain ⟨hf1, -⟩ := fin D (S.C D) pointIndex x hIn M hM.1
    have cg := hf1 _ _ _ m1 hReflRelation
    obtain ⟨j, A, e⟩ := congr_cast_sub (p := p) cg
    exact ⟨j, A, by rw [sub_zero] at e; rw [← e, show queryKey (1 : SquareMatrix D.n ℤ) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one]⟩
  set τ := v.σ ^ f
  obtain ⟨δ₀, hsep, hSepAux, charPoly2, hPc⟩ := sep D 𝔱 x hPoint
  obtain ⟨N, hPos13, hN⟩ := hOrderSpec 𝔱 x δ₀ hPoint hsep
  obtain ⟨-, -, hTranslateDelta, -⟩ := hTranslation D x hPoint.1.1 δ₀ hsep.1.1.1 hsep.1.2.1 (realMap_fixes_of_fixes_torus D hPoint.1.2.2 hsep.1.2.2)
  haveI : Finite (minpolyRootSet δ₀) := (rootSet_finite _ _).to_subtype
  haveI : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (minpolyRootSet δ₀)) :=
    IntermediateField.finiteDimensional_adjoin fun b hb =>
      (show IsAlgebraic ℚ b from ⟨_, (mem_rootSet.1 hb).1, (mem_rootSet.1 hb).2⟩).isIntegral
  set k' : TriBits := k ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀) ⊔ pointIndex
  have hTauFixZeta : τ ((S.C D).ζ 3) = (S.C D).ζ 3 := pow_mem (S := MulAction.stabilizer IsIntegralAutomorph ((S.C D).ζ 3)) hζ f
  have hTauRestrict : Invariant2 k' τ := by
    obtain ⟨s, hs⟩ := (Dvd.intro _ rfl : iteratedBound ∣ iteratedBound * D.n.factorial).trans cf
    obtain ⟨s', hs'⟩ := (Dvd.intro_left _ rfl : D.n.factorial ∣ iteratedBound * D.n.factorial).trans cf
    have h1 : Invariant2 k τ := by
      show Invariant2 k (v.σ ^ f); rw [hs, pow_mul]; exact (fixingSubgroup k).pow_mem (hNLeK v.σ) s
    have h2 : Invariant2 (IntermediateField.adjoin ℚ (minpolyRootSet δ₀)) τ := by
      show Invariant2 _ (v.σ ^ f); rw [hs', pow_mul]; exact (fixingSubgroup _).pow_mem (factorial_pow_fixes_root_field δ₀ v.σ) s'
    exact fixedBy_iff_le_fixedField.2 (sup_le (sup_le (fixedBy_iff_le_fixedField.1 h1) (fixedBy_iff_le_fixedField.1 h2)) (fixedBy_iff_le_fixedField.1 (hkx τ u hTauFixZeta hAuxBound)))
  let mk : IsIntegralAutomorph → ℕ → SquareMatrix D.n ℤ := fun σ => if σ = τ then u else if h : ∃ w, (S.C D).GaloisCompatibleData σ x x w then h.choose else 1
  have hMkRelation : ∀ σ, Invariant2 k' σ → (S.C D).GaloisCompatibleData σ x x (mk σ) := fun σ hσ => by
    by_cases e : σ = τ
    · simp only [mk, if_pos e]; rw [e]; exact hAuxBound
    · have ex := (hOrthogonal D (S.C D) pointIndex x hIn).2.1 σ fun a m => hσ a (le_sup_right (a := k ⊔ _) m)
      simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
  have hMkRelationOrOne : ∀ σ, (S.C D).GaloisCompatibleData σ x x (mk σ) ∨ mk σ = 1 := fun σ => by
    by_cases e : σ = τ
    · left; simp only [mk, if_pos e]; rw [e]; exact hAuxBound
    · by_cases ex : ∃ w, (S.C D).GaloisCompatibleData σ x x w
      · left; simp only [mk, if_neg e, dif_pos ex]; exact ex.choose_spec
      · right; simp only [mk, if_neg e, dif_neg ex]
  have hMkTau : mk τ = u := if_pos rfl
  let wt : ℂ → ℤ := fun b => signOfUnit (Complex.I * eval b charPoly2)
  obtain ⟨P, hPb, hPe⟩ := hPolyExists D.n N δ₀ wt k' mk hPos13 hsep.2.2.1 inferInstance
    (fun b hb => ⟨(le_sup_left : k ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀) ≤ k') ((le_sup_right : IntermediateField.adjoin ℚ (minpolyRootSet δ₀) ≤ k ⊔ IntermediateField.adjoin ℚ (minpolyRootSet δ₀))
        (IntermediateField.subset_adjoin ℚ (minpolyRootSet δ₀) hb)), hTranslateDelta b hb, abs_signOfUnit_le_one _, by
      obtain ⟨z, hz, hzb⟩ := exists_eigenvector_of_root δ₀ hb
      show signOfUnit (Complex.I * eval b⁻¹ charPoly2) = -signOfUnit (Complex.I * eval b charPoly2)
      rw [inv_eq_conj_of_norm_one (hTranslateDelta b hb)]; exact (ad_eigen_weight_of_polynomial D hPoint.1.1 hPc hz hzb).2⟩)
    (fun M hM => by
      obtain ⟨hf1, E, hFiniteAux, hE⟩ := fin D (S.C D) pointIndex x hIn M hM
      refine ⟨fun σ σ' hσ hσ' => hf1 _ _ _ (hMkRelation _ ((fixingSubgroup k').mul_mem hσ hσ'))
          ((S.C D).mul σ' σ x x x _ _ (hMkRelation σ' hσ') (hMkRelation σ hσ)), fun σ M' hσ hd =>
          ((S.C D).wf _ x x _ (hMkRelation σ hσ)).2.2.2.1 M' M hM hd, E, hFiniteAux, fun σ hσ => ?_⟩
      rcases hMkRelationOrOne σ with hm | e
      · exact hE σ _ hσ hm
      · rw [e]; intro i j; simp)
    (fun q w hq hw => by
      have hfw : Invariant2 k' w.σ := hw.perm_apply_eq_of_fixes_torsion
      obtain ⟨ψ, hψ, hPsiAux, hψs⟩ := hN q w (mk w.σ) hq (hw.mono le_sup_left) (hMkRelation _ hfw)
      obtain ⟨P', hP'⟩ := hSepAux ψ hψ
      obtain ⟨-, -, hTranslatePsi, -⟩ := hTranslation D x hPoint.1.1 ψ hψ.1.1 hψ.2.1 (realMap_fixes_of_fixes_torus D hPoint.1.2.2 hψ.2.2)
      refine ⟨P', fun b hb => ?_, fun M hM hc => hP' ▸ hPsiAux M hM hc⟩
      obtain ⟨z, hz, hzb⟩ := exists_eigenvector_of_root δ₀ hb
      obtain ⟨e1, e2⟩ := aeval_eigen_and_root hP' hz hzb
      exact ⟨hTranslatePsi _ e2, hψs z _ _ hz (ad_eigen_weight_of_polynomial D hPoint.1.1 hPc hz hzb).1 e1⟩)
    p f v τ hTauRestrict (isFrobeniusLike_pow v hAtZero3)
  rw [hMkTau] at hPe
  have hom := ad_equivariance_of_congruences hp D.L hPe fun M M0 a => (hWellFormed.2.2.2.2 M M0 a).1
  have det := det_aeval_ne_zero δ₀ hsep.2.2.1 P fun b hb h0 => by
    have := (hPb b hb).1; rw [h0, norm_zero] at this; exact zero_ne_one this
  have hfix : ∀ a ∈ 𝔱, aeval δ₀ P *ᵥ a = a := fun a ha => by
    obtain ⟨N', hScale, a', ha'⟩ := exists_integral_multiple7 a
    have mt : matrixCentralizer a' ∈ 𝔱 := by rw [ha']; exact 𝔱.smul_mem _ ha
    have := fixes_int_vector_of_congruences hp hPe a' fun M i M0 => hAux D (S.C D) τ x u hAuxBound a' (ad_kills_torus D hPoint mt) M i M0
    rw [ha', mulVec_smul] at this
    exact smul_right_injective _ (Nat.cast_ne_zero.2 hScale.ne') this
  obtain ⟨iso, -⟩ := hTranslation D x hPoint.1.1 _ hom det (realMap_fixes_of_fixes_torus D hPoint.1.2.2 hfix)
  refine ⟨aeval δ₀ P, ⟨iso.2.2, det, hfix⟩, ?_, fun M hM => hPe M hM.1 hM.2.2⟩
  have e : (p : ℚ) ^ f • aeval δ₀ P = aeval δ₀ (C ((p : ℚ) ^ f) * P) := by
    rw [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [e]
  refine isIntegral_aeval_of_roots δ₀ hsep.2.2.1 _ fun b hb => ?_
  rw [map_mul, aeval_C]
  convert (hPb b hb).2 using 2
  simp

end PureShimura2.hasTranslationInvariantSize
