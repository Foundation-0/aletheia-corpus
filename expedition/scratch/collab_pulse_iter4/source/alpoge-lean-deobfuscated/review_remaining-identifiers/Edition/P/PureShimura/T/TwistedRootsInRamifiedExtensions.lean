/- Reading edition
Works in an extension with a uniformizer v and root of unity ζ, defining twisted roots
ζ^i·v permuted by an automorphism τ and showing τ-fixed diagonal conjugates and power sums
descend to the base.
-/

import P.PureShimura.C.CongruenceApproximationInRamifiedExtensions
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
open Matrix PureShimura2.L SecondAuxIndex IsLocalRing Polynomial
open Transfer4 (WeightedLieData)
open LatticeModel (AdmissibleSubspaceSequence)
variable {n l : ℕ} {H : WeightedLieData n l} {Λ : AuxVar2 l} {ν μ : Fin l → ℤ}
@[to_additive sum_range_shift_of_end_eq_start]
theorem shift {M : Type} [CommMonoid M] {e : ℕ} (f : ℕ → M) (h : f e = f 0) :
    ∏ i ∈ Finset.range e, f (i + 1) = ∏ i ∈ Finset.range e, f i := by
  cases e with
  | zero => rfl
  | succ e => rw [Finset.prod_range_succ, h, Finset.prod_range_succ']
theorem exists_frobenius_compatible_eval {R σ : Type} [CommRing R] [Fintype σ] (S : Subring R) (x : σ → R) (a : ∀ j, ∑ i, x i ^ (j + 1) ∈ S)
    (b : ∀ N : ℕ, 0 < N → N ≤ Fintype.card σ → ∀ y : R, N * y ∈ S → y ∈ S) (j) : (∏ i, (X - C (x i))).coeff j ∈ S := by
  classical
  have k : ∀ N ≤ Fintype.card σ, MvPolynomial.aeval x (MvPolynomial.esymm σ ℤ N) ∈ S := fun N => by
    induction N using Nat.strong_induction_on with
    | _ N ih =>
    intro h
    obtain rfl | z := N.eq_zero_or_pos
    · simp
    have := congrArg (MvPolynomial.aeval x) (MvPolynomial.mul_esymm_eq_sum σ ℤ N)
    simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum, MvPolynomial.aeval_X] at this
    refine b N z h _ (this ▸ mul_mem (pow_mem (neg_mem (one_mem _)) _) (sum_mem fun c m => ?_))
    obtain ⟨c1, c2⟩ := Finset.mem_filter.1 m
    replace c1 := Finset.HasAntidiagonal.mem_antidiagonal.1 c1
    refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (ih _ c2 (by omega))) ?_
    rw [show c.2 = c.2 - 1 + 1 by omega]
    exact a _
  rcases subsingleton_or_nontrivial R with _ | _
  · rw [Subsingleton.elim (coeff _ j) 0]
    exact zero_mem S
  rw [show ∏ i, (X - C (x i)) = ((Finset.univ.val.map x).map fun r => X - C r).prod by rw [Multiset.map_map]; rfl]
  rcases le_or_gt j (Finset.univ.val.map x).card with h | h
  · rw [Multiset.prod_X_sub_C_coeff _ h, ← MvPolynomial.aeval_esymm_eq_multiset_esymm σ ℤ]
    exact mul_mem (pow_mem (neg_mem (one_mem _)) _) (k _ (by simp))
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_multiset_prod_X_sub_C_eq_card])]
    exact zero_mem S
section
variable {R : Type} [CommRing R] {A : Subring R}
theorem weyl_mul_diagonal_comm {g : SquareMatrix n R} {w} (h : WittMultiIndex H w g) {f f' : (Fin l → ℤ) → R} (e : ∀ v, f' (w v) = f v) :
    g * diagonal (fun a => f (H.wt a)) = diagonal (fun a => f' (H.wt a)) * g := Matrix.ext fun a b => by
  rw [mul_diagonal, diagonal_mul]
  by_cases k : H.wt a = w (H.wt b)
  · rw [k, e, mul_comm]
  · rw [h a b k, zero_mul, mul_zero]
theorem mem_G_unipotent_mul_torus {g : SquareMatrix n R} (h : g ∈ G H Λ A) : ∃ e ∈ U H A Λ, ∃ t ∈ T H A, g = e * t :=
  SecondAuxIndex.G_induction (P := fun g => ∃ e ∈ U H A Λ, ∃ t ∈ T H A, g = e * t)
    (fun u a => ⟨1, one_mem _, _, mem_torus_iff.2 ⟨u, a, rfl⟩, (one_mul _).symm⟩)
    (fun _ a b _ d => ⟨_, SecondAuxIndex.rootElt_mem_U a b d, 1, one_mem _, (mul_one _).symm⟩) (by
      rintro _ _ ⟨e, a, t, b, rfl⟩ ⟨e', a', t', b', rfl⟩
      obtain ⟨y, c, d⟩ := torus_mul_unipotent_eq b a'
      exact ⟨_, mul_mem a c, _, mul_mem b b', by rw [mul_assoc, ← mul_assoc t, d, mul_assoc, mul_assoc]⟩) h
theorem w0 (γ : TaggedIndex H R[X]) {g : SquareMatrix n R[X]} (h : g ∈ G H Λ ⊤) (b : ∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) {v : R}
    (k : ∀ i j, H.wt i ⬝ᵥ μ < H.wt j ⬝ᵥ μ → X - C v ∣ g i j) (i j) : (X - C v) ^ (H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ).toNat ∣ g i j := by
  obtain ⟨g', -, e⟩ := G_le_units γ h
  have d1 : ∀ M N : SquareMatrix n R[X], (M * N).map derivative = M.map derivative * N + M * N.map derivative := fun M N =>
    Matrix.ext fun a b => by simp only [map_apply, Matrix.mul_apply, Matrix.add_apply, map_sum, derivative_mul, Finset.sum_add_distrib]
  have d2 : ∀ y : Vec2 n R[X], (ad H.L R[X] y).map derivative = ad H.L R[X] fun i => derivative (y i) := fun y =>
    Matrix.ext fun a b => by simp [PureShimura2.ad, Matrix.sum_apply, derivative_sum]
  obtain ⟨y, hy⟩ := γ.tripleUltrafilter (δ := g.map derivative * g') fun s => by
    have := congrArg (fun M => M.map derivative * g') (isHomogeneous_of_mem γ h (g' *ᵥ Pi.single s 1))
    have f := (d1 g g').symm.trans (congrArg (fun M => M.map derivative) e)
    simp only [d1, d2, mulVec_mulVec, e, one_mulVec] at this
    rw [show (fun i => derivative ((g' *ᵥ Pi.single s 1) i)) = g'.map derivative *ᵥ Pi.single s 1 from by
        rw [mulVec_single_one, mulVec_single_one]; rfl,
      show (fun i => derivative ((Pi.single s 1 : Vec2 n R[X]) i)) = 0 from funext fun i => by by_cases z : i = s <;> simp [z],
      ad_zero, zero_mul, zero_add, isHomogeneous_of_mem γ h, add_mul, mul_assoc, mul_assoc, mul_assoc, e, mul_one, ← (isHomogeneous_of_mem γ h).inv2 e, mulVec_mulVec,
      eq_neg_of_add_eq_zero_right (f.trans (Matrix.ext fun a b => by by_cases z : a = b <;> simp [z])), neg_mulVec,
      ad_neg] at this
    rw [← this, mul_assoc]
    abel
  have hWeightIBounds := abs_le.1 (b i)
  have hWeightJBounds := abs_le.1 (b j)
  obtain z | z | z : (H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ).toNat = 0 ∨ H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = 1 ∨ H.wt j ⬝ᵥ μ - H.wt i ⬝ᵥ μ = 2 := by omega
  · rw [z, pow_zero]; exact one_dvd _
  · rw [z]; exact (pow_one _).dvd.trans (k i j (by omega))
  have : X - C v ∣ g.map derivative i j := by
    rw [← mul_one (g.map _), ← mul_eq_one_comm.1 e, ← mul_assoc, hy, Matrix.mul_apply]
    refine Finset.dvd_sum fun s _ => (lt_or_ge (H.wt s ⬝ᵥ μ) (H.wt j ⬝ᵥ μ)).elim (fun f => (k s j f).mul_left _) fun f => ?_
    rw [ad_mem_graded_of_support (S := Set.range H.wt) (fun i f => (f ⟨i, rfl⟩).elim) i s (fun ⟨c, q⟩ => by
      have := abs_le.1 (b c)
      rw [q, sub_dotProduct] at this
      omega), zero_mul]
    exact dvd_zero _
  obtain ⟨q, f⟩ := k i j (by omega)
  rw [map_apply, f, derivative_mul, derivative_X_sub_C, one_mul, dvd_add_left (dvd_mul_right _ _)] at this
  rw [z, f]
  exact (sq _).dvd.trans (mul_dvd_mul_left _ this)
def powAct {ϱ rhoInv : SquareMatrix n R} (e : ϱ * rhoInv = 1) : (Fin n → R) →+* SquareMatrix n R where
  toFun d := ϱ * diagonal d * rhoInv
  map_one' := (congrArg (· * rhoInv) (mul_one ϱ)).trans e
  map_mul' a b := by
    have : ϱ * diagonal a * rhoInv * (ϱ * diagonal b * rhoInv) = ϱ * (diagonal a * diagonal b) * rhoInv := by
      simp only [mul_assoc, ← mul_assoc rhoInv ϱ, mul_eq_one_comm.1 e, one_mul]
    rw [this, diagonal_mul_diagonal]
    rfl
  map_zero' := by rw [diagonal_zero', mul_zero, zero_mul]
  map_add' a b := by rw [← add_mul, ← mul_add, diagonal_add]; rfl
end
variable {p ε : ℕ} {K F : Type} [Field K] [Field F] (E : AdmissibleSubspaceSequence p ε K F)
theorem wittAdditionPullback {N : ℕ} (h : N.Coprime p) : IsUnit (N : E.W.toSubring) := by
  obtain ⟨a, b, e⟩ : IsCoprime (N : E.W.toSubring) p := h.cast
  refine (isUnit_or_isUnit_of_add_one e).elim isUnit_of_mul_isUnit_right fun u => absurd (isUnit_of_mul_isUnit_right u)
    ((residue_eq_zero_iff10 E.basics2.1 _).2 ?_)
  rw [show ((p : E.W.toSubring) : K) = E.ϖ.1 from E.basics2.2.2.1.symm, Units.inv_mul]
  exact one_mem _
abbrev hIndep12 : E.W →+* F := E.ι.comp E.W.subtype
theorem mem_range_of_fixed_val_bound {a : F} {r : ℤ} (h : E.τ a = a) (k : a * (E.v ^ r).1 ∈ E.O) (b : r < ε) : a ∈ (hIndep12 E).range := by
  obtain ⟨a, rfl⟩ := (E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.2.1 a).1 h
  exact ⟨⟨a, inverseTransport_of_fixing E k b⟩, rfl⟩
theorem down2 {M : SquareMatrix n F} (h : M.map E.τ = M) : ∃ g : SquareMatrix n K, g.map E.ι = M := by
  choose g hg using fun i j => (E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.2.1 _).1 (partitionEntropy h i j)
  exact ⟨of g, Matrix.ext hg⟩
def traceOrthogonalCenter (i : ℕ) : Fˣ := E.ζ ^ i * E.v
theorem twisted_root_zero : traceOrthogonalCenter E 0 = E.v := by simp [traceOrthogonalCenter]
theorem twisted_root_period : traceOrthogonalCenter E ε = traceOrthogonalCenter E 0 := by simp [traceOrthogonalCenter, E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.1]
theorem frobenius_twisted_root_succ (i) : E.τ (traceOrthogonalCenter E i) = traceOrthogonalCenter E (i + 1) := by simp [traceOrthogonalCenter, E.is_galois_of_algebraic_alg_closed.2.2.1, E.is_galois_of_algebraic_alg_closed.2.2.2.1, pow_succ, mul_assoc]
theorem zeta_mem_units : E.ζ ∈ E.O.toSubring.toSubmonoid.units := by
  obtain ⟨r, u, a, e⟩ := (isUniformizer_of_dvr E.basics2.2.1).fac E.ζ
  have h := E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.1
  rw [e, mul_pow, ← zpow_natCast, ← _root_.zpow_mul, mul_eq_one_iff_eq_inv] at h
  have h1 := ((isUniformizer_of_dvr E.basics2.2.1).pow (r * ε)).1 (by rw [h]; exact (pow_mem a ε).2)
  have h2 := ((isUniformizer_of_dvr E.basics2.2.1).pow (-(r * ε))).1 (by rw [_root_.zpow_neg, h, inv_inv]; exact (pow_mem a ε).1)
  rwa [e, (mul_eq_zero.1 (show r * ε = 0 by omega)).resolve_right (ramification_pos E).ne', zpow_zero, one_mul]
theorem exists_scalar_mul_integral_poly : IsPrimitiveRoot E.ζ.1 ε := ⟨by rw [← Units.val_pow_eq_pow_val, E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.1, Units.val_one],
  fun i h => E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.2.2 i (by simp [h])⟩
theorem cusp_factor_counting_bound_holds : X ^ ε - C (p : F) = ∏ i ∈ Finset.range ε, (X - C (traceOrthogonalCenter E i).1) := by
  simpa only [traceOrthogonalCenter, Units.val_mul, Units.val_pow_eq_pow_val] using X_pow_sub_C_eq_prod (exists_scalar_mul_integral_poly E) E.basics2.2.2.2.2.2 E.basics2.2.2.2.1
theorem pow_dvd_eval_zero_of_root_mult {P : E.W[X]} {j : ℕ} (h : (X - C E.v.1) ^ j ∣ P.map (hIndep12 E)) : (p : E.W) ^ j ∣ P.eval 0 := by
  have k : ∀ i, (X - C (traceOrthogonalCenter E i).1) ^ j ∣ P.map (hIndep12 E) := fun i => by
    induction i with
    | zero => rwa [twisted_root_zero]
    | succ i ih =>
      have := Polynomial.map_dvd (E.τ : F →+* F) ih
      rwa [Polynomial.map_map, show (E.τ : F →+* F).comp (hIndep12 E) = hIndep12 E from RingHom.ext fun a =>
        (E.is_galois_of_algebraic_alg_closed.2.2.2.2.2.2.1 _).2 ⟨a.1, rfl⟩, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C, RingHom.coe_coe, frobenius_twisted_root_succ] at this
  have := Finset.prod_dvd_of_coprime (t := Finset.range ε) (fun a b c d f => (isCoprime_X_sub_C_of_isUnit_sub
    (sub_ne_zero.2 fun z => f ((exists_scalar_mul_integral_poly E).pow_inj (Finset.mem_range.1 b) (Finset.mem_range.1 d) (by
      simpa [traceOrthogonalCenter] using z))).isUnit).pow) fun i _ => k i
  rw [Finset.prod_pow, ← cusp_factor_counting_bound_holds, show (X ^ ε - C (p : F)) ^ j = ((X ^ ε - C (p : E.W)) ^ j).map (hIndep12 E) by simp,
    map_dvd_map _ (fun _ _ h => Subtype.ext (E.ι.injective h)) ((monic_X_pow_sub_C _ E.basics2.2.2.2.2.2.ne').pow j)] at this
  replace this := eval_dvd (x := 0) this
  rw [eval_pow, eval_sub, eval_pow, eval_X, eval_C, zero_pow E.basics2.2.2.2.2.2.ne', zero_sub] at this
  exact (pow_dvd_pow_of_dvd (dvd_neg.2 dvd_rfl) j).trans this
def unitPowProd (m : ℕ → Fin l → ℤ) (s : Fin l) : Fˣ := ∏ i ∈ Finset.range ε, (-traceOrthogonalCenter E i) ^ m i s
theorem unit_pow_twisted_product (m : ℕ → Fin l → ℤ) (v) : selectCoordinateBlock (unitPowProd E m) v = ∏ i ∈ Finset.range ε, (-traceOrthogonalCenter E i) ^ (v ⬝ᵥ m i) := by
  simp only [← selectCoordinateBlock_zpow, selectCoordinateBlock, unitPowProd, ← Finset.prod_zpow]
  exact Finset.prod_comm
variable {k ϱ rhoInv : SquareMatrix n F} {w : IntLatticeAut l} {m : ℕ → Fin l → ℤ} (e : ϱ * rhoInv = 1) (hw : WittMultiIndex H w (rhoInv * ϱ.map E.τ))
include hw
theorem twisted_diag_map_fixed {f : (Fin l → ℤ) → F} (h : ∀ v, f (w v) = E.τ (f v)) :
    (powAct e fun a => f (H.wt a)).map E.τ = powAct e fun a => f (H.wt a) := by
  show (ϱ * _ * rhoInv).map _ = ϱ * _ * rhoInv
  rw [Matrix.map_mul, Matrix.map_mul, diagonal_map (map_zero _), ← one_mul (ϱ.map _), ← e, mul_assoc ϱ, mul_assoc ϱ,
    weyl_mul_diagonal_comm hw h, mul_assoc, mul_assoc, mul_assoc, ← Matrix.map_mul, e, Matrix.map_one _ (map_zero _) (map_one _), mul_one,
    mul_assoc]
variable (γ : degreeFactor3 H E.W.toSubring) (hν : ∀ i, |H.wt i ⬝ᵥ ν| ≤ ε) (hk : k ∈ G H Λ E.O.toSubring) (hRhoEq8 : ϱ = H.scale2 ν E.v * k)
  (m1 : ∀ i v, w v ⬝ᵥ m (i + 1) = v ⬝ᵥ m i) (rho_inv_mul_rho : m ε = m 0)
include γ hν hk hRhoEq8 m1 rho_inv_mul_rho
theorem power_sum_diag_mem_range (j : ℕ) : (powAct e fun a => ∑ i ∈ Finset.range ε, (H.wt a ⬝ᵥ m i : ℤ) * (traceOrthogonalCenter E i).1 ^ (j + 1)) ∈ integralMatrices (hIndep12 E).range := by
  have taggedIndex := (degreeFactor_extension E γ).d.toTaggedIndex
  have f := twisted_diag_map_fixed E e hw (f := fun v => ∑ i ∈ Finset.range ε, (v ⬝ᵥ m i : ℤ) * (traceOrthogonalCenter E i).1 ^ (j + 1)) fun v => by
    rw [← sum_range_shift_of_end_eq_start (fun i => (w v ⬝ᵥ m i : ℤ) * (traceOrthogonalCenter E i).1 ^ (j + 1)) (by rw [rho_inv_mul_rho, twisted_root_period])]
    simp only [map_sum, map_mul, map_pow, map_intCast, frobenius_twisted_root_succ, m1]
  have hZetaMem : E.ζ.1 ∈ E.O.toSubring := (zeta_mem_units E).1
  obtain ⟨y, hy⟩ := (mem_ring E γ).d.toTaggedIndex.tripleUltrafilter (ad_degree_commutator fun s => ∑ i ∈ Finset.range ε,
    (m i s : E.O.toSubring) * ((⟨_, hZetaMem⟩ : E.O.toSubring) ^ i * ((⟨_, hZetaMem⟩ : E.O.toSubring) ^ i * ⟨_, (isUniformizer_of_dvr E.basics2.2.1).mem⟩) ^ j))
  replace hy := congrArg (fun M => E.v.1 • E.O.toSubring.subtype.mapMatrix M) hy
  have q : (powAct e fun a => ∑ i ∈ Finset.range ε, (H.wt a ⬝ᵥ m i : ℤ) * (traceOrthogonalCenter E i).1 ^ (j + 1)) =
      ad H.L F (ϱ *ᵥ E.v.1 • fun i => (y i).1) := by
    simp only [SecondAuxIndex.ad_map_ringHom] at hy
    rw [(isHomogeneous_of_mem taggedIndex (hRhoEq8 ▸ mul_mem (SecondAuxIndex.T_le_G (torusElt_mem_torus2 _ _)) (mem_G_of_le le_top hk))).ad_mulVec_eq_conj e, ad_smul]
    refine congrArg (ϱ * · * rhoInv) (Eq.trans ?_ hy)
    rw [degree4, RingHom.mapMatrix_apply, diagonal_map (map_zero _), ← diagonal_smul]
    refine congrArg diagonal (funext fun a => ?_)
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, map_pow, map_intCast, Finset.mul_sum, Int.cast_sum,
      Int.cast_mul, Finset.sum_mul, traceOrthogonalCenter, Units.val_mul, Units.val_pow_eq_pow_val, Subring.subtype_apply]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  rw [q] at f ⊢
  have f2 := sub_eq_zero.1 (taggedIndex.inj ((ad_sub _ _).trans (sub_eq_zero.2 ((SecondAuxIndex.ad_map_ringHom (E.τ : F →+* F) _).symm.trans f))))
  refine mem_entrywise_iff.2 (ad_entry_mem fun a => mem_range_of_fixed_val_bound E (congrFun f2 a) (r := -(1 + H.wt a ⬝ᵥ ν)) ?_ (by have := abs_le.1 (hν a); omega))
  rw [hRhoEq8, mulVec_smul, ← mulVec_mulVec, WeightedLieData.scale2, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, ← mul_assoc, ← Units.val_mul,
    ← _root_.zpow_one_add, mul_right_comm, _root_.zpow_neg, Units.mul_inv, one_mul]
  simp only [mulVec, dotProduct]
  exact sum_mem fun c _ => mul_mem (SecondAuxIndex.G_entries_mem (mem_ring E γ).d.two hk a c) (y c).2
end PureShimura2.FiniteGrowthAlgebra.ChevalleyLocal
