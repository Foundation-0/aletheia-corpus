import Ising.PaperII.Arithmetic.FoldedAlgebra.Roots
import Ising.PaperII.Arithmetic.Supports.Main
import Ising.PaperII.Pressure.Analyticity.Layers
import Ising.PaperII.Arithmetic.SpinReversal.Power
import Ising.PaperII.Arithmetic.SpinReversal.Reduce
import Ising.PaperII.Arithmetic.IsotropicCoefficients.Shell
import Ising.PaperII.DifferentialAlgebra.Layers.Magnetization
import Ising.PaperII.Supplements.Appendices.Closure
import Ising.PaperII.Supplements.Appendices.Convex

set_option autoImplicit false

/-!
# Paper II, appendices G-I: second reading (traces, common letters, closure steps)

Statements and proofs by the second independent reader of 2026-12-17, who read every sentence of the
appendices again. Each docstring names the passage.
-/

open Filter Topology Polynomial
open scoped LaurentPolynomial

namespace Ising3D

universe u

section roots
variable {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]

/-- Multiplication by the class of `p` in `F[X]/(P)`, for a monic `P` with `P(0) = 1` equal to its
reverse, over a field `K` in which `P` splits: the trace of `p(Z)^k` is `Σ p(r)^k` and the norm of
`p(Z)` is `∏ p(r)`, over the zeros `r` of `P` with multiplicity. -/
theorem p2X_aux_trace_norm_roots (P : F[X]) (hm : P.Monic) (h0 : P.coeff 0 = 1)
    (hr : P.reverse = P) (hs : (P.map (algebraMap F K)).Splits) (p : F[X]) :
    algebraMap F K (Algebra.trace F (AdjoinRoot P) (AdjoinRoot.mk P p)) =
        ((P.map (algebraMap F K)).roots.map fun r ↦ eval₂ (algebraMap F K) r p).sum ∧
      algebraMap F K (Algebra.norm F (AdjoinRoot.mk P p)) =
        ((P.map (algebraMap F K)).roots.map fun r ↦ eval₂ (algebraMap F K) r p).prod := by
  classical
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  set f := algebraMap F K with hf
  set PK := P.map f with hPK
  let pb : PowerBasis F (AdjoinRoot P) := AdjoinRoot.powerBasis' hm
  have hdim : pb.dim = P.natDegree := AdjoinRoot.powerBasis'_dim hm
  let m := Algebra.leftMulMatrix pb.basis
  have hmK : PK.Monic := hm.map f
  have h0K : PK.coeff 0 = 1 := by rw [hPK, coeff_map, h0, map_one]
  have hrK : PK.reverse = PK := by
    ext k
    rw [coeff_reverse, hm.natDegree_map, hPK, coeff_map, coeff_map, ← coeff_reverse, hr]
  have hcard : Multiset.card PK.roots = pb.dim := by
    rw [← hs.natDegree_eq_card_roots, hm.natDegree_map, hdim]
  have hrev : (m (AdjoinRoot.root P)).charpolyRev = P := by
    have h := charpoly_leftMulMatrix pb
    have hg : pb.gen = AdjoinRoot.root P := rfl
    rw [hg, AdjoinRoot.minpoly_root hm.ne_zero, hm.leadingCoeff, inv_one, map_one, mul_one] at h
    rw [← Matrix.reverse_charpoly, h, hr]
  have hpow : ∀ (a : AdjoinRoot P) (k : ℕ), f (Algebra.trace F (AdjoinRoot P) (a ^ k)) =
      (((m a).map f) ^ k).trace := by
    intro a k
    have h1 : ((m a).map f) ^ k = (m (a ^ k)).map f := by
      rw [map_pow, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]
    rw [Algebra.trace_eq_matrix_trace pb.basis, h1]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum]
    rfl
  have hZ : ∀ k : ℕ, f (Algebra.trace F (AdjoinRoot P) (AdjoinRoot.root P ^ k)) =
      (PK.roots.map fun r ↦ r ^ k).sum := by
    intro k
    rw [hpow]
    cases k with
    | zero => simp [Matrix.trace_one, hcard]
    | succ k =>
      refine p2C_trace_pow_of_prod _ _ ?_ k
      rw [p2C_mx_charpolyRev_map, hrev]
      exact (p2N_prod_roots PK hmK h0K hrK hs).2.1
  have htr : ∀ q : F[X], f (Algebra.trace F (AdjoinRoot P) (AdjoinRoot.mk P q)) =
      (PK.roots.map fun r ↦ eval₂ f r q).sum := by
    intro q
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ =>
      rw [map_add, map_add, map_add, h₁, h₂, ← Multiset.sum_map_add]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦ (eval₂_add _ _).symm)
    | monomial k a =>
      have h1 : AdjoinRoot.mk P (monomial k a) = a • AdjoinRoot.root P ^ k := by
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X,
          Algebra.smul_def, AdjoinRoot.algebraMap_eq]
      rw [h1, map_smul, smul_eq_mul, map_mul, hZ, ← Multiset.sum_map_mul_left]
      exact congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦ (eval₂_monomial _ _).symm)
  refine ⟨htr p, ?_⟩
  have h2 := p2C_charpolyRev_of_trace_pow ((m (AdjoinRoot.mk P p)).map f)
    (PK.roots.map fun r ↦ eval₂ f r p) fun k ↦ by
      rw [← hpow, ← map_pow, htr, Multiset.map_map]
      refine congrArg Multiset.sum (Multiset.map_congr rfl fun r _ ↦ ?_)
      rw [Function.comp_apply, eval₂_pow]
  have h3 := p2C_coeff_charpolyRev_card ((m (AdjoinRoot.mk P p)).map f)
  have h4 := coeff_multiset_prod_of_natDegree_le
    ((PK.roots.map fun r ↦ eval₂ f r p).map fun a ↦ (1 - C a * X : K[X])) 1 (fun q hq ↦ by
      obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 hq
      compute_degree)
  have h5 : ((PK.roots.map fun r ↦ eval₂ f r p).map fun a ↦ (1 - C a * X : K[X])).map
      (fun q : K[X] ↦ q.coeff 1) = (PK.roots.map fun r ↦ eval₂ f r p).map Neg.neg := by
    rw [Multiset.map_map]
    refine Multiset.map_congr rfl fun r _ ↦ ?_
    rw [Function.comp_apply, coeff_sub, coeff_C_mul, coeff_X_one, mul_one, coeff_one,
      ite_eq_right one_ne_zero, zero_sub]
  rw [Multiset.card_map, Multiset.card_map, mul_one, hcard, h5, Multiset.prod_map_neg,
    Multiset.card_map, hcard] at h4
  rw [h2, Fintype.card_fin, h4] at h3
  rw [Algebra.norm_eq_matrix_det pb.basis]
  have h6 : f (Algebra.leftMulMatrix pb.basis (AdjoinRoot.mk P p)).det =
      ((m (AdjoinRoot.mk P p)).map f).det := by
    rw [RingHom.map_det]; rfl
  rw [h6]
  exact (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) h3).symm
end roots

/-- The class of `2 + Z + Z⁻¹` in `F[Z]/(P)`, `P(0) = 1`, is the class of the polynomial
`2 + Z - (P - 1)/Z`, whose value at a zero `r` of `P` is `2 + r + r⁻¹`. -/
theorem p2X_aux_fold_class {F K : Type*} [Field F] [Field K] [Algebra F K] (P : F[X])
    (h0 : P.coeff 0 = 1) (φ : F[T;T⁻¹] →ₐ[F] AdjoinRoot P) (hφ : ∀ a, φ a = p2N_lau P a) :
    φ (2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) =
        AdjoinRoot.mk P (2 + X - divX P) ∧
      ∀ r : K, r ≠ 0 → eval₂ (algebraMap F K) r P = 0 →
        eval₂ (algebraMap F K) r (2 + X - divX P) = 2 + r + r⁻¹ := by
  have hd := divX_mul_X_add P
  rw [h0, C_1] at hd
  obtain ⟨hu, -, hp, hT⟩ := p2N_lau_spec P (by rw [h0]; exact one_ne_zero)
  constructor
  · have h1 : φ (LaurentPolynomial.T 1) = AdjoinRoot.root P := by
      rw [hφ, ← Polynomial.toLaurent_X, hp, AdjoinRoot.mk_X]
    have h2 : φ (LaurentPolynomial.T (-1)) = Ring.inverse (AdjoinRoot.root P) := by
      have h := hT 1
      rw [pow_one, Nat.cast_one] at h
      rw [hφ, h]
    have h3 : AdjoinRoot.mk P (divX P) * AdjoinRoot.root P = -1 := by
      have h := congrArg (AdjoinRoot.mk P) hd
      rw [map_add, map_mul, AdjoinRoot.mk_X, map_one, AdjoinRoot.mk_self] at h
      linear_combination h
    have h4 : Ring.inverse (AdjoinRoot.root P) = -AdjoinRoot.mk P (divX P) := by
      have h5 := Ring.mul_inverse_cancel _ hu
      linear_combination (-AdjoinRoot.mk P (divX P)) * h5 +
        Ring.inverse (AdjoinRoot.root P) * h3
    rw [map_add, map_add, h1, h2, h4, map_sub, map_add, AdjoinRoot.mk_X, map_ofNat, map_ofNat]
    ring
  · intro r hr hP
    have h := congrArg (eval₂ (algebraMap F K) r) hd
    rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_one, hP] at h
    have h1 : eval₂ (algebraMap F K) r (divX P) = -r⁻¹ := by
      field_simp
      linear_combination h
    rw [eval₂_sub, eval₂_add, eval₂_X, h1, eval₂_ofNat]
    ring

/-- (Appendix G, l.103-115, 228-231, 259-265; Appendix H, l.294-296; G.10, G.29, G.33, H.31) "The
trace formula gives a second proof of the moment identity": in `d` directions `C_{V,n} = (1/2V)
Tr((2 + Z + Z⁻¹)^n)` on `F[Z]/(Q_V(Z, 𝐲))`, which is `C_n^{(d)}(𝐲)` on a stable torus, at all
values `𝐲` in a field of characteristic zero (also `y_d = 1`); and the norm behind "the logarithm
of the norm", `Nm(1 - η (2 + Z + Z⁻¹)) = (Q_V(t, 𝐲)/(1 + t)^V)²`, `η = t/(1 + t)²`. -/
theorem p2X_directional_trace {d : ℕ} (N : Fin d → ℕ) [∀ i, NeZero (N i)] {F : Type*} [Field F]
    [CharZero F]
    [Algebra ℚ F] (y : Fin d → F) (P : F[X]) (hP : P = p2N_QT N X fun i ↦ C (y i)) :
    (∀ n : ℕ, 1 ≤ n → MvPolynomial.aeval y (p2N_CV N n) =
        (2 * ((∏ i, N i : ℕ) : F))⁻¹ * Algebra.trace F (AdjoinRoot P)
          (p2N_lau P ((2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ n))) ∧
    (∀ n : ℕ, 1 ≤ n → (∀ i, 2 * n ≤ N i) → p2N_ev y (p2N_C d n) =
        (2 * ((∏ i, N i : ℕ) : F))⁻¹ * Algebra.trace F (AdjoinRoot P)
          (p2N_lau P ((2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ n))) ∧
    ∀ t : F, 1 + t ≠ 0 → Algebra.norm F (p2N_lau P
        (1 - LaurentPolynomial.C (t / (1 + t) ^ 2) *
          (2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)))) =
      (p2N_QT N t y / (1 + t) ^ (∏ i, N i)) ^ 2 := by
  classical
  obtain ⟨hm, hdeg, h0, -⟩ := p2N_QT_reciprocal N y
  have hr := p2N_QT_field N y
  rw [← hP] at hm hdeg h0 hr
  let K := AlgebraicClosure F
  have hs : (P.map (algebraMap F K)).Splits := IsAlgClosed.splits _
  have hchar : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  have hmap : P.map (algebraMap F K) = p2N_QT N X fun i ↦ C (algebraMap F K (y i)) := by
    rw [hP, p2N_QT_map]
  obtain ⟨φ, hφ⟩ := (p2N_lau_spec P (by rw [h0]; exact one_ne_zero)).2.1
  obtain ⟨hc1, hc2⟩ := p2X_aux_fold_class (K := K) P h0 φ hφ
  have hroot : ∀ r ∈ (P.map (algebraMap F K)).roots,
      eval₂ (algebraMap F K) r (2 + X - divX P) = 2 + r + r⁻¹ := by
    intro r hr'
    have h1 := (mem_roots'.1 hr').2
    rw [IsRoot.def, eval_map] at h1
    refine hc2 r ?_ h1
    rintro rfl
    rw [eval₂_at_zero, h0, map_one] at h1
    exact one_ne_zero h1
  have hA : ∀ n : ℕ, 1 ≤ n → MvPolynomial.aeval y (p2N_CV N n) =
        (2 * ((∏ i, N i : ℕ) : F))⁻¹ * Algebra.trace F (AdjoinRoot P)
          (p2N_lau P ((2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1)) ^ n)) := by
    intro n hn
    apply (algebraMap F K).injective
    have h1 := (p2N_CV_roots N (fun i ↦ algebraMap F K (y i)) (by rw [← hmap]; exact hs) n hn).2
    rw [← hmap] at h1
    have h2 : MvPolynomial.aeval (fun i ↦ algebraMap F K (y i)) (p2N_CV N n) =
        algebraMap F K (MvPolynomial.aeval y (p2N_CV N n)) := by
      have h := MvPolynomial.aeval_algebraMap_apply (R := ℚ) K y (p2N_CV N n)
      exact h
    rw [h2] at h1
    rw [h1, map_mul, map_inv₀, map_mul, map_natCast, map_ofNat, ← hφ, map_pow, hc1, ← map_pow,
      (p2X_aux_trace_norm_roots P hm h0 hr hs _).1]
    congr 2
    refine Multiset.map_congr rfl fun r hr' ↦ ?_
    rw [eval₂_pow, hroot r hr']
  refine ⟨hA, fun n hn hN ↦ ?_, fun t ht ↦ ?_⟩
  · rw [← hA n hn, ← (p2N_directional_C N n hn hN).2.1, p2N_aeval_toQ]
  · apply (algebraMap F K).injective
    set f := algebraMap F K with hf
    have ht' : 1 + f t ≠ 0 := by
      rw [← map_one f, ← map_add]
      exact (map_ne_zero f).2 ht
    have hcl : p2N_lau P (1 - LaurentPolynomial.C (t / (1 + t) ^ 2) *
        (2 + LaurentPolynomial.T 1 + LaurentPolynomial.T (-1))) =
        AdjoinRoot.mk P (1 - C (t / (1 + t) ^ 2) * (2 + X - divX P)) := by
      have hC : φ (LaurentPolynomial.C (t / (1 + t) ^ 2)) =
          AdjoinRoot.mk P (C (t / (1 + t) ^ 2)) := by
        rw [AdjoinRoot.mk_C]
        exact φ.commutes _
      rw [← hφ, map_sub, map_one, map_mul, hc1, hC]
      simp only [map_sub, map_one, map_mul]
    rw [hcl, (p2X_aux_trace_norm_roots P hm h0 hr hs _).2]
    have hmK : (P.map f).Monic := hm.map f
    have h0K : (P.map f).coeff 0 = 1 := by rw [coeff_map, h0, map_one]
    have hrK : (P.map f).reverse = P.map f := by
      rw [hmap]; exact p2N_QT_field N _
    have h1 := p2N_sq_roots (P.map f) hmK h0K hrK hs (f t)
    have hcard : Multiset.card (P.map f).roots = ∏ i, N i := by
      rw [← hs.natDegree_eq_card_roots, hm.natDegree_map, hdeg]
    have h2 : (P.map f).eval (f t) = f (p2N_QT N t y) := by
      rw [eval_map, eval₂_at_apply, hP, p2N_QT_eval]
    have h3 : ((P.map f).roots.map fun r ↦ (1 + f t) ^ 2 - (2 + r + r⁻¹) * f t).prod =
        (1 + f t) ^ (2 * ∏ i, N i) * ((P.map f).roots.map fun r ↦
          eval₂ f r (1 - C (t / (1 + t) ^ 2) * (2 + X - divX P))).prod := by
      have h4 : (P.map f).roots.map (fun r ↦ (1 + f t) ^ 2 - (2 + r + r⁻¹) * f t) =
          (P.map f).roots.map (fun r ↦ (1 + f t) ^ 2 *
            eval₂ f r (1 - C (t / (1 + t) ^ 2) * (2 + X - divX P))) := by
        refine Multiset.map_congr rfl fun r hr' ↦ ?_
        rw [eval₂_sub, eval₂_one, eval₂_mul, eval₂_C, hroot r hr', map_div₀, map_pow, map_add,
          map_one]
        field_simp
      rw [h4, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard, pow_mul]
    rw [h2, h3] at h1
    have h6 : f ((p2N_QT N t y / (1 + t) ^ ∏ i, N i) ^ 2) =
        f (p2N_QT N t y) ^ 2 / (1 + f t) ^ (2 * ∏ i, N i) := by
      rw [map_pow, map_div₀, map_pow, map_add, map_one, div_pow, ← pow_mul, mul_comm _ 2]
    rw [h6, h1, mul_div_cancel_left₀ _ (pow_ne_zero _ ht')]

/-- On the diagonal the box polynomial of a finite set of sites of `ℤ³` is the library's
`exAH_QV`. -/
theorem p2X_aux_QB_diagonal (V : Finset Site) :
    p2N_QB V (X : (ℤ[X])[X]) (fun _ ↦ C X) = exAH_QV V := by
  rw [p2N_QB, p2N_Q, exAH_QV]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have h1 : ∑ i, p2N_ei (p2N_lu 3) S i = (bonds S).card := by
    rw [bonds, Finset.card_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [p2N_ei, Finset.card_filter]
    rfl
  have h2 : ∑ i, p2N_pi (p2N_lu 3) S i = 3 * S.card - (bonds S).card := by
    have h3 : ∑ i, (p2N_pi (p2N_lu 3) S i + p2N_ei (p2N_lu 3) S i) = 3 * S.card := by
      rw [Finset.sum_congr rfl fun i _ ↦ p2N_pi_add_ei _ S i, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul]
    rw [Finset.sum_add_distrib, h1] at h3
    omega
  rw [Finset.prod_pow_eq_pow_sum, h2, ← map_pow, mul_comm, C_mul_X_pow_eq_monomial]

/-- (Appendix G, l.39-42, 218-221; Appendix H, l.284-286; G.04, G.28, H.30) The paper uses the
letters `Q_{abc}`, `H_{abc,m}`, `Z_V`, `ψ_V` both for the isotropic and for the directional model,
"the finite-lattice formula of appendix A gives the same result": at `y_1 = y_2 = y_3 = y` the box
polynomial of appendix G is the one of appendix A, and at equal couplings the partition function
and the pressure of the torus are those of section 2. -/
theorem p2X_common_letters :
    (∀ (a b c m : ℕ), (p2N_QBX (p2N_box ![a, b, c])).map
        (MvPolynomial.aeval fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom = p2J_Qbox a b c ∧
      p2N_ev (fun _ : Fin 3 ↦ (X : ℤ[X])) (p2B_H (p2N_QBX (p2N_box ![a, b, c])) m) =
        p2B_H (p2J_Qbox a b c) m) ∧
    ∀ (L : ℕ) [NeZero L] (K h : ℝ),
      p2N_ZT (fun _ : Fin 3 ↦ L) (fun _ ↦ K) h = exAH_Z L K h ∧
        p2N_psiT (fun _ : Fin 3 ↦ L) (fun _ ↦ K) h = p2E_psi L K h := by
  have hb : ∀ a b c : ℕ, p2N_box ![a, b, c] = box ![a, b, c] := by
    intro a b c
    rw [p2N_box, box]
  have h1 : ∀ a b c : ℕ, (p2N_QBX (p2N_box ![a, b, c])).map
        (MvPolynomial.aeval fun _ : Fin 3 ↦ (X : ℤ[X])).toRingHom = p2J_Qbox a b c := by
    intro a b c
    rw [p2N_QBX_map, p2J_Qbox, ← hb, ← p2X_aux_QB_diagonal]
    congr 1
    funext i
    exact congrArg C (MvPolynomial.aeval_X _ _)
  refine ⟨fun a b c m ↦ ⟨h1 a b c, ?_⟩, fun L _ K h ↦ ?_⟩
  · rw [← h1 a b c, p2B_H_map _ _ (p2O_QBX_coeff_zero _)]
    rfl
  have h2 : p2N_ZT (fun _ : Fin 3 ↦ L) (fun _ ↦ K) h = exAH_Z L K h := by
    rw [p2N_ZT, exAH_Z]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [p2N_wT]
    refine congrArg Real.exp (congrArg (· + h * ∑ x : InfraSite L, spin S x) ?_)
    exact (Finset.mul_sum _ _ _).symm
  refine ⟨h2, ?_⟩
  rw [p2N_psiT, h2, p2E_psi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]

/-- `φ(a) + φ(b) < φ(a + b)` for `a, b > 0`, `φ(s) = (s/3)^{3/2}`. -/
theorem p2X_aux_phi_lt {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    p2Q_phi a + p2Q_phi b < p2Q_phi (a + b) := by
  have h : ∀ x : ℝ, 0 < x → x ^ (3 / 2 : ℝ) = x * x ^ (1 / 2 : ℝ) := by
    intro x hx
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one]
  have ha' : 0 < a / 3 := by positivity
  have hb' : 0 < b / 3 := by positivity
  rw [p2Q_phi, p2Q_phi, p2Q_phi, add_div, h _ ha', h _ hb', h _ (by positivity), add_mul]
  have h1 : (a / 3) ^ (1 / 2 : ℝ) < (a / 3 + b / 3) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow ha'.le (by linarith) (by norm_num)
  have h2 : (b / 3) ^ (1 / 2 : ℝ) < (a / 3 + b / 3) ^ (1 / 2 : ℝ) :=
    Real.rpow_lt_rpow hb'.le (by linarith) (by norm_num)
  exact add_lt_add (mul_lt_mul_of_pos_left h1 ha') (mul_lt_mul_of_pos_left h2 hb')

/-- `Σ φ(p_j) ≤ φ(Σ p_j)` for positive `p_j`, strictly for two or more terms. -/
theorem p2X_aux_phi_sum {ι : Type*} (J : Finset ι) (p : ι → ℕ) (hp : ∀ j ∈ J, 1 ≤ p j) :
    ∑ j ∈ J, p2Q_phi (p j) ≤ p2Q_phi ((∑ j ∈ J, p j : ℕ) : ℝ) ∧
      (2 ≤ J.card → ∑ j ∈ J, p2Q_phi (p j) < p2Q_phi ((∑ j ∈ J, p j : ℕ) : ℝ)) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [p2Q_phi_zero]
  | insert i J hi ih =>
    have ih' := (ih fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)).1
    have hpi : (0 : ℝ) < p i := by exact_mod_cast hp i (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add]
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simp
    · have hpos : (0 : ℝ) < ((∑ j ∈ J, p j : ℕ) : ℝ) := by
        exact_mod_cast Finset.sum_pos
          (fun j hj ↦ hp j (Finset.mem_insert_of_mem hj)) hJ
      have h1 := p2X_aux_phi_lt hpi hpos
      have h2 : p2Q_phi (p i) + ∑ j ∈ J, p2Q_phi (p j) <
          p2Q_phi (p i + ((∑ j ∈ J, p j : ℕ) : ℝ)) := by linarith
      exact ⟨h2.le, fun _ ↦ h2⟩

/-- A monomial `t^n y^s` of `(Q_V - 1)^r` comes from `r` nonempty sets `S_1, …, S_r` of sites of
`V` with `Σ |S_j| = n` and `Σ p(S_j) = s`. -/
theorem p2X_aux_power_terms (V : Finset Site) (r : ℕ) : ∀ n s : ℕ,
    (((exAH_QV V - 1) ^ r).coeff n).coeff s ≠ 0 →
      ∃ S : Fin r → Finset Site, (∀ j, (S j).Nonempty ∧ S j ⊆ V) ∧ ∑ j, (S j).card = n ∧
        ∑ j, isoFld_half (S j) = s := by
  induction r with
  | zero =>
    intro n s h
    rw [pow_zero, coeff_one] at h
    by_cases hn : n = 0
    · subst hn
      rw [ite_eq_left rfl, coeff_one] at h
      have hs : s = 0 := by
        by_contra hs
        exact h (ite_eq_right hs)
      subst hs
      exact ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, by simp, by simp⟩
    · rw [ite_eq_right hn, coeff_zero] at h
      exact absurd rfl h
  | succ r ih =>
    intro n s h
    rw [pow_succ, coeff_mul, finsetSum_coeff] at h
    obtain ⟨⟨n₁, n₂⟩, hn, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    rw [coeff_mul] at h1
    obtain ⟨⟨s₁, s₂⟩, hs, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hn hs
    obtain ⟨S, hS1, hS2, hS3⟩ := ih n₁ s₁ (left_ne_zero_of_mul h2)
    have h3 := right_ne_zero_of_mul h2
    have h4 : exAH_QV V - 1 = ∑ T ∈ V.powerset.erase ∅,
        monomial T.card ((X : ℤ[X]) ^ isoFld_half T) := by
      have h5 : ∀ T : Finset Site, 3 * T.card - (bonds T).card = isoFld_half T :=
        fun T ↦ (p2M_half_eq T).2
      rw [exAH_QV, ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset V)]
      simp only [h5]
      have h6 : isoFld_half ∅ = 0 := by rw [← h5]; simp
      rw [h6, Finset.card_empty, pow_zero, monomial_zero_one, add_sub_cancel_left]
    dsimp only at h3
    rw [h4, finsetSum_coeff, finsetSum_coeff] at h3
    obtain ⟨T, hT, h5⟩ := Finset.exists_ne_zero_of_sum_ne_zero h3
    rw [Finset.mem_erase, Finset.mem_powerset] at hT
    rw [coeff_monomial, Finsupp.single_apply] at h5
    have hc : T.card = n₂ := by
      by_contra hc
      rw [ite_eq_right hc, coeff_zero] at h5
      exact h5 rfl
    rw [ite_eq_left hc, coeff_X_pow] at h5
    have hh : s₂ = isoFld_half T := by
      by_contra hh
      exact h5 (ite_eq_right hh)
    refine ⟨Fin.snoc (α := fun _ ↦ Finset Site) S T, ?_, ?_, ?_⟩
    · intro j
      refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · rw [Fin.snoc_last]
        exact ⟨Finset.ne_empty_iff_nonempty.1 hT.1, hT.2⟩
      · rw [Fin.snoc_castSucc]
        exact hS1 i
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hS2, hc, hn]
    · rw [Fin.sum_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rw [hS3, ← hh, hs]

/-- (Appendix I, l.61-63, I.10) "Each term in `(Q_{LLL} - 1)^r` of `y`-degree `s = Σ_j p(S_j)` has
`t`-degree at most `Σ_j φ(p(S_j)) ≤ φ(s)`, strictly less for `r ≥ 2`", `φ(s) = (s/3)^{3/2}`: for
nonempty finite sets `S_1, …, S_r`, and for the coefficients of `(Q_V - 1)^r` for every finite
set `V` of vertices with plus boundary conditions. -/
theorem p2X_power_terms_degree :
    (∀ (r : ℕ) (S : Fin r → Finset Site), (∀ j, (S j).Nonempty) →
      ((∑ j, (S j).card : ℕ) : ℝ) ≤ ∑ j, p2Q_phi (isoFld_half (S j)) ∧
      ∑ j, p2Q_phi (isoFld_half (S j)) ≤ p2Q_phi ((∑ j, isoFld_half (S j) : ℕ) : ℝ) ∧
      (2 ≤ r → ∑ j, p2Q_phi (isoFld_half (S j)) <
        p2Q_phi ((∑ j, isoFld_half (S j) : ℕ) : ℝ))) ∧
    ∀ (V : Finset Site) (r n s : ℕ), (((exAH_QV V - 1) ^ r).coeff n).coeff s ≠ 0 →
      (n : ℝ) ≤ p2Q_phi s ∧ (2 ≤ r → (n : ℝ) < p2Q_phi s) := by
  have h1 : ∀ (r : ℕ) (S : Fin r → Finset Site), (∀ j, (S j).Nonempty) →
      ((∑ j, (S j).card : ℕ) : ℝ) ≤ ∑ j, p2Q_phi (isoFld_half (S j)) ∧
      ∑ j, p2Q_phi (isoFld_half (S j)) ≤ p2Q_phi ((∑ j, isoFld_half (S j) : ℕ) : ℝ) ∧
      (2 ≤ r → ∑ j, p2Q_phi (isoFld_half (S j)) <
        p2Q_phi ((∑ j, isoFld_half (S j) : ℕ) : ℝ)) := by
    intro r S hS
    obtain ⟨h2, h3⟩ := p2X_aux_phi_sum Finset.univ (fun j ↦ isoFld_half (S j))
      fun j _ ↦ p2M_half_pos _ (hS j)
    rw [Finset.card_univ, Fintype.card_fin] at h3
    refine ⟨?_, h2, h3⟩
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum fun j _ ↦ p2Q_le_phi (isoFld_card_sq_le (S j))
  refine ⟨h1, fun V r n s h ↦ ?_⟩
  obtain ⟨S, hS, hn, hs⟩ := p2X_aux_power_terms V r n s h
  obtain ⟨h2, h3, h4⟩ := h1 r S fun j ↦ (hS j).1
  rw [hn] at h2
  rw [hs] at h3 h4
  exact ⟨h2.trans h3, fun hr ↦ h2.trans_lt (h4 hr)⟩

/-- A derivation of a field `F` of characteristic zero extends to every algebraic extension `K`:
`Ω_K = K ⊗ Ω_F` because `K/F` is formally étale. -/
theorem p2X_aux_exists_extension {F K : Type*} [Field F] [CharZero F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] (d : Derivation ℤ F F) :
    ∃ D : Derivation ℤ K K, ∀ a, D (algebraMap F K a) = algebraMap F K (d a) := by
  have : Algebra.FormallyEtale F K := Algebra.FormallyEtale.of_isSeparable F K
  let l : Ω[F⁄ℤ] →ₗ[F] K := (Algebra.linearMap F K) ∘ₗ d.liftKaehlerDifferential
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℤ F K
  refine ⟨((LinearMap.liftBaseChange K l) ∘ₗ e.symm.toLinearMap).compDer
    (KaehlerDifferential.D ℤ K), fun a ↦ ?_⟩
  change LinearMap.liftBaseChange K l (e.symm (KaehlerDifferential.D ℤ K (algebraMap F K a))) = _
  rw [KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap,
    LinearMap.liftBaseChange_tmul, one_smul]
  change algebraMap F K (d.liftKaehlerDifferential (KaehlerDifferential.D ℤ F a)) = _
  rw [Derivation.liftKaehlerDifferential_comp_D]

/-- (Appendix I, l.233-236, I.29; strengthens p2X_derivation_embedding) "In characteristic zero the
derivation extends uniquely to algebraic extensions and commutes with each embedding over
`E(ξ)`. Every conjugate would therefore have derivative `𝓑_V/ξ`": existence of the extension,
its uniqueness, and the embeddings. -/
theorem p2X_derivation_extends {F K Ω : Type*} [Field F] [CharZero F] [Field K] [Field Ω]
    [Algebra F K] [Algebra F Ω]
    [Algebra.IsAlgebraic F K] (d : Derivation ℤ F F) (D' : Derivation ℤ Ω Ω)
    (hD' : ∀ a, D' (algebraMap F Ω a) = algebraMap F Ω (d a)) :
    ∃ D : Derivation ℤ K K, (∀ a, D (algebraMap F K a) = algebraMap F K (d a)) ∧
      (∀ D₁ : Derivation ℤ K K, (∀ a, D₁ (algebraMap F K a) = algebraMap F K (d a)) → D₁ = D) ∧
      (∀ (φ : K →ₐ[F] Ω) (x : K), D' (φ x) = φ (D x)) ∧
      ∀ (f : K) (b : F), D f = algebraMap F K b → ∀ φ : K →ₐ[F] Ω, D' (φ f) = algebraMap F Ω b := by
  obtain ⟨D, hD⟩ := p2X_aux_exists_extension (K := K) d
  have h := fun φ : K →ₐ[F] Ω ↦ p2X_derivation_embedding d D D' hD hD' φ
  refine ⟨D, hD, fun D₁ hD₁ ↦ ?_, fun φ ↦ (h φ).1, fun f b hf φ ↦ (h φ).2.2 f b hf⟩
  exact (p2X_derivation_embedding d D D hD hD (AlgHom.id F K)).2.1 D₁ hD₁

/-- (Appendix I, l.446-450, I.47) "Choose a relation of least order and then least degree in the
highest derivative. Its partial derivative with respect to that variable cannot vanish on the
germ, by minimality": for a differentially algebraic `g` there are `m` and a polynomial `P` with
coefficients in `F[g, …, δ^{m-1} g]` with `P(δ^m g) = 0` and `P'(δ^m g) ≠ 0`. -/
theorem p2X_minimal_relation {k K : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    (δ : Derivation k K K)
    (F : IntermediateField k K) {g : K} (h : p2R_DA δ F g) :
    ∃ (m : ℕ) (P : (Algebra.adjoin F (Set.range fun i : Fin m ↦ (⇑δ)^[i] g))[X]),
      aeval ((⇑δ)^[m] g) P = 0 ∧ aeval ((⇑δ)^[m] g) (derivative P) ≠ 0 := by
  classical
  obtain ⟨m, hm⟩ := p2R_exists_algebraic h
  set A := Algebra.adjoin F (Set.range fun i : Fin m ↦ (⇑δ)^[i] g) with hA
  have hcA : CharZero A := by
    have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
    exact ⟨fun a b hab ↦ Nat.cast_injective (R := K) (by
      simpa using congrArg (algebraMap A K) hab)⟩
  have hex : ∃ n, ∃ P : A[X], P ≠ 0 ∧ aeval ((⇑δ)^[m] g) P = 0 ∧ P.natDegree = n := by
    obtain ⟨P, h1, h2⟩ := hm
    exact ⟨_, P, h1, h2, rfl⟩
  obtain ⟨P, hP0, hP, hdeg⟩ := Nat.find_spec hex
  refine ⟨m, P, hP, fun hd ↦ ?_⟩
  have hpos : P.natDegree ≠ 0 := by
    intro h0
    rw [eq_C_of_natDegree_eq_zero h0, aeval_C] at hP
    have h3 : P.coeff 0 = 0 := by
      apply Subtype.val_injective
      exact hP
    exact hP0 (by rw [eq_C_of_natDegree_eq_zero h0, h3, C_0])
  have hd0 : derivative P ≠ 0 := fun h0 ↦ hpos (derivative_eq_zero.1 h0)
  refine Nat.find_min hex ?_ ⟨derivative P, hd0, hd, rfl⟩
  rw [← hdeg]
  exact natDegree_derivative_lt hpos

/-- (Appendix I, l.461-466, I.48; strengthens p2X_composite_derivatives) "The equation for `a`
becomes an equation in the `D_b` derivatives of the composite over the differential field
generated by `b`", `D_b = (∂_ξ b)^{-1} ∂_ξ`: an equation with coefficients `p(s) ∈ E[s]` becomes
the one with the coefficients `p(b)`, and a nonzero equation remains nonzero. -/
theorem p2X_composite_equation {E : Type u} [Field E] [CharZero E] {𝒦₁ 𝒦₂ : p2R_GermField E}
    (φ : p2R_Comp 𝒦₁ 𝒦₂)
    (b : 𝒦₂.K) (hb : b = φ.map ⟨𝒦₁.x, φ.x_mem⟩) (hb' : 𝒦₂.d b ≠ 0) (a : φ.dom)
    (P : MvPolynomial ℕ E[X])
    (hP : MvPolynomial.eval₂ (aeval 𝒦₁.x : E[X] →ₐ[E] 𝒦₁.K).toRingHom
      (fun n ↦ (⇑𝒦₁.d)^[n] (a : 𝒦₁.K)) P = 0) :
    MvPolynomial.eval₂ (aeval b : E[X] →ₐ[E] 𝒦₂.K).toRingHom
        (fun n ↦ (⇑((𝒦₂.d b)⁻¹ • 𝒦₂.d))^[n] (φ.map a)) P = 0 ∧
      (P ≠ 0 → MvPolynomial.map (aeval b : E[X] →ₐ[E] 𝒦₂.K).toRingHom P ≠ 0) := by
  subst hb
  constructor
  · obtain ⟨h1, -⟩ := p2X_composite_derivatives φ hb' a
    choose hm he using h1
    simp only [he]
    let x' : φ.dom := ⟨𝒦₁.x, φ.x_mem⟩
    have h2 : MvPolynomial.eval₂ (aeval x' : E[X] →ₐ[E] φ.dom).toRingHom
        (fun n ↦ (⟨_, hm n⟩ : φ.dom)) P = 0 := by
      apply Subtype.val_injective
      have h3 := MvPolynomial.eval₂_comp_left (φ.dom.val : φ.dom →+* 𝒦₁.K)
        (aeval x' : E[X] →ₐ[E] φ.dom).toRingHom (fun n ↦ (⟨_, hm n⟩ : φ.dom)) P
      refine h3.trans (Eq.trans ?_ hP)
      congr 1
      refine Polynomial.ringHom_ext (fun e ↦ ?_) ?_
      · simp
      · simp [x']
    have h4 := MvPolynomial.eval₂_comp_left (φ.map : φ.dom →+* 𝒦₂.K)
      (aeval x' : E[X] →ₐ[E] φ.dom).toRingHom (fun n ↦ (⟨_, hm n⟩ : φ.dom)) P
    rw [h2, map_zero] at h4
    refine Eq.trans ?_ h4.symm
    congr 1
    refine Polynomial.ringHom_ext (fun e ↦ ?_) ?_
    · simp
    · simp [x']
  · intro h0 h
    let 𝒦 : p2R_GermField E :=
      { K := 𝒦₂.K
        d := (𝒦₂.d (φ.map ⟨𝒦₁.x, φ.x_mem⟩))⁻¹ • 𝒦₂.d
        x := φ.map ⟨𝒦₁.x, φ.x_mem⟩
        d_x := inv_mul_cancel₀ hb' }
    have h1 : Transcendental E (φ.map ⟨𝒦₁.x, φ.x_mem⟩) := p2R_x_transcendental 𝒦
    have h2 := transcendental_iff_injective.1 h1
    exact h0 (MvPolynomial.map_injective _ h2 (h.trans (map_zero _).symm))

end Ising3D
