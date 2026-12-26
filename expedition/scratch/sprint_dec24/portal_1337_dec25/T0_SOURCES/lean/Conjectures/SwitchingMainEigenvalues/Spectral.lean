/-
Spectral grouping for integral symmetric matrices, and the application of the rank
criterion: some sign vector has nonzero projection on every eigenspace except for at
most half of those belonging to simple integer eigenvalues.
-/
import Conjectures.SwitchingMainEigenvalues.Blocks
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.RationalRoot

namespace Conjectures.SwitchingMainEigenvalues

open Finset Matrix Polynomial Module

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The eigenspace of a real matrix. -/
def eig (A : Matrix V V ℝ) (t : ℝ) : Submodule ℝ (V → ℝ) :=
  End.eigenspace (Matrix.toLin' A) t

lemma mem_eig {A : Matrix V V ℝ} {t : ℝ} {v : V → ℝ} : v ∈ eig A t ↔ A *ᵥ v = t • v := by
  rw [eig, End.mem_eigenspace_iff, Matrix.toLin'_apply]

/-- The integer eigenvalues of multiplicity one. -/
def simpleIntegers (A : Matrix V V ℝ) : Set ℝ :=
  {t | (∃ k : ℤ, t = k) ∧ finrank ℝ (eig A t) = 1}

/-- Dimensions of distinct eigenspaces add. -/
lemma finrank_biSup_eig (A : Matrix V V ℝ) (K : Finset ℝ) :
    finrank ℝ (⨆ t ∈ K, eig A t : Submodule ℝ (V → ℝ)) = ∑ t ∈ K, finrank ℝ (eig A t) := by
  have hind : iSupIndep (fun t => eig A t) := End.eigenspaces_iSupIndep (Matrix.toLin' A)
  induction K using Finset.induction_on with
  | empty => simp
  | insert a K ha ih =>
    have hdis : Disjoint (eig A a) (⨆ t ∈ K, eig A t) := by
      refine (hind a).mono_right (iSup₂_le fun t ht => ?_)
      exact le_iSup₂ (f := fun j (_ : j ≠ a) => eig A j) t (fun h => ha (h ▸ ht))
    rw [Finset.iSup_insert, sum_insert ha, ← ih]
    have h := Submodule.finrank_sup_add_finrank_inf_eq (eig A a) (⨆ t ∈ K, eig A t)
    rw [hdis.eq_bot, finrank_bot, add_zero] at h
    exact h

/-- The real image of an integer matrix. -/
abbrev realOf (M : Matrix V V ℤ) : Matrix V V ℝ := M.map (Int.castRingHom ℝ)

/-- The rational image of an integer matrix. -/
abbrev ratOf (M : Matrix V V ℤ) : Matrix V V ℚ := M.map (Int.castRingHom ℚ)

omit [Fintype V] [DecidableEq V] in
lemma realOf_apply (M : Matrix V V ℤ) (i j : V) : realOf M i j = (M i j : ℝ) := rfl

omit [Fintype V] [DecidableEq V] in
lemma isHermitian_realOf {M : Matrix V V ℤ} (hM : M.IsSymm) : (realOf M).IsHermitian := by
  refine Matrix.IsHermitian.ext fun i j => ?_
  rw [star_trivial, realOf_apply, realOf_apply, hM.apply i j]

/-- `∑ P_n ∑_{k<n} t^{n-1-k} Xᵏ`, the quotient `(P(X) - P(t)) / (X - t)`. -/
noncomputable def qpoly (P : ℝ[X]) (t : ℝ) : ℝ[X] :=
  ∑ n ∈ range (P.natDegree + 1),
    Polynomial.C (P.coeff n) * ∑ k ∈ range n, X ^ k * Polynomial.C t ^ (n - 1 - k)

lemma qpoly_mul (P : ℝ[X]) (t : ℝ) : qpoly P t * (X - Polynomial.C t) = P - Polynomial.C (P.eval t) := by
  unfold qpoly
  rw [sum_mul]
  have h : ∀ n, (Polynomial.C (P.coeff n) * ∑ k ∈ range n, X ^ k * Polynomial.C t ^ (n - 1 - k)) * (X - Polynomial.C t)
      = Polynomial.C (P.coeff n) * X ^ n - Polynomial.C (P.coeff n * t ^ n) := by
    intro n
    rw [mul_assoc, geom_sum₂_mul, mul_sub, C_mul, C_pow]
  rw [sum_congr rfl fun n _ => h n, sum_sub_distrib, ← as_sum_range_C_mul_X_pow, ← map_sum,
    ← eval_eq_sum_range]

lemma eval_qpoly (P : ℝ[X]) (t : ℝ) : (qpoly P t).eval t = P.derivative.eval t := by
  have h := congrArg (fun Q : ℝ[X] => Q.derivative.eval t) (qpoly_mul P t)
  simpa [derivative_mul, derivative_sub] using h

/-- The core spectral statement for an integral symmetric matrix. -/
theorem exists_sign_matrix (M : Matrix V V ℤ) (hM : M.IsSymm) :
    ∃ x : V → Bool,
      {t | eig (realOf M) t ≠ ⊥ ∧ ∀ u ∈ eig (realOf M) t, ∑ v, u v * sgn (x v) = 0}
        ⊆ simpleIntegers (realOf M) ∧
      {t | eig (realOf M) t ≠ ⊥ ∧ ∀ u ∈ eig (realOf M) t, ∑ v, u v * sgn (x v) = 0}.Finite ∧
      (simpleIntegers (realOf M)).Finite ∧
      2 * {t | eig (realOf M) t ≠ ⊥ ∧ ∀ u ∈ eig (realOf M) t, ∑ v, u v * sgn (x v) = 0}.ncard
        ≤ (simpleIntegers (realOf M)).ncard := by
  classical
  set A := realOf M with hA
  have hH : A.IsHermitian := isHermitian_realOf hM
  set T : End ℝ (V → ℝ) := Matrix.toLin' A with hT
  set Λ : Finset ℝ := univ.image hH.eigenvalues with hΛ
  set b := hH.eigenvectorBasis with hb
  have hbT : ∀ i, T (b i).ofLp = hH.eigenvalues i • (b i).ofLp := fun i => by
    rw [hT, Matrix.toLin'_apply]
    exact hH.mulVec_eigenvectorBasis i
  have hbne : ∀ i, (b i).ofLp ≠ 0 := fun i h => by
    have : b i = 0 := by
      ext v
      exact congrFun h v
    exact b.orthonormal.ne_zero i this
  have symm : ∀ u w : V → ℝ, u ⬝ᵥ T w = T u ⬝ᵥ w := by
    intro u w
    have hAT : Aᵀ = A := by
      ext i j
      rw [transpose_apply, hA, realOf_apply, realOf_apply, hM.apply i j]
    rw [hT, Matrix.toLin'_apply, Matrix.toLin'_apply, dotProduct_mulVec, ← mulVec_transpose, hAT]
  have mem_Λ : ∀ t, t ∈ Λ ↔ eig A t ≠ ⊥ := by
    intro t
    constructor
    · intro ht h
      obtain ⟨i, _, rfl⟩ := mem_image.1 ht
      have : (b i).ofLp ∈ eig A (hH.eigenvalues i) := End.mem_eigenspace_iff.2 (hbT i)
      rw [h, Submodule.mem_bot] at this
      exact hbne i this
    · intro h
      obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 h
      by_contra ht
      have hort : ∀ i, (b i).ofLp ⬝ᵥ u = 0 := by
        intro i
        have h1 := symm (b i).ofLp u
        rw [End.mem_eigenspace_iff.1 hu, hbT i, dotProduct_smul, smul_dotProduct] at h1
        have h2 : (t - hH.eigenvalues i) * ((b i).ofLp ⬝ᵥ u) = 0 := by
          rw [sub_mul, sub_eq_zero]
          exact h1
        refine (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 fun e => ht ?_)
        exact mem_image.2 ⟨i, mem_univ _, e.symm⟩
      apply hu0
      have : WithLp.toLp 2 u = 0 := by
        rw [← b.sum_repr' (WithLp.toLp 2 u)]
        refine sum_eq_zero fun i _ => ?_
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hort i,
          zero_smul]
      exact congrArg WithLp.ofLp this
  -- eigenvalues are algebraic integers
  have charR : ∀ t ∈ Λ, A.charpoly.IsRoot t := by
    intro t ht
    have h : End.HasEigenvalue T t := (mem_Λ t).1 ht
    rw [End.hasEigenvalue_iff_isRoot_charpoly, hT] at h
    rwa [Matrix.charpoly_toLin'] at h
  have charZ : ∀ t ∈ Λ, aeval t M.charpoly = 0 := by
    intro t ht
    have h := charR t ht
    rw [hA, realOf, Matrix.charpoly_map, IsRoot.def, eval_map] at h
    exact h
  have intZ : ∀ t ∈ Λ, IsIntegral ℤ t := fun t ht =>
    ⟨M.charpoly, M.charpoly_monic, charZ t ht⟩
  have intQ : ∀ t ∈ Λ, IsIntegral ℚ t := fun t ht => (intZ t ht).tower_top
  have hchar : (ratOf M).charpoly = M.charpoly.map (Int.castRingHom ℚ) :=
    Matrix.charpoly_map _ _
  have charQ : ∀ t ∈ Λ, aeval t (ratOf M).charpoly = 0 := by
    intro t ht
    rw [hchar, ← algebraMap_int_eq, aeval_map_algebraMap]
    exact charZ t ht
  have roots_mem : ∀ t ∈ Λ, ∀ s : ℝ, aeval s (minpoly ℚ t) = 0 →
      s ∈ Λ ∧ minpoly ℚ s = minpoly ℚ t := by
    intro t ht s hs
    have hdvd : minpoly ℚ t ∣ (ratOf M).charpoly := minpoly.dvd ℚ t (charQ t ht)
    have hsc : aeval s (ratOf M).charpoly = 0 := by
      obtain ⟨c, hc⟩ := hdvd
      rw [hc, map_mul, hs, zero_mul]
    refine ⟨(mem_Λ s).2 ?_, (minpoly.eq_of_irreducible_of_monic
      (minpoly.irreducible (intQ t ht)) hs (minpoly.monic (intQ t ht))).symm⟩
    change End.HasEigenvalue T s
    rw [End.hasEigenvalue_iff_isRoot_charpoly, hT, Matrix.charpoly_toLin', hA, realOf,
      Matrix.charpoly_map, IsRoot.def, eval_map]
    rwa [hchar, ← algebraMap_int_eq, aeval_map_algebraMap] at hsc
  set P : ℚ[X] := ∏ f ∈ Λ.image (minpoly ℚ), f with hP
  have hPsep : P.Separable := by
    refine separable_prod' ?_ ?_
    · rintro f hf g hg hfg
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hf
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hg
      refine (Irreducible.coprime_iff_not_dvd (minpoly.irreducible (intQ s hs))).2 fun h => hfg ?_
      exact eq_of_monic_of_associated (minpoly.monic (intQ s hs)) (minpoly.monic (intQ t ht))
        ((minpoly.irreducible (intQ s hs)).associated_of_dvd
          (minpoly.irreducible (intQ t ht)) h)
    · intro f hf
      obtain ⟨s, hs, rfl⟩ := mem_image.1 hf
      exact (minpoly.irreducible (intQ s hs)).separable
  have hProot : ∀ t ∈ Λ, aeval t P = 0 := by
    intro t ht
    rw [hP, map_prod]
    exact prod_eq_zero (mem_image_of_mem _ ht) (minpoly.aeval ℚ t)
  set PR : ℝ[X] := P.map (algebraMap ℚ ℝ) with hPR
  have hPRroot : ∀ t ∈ Λ, PR.eval t = 0 := by
    intro t ht
    rw [hPR, eval_map_algebraMap]
    exact hProot t ht
  have hPRder : ∀ t ∈ Λ, PR.derivative.eval t ≠ 0 := by
    intro t ht
    rw [hPR, derivative_map, eval_map_algebraMap]
    exact hPsep.aeval_derivative_ne_zero (hProot t ht)
  have hPT : aeval T PR = 0 := by
    have hbasis : ∀ i, aeval T PR (b i).ofLp = 0 := by
      intro i
      have hv : End.HasEigenvector T (hH.eigenvalues i) (b i).ofLp :=
        ⟨End.mem_eigenspace_iff.2 (hbT i), hbne i⟩
      rw [End.aeval_apply_of_hasEigenvector hv,
        hPRroot _ (mem_image_of_mem _ (mem_univ i)), zero_smul]
    refine LinearMap.ext fun u => ?_
    have hu : u = ∑ i, b.repr (WithLp.toLp 2 u) i • (b i).ofLp := by
      have h := congrArg WithLp.ofLp (b.sum_repr (WithLp.toLp 2 u))
      rw [WithLp.ofLp_sum] at h
      exact h.symm
    rw [hu, map_sum, LinearMap.zero_apply]
    exact sum_eq_zero fun i _ => by rw [map_smul, hbasis, smul_zero]
  -- what a sign vector sees of the eigenspaces is defined over `ℚ`
  have pair : ∀ (t : ℝ) (u w : V → ℝ), u ∈ eig A t → ∀ Q : ℝ[X],
      u ⬝ᵥ aeval T Q w = Q.eval t * (u ⬝ᵥ w) := by
    intro t u w hu Q
    have hpow : ∀ (k : ℕ) (w : V → ℝ), u ⬝ᵥ (T ^ k) w = t ^ k * (u ⬝ᵥ w) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        intro w
        rw [pow_succ, Module.End.mul_apply, ih, symm, End.mem_eigenspace_iff.1 hu,
          smul_dotProduct, smul_eq_mul, pow_succ, mul_assoc]
    induction Q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, LinearMap.add_apply, dotProduct_add, hp, hq, eval_add, add_mul]
    | monomial k c =>
      rw [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, dotProduct_smul, hpow,
        eval_monomial, smul_eq_mul, mul_assoc]
  have transfer : ∀ x : V → ℚ, ∀ t ∈ Λ, ∀ s ∈ Λ, minpoly ℚ s = minpoly ℚ t →
      (∃ u ∈ eig A t, u ⬝ᵥ (fun v => (x v : ℝ)) ≠ 0) →
      ∃ u ∈ eig A s, u ⬝ᵥ (fun v => (x v : ℝ)) ≠ 0 := by
    rintro x t ht s hs hst ⟨u, hu, hux⟩
    set y : V → ℝ := fun v => (x v : ℝ) with hy
    set W : ℝ → (V → ℝ) := fun r => aeval T (qpoly PR r) y with hW
    have hWmem : ∀ r ∈ Λ, W r ∈ eig A r := by
      intro r hr
      have h : aeval T ((X - Polynomial.C r) * qpoly PR r) = 0 := by
        rw [mul_comm, qpoly_mul, hPRroot r hr, map_zero, sub_zero, hPT]
      rw [map_mul] at h
      have h' := LinearMap.congr_fun h y
      rw [Module.End.mul_apply, map_sub, aeval_X, aeval_C, LinearMap.sub_apply,
        Module.algebraMap_end_apply, LinearMap.zero_apply, sub_eq_zero] at h'
      exact End.mem_eigenspace_iff.2 h'
    have hpairW : ∀ r ∈ Λ, ∀ u ∈ eig A r, u ⬝ᵥ W r = PR.derivative.eval r * (u ⬝ᵥ y) := by
      intro r _ u hu
      rw [hW]
      dsimp only
      rw [pair r u y hu, eval_qpoly]
    have hrat : ∀ j, ∃ G : ℚ[X], ∀ r, W r j = aeval r G := by
      intro j
      have hTk : ∀ k, (T ^ k) y j = ((((ratOf M) ^ k) *ᵥ x) j : ℝ) := by
        intro k
        have hpow : A ^ k = ((ratOf M) ^ k).map (algebraMap ℚ ℝ) := by
          have : A = (algebraMap ℚ ℝ).mapMatrix (ratOf M) := by
            ext i j
            simp [hA, realOf, ratOf]
          rw [this, ← map_pow]
          rfl
        rw [hT, ← Matrix.toLin'_pow, Matrix.toLin'_apply, hpow]
        exact ((algebraMap ℚ ℝ).map_mulVec ((ratOf M) ^ k) x j).symm
      refine ⟨∑ n ∈ range (PR.natDegree + 1), Polynomial.C (P.coeff n) *
        ∑ k ∈ range n, Polynomial.C ((((ratOf M) ^ k) *ᵥ x) j) * X ^ (n - 1 - k), fun r => ?_⟩
      have hq : aeval T (qpoly PR r) = ∑ n ∈ range (PR.natDegree + 1),
          PR.coeff n • ∑ k ∈ range n, r ^ (n - 1 - k) • T ^ k := by
        rw [qpoly, map_sum]
        refine sum_congr rfl fun n _ => ?_
        rw [← smul_eq_C_mul, map_smul, map_sum]
        congr 1
        refine sum_congr rfl fun k _ => ?_
        rw [← C_pow, mul_comm, ← smul_eq_C_mul, map_smul, map_pow, aeval_X]
      simp only [hW, hq, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, hTk, map_sum, map_mul, map_pow, aeval_C, aeval_X]
      refine sum_congr rfl fun n _ => ?_
      rw [hPR, coeff_map]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      rw [mul_comm]
      rfl
    have hWt : W t ≠ 0 := by
      intro h
      have h1 := hpairW t ht u hu
      rw [h, dotProduct_zero] at h1
      exact mul_ne_zero (hPRder t ht) hux h1.symm
    have hWs : W s ≠ 0 := by
      intro h
      apply hWt
      funext j
      obtain ⟨G, hG⟩ := hrat j
      have h1 : aeval s G = 0 := by
        rw [← hG, h]
        rfl
      have h2 : minpoly ℚ t ∣ G := hst ▸ minpoly.dvd ℚ s h1
      obtain ⟨c, hc⟩ := h2
      rw [hG, hc, map_mul, minpoly.aeval, zero_mul]
      rfl
    refine ⟨W s, hWmem s hs, fun h => hWs ?_⟩
    have h1 := hpairW s hs (W s) (hWmem s hs)
    rw [h, mul_zero] at h1
    exact dotProduct_self_eq_zero.1 h1
  -- a class with a single element is an integer
  have single : ∀ t ∈ Λ, (∀ s ∈ Λ, minpoly ℚ s = minpoly ℚ t → s = t) → ∃ k : ℤ, t = k := by
    intro t ht h
    set f := minpoly ℚ t with hf
    set g := f.map (algebraMap ℚ ℝ) with hg
    have hg0 : g ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero (intQ t ht))
    have hgsplit : g.Splits := by
      refine Splits.of_dvd hH.splits_charpoly A.charpoly_monic.ne_zero ?_
      have : A.charpoly = (ratOf M).charpoly.map (algebraMap ℚ ℝ) := by
        rw [← Matrix.charpoly_map]
        congr 1
      rw [this]
      exact Polynomial.map_dvd _ (minpoly.dvd ℚ t (charQ t ht))
    have hgsep : g.Separable := (minpoly.irreducible (intQ t ht)).separable.map
    have hsub : g.roots.toFinset ⊆ {t} := by
      intro s hs
      rw [Multiset.mem_toFinset, mem_roots hg0, IsRoot.def, hg, eval_map_algebraMap] at hs
      obtain ⟨hsΛ, hsm⟩ := roots_mem t ht s hs
      exact mem_singleton.2 (h s hsΛ hsm)
    have hdeg : f.natDegree ≤ 1 := by
      have h1 := card_le_card hsub
      rw [Multiset.toFinset_card_of_nodup (nodup_roots hgsep), card_singleton,
        ← hgsplit.natDegree_eq_card_roots, hg, natDegree_map] at h1
      exact h1
    have hdeg1 : f.natDegree = 1 := le_antisymm hdeg (minpoly.natDegree_pos (intQ t ht))
    obtain ⟨q, hq⟩ := minpoly.natDegree_eq_one_iff.1 hdeg1
    have : IsIntegral ℤ q := by
      have h1 := intZ t ht
      rw [← hq] at h1
      exact isIntegral_algebraMap_iff.1 h1
    obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.1 this
    refine ⟨k, ?_⟩
    rw [← hq, ← hk]
    simp
  -- the blocks
  set B : Finset ℝ := Λ.filter (fun t => finrank ℝ (eig A t) = 1 ∧ ∃ k : ℤ, t = k) with hBdef
  have hBΛ : B ⊆ Λ := filter_subset _ _
  have pos : ∀ t ∈ Λ, 1 ≤ finrank ℝ (eig A t) := fun t ht =>
    Submodule.one_le_finrank_iff.2 ((mem_Λ t).1 ht)
  have hBeq : (B : Set ℝ) = simpleIntegers A := by
    ext t
    simp only [hBdef, coe_filter, simpleIntegers, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, h1, h2⟩
      exact ⟨h2, h1⟩
    · rintro ⟨h2, h1⟩
      refine ⟨(mem_Λ t).2 fun h => ?_, h1, h2⟩
      rw [h, finrank_bot] at h1
      exact zero_ne_one h1
  have int_minpoly : ∀ s ∈ Λ, ∀ t ∈ B, minpoly ℚ s = minpoly ℚ t → s = t := by
    intro s _ t ht h
    obtain ⟨k, hk⟩ := (mem_filter.1 ht).2.2
    have e : t = algebraMap ℚ ℝ (k : ℚ) := by simp [hk]
    have h1 : minpoly ℚ s = X - Polynomial.C (k : ℚ) := by
      rw [h, e, minpoly.eq_X_sub_C]
    have h2 := minpoly.aeval ℚ s
    rw [h1, map_sub, aeval_X, aeval_C, sub_eq_zero] at h2
    rw [h2, e]
  set idx : ℝ → ℕ := fun t => if h : t ∈ B then (B.equivFin ⟨t, h⟩ : ℕ) else 0 with hidx
  have idx_lt : ∀ t ∈ B, idx t < B.card := by
    intro t ht
    simp only [hidx, dite_eq_left ht]
    exact (B.equivFin ⟨t, ht⟩).2
  have idx_inj : ∀ s ∈ B, ∀ t ∈ B, idx s = idx t → s = t := by
    intro s hs t ht h
    simp only [hidx, dite_eq_left hs, dite_eq_left ht] at h
    have := B.equivFin.injective (Fin.ext h)
    exact congrArg Subtype.val this
  have idx_surj : ∀ i < B.card, ∃ t ∈ B, idx t = i := by
    intro i hi
    refine ⟨(B.equivFin.symm ⟨i, hi⟩).1, (B.equivFin.symm ⟨i, hi⟩).2, ?_⟩
    simp only [hidx, dite_eq_left (B.equivFin.symm ⟨i, hi⟩).2, Subtype.coe_eta,
      Equiv.apply_symm_apply]
  set lab : ℝ → ℚ[X] ⊕ ℕ := fun t => if t ∈ B then .inr (idx t / 2) else .inl (minpoly ℚ t)
    with hlab
  set L := Λ.image lab with hL
  set fib : ℚ[X] ⊕ ℕ → Finset ℝ := fun l => Λ.filter (fun t => lab t = l) with hfib
  have mem_fib : ∀ l t, t ∈ fib l ↔ t ∈ Λ ∧ lab t = l := fun l t => mem_filter
  have lab_inl : ∀ t ∈ Λ, t ∉ B → ∀ s, s ∈ fib (lab t) ↔ s ∈ Λ ∧ minpoly ℚ s = minpoly ℚ t := by
    intro t ht htB s
    have e : lab t = .inl (minpoly ℚ t) := ite_eq_right htB
    rw [mem_fib, e]
    refine and_congr_right fun hs => ?_
    by_cases hsB : s ∈ B
    · have es : lab s = .inr (idx s / 2) := ite_eq_left hsB
      rw [es]
      refine ⟨fun h => (Sum.inr_ne_inl h).elim, fun h => ?_⟩
      have := int_minpoly t ht s hsB h.symm
      exact absurd (this ▸ hsB) htB
    · have es : lab s = .inl (minpoly ℚ s) := ite_eq_right hsB
      rw [es, Sum.inl.injEq]
  have lab_inr : ∀ s j, lab s = .inr j ↔ s ∈ B ∧ idx s / 2 = j := by
    intro s j
    by_cases hsB : s ∈ B
    · have es : lab s = .inr (idx s / 2) := ite_eq_left hsB
      rw [es, Sum.inr.injEq, and_iff_right hsB]
    · have es : lab s = .inl (minpoly ℚ s) := ite_eq_right hsB
      rw [es]
      exact ⟨fun h => (Sum.inl_ne_inr h).elim, fun h => absurd h.1 hsB⟩
  have fib_ne : ∀ l ∈ L, (fib l).Nonempty := by
    intro l hl
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hl
    exact ⟨t, (mem_fib _ _).2 ⟨ht, rfl⟩⟩
  have card_le_sum : ∀ l, (fib l).card ≤ ∑ t ∈ fib l, finrank ℝ (eig A t) := by
    intro l
    rw [card_eq_sum_ones]
    exact sum_le_sum fun t ht => pos t ((mem_fib _ _).1 ht).1
  have one_le : ∀ l ∈ L, 1 ≤ ∑ t ∈ fib l, finrank ℝ (eig A t) := fun l hl =>
    (card_pos.2 (fib_ne l hl)).trans_le (card_le_sum l)
  have two_le : ∀ l ∈ L, l ≠ .inr (B.card / 2) → 2 ≤ ∑ t ∈ fib l, finrank ℝ (eig A t) := by
    intro l hl hne
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hl
    by_cases htB : t ∈ B
    · have e : lab t = .inr (idx t / 2) := ite_eq_left htB
      have hlt := idx_lt t htB
      have hj : 2 * (idx t / 2) + 1 < B.card := by
        have : idx t / 2 ≠ B.card / 2 := fun h => hne (by rw [e, h])
        omega
      obtain ⟨s, hs, hsi⟩ := idx_surj (2 * (idx t / 2)) (by omega)
      obtain ⟨s', hs', hsi'⟩ := idx_surj (2 * (idx t / 2) + 1) hj
      have hss : s ≠ s' := fun h => by
        rw [h, hsi'] at hsi
        omega
      refine le_trans ?_ (card_le_sum _)
      refine one_lt_card.2 ⟨s, ?_, s', ?_, hss⟩
      · rw [mem_fib, e]
        exact ⟨hBΛ hs, (lab_inr _ _).2 ⟨hs, by omega⟩⟩
      · rw [mem_fib, e]
        exact ⟨hBΛ hs', (lab_inr _ _).2 ⟨hs', by omega⟩⟩
    · have htf : t ∈ fib (lab t) := (mem_fib _ _).2 ⟨ht, rfl⟩
      by_cases h : ∀ s ∈ Λ, minpoly ℚ s = minpoly ℚ t → s = t
      · have h2 : finrank ℝ (eig A t) ≠ 1 := fun h1 =>
          htB (mem_filter.2 ⟨ht, h1, single t ht h⟩)
        have h3 := pos t ht
        exact le_trans (by omega) (single_le_sum (fun _ _ => Nat.zero_le _) htf)
      · push Not at h
        obtain ⟨s, hs, hsm, hst⟩ := h
        refine le_trans ?_ (card_le_sum _)
        exact one_lt_card.2 ⟨s, (lab_inl t ht htB s).2 ⟨hs, hsm⟩, t, htf, hst⟩
  -- transport to `Fin n` and apply the rank criterion
  set eV := Fintype.equivFin V with heV
  set φ : (V → ℝ) ≃ₗ[ℝ] F (Fintype.card V) := LinearEquiv.funCongrLeft ℝ ℝ eV.symm with hφ
  set lb : Fin L.card → ℚ[X] ⊕ ℕ := fun i => (L.equivFin.symm i).1 with hlb
  have lb_mem : ∀ i, lb i ∈ L := fun i => (L.equivFin.symm i).2
  have lb_inj : Function.Injective lb := fun i j h => L.equivFin.symm.injective (Subtype.ext h)
  set U : Fin L.card → Submodule ℝ (F (Fintype.card V)) := fun i =>
    (⨆ t ∈ fib (lb i), eig A t : Submodule ℝ (V → ℝ)).map (φ : (V → ℝ) →ₗ[ℝ] F _) with hUdef
  have hU : ∀ S : Finset (Fin L.card), S.Nonempty →
      2 * S.card ≤ finrank ℝ (⨆ i ∈ S, U i : Submodule ℝ (F (Fintype.card V))) + 1 := by
    intro S _
    have hsup : (⨆ i ∈ S, U i : Submodule ℝ (F (Fintype.card V))) =
        (⨆ t ∈ S.biUnion (fun i => fib (lb i)), eig A t : Submodule ℝ (V → ℝ)).map
          (φ : (V → ℝ) →ₗ[ℝ] F _) := by
      rw [Finset.iSup_biUnion]
      simp only [hUdef, Submodule.map_iSup]
    have hdisj : (S : Set (Fin L.card)).PairwiseDisjoint (fun i => fib (lb i)) := by
      intro i _ j _ hij
      refine disjoint_left.2 fun t hti htj => hij (lb_inj ?_)
      rw [← ((mem_fib _ _).1 hti).2, ← ((mem_fib _ _).1 htj).2]
    rw [hsup, LinearEquiv.finrank_map_eq, finrank_biSup_eig, sum_biUnion hdisj]
    set d : Fin L.card → ℕ := fun i => ∑ t ∈ fib (lb i), finrank ℝ (eig A t) with hd
    have key : ∀ i, 2 ≤ d i + (if lb i = .inr (B.card / 2) then 1 else 0) := by
      intro i
      split_ifs with h
      · have := one_le _ (lb_mem i)
        simp only [hd]
        omega
      · have := two_le _ (lb_mem i) h
        simp only [hd]
        omega
    have h1 := sum_le_sum (s := S) fun i _ => key i
    rw [sum_const, smul_eq_mul, sum_add_distrib, sum_boole] at h1
    have h2 : (S.filter fun i => lb i = .inr (B.card / 2)).card ≤ 1 := by
      refine card_le_one.2 fun i hi j hj => lb_inj ?_
      rw [(mem_filter.1 hi).2, (mem_filter.1 hj).2]
    simp only [Nat.cast_id] at h1
    change 2 * S.card ≤ (∑ i ∈ S, d i) + 1
    generalize ∑ i ∈ S, d i = a at h1 ⊢
    omega
  obtain ⟨x, hx⟩ := exists_sign_hitting U hU
  set xq : V → ℚ := fun v => if x (eV v) then -1 else 1 with hxq
  have hxr : (fun v => (xq v : ℝ)) = fun v => sgn (x (eV v)) := by
    funext v
    simp only [hxq, sgn]
    split_ifs <;> simp
  set Hit : ℝ → Prop := fun t => ∃ u ∈ eig A t, u ⬝ᵥ (fun v => (xq v : ℝ)) ≠ 0 with hHit
  have block : ∀ l ∈ L, ∃ t ∈ fib l, Hit t := by
    intro l hl
    set i := L.equivFin ⟨l, hl⟩ with hi
    have hlbi : lb i = l := by simp [hlb, hi]
    obtain ⟨w, hw, hwx⟩ := hx i
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.1 hw
    by_contra h
    push Not at h
    apply hwx
    have hker : (⨆ t ∈ fib (lb i), eig A t : Submodule ℝ (V → ℝ)) ≤
        LinearMap.ker ((dotProductBilin ℝ ℝ).flip (fun v => (xq v : ℝ))) := by
      refine iSup₂_le fun t ht u hu => ?_
      rw [hlbi] at ht
      have := h t ht
      simp only [hHit, not_exists, not_and, not_not] at this
      exact this u hu
    have h0 : u ⬝ᵥ (fun v => (xq v : ℝ)) = 0 := hker hu
    rw [hxr] at h0
    rw [← h0]
    refine Fintype.sum_equiv eV.symm _ _ fun j => ?_
    simp [hφ, LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply]
  have missed_B : ∀ t ∈ Λ, ¬ Hit t → t ∈ B := by
    intro t ht hmiss
    by_contra htB
    obtain ⟨s, hs, hsH⟩ := block _ (mem_image_of_mem lab ht)
    obtain ⟨hsΛ, hsm⟩ := (lab_inl t ht htB s).1 hs
    exact hmiss (transfer xq s hsΛ t ht hsm.symm hsH)
  have partner : ∀ t ∈ Λ, ¬ Hit t → ∃ s ∈ B, s ≠ t ∧ idx s / 2 = idx t / 2 ∧ Hit s := by
    intro t ht hmiss
    have htB := missed_B t ht hmiss
    obtain ⟨s, hs, hsH⟩ := block _ (mem_image_of_mem lab ht)
    have e : lab t = .inr (idx t / 2) := ite_eq_left htB
    rw [mem_fib, e, lab_inr] at hs
    exact ⟨s, hs.2.1, fun h => hmiss (h ▸ hsH), hs.2.2, hsH⟩
  set Miss := Λ.filter (fun t => ¬ Hit t) with hMiss
  have hcount : Miss.card ≤ B.card / 2 := by
    have h : Miss.card ≤ (range (B.card / 2)).card := by
      refine card_le_card_of_injOn (fun t => idx t / 2) (fun t ht => ?_) (fun t ht t' ht' h => ?_)
      · obtain ⟨ht, hm⟩ := mem_filter.1 ht
        have htB := missed_B t ht hm
        obtain ⟨s, hs, hst, hsj, _⟩ := partner t ht hm
        have h1 : idx s ≠ idx t := fun e => hst (idx_inj s hs t htB e)
        have h2 := idx_lt s hs
        have h3 := idx_lt t htB
        rw [coe_range, Set.mem_Iio]
        change idx t / 2 < B.card / 2
        omega
      · obtain ⟨ht, hm⟩ := mem_filter.1 ht
        obtain ⟨ht', hm'⟩ := mem_filter.1 ht'
        have htB := missed_B t ht hm
        have htB' := missed_B t' ht' hm'
        obtain ⟨s, hs, hst, hsj, hsH⟩ := partner t ht hm
        by_contra hne
        have h1 : idx s ≠ idx t := fun e => hst (idx_inj s hs t htB e)
        have h2 : idx s ≠ idx t' := fun e => hm' (idx_inj s hs t' htB' e ▸ hsH)
        have h3 : idx t ≠ idx t' := fun e => hne (idx_inj t htB t' htB' e)
        dsimp only at h
        omega
    rwa [card_range] at h
  have hset : {t | eig A t ≠ ⊥ ∧ ∀ u ∈ eig A t, ∑ v, u v * sgn (x (eV v)) = 0} = (Miss : Set ℝ) := by
    ext t
    simp only [hMiss, coe_filter, Set.mem_ofPred_eq, mem_Λ]
    refine and_congr_right fun _ => ?_
    simp only [hHit, not_exists, not_and, not_not, hxr]
    rfl
  refine ⟨fun v => x (eV v), ?_⟩
  rw [hset, ← hBeq]
  refine ⟨fun t ht => ?_, Miss.finite_toSet, B.finite_toSet, ?_⟩
  · obtain ⟨ht, hm⟩ := mem_filter.1 ht
    exact missed_B t ht hm
  · rw [Set.ncard_coe_finset, Set.ncard_coe_finset]
    omega

end Conjectures.SwitchingMainEigenvalues
