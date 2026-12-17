/- Reading edition
Shows eigenvalues and eigenspaces of bounded algebraic matrices stay bounded, diagonalizes
block matrices with bounded entries, and proves vanishing at algebraic points forces small
valuation at places where a factorial is a unit.
-/

import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.PureShimura.W.WronskianJacobianDeterminants
import P.PureShimura.A.AlgebraicMatrixFunctionsAndLevels

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.heightSubmodule.IndexBound
open Matrix MvPolynomial PureShimura2 PureShimuraBounds2.AlgebraicHeight Filter
open PureShimura2.FunctionalTranscendence.WronskianJacobian (matrixBlock)
open PureShimura2.H.LevelBoundAlgebraic (AlgNumbers eventually_valuation_lt_one_of_vanishing)
variable {R : ℕ}

theorem height_bound_eigenvalue {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {u : ι → ℂ} {μ : ℂ} (l : Fintype.card ι ≤ R) (h : ∀ i j, flagWeightsSatisfy R (J i j))
    (e : J *ᵥ u = μ • u) (z : u ≠ 0) : flagWeightsSatisfy (scale2^[5] R) μ := by
  classical
  obtain ⟨i₀, z⟩ := Function.ne_iff.1 z
  have l' := (l.trans (scale_le_level_bound R)).trans (scale_le_level_bound _)
  let w : (ι × ι → Fin (scale2 R + 1)) × ι → ℂ := fun a => u a.2 / u i₀ * monomialProduct (scale2 R) (fun p : ι × ι => J p.1 p.2) a.1
  refine PolynomialAction.scaleChain (B := scale2 (scale2 (scale2 R))) (v := w) (i₀ := (0, i₀)) (fun ⟨a, i⟩ => ?_) (by simp only [w, coordLevel_zero, div_self z, mul_one])
    (scale2 R).factorial_pos ((factorial_le_tensorPow _).trans (scale_le_level_bound _)) ((Fintype.card_prod _ _).trans_le
      (val_prod_le_add (card_exponent_fun_le ((Fintype.card_prod _ _).trans_le (val_prod_le_add l l))) l'))
  convert (AlgebraicHeight.L.sum2 fun j (_ : j ∈ Finset.univ) => (scaled_coordinate_bound (c := fun p : ι × ι => J p.1 p.2) (k := (i, j)) (alg_bound_mono (h i j) (scale_le_level_bound R)) a).map_mem2
    (z := u j / u i₀) fun b => AlgebraicHeight.L.base_proof (v := w) (b, j)).mono (B' := scale2 (scale2 (scale2 R))) (by simpa using val_prod_le_add l' le_rfl) using 1
  have : μ * u i = ∑ j, J i j * u j := (congrFun e i).symm
  simp only [w]
  rw [mul_assoc, ← mul_assoc μ, ← mul_div_assoc, this, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem eigenspace_boundedInvariant {ι : Type} [Fintype ι] {J : Matrix ι ι ℂ} {μ : ℂ} (b : ScaleAtLeast65536 R) (l : Fintype.card ι ≤ R) (h : ∀ i j, flagWeightsSatisfy R (J i j))
    (m : flagWeightsSatisfy R μ) : coeffBound2 (A 1 R) fun u : ι → ℂ => J *ᵥ u = μ • u := fun _ u _ u' q k => funext fun i => by
  have r : 2 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have p : ∀ c j, flagWeightsSatisfy R c → productCoeff (scale2^[8] R) (C c * X (j, ()) : MvPolynomial (ι × Unit) ℂ) := fun c j a =>
    boundedPoly_mul (by simpa using l) (boundedPoly_C a) (poly_bound_X (by omega) _) r
  have e : ∀ u : ι → ℂ, (J *ᵥ u) i = (μ • u) i ↔ eval (fun j : ι × Unit => u j.1) (∑ j, C (J i j) * X (j, ())) =
      eval (fun j : ι × Unit => u j.1) (C μ * X (i, ())) := fun u => by simp [mulVec, dotProduct]
  exact (e u').2 ((q _ _ (permutation_expansion_mono (poly_bound_sum_monomials (R := scale2^[8] R) (l.trans (ground_le_iterated_scale _ _)) fun j _ => p _ j (h i j)) (iterate_le_A_one_of_large (k := 12) b))
    (permutation_expansion_mono (p μ i m) (iterate_le_A_one_of_large b))).1 ((e u).1 (congrFun k i)))
theorem block_diagonal_mul_vec_cons {N : ℕ} (T : SquareMatrix N ℂ) (s : ℂ) (v : Fin N → ℂ) : matrixBlock 1 0 T *ᵥ Fin.cons s v = Fin.cons s (T *ᵥ v) := by
  funext i
  cases i using Fin.cases <;> simp [matrixBlock, mulVec, dotProduct, Fin.sum_univ_succ]
theorem norm_charpoly_root_le (hRelation30 : K.boundedSubspaceSpanning) (R N : ℕ) (J W : SquareMatrix (N + 1) ℂ) (T : SquareMatrix N ℂ) (b : ScaleAtLeast65536 R) (n : N < R) (hIndexJ : ∀ i j, flagWeightsSatisfy R (J i j))
    (h0 : ∀ i, flagWeightsSatisfy R (W i 0)) (hW : W.det ≠ 0) (e : J * W = W * matrixBlock 1 0 T) (top : ⨆ μ, Module.End.eigenspace T.mulVecLin μ = ⊤)
    (h1 : (T - 1).det ≠ 0) : ∃ (P : SquareMatrix N ℂ) (Λ : Fin N → ℂ), P.det ≠ 0 ∧ T * P = P * diagonal Λ ∧ (∀ a, flagWeightsSatisfy (A 30 R) (Λ a)) ∧
      ∀ i j, flagWeightsSatisfy (A 30 R) ((W * matrixBlock 1 0 P) i j) := by
  have hMulVecInjective := mulVec_injective_of_det_ne_zero hW
  have n : Fintype.card (Fin (N + 1)) ≤ R := (Fintype.card_fin _).trans_le n
  have sp : ⊤ ≤ Submodule.span ℂ (Set.range (Subtype.val :
      {v : Fin N → ℂ // ∃ μ : ℂ, flagWeightsSatisfy (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, flagWeightsSatisfy (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)) := by
    refine top.ge.trans (iSup_le fun μ v hEigenvector => ?_)
    replace hEigenvector : T *ᵥ v = μ • v := Module.End.mem_eigenspace_iff.1 hEigenvector
    by_cases z : v = 0
    · exact z ▸ zero_mem _
    have m1 : μ ≠ 1 := fun c => z (eq_zero_of_mulVec_eq_zero h1 (by rw [sub_mulVec, hEigenvector, c, one_smul, one_mulVec, sub_self]))
    have k : J *ᵥ W *ᵥ Fin.cons 0 v = μ • W *ᵥ Fin.cons 0 v := by
      rw [mulVec_mulVec, e, ← mulVec_mulVec, block_diagonal_mul_vec_cons, hEigenvector, ← mulVec_smul]
      exact congrArg _ (funext (Fin.cases (mul_zero μ).symm fun _ => rfl))
    have al : flagWeightsSatisfy (A 1 R) μ := alg_bound_mono (height_bound_eigenvalue n hIndexJ k fun c => z (funext fun i => congrFun (eq_zero_of_mulVec_eq_zero hW c) i.succ)) (iterate_le_A_one_of_large b)
    let π := LinearMap.funLeft ℂ ℂ (Fin.succ (n := N)) ∘ₗ W⁻¹.mulVecLin
    have hπ : ∀ s x, π (W *ᵥ Fin.cons s x) = x := fun s x => by
      show (W⁻¹ *ᵥ W *ᵥ Fin.cons s x) ∘ Fin.succ = x
      rw [mulVec_mulVec, nonsing_inv_mul _ hW.isUnit, one_mulVec]; rfl
    rw [← hπ 0 v]
    have r := le_ack_iterate2 1 R
    have r' := r.trans (le_ack_iterate2 1 _)
    refine Submodule.mem_comap.1 (Submodule.span_le.2 ?_ ((hRelation30 _ _ (Module.End.eigenspace J.mulVecLin μ) (le_trans b r')
      (n.trans r') fun w a w' a' q h => Module.End.mem_eigenspace_iff.2 (eigenspace_boundedInvariant (le_trans b r) (n.trans r) (fun i j => alg_bound_mono (hIndexJ i j) r) al
        w a w' a' q (Module.End.mem_eigenspace_iff.1 h))).le (Module.End.mem_eigenspace_iff.2 k)))
    rintro u ⟨k', a⟩
    replace k' : J *ᵥ u = μ • u := Module.End.mem_eigenspace_iff.1 k'
    obtain ⟨x, hx⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_iff_isUnit_det W).2 hW.isUnit) u
    rw [← Fin.cons_self_tail x] at hx
    rw [← hx, mulVec_mulVec, e, ← mulVec_mulVec, block_diagonal_mul_vec_cons, ← mulVec_smul] at k'
    rw [show x 0 = 0 from by_contra fun c => m1 (mul_left_eq_self₀.1 (congrFun (hMulVecInjective k') 0).symm |>.resolve_right c)] at hx
    refine Submodule.subset_span ⟨⟨Fin.tail x, μ, alg_bound_mono al (monotone_A (by omega) R), funext fun i => congrFun (hMulVecInjective k') i.succ, fun i => ?_⟩,
      (hπ 0 _).symm.trans (congrArg π hx)⟩
    rw [hx]
    rw [A_comp_eq_add, A_comp_eq_add] at a
    exact alg_bound_mono (a (i, ())) (monotone_A (by omega) R)
  obtain ⟨κ, a, -, s, li⟩ := exists_linearIndependent' ℂ (Subtype.val :
    {v : Fin N → ℂ // ∃ μ : ℂ, flagWeightsSatisfy (A 30 R) μ ∧ T *ᵥ v = μ • v ∧ ∀ i, flagWeightsSatisfy (A 30 R) ((W *ᵥ Fin.cons 0 v) i)} → _)
  have ε := ((Module.Basis.mk li (sp.trans s.ge)).indexEquiv (Pi.basisFun ℂ (Fin N))).symm
  choose Λ l1 routing_lower_bound routing_index_count_le_two_pow_T using fun k => (a (ε k)).2
  refine ⟨of fun i k => (a (ε k)).1 i, Λ, ((isUnit_iff_isUnit_det _).1 (linearIndependent_cols_iff_isUnit.1
    (li.comp ε ε.injective))).ne_zero, Matrix.ext fun i k => ?_, l1, fun i j => ?_⟩
  · rw [mul_diagonal, mul_comm _ (Λ k)]
    exact congrFun (routing_lower_bound k) i
  · cases j using Fin.cases with
    | zero => simpa [mul_apply, Fin.sum_univ_succ, matrixBlock] using alg_bound_mono (h0 i) (le_ack_iterate2 30 R)
    | succ k => simpa [mul_apply, Fin.sum_univ_succ, matrixBlock, mulVec, dotProduct] using routing_index_count_le_two_pow_T k i

section
variable {V : ValuationSubring ℂ} {p N : ℕ}
theorem valuation_int_cast_le_one4 (c : ℤ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (intCast_mem V c)
theorem valuation_nat_cast_le_one4 (c : ℕ) : V.valuation c ≤ 1 := (V.valuation_le_one_iff _).2 (natCast_mem V c)
theorem valuation_eq_one_of_dvd (h : p ∣ N) (e : V.valuation N = 1) : V.valuation p = 1 := by
  obtain ⟨q, rfl⟩ := h
  rw [Nat.cast_mul, map_mul] at e
  exact (valuation_nat_cast_le_one4 p).antisymm (e.ge.trans (mul_le_of_le_one_right' (valuation_nat_cast_le_one4 q)))
theorem flattenMatrix (h : p.Coprime N) (l : V.valuation p < 1) : V.valuation N = 1 := (valuation_nat_cast_le_one4 N).eq_of_not_lt fun k => by
  obtain ⟨a, b, e⟩ := Nat.isCoprime_iff_coprime.2 h
  have e : (a * p + b * N : ℂ) = 1 := by exact_mod_cast e
  have := V.valuation.map_add_lt (x := a * p) (y := b * N) ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (valuation_int_cast_le_one4 a)).trans_lt l))
    ((map_mul _ _ _).trans_lt ((mul_le_of_le_one_left' (valuation_int_cast_le_one4 b)).trans_lt k))
  simp [e] at this
theorem valuation_nat_eq_one_of_primes (h : ∀ p : ℕ, p.Prime → V.valuation p = 1) (z : 0 < N) : V.valuation N = 1 := by
  induction N using induction_on_primes with
  | zero => omega
  | one => simp
  | prime_mul p a k ih => rw [Nat.cast_mul, map_mul, h p k, ih (Nat.pos_of_mul_pos_left z), mul_one]
theorem exists_valuation_prime_lt_one (h : p.Prime) : ∃ V : ValuationSubring ℂ, V.valuation p < 1 := by
  obtain ⟨V, -, k⟩ := (Ideal.span {(p : (⊥ : Subring ℂ))}).image_subset_nonunits_valuationSubring (Ideal.span_singleton_ne_top fun u => by
    obtain ⟨⟨_, m⟩, e⟩ := u.exists_right_inv
    obtain ⟨n, rfl⟩ := Subring.mem_bot.1 m
    have e : (p * n : ℂ) = 1 := congrArg Subtype.val e
    exact h.not_dvd_one (Int.natCast_dvd_natCast.1 (Dvd.intro n (by exact_mod_cast e))))
  exact ⟨V, V.mem_nonunits_iff.1 (k ⟨_, Ideal.mem_span_singleton_self _, rfl⟩)⟩
end
def awayFromPrimesFilter {Ω : Type} (O : Ω → ValuationSubring ℂ) : Filter Ω :=
  ⟨{s | ∃ N : ℕ, 0 < N ∧ ∀ ω, (O ω).valuation N = 1 → ω ∈ s}, ⟨1, one_pos, fun _ _ => trivial⟩,
    fun ⟨N, p, k⟩ l => ⟨N, p, fun ω e => l (k ω e)⟩, fun ⟨N, p, k⟩ ⟨N', p', k'⟩ => ⟨N * N', Nat.mul_pos p p', fun ω e =>
      ⟨k ω (valuation_eq_one_of_dvd (dvd_mul_right N N') e), k' ω (valuation_eq_one_of_dvd (dvd_mul_left N' N) e)⟩⟩⟩
variable {σ : Type} [Fintype σ] {𝓕 : Set ((σ → ℂ) → ℂ)} {f g : (σ → ℂ) → ℂ}
theorem exists_polynomial_aeval_eq (h : ArithmeticCompatibleForms ℂ R f) : ∃ P : MvPolynomial σ AlgNumbers, ∀ x, f x = aeval x P := by
  obtain ⟨P, p, e⟩ := h ()
  obtain ⟨P, rfl⟩ := (mem_range_map_iff_coeffs_subset (f := algebraMap AlgNumbers ℂ) (x := P)).2 fun c k => by
    obtain ⟨μ, -, rfl⟩ := mem_coeffs_iff.1 k
    obtain ⟨Q, q, -, -, z⟩ := p.2 μ
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨Q, q, z⟩)⟩, rfl⟩
  exact ⟨rename (Prod.fst : σ × Unit → σ) P, fun x => ((e x).trans (eval_map _ _ _)).trans (aeval_rename _ x P).symm⟩
theorem exists_uniform_valuation_vanishing_bound (hP : ∀ f ∈ insert g 𝓕, ArithmeticCompatibleForms ℂ R f) (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ V : ValuationSubring ℂ, V.valuation N = 1 →
      ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := by
  obtain ⟨G, hG⟩ := exists_polynomial_aeval_eq (hP g (.inl rfl))
  obtain ⟨N, hPos13, k⟩ := eventually_valuation_lt_one_of_vanishing (Ω := {ω : ValuationSubring ℂ × (σ → ℂ) // (∀ i, ω.2 i ∈ ω.1) ∧ ∀ f ∈ 𝓕, ω.1.valuation (f ω.2) < 1})
    (awayFromPrimesFilter (·.1.1)) (·.1.1) (·.1.2) (fun N p => ⟨N, p, fun _ e => e⟩) (·.2.1) G fun x k => by
      rw [← map_eq_zero (algebraMap AlgNumbers ℂ), ← aeval_algebraMap_apply, ← hG]
      refine h _ (fun i => mem_algebraicClosure_iff.1 (x i).2) fun f m => ?_
      obtain ⟨P, e⟩ := exists_polynomial_aeval_eq (hP f (.inr m))
      rw [e, aeval_algebraMap_apply, k P (.of_forall fun ω => e _ ▸ ω.2.2 f m), map_zero]
  exact ⟨N, hPos13, fun V e x a c => (congrArg V.valuation (hG x)).trans_lt (k ⟨(V, x), a, c⟩ e)⟩
theorem coordWeight (adjugateTracePairing : K.valuationEquivalenceExtension) (b : ScaleAtLeast65536 R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, ArithmeticCompatibleForms ℂ R f) : valuedInvariant (A 1 R) fun V (_ : Unit) =>
    ∀ x, (∀ i, x i ∈ V) → (∀ f ∈ 𝓕, V.valuation (f x) < 1) → V.valuation (g x) < 1 := fun V _ V' _ q s x' a c => by
  have r : 1 ≤ R := le_trans (by omega) (show 65536 ≤ R from b)
  have one : productCoeff R (C 1 : MvPolynomial (FiniteCoords.ι ℂ (σ → ℂ)) ℂ) := boundedPoly_C (by simpa using of_int_cast_abs_le (K := ℂ) (c := 1) (by simpa using r) r)
  have e1 : ∀ x : σ → ℂ, ev (K := ℂ) x (C 1) = 1 := fun x => eval_C 1
  obtain ⟨x, q⟩ := adjugateTracePairing Unit (σ → ℂ) R b ((Fintype.card_eq_zero_iff.2 (inferInstanceAs (IsEmpty Empty))).trans_le (Nat.zero_le R))
    ((Fintype.card_congr (Equiv.prodPUnit σ)).trans_le n) V' () V () (fun P Q p p' => (q P Q p p').symm) x'
  replace q : ∀ P Q, productCoeff R P → productCoeff R Q → (V'.1.valuation (ev x' P) ≤ V'.1.valuation (ev x' Q) ↔
    V.1.valuation (ev x P) ≤ V.1.valuation (ev x Q)) := eqv_snd q
  have t : ∀ f ∈ insert g 𝓕, V'.1.valuation (f x') < 1 ↔ V.1.valuation (f x) < 1 := fun f m => by
    obtain ⟨P, p, e⟩ := hP f m ()
    replace e : ∀ x, ev x P = f x := fun x => (e x).symm
    simpa only [e, e1, Valuation.map_one, not_le] using (q _ _ one p).not
  refine (t g (.inl rfl)).2 (s x (fun i => ?_) fun f m => (t f (.inr m)).1 (c f m))
  obtain ⟨P, p, e⟩ : ∃ P, productCoeff R P ∧ ∀ x : σ → ℂ, ev (K := ℂ) x P = x i :=
    ⟨X (i, ()), poly_bound_X r _, fun x => eval_X (f := FiniteCoords.e (K := ℂ) x) (i, ())⟩
  have := q _ _ p one
  simp only [e, e1, Valuation.map_one, ValuationSubring.valuation_le_one_iff] at this
  exact this.1 (a i)
theorem valuation_lt_one_of_algebraic_vanishing (adjugateTracePairing : K.valuationEquivalenceExtension) (v1 : K.UniformBoundStatement) (b : ScaleAtLeast65536 R) (n : Fintype.card σ ≤ R) (hP : ∀ f ∈ insert g 𝓕, ArithmeticCompatibleForms ℂ R f)
    (h : ∀ x, (∀ i, IsAlgebraic ℚ (x i)) → (∀ f ∈ 𝓕, f x = 0) → g x = 0) (O : ValuationSubring ℂ)
    (o : O.valuation ((A 9 R).factorial : ℂ) = 1) :
    ∀ x, (∀ i, x i ∈ O) → (∀ f ∈ 𝓕, O.valuation (f x) < 1) → O.valuation (g x) < 1 := by
  obtain ⟨N, hPos13, hN⟩ := exists_uniform_valuation_vanishing_bound hP h
  have hVectorBound := v1 _ _ (le_trans b (le_ack_iterate2 1 R)) (coordWeight adjugateTracePairing b n hP) fun c => by
    obtain ⟨p, l, k⟩ := Nat.exists_infinite_primes (c + N + 1)
    obtain ⟨V, v⟩ := exists_valuation_prime_lt_one k
    exact ⟨p, k, by omega, V, v, hN V (flattenMatrix (k.coprime_iff_not_dvd.2 (Nat.not_dvd_of_pos_of_lt hPos13 (by omega))) v)⟩
  have l := monotone_A (show 1 ≤ 9 by omega) R
  generalize A 1 R = a at hVectorBound l
  generalize A 9 R = a' at o l
  by_cases c : ∀ p : ℕ, p.Prime → O.valuation p = 1
  · exact hN O (valuation_nat_eq_one_of_primes c hPos13)
  obtain ⟨p, c⟩ := not_forall.1 c
  obtain ⟨k, c⟩ := Classical.not_imp.1 c
  exact hVectorBound p k (not_le.1 fun u => c (valuation_eq_one_of_dvd (Nat.dvd_factorial k.pos (u.trans l)) o)) O ((valuation_nat_cast_le_one4 p).lt_of_ne c)

end PureShimuraBounds2.heightSubmodule.IndexBound
