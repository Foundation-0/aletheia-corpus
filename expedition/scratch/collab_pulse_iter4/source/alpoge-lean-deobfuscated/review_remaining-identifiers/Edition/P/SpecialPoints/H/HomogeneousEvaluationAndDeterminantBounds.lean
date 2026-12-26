/- Reading edition
Extracts independent evaluation matrices, expands homogeneous components into finitely
many monomials, and bounds monomial values and determinants for use in valuation
estimates.
-/

import Mathlib
import P.SpecialPoints.E.EffectiveModelAndReductionSpecs
import P.SpecialPoints.B.BoundedAlgebraicInterface

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M.CoordPolynomial
open PureShimura2.MatrixGroup MvPolynomial

theorem exists_eval_det_ne_zero {K Y : Type} [Field K] : ∀ (r : ℕ) (f : Fin r → Y → K), LinearIndependent K f →
    ∃ y : Fin r → Y, (Matrix.of fun i j => f i (y j)).det ≠ 0
  | 0, _, _ => ⟨Fin.elim0, by simp⟩
  | r + 1, f, hf => by
    obtain ⟨y, hy⟩ := exists_eval_det_ne_zero r (fun i => f (Fin.castSucc i)) (hf.comp _ (Fin.castSucc_injective r))
    let c : Fin (r + 1) → K := fun i => (-1) ^ (i + Fin.last r : ℕ) *
      (Matrix.of fun a b => f (i.succAbove a) (y b)).det
    have hc : c (Fin.last r) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) ?_
      simpa [Fin.succAbove_last] using hy
    have hg : (∑ i, c i • f i) ≠ 0 := fun h => hc (Fintype.linearIndependent_iff.1 hf c h _)
    obtain ⟨x, hx⟩ := Function.ne_iff.1 hg
    refine ⟨Fin.snoc (α := fun _ => Y) y x, ?_⟩
    rw [Matrix.det_succ_column _ (Fin.last r)]
    convert hx using 1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hs : (Matrix.of fun i j => f i (Fin.snoc (α := fun _ => Y) y x j)).submatrix i.succAbove
        (Fin.last r).succAbove = Matrix.of fun a b => f (i.succAbove a) (y b) := by
      ext a b; simp [Fin.succAbove_last]
    rw [hs]; simp only [Matrix.of_apply, Fin.snoc_last]; ring

theorem exists_independent_spanning_subfamily {K Y ι : Type} [Field K] [Fintype ι] (v : ι → Y → K) :
    ∃ (r : ℕ) (σ : Fin r → ι), LinearIndependent K (fun j => v (σ j)) ∧ Function.Injective σ ∧
      ∀ c, v c ∈ Submodule.span K (Set.range fun j => v (σ j)) := by
  obtain ⟨b, hb, hbSubset, hli⟩ := exists_linearIndependent K (Set.range v)
  have hfin : b.Finite := (Set.finite_range v).subset hb
  haveI : Fintype b := hfin.fintype
  let e := Fintype.equivFin b
  have hmem : ∀ j : Fin (Fintype.card b), ∃ c, v c = ((e.symm j : b) : Y → K) := fun j => hb (e.symm j).2
  choose σ hσ using hmem
  have hvs : (fun j => v (σ j)) = fun j => ((e.symm j : b) : Y → K) := funext hσ
  have hliPerm : LinearIndependent K fun j => v (σ j) := by
    rw [hvs]; exact hli.comp _ e.symm.injective
  refine ⟨_, σ, hliPerm, fun i j h => hliPerm.injective (by simp only [h]), fun c => ?_⟩
  have hr : Set.range (fun j => v (σ j)) = b := by
    rw [hvs]; ext u; constructor
    · rintro ⟨j, rfl⟩; exact (e.symm j).2
    · intro hu; exact ⟨e ⟨u, hu⟩, by simp⟩
  rw [hr, hbSubset]; exact Submodule.subset_span ⟨c, rfl⟩

theorem valuation_mul_lt_one3 {V : ValuationSubring ℂ} {x y : ℂ} (hx : V.valuation x ≤ 1) (hy : V.valuation y < 1) :
    V.valuation (x * y) < 1 := by
  rw [Valuation.map_mul]
  exact lt_of_le_of_lt (mul_le_of_le_one_left' hx) hy

theorem valuation_small_int_eq_one {n : ℤ} {p : ℕ} (hp : p.Prime) (h0 : n ≠ 0) (hn : |n| < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (n : ℂ) = 1 := by
  have hle : ∀ k : ℤ, V.valuation (k : ℂ) ≤ 1 := fun k => (V.valuation_le_one_iff _).2 (intCast_mem V k)
  refine le_antisymm (hle n) (not_lt.1 fun hlt => ?_)
  have hcop : IsCoprime (p : ℤ) n := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnd : ¬ p ∣ n.natAbs := fun hd => by
      have h1 := Nat.le_of_dvd (Int.natAbs_pos.2 h0) hd
      have h2 : (n.natAbs : ℤ) < p := by rw [Int.natCast_natAbs]; exact hn
      omega
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 hnd
  obtain ⟨u, w, huw⟩ := hcop
  have h1 : ((u * p + w * n : ℤ) : ℂ) = 1 := by rw [huw]; simp
  have h2 : V.valuation ((u * p + w * n : ℤ) : ℂ) < 1 := by
    push_cast
    refine Valuation.map_add_lt _ (valuation_mul_lt_one3 (hle u) (by exact_mod_cast hV)) (valuation_mul_lt_one3 (hle w) hlt)
  rw [h1, Valuation.map_one] at h2
  exact lt_irrefl _ h2

theorem integral_mem_valuation_subring2 {y : ℂ} (h : IsIntegral ℤ y) (V : ValuationSubring ℂ) : y ∈ V := by
  have h' : IsIntegral (V.valuation.integer) y := h.tower_top
  have := (Valuation.integer.integers V.valuation).mem_of_integral h'
  exact (V.valuation_le_one_iff _).1 this

theorem mem_valuation_of_height_lt_prime {R : ℕ} {z : ℂ} (hz : flagWeightsSatisfy R z) {p : ℕ} (hp : p.Prime) (hRLt : R < p) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : z ∈ V := by
  obtain ⟨P, hP0, -, hPc, hPz⟩ := hz
  have hlc : V.valuation (P.leadingCoeff : ℂ) = 1 :=
    valuation_small_int_eq_one hp (Polynomial.leadingCoeff_ne_zero.2 hP0) (lt_of_le_of_lt (hPc P.natDegree) (by exact_mod_cast hRLt)) V hV
  have hmem : P.leadingCoeff • z ∈ V := integral_mem_valuation_subring2 (isIntegral_leadingCoeff_smul (p := P) (x := z) hPz) V
  rw [zsmul_eq_mul, ← V.valuation_le_one_iff, Valuation.map_mul, hlc, one_mul] at hmem
  exact (V.valuation_le_one_iff _).1 hmem

theorem algebraic_of_bounded_height {R : ℕ} {z : ℂ} (h : flagWeightsSatisfy R z) : z ∈ AlgNumbers := by
  obtain ⟨P, hP0, -, -, hPz⟩ := h
  have : IsAlgebraic ℤ z := ⟨P, hP0, hPz⟩
  exact (this.extendScalars (algebraMap ℤ ℚ).injective_int).isIntegral

section
variable {T : AuxiliaryBounds}

theorem eq_zero_of_forall_eval_eq_zero2 (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 := T.ind {f} ((linearIndepOn_singleton_iff AlgNumbers).2 hf)
  exact (linearIndepOn_singleton_iff ℂ).1 h1 (funext fun x => h x)

theorem eval_aeval_eq_aeval_eval {κ : Type} (z : κ → T.R) (x : T.X) (P : MvPolynomial κ AlgNumbers) :
    T.ev x (aeval z P) = aeval (fun i => T.ev x (z i)) P := by
  rw [← AlgHom.comp_apply, comp_aeval]

theorem aeval_smul_of_homogeneous3 {κ : Type} {Q : MvPolynomial κ AlgNumbers} {j : ℕ} (hQ : Q.IsHomogeneous j) (c : ℂ) (w : κ → ℂ) :
    aeval (c • w) Q = c ^ j * aeval w Q := by
  conv_lhs => rw [Q.as_sum]
  conv_rhs => rw [Q.as_sum]
  simp only [map_sum, aeval_monomial, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hDegEq : m.degree = j := by
    have := hQ (mem_support_iff.1 hm)
    rw [Finsupp.degree_eq_weight_one]; exact this
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [← Finsupp.degree_apply, hDegEq]; ring

theorem degree_aeval_of_homogeneous {κ : Type} (z : κ → T.R) (hz : ∀ i, T.extendedDegree 1 (z i)) {Q : MvPolynomial κ AlgNumbers} {j : ℕ}
    (hQ : Q.IsHomogeneous j) : T.extendedDegree j (aeval z Q) := by
  intro s x
  show T.ev (s • x) (aeval z Q) = s.1 ^ j * T.ev x (aeval z Q)
  rw [eval_aeval_eq_aeval_eval, eval_aeval_eq_aeval_eval]
  have : (fun i => T.ev (s • x) (z i)) = s.1 • fun i => T.ev x (z i) := by
    funext i; simpa [Pi.smul_apply] using hz i s x
  rw [this, aeval_smul_of_homogeneous3 hQ]

theorem aeval_eq_aeval_homogeneous_component {κ : Type} (z : κ → T.R) (hz : ∀ i, T.extendedDegree 1 (z i)) (d : ℕ) (P : MvPolynomial κ AlgNumbers)
    (h : T.extendedDegree d (aeval z P)) : aeval z P = aeval z (homogeneousComponent d P) := by
  classical
  set N := max P.totalDegree d + 1 with hN
  have hP : P = ∑ j ∈ Finset.range N, homogeneousComponent j P := by
    conv_lhs => rw [← sum_homogeneousComponent P]
    refine Finset.sum_subset (fun j hj => ?_) (fun j hj hj' => ?_)
    · simp only [Finset.mem_range] at hj ⊢; omega
    · simp only [Finset.mem_range] at hj hj'
      exact homogeneousComponent_eq_zero _ _ (by omega)
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_eval_eq_zero2 _ fun x => ?_
  have hsum : ∀ y, T.ev y (aeval z P) =
      ∑ j ∈ Finset.range N, T.ev y (aeval z (homogeneousComponent j P)) := by
    intro y; conv_lhs => rw [hP]
    rw [map_sum, map_sum]
  have hEvSmulComp : ∀ j (s : ℂˣ), T.ev (s • x) (aeval z (homogeneousComponent j P)) =
      s.1 ^ j * T.ev x (aeval z (homogeneousComponent j P)) :=
    fun j s => degree_aeval_of_homogeneous z hz (homogeneousComponent_isHomogeneous j P) s x
  have key : ∀ s : ℂ, s ≠ 0 → ∑ j ∈ Finset.range N,
      T.ev x (aeval z (homogeneousComponent j P)) * (s ^ j - s ^ d) = 0 := by
    intro s hs
    have h1 : T.ev (Units.mk0 s hs • x) (aeval z P) = s ^ d * T.ev x (aeval z P) := h (Units.mk0 s hs) x
    rw [hsum, hsum] at h1
    simp only [hEvSmulComp, Units.val_mk0] at h1
    rw [← sub_eq_zero] at h1
    rw [← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  let Q : Polynomial ℂ := ∑ j ∈ Finset.range N,
    Polynomial.C (T.ev x (aeval z (homogeneousComponent j P))) * (Polynomial.X ^ j - Polynomial.X ^ d)
  have hQ : Q = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine Set.Infinite.mono (fun s (hs : s ≠ 0) => ?_) (Set.finite_singleton (0 : ℂ)).infinite_compl
    simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Q, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X]
    exact key s hs
  have hc0 : ∀ j ∈ Finset.range N, j ≠ d → T.ev x (aeval z (homogeneousComponent j P)) = 0 := by
    intro j hj hNe22
    have h2 := congrArg (fun q => Polynomial.coeff q j) hQ
    simpa [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow, hNe22, hj, mul_sub] using h2
  have hd : d ∈ Finset.range N := by simp only [Finset.mem_range, N]; omega
  rw [map_sub, hsum x, Finset.sum_eq_single d (fun j hj hNe22 => hc0 j hj hNe22) (fun h => absurd hd h)]
  exact sub_self _

end

def degreeExponents (κ : Type) [Fintype κ] (d : ℕ) : Finset (κ →₀ ℕ) := by
  classical exact ((Finset.univ : Finset (κ → Fin (d + 1))).image
    fun e => Finsupp.equivFunOnFinite.symm fun i => (e i : ℕ)).filter fun c => c.degree = d

theorem mem_degree_exponents_iff {κ : Type} [Fintype κ] {d : ℕ} {c : κ →₀ ℕ} : c ∈ degreeExponents κ d ↔ c.degree = d := by
  classical
  unfold degreeExponents
  rw [Finset.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨Finset.mem_image.2 ⟨fun i => ⟨c i, ?_⟩, Finset.mem_univ _, ?_⟩, h⟩⟩
  · have : c i ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  · ext i; simp

theorem card_degree_exponents_le {κ : Type} [Fintype κ] (d : ℕ) : (degreeExponents κ d).card ≤ (d + 1) ^ Fintype.card κ := by
  classical
  unfold degreeExponents
  refine (Finset.card_filter_le _ _).trans ((Finset.card_image_le).trans ?_)
  simp

theorem homogeneous_component_eq_sum {κ : Type} [Fintype κ] (d : ℕ) (P : MvPolynomial κ AlgNumbers) :
    homogeneousComponent d P = ∑ c ∈ degreeExponents κ d, monomial c (P.coeff c) := by
  classical
  ext c'
  rw [coeff_homogeneousComponent, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases h : c'.degree = d
  · rw [if_pos h, if_pos (mem_degree_exponents_iff.2 h)]
  · rw [if_neg h, if_neg (fun h' => h (mem_degree_exponents_iff.1 h'))]

theorem bounded_height_monomial_value {R : ℕ} {κ : Type} [Fintype κ] (hκ : Fintype.card κ ≤ R) (w : κ → ℂ) (hw : ∀ k, flagWeightsSatisfy R (w k))
    (c : κ →₀ ℕ) (hc : ∀ k, c k ≤ R) : flagWeightsSatisfy (AlgebraicHeight.scale2^[8] R) (c.prod fun k n => w k ^ n) := by
  have hPowWeights : ∀ k, flagWeightsSatisfy (AlgebraicHeight.scale2^[4] R) (w k ^ c k) := by
    intro k
    have := AlgebraicHeight.bounded_prod3 (s := Finset.range (c k)) (f := fun _ => w k) (by simpa using hc k) (fun _ _ => hw k)
    simpa using this
  have := AlgebraicHeight.bounded_prod3 (s := c.support) (f := fun k => w k ^ c k) (R := AlgebraicHeight.scale2^[4] R)
    ((Finset.card_le_univ _).trans (hκ.trans (AlgebraicHeight.ground_le_iterated_scale 4 R))) (fun k _ => hPowWeights k)
  simpa [Finsupp.prod, ← Function.iterate_add_apply] using this

theorem bounded_height_det {R r : ℕ} (hB : ScaleAtLeast65536 R) (hr : r ≤ AlgebraicHeight.scale2 R) (M : Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i j, flagWeightsSatisfy (AlgebraicHeight.scale2^[8] R) (M i j)) : flagWeightsSatisfy (AlgebraicHeight.scale2^[20] R) M.det := by
  have h2 : ∀ k, 2 ≤ AlgebraicHeight.scale2^[k] R := fun k => le_trans (by unfold ScaleAtLeast65536 at hB; omega) (AlgebraicHeight.ground_le_iterated_scale k R)
  rw [Matrix.det_apply]
  have hProdWeights : ∀ τ : Equiv.Perm (Fin r), flagWeightsSatisfy (AlgebraicHeight.scale2^[12] R) (∏ i, M (τ i) i) := by
    intro τ
    have := AlgebraicHeight.bounded_prod3 (s := Finset.univ) (f := fun i => M (τ i) i) (R := AlgebraicHeight.scale2^[8] R)
      (by simpa using hr.trans (AlgebraicHeight.iterated_scale_mono (k := 1) (l := 8) (by norm_num) R)) (fun i _ => hM _ _)
    simpa [← Function.iterate_add_apply] using this
  have hSignProdWeights : ∀ τ : Equiv.Perm (Fin r), flagWeightsSatisfy (AlgebraicHeight.scale2^[16] R) (Equiv.Perm.sign τ • ∏ i, M (τ i) i) := by
    intro τ
    rw [Units.smul_def, zsmul_eq_mul]
    have hs : flagWeightsSatisfy (AlgebraicHeight.scale2^[12] R) (((Equiv.Perm.sign τ : ℤ) : ℂ)) := by
      refine AlgebraicHeight.of_int_cast_abs_le ?_ (le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12))
      rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> rw [h] <;>
        simp only [Units.val_one, Units.val_neg, abs_neg, abs_one] <;>
        exact_mod_cast le_trans (by norm_num : (1 : ℕ) ≤ 2) (h2 12)
    have := AlgebraicHeight.bounded_mul6 hs (hProdWeights τ) (h2 12)
    simpa [← Function.iterate_add_apply] using this
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin r))).card ≤ AlgebraicHeight.scale2^[16] R := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    exact (AlgebraicHeight.factorial_le_tensorPow r).trans ((AlgebraicHeight.tensor_pow_monotone hr).trans (AlgebraicHeight.iterated_scale_mono (by norm_num : 2 ≤ 16) R))
  have := AlgebraicHeight.bounded_sum4 (s := Finset.univ) (R := AlgebraicHeight.scale2^[16] R) (f := fun τ => Equiv.Perm.sign τ • ∏ i, M (τ i) i)
    hcard (fun τ _ => hSignProdWeights τ)
  simpa [← Function.iterate_add_apply] using this

theorem homogeneous_valuation_bound_of_growth {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : VanishingSetReductionBound F := by
  classical
  intro T m R hM d hd X hX H p hp hRLt V hV a hda hMatchData
  obtain ⟨hB, hκ, -⟩ := hM
  have hA : ∀ k ≤ 16384, AlgebraicHeight.scale2^[k] R ≤ F R := fun k hk =>
    (AlgebraicHeight.iterate_le_A_one_of_large hB hk).trans ((Function.monotone_iterate_of_id_le (fun n => (lt_ack_right 6 n).le)
      (by norm_num : 1 ≤ 9) R).trans (g.le R))
  have hRLtP : R < p := lt_of_le_of_lt (hA 0 (by norm_num) : R ≤ F R) hRLt
  have hEvWeights : ∀ x ∈ X, ∀ i, flagWeightsSatisfy R (T.ev x (m.z i)) := fun x hx i => hX x hx (i, ())
  have hqb : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ AlgNumbers := fun x hx i => algebraic_of_bounded_height (hEvWeights x hx i)
  have hEvMemV : ∀ x ∈ X, ∀ i, T.ev x (m.z i) ∈ V := fun x hx i => mem_valuation_of_height_lt_prime (hEvWeights x hx i) hp hRLtP V hV
  have hadj : ∀ b : m.A V ⊤, b.1 ∈ Algebra.adjoin AlgNumbers (Set.range m.z) := by
    intro b
    have hle : m.A V ⊤ ≤ (Algebra.adjoin AlgNumbers (Set.range m.z)).toSubring := by
      refine Subring.closure_le.2 (Set.union_subset ?_ ?_)
      · rintro _ ⟨q, -, rfl⟩; exact Subalgebra.algebraMap_mem _ q
      · rintro _ ⟨i, rfl⟩; exact Algebra.subset_adjoin ⟨i, rfl⟩
    exact hle b.2
  obtain ⟨P, hP⟩ : ∃ P : MvPolynomial m.κ AlgNumbers, aeval m.z P = a.1 := by
    have := hadj a
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    exact this
  have hPolyBound := aeval_eq_aeval_homogeneous_component m.z m.hOneLeZ2 d P (by rw [hP]; exact hda)
  have haM : a.1 = ∑ c ∈ degreeExponents m.κ d, algebraMap AlgNumbers T.R (P.coeff c) * m.generatorMonomial c := by
    rw [← hP, hPolyBound, homogeneous_component_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [aeval_monomial]; rfl
  have hcle : ∀ c ∈ degreeExponents m.κ d, ∀ k, c k ≤ R := by
    intro c hc k
    have : c k ≤ c.degree := by
      rw [Finsupp.degree_eq_sum]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
    rw [mem_degree_exponents_iff.1 hc] at this; omega
  let evalVals : X → m.κ → AlgNumbers := fun x i => ⟨T.ev x.1 (m.z i), hqb x.1 x.2 i⟩
  let monomialEval : degreeExponents m.κ d → X → AlgNumbers := fun c x => c.1.prod fun i k => evalVals x i ^ k
  have hvf : ∀ c x, algebraMap AlgNumbers ℂ (monomialEval c x) = T.ev x.1 (m.generatorMonomial c.1) := by
    intro c x
    simp only [monomialEval, AuxiliaryBounds.termModel.generatorMonomial, Finsupp.prod, map_prod, map_pow]
    rfl
  let va : X → AlgNumbers := fun x => ∑ c : degreeExponents m.κ d, P.coeff c.1 * monomialEval c x
  have hva : ∀ x : X, algebraMap AlgNumbers ℂ (va x) = T.ev x.1 a.1 := by
    intro x
    rw [haM, ← Finset.sum_coe_sort (degreeExponents m.κ d) (fun c => algebraMap AlgNumbers T.R (P.coeff c) * m.generatorMonomial c),
      map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_mul, map_mul, hvf, AlgHom.commutes]
  obtain ⟨r, σ, hli, hσ, hSpanRepr⟩ := exists_independent_spanning_subfamily (K := AlgNumbers) (Y := X) monomialEval
  obtain ⟨y, hy⟩ := exists_eval_det_ne_zero r (fun j => monomialEval (σ j)) hli
  have hmem : va ∈ Submodule.span AlgNumbers (Set.range fun j => monomialEval (σ j)) := by
    have : va = ∑ c : degreeExponents m.κ d, P.coeff c.1 • monomialEval c := by
      funext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, va]
    rw [this]; exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (hSpanRepr c)
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun AlgNumbers).1 hmem
  have hvaRepr : ∀ x, va x = ∑ i, μ i * monomialEval (σ i) x := fun x => by
    rw [← hμ]; simp [Finset.sum_apply]
  set f : T.R := a.1 - ∑ i, algebraMap AlgNumbers T.R (μ i) * m.generatorMonomial (σ i).1 with hf
  have hShearMem3 : ∀ c, m.generatorMonomial c ∈ Algebra.adjoin AlgNumbers (Set.range m.z) := by
    intro c; unfold AuxiliaryBounds.termModel.generatorMonomial Finsupp.prod
    exact Subalgebra.prod_mem _ fun k _ => Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self k)) _
  have hExtDeg : ∀ c ∈ degreeExponents m.κ d, T.extendedDegree d (m.generatorMonomial c) := by
    intro c hc
    have := degree_aeval_of_homogeneous m.z m.hOneLeZ2 (isHomogeneous_monomial (1 : AlgNumbers) (mem_degree_exponents_iff.1 hc))
    rwa [aeval_monomial, map_one, one_mul] at this
  have hfix : f ∈ T.fixedPoints m.Γ := (m.full f).2 (Subalgebra.sub_mem _ (hadj a)
    (Subalgebra.sum_mem _ fun i _ => Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (hShearMem3 _)))
  have hDf : T.extendedDegree d f := by
    intro s x
    show T.ev (s • x) f = s.1 ^ d * T.ev x f
    have ha' : T.ev (s • x) a.1 = s.1 ^ d * T.ev x a.1 := hda s x
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [ha', mul_sub, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show T.ev (s • x) (m.generatorMonomial (σ i).1) = s.1 ^ d * T.ev x (m.generatorMonomial (σ i).1) from hExtDeg _ (σ i).2 s x]
    ring
  have hfVanish : ∀ x ∈ X, T.ev x f = 0 := by
    intro x hx
    simp only [hf, map_sub, map_sum, map_mul, AlgHom.commutes]
    rw [← hva ⟨x, hx⟩, hvaRepr ⟨x, hx⟩, map_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_mul, hvf]
  set M : Matrix (Fin r) (Fin r) AlgNumbers := Matrix.of fun i j => monomialEval (σ i) (y j) with hMDef
  have hvm : Matrix.vecMul μ M = fun j => va (y j) := by
    funext j
    simp only [Matrix.vecMul, dotProduct, M, Matrix.of_apply]
    rw [hvaRepr]
  have hDetUnit : IsUnit M.det := isUnit_iff_ne_zero.2 hy
  have hMuEq : μ = Matrix.vecMul (fun j => va (y j)) M⁻¹ := by
    rw [← hvm, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hDetUnit, Matrix.vecMul_one]
  have hMEntry : ∀ i j, algebraMap AlgNumbers ℂ (M i j) = (σ i).1.prod fun k n => T.ev (y j).1 (m.z k) ^ n := by
    intro i j
    simp only [M, Matrix.of_apply, monomialEval, Finsupp.prod, map_prod, map_pow]
    rfl
  have hMEntryMemV : ∀ i j, algebraMap AlgNumbers ℂ (M i j) ∈ V := by
    intro i j
    rw [hMEntry]
    simp only [Finsupp.prod]
    exact prod_mem fun k _ => pow_mem (hEvMemV _ (y j).2 k) _
  have hr : r ≤ AlgebraicHeight.scale2 R := by
    have h1 : r ≤ (degreeExponents m.κ d).card := by
      simpa using Fintype.card_le_of_injective σ hσ
    exact h1.trans ((card_degree_exponents_le d).trans (AlgebraicHeight.twice_pow_le (by omega) (by omega)))
  have hFlagWeights : flagWeightsSatisfy (AlgebraicHeight.scale2^[20] R) (M.map (algebraMap AlgNumbers ℂ)).det := by
    refine bounded_height_det hB hr _ fun i j => ?_
    rw [Matrix.map_apply, hMEntry]
    exact bounded_height_monomial_value hκ _ (fun k => hEvWeights _ (y j).2 k) _ (hcle _ (σ i).2)
  have hδ : algebraMap AlgNumbers ℂ M.det = (M.map (algebraMap AlgNumbers ℂ)).det := RingHom.map_det _ _
  have hDetInvMemV : (algebraMap AlgNumbers ℂ M.det)⁻¹ ∈ V := by
    rw [hδ]
    exact mem_valuation_of_height_lt_prime (AlgebraicHeight.bounded_inv hFlagWeights) hp (lt_of_le_of_lt (hA 20 (by norm_num)) hRLt) V hV
  have hinv : ∀ i j, algebraMap AlgNumbers ℂ (M⁻¹ i j) ∈ V := by
    intro i j
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, map_mul, Ring.inverse_eq_inv', map_inv₀]
    refine mul_mem hDetInvMemV ?_
    let intMatrix : Matrix (Fin r) (Fin r) V.toSubring := Matrix.of fun i j => ⟨_, hMEntryMemV i j⟩
    have h1 : (algebraMap AlgNumbers ℂ).mapMatrix M = V.toSubring.subtype.mapMatrix intMatrix := by ext i j; rfl
    have h2 := congrFun (congrFun (RingHom.map_adjugate (algebraMap AlgNumbers ℂ) M) i) j
    rw [h1, ← RingHom.map_adjugate] at h2
    have h3 : algebraMap AlgNumbers ℂ (M.adjugate i j) = (intMatrix.adjugate i j : ℂ) := h2
    rw [h3]; exact (intMatrix.adjugate i j).2
  have hMuValLt : ∀ i, V.valuation (algebraMap AlgNumbers ℂ (μ i)) < 1 := by
    intro i
    rw [hMuEq]
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul]
    refine V.valuation.map_sum_lt one_ne_zero fun j _ => ?_
    rw [mul_comm]
    refine valuation_mul_lt_one3 ((V.valuation_le_one_iff _).2 (hinv j i)) ?_
    rw [hva]; exact hMatchData _ (y j).2
  have hfin : a.1 = ∑ i, algebraMap AlgNumbers T.R (μ i) * m.generatorMonomial (σ i).1 := sub_eq_zero.1 (H f hfix hDf hfVanish)
  have hMonoMem : ∀ c, m.generatorMonomial c ∈ m.A V ⊤ := by
    intro c; unfold AuxiliaryBounds.termModel.generatorMonomial Finsupp.prod
    exact Subring.prod_mem _ fun k _ =>
      Subring.pow_mem _ (Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self k))) _
  have hMuMem : ∀ i, algebraMap AlgNumbers T.R (μ i) ∈ m.A V ⊤ := fun i =>
    Subring.subset_closure (Or.inl ⟨μ i, ⟨(V.valuation_le_one_iff _).1 (hMuValLt i).le, by simp⟩, rfl⟩)
  have hsum : a = ∑ i, (⟨_, hMuMem i⟩ : m.A V ⊤) * ⟨_, hMonoMem (σ i).1⟩ := by
    apply Subtype.ext; rw [hfin]; push_cast; rfl
  rw [hsum]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨μ i, hMuValLt i, rfl⟩)

theorem homogeneous_valuation_bound_iterated {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F) : VanishingSetReductionBound (hxPolar F) := by
  intro T m R hM d hd X hX H p hp hRLt
  have hIdLeF : id ≤ F := fun n =>
    (Function.id_le_iterate_of_id_le (fun k => (lt_ack_right 6 k).le) 9 n).trans (g.le n)
  exact homogeneous_valuation_bound_of_growth g T m R hM d hd X hX H p hp
    (lt_of_le_of_lt (Function.monotone_iterate_of_id_le hIdLeF (by norm_num : 1 ≤ 99) R : F R ≤ hxPolar F R) hRLt)

end PureShimuraBounds2.M.CoordPolynomial
