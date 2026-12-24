/- Reading edition
Shows algebraic numbers are integral at almost all primes, builds finite-dimensional spans
of degree-d monomials, and proves that vanishing on a point set is detected by finitely
many points.
-/

import Mathlib
import P.PureShimura.M.ModPFrobeniusLiftReductionSteps

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModPFrobenius
open MvPolynomial PureShimura2.MatrixGroup PureShimura2.MatrixGroup.AuxiliaryBounds

theorem valuation_natCast_eq_one_of_coprime6 (p N : ℕ) (hp : p.Prime) (hN : ¬ p ∣ N) (V : ValuationSubring ℂ)
    (hV : V.valuation (p : ℂ) < 1) : V.valuation (N : ℂ) = 1 := by
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hN)
  obtain ⟨a, b, hab⟩ := hcop
  have hab' : (a : ℂ) * p + b * N = 1 := by exact_mod_cast hab
  have hint : ∀ z : ℤ, V.valuation (z : ℂ) ≤ 1 := fun z =>
    (V.valuation_le_one_iff _).2 (intCast_mem V z)
  refine le_antisymm ((V.valuation_le_one_iff _).2 (natCast_mem V N)) (not_lt.1 fun hlt => ?_)
  have h1 : V.valuation ((a : ℂ) * p) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint a)) hV
  have h2 : V.valuation ((b : ℂ) * N) < 1 := by
    rw [map_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_left' (hint b)) hlt
  have h3 := Valuation.map_add_lt _ h1 h2
  rw [hab', map_one] at h3
  exact lt_irrefl _ h3

theorem algebraic_mem_valuationSubring_almost_all (β : ℂ) (hβ : β ∈ algebraicClosure ℚ ℂ) : ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N →
    ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 → β ∈ V := by
  have h1 : IsAlgebraic ℚ β := mem_algebraicClosure_iff.1 hβ
  have h2 : IsAlgebraic ℤ β := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).2 h1
  obtain ⟨y, hy0, hy⟩ := h2.exists_integral_multiple
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy0, fun p hp hNotDvd V hV => ?_⟩
  have hy' : IsIntegral ℤ ((y : ℂ) * β) := by rwa [Algebra.smul_def, eq_intCast] at hy
  have hyV : (y : ℂ) * β ∈ V := by
    have hi : IsIntegral V ((y : ℂ) * β) := hy'.tower_top
    obtain ⟨b, hb⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
    rw [← hb]; exact b.2
  have hValY : V.valuation (y : ℂ) = 1 := by
    have h := valuation_natCast_eq_one_of_coprime6 p y.natAbs hp hNotDvd V hV
    rcases Int.natAbs_eq y with e | e
    · rw [e, Int.cast_natCast]; exact h
    · rw [e, Int.cast_neg, Int.cast_natCast, Valuation.map_neg]; exact h
  rw [← V.valuation_le_one_iff]
  have h3 : V.valuation ((y : ℂ) * β) ≤ 1 := (V.valuation_le_one_iff _).2 hyV
  rwa [map_mul, hValY, one_mul] at h3

theorem algebraic_family_mem_valuationSubring {ι : Type} [Fintype ι] (β : ι → ℂ) (hβ : ∀ i, β i ∈ algebraicClosure ℚ ℂ) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∀ V : ValuationSubring ℂ, V.valuation (p : ℂ) < 1 →
      ∀ i, β i ∈ V := by
  choose N hN h using fun i => algebraic_mem_valuationSubring_almost_all (β i) (hβ i)
  exact ⟨∏ i, N i, Finset.prod_pos fun i _ => hN i, fun p hp hNotDvd V hV i =>
    h i p hp (fun hd => hNotDvd (dvd_trans hd (Finset.dvd_prod_of_mem N (Finset.mem_univ i)))) V hV⟩

theorem valuation_eq_one_of_unit_mem (V : ValuationSubring ℂ) (β : ℂ) (h0 : β ≠ 0) (h1 : β ∈ V) (h2 : β⁻¹ ∈ V) :
    V.valuation β = 1 := by
  have hle : V.valuation β ≤ 1 := (V.valuation_le_one_iff β).2 h1
  have hle' : V.valuation β⁻¹ ≤ 1 := (V.valuation_le_one_iff _).2 h2
  have hm : V.valuation β * V.valuation β⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
  refine le_antisymm hle (not_lt.1 fun hlt => ?_)
  have h3 : V.valuation β * V.valuation β⁻¹ < 1 := lt_of_le_of_lt (mul_le_of_le_one_right' hle') hlt
  exact absurd hm (ne_of_lt h3)

variable {T : AuxiliaryBounds}

theorem isHomogeneous_mul4 {a b : ℕ} {f g : T.R} (hf : T.extendedDegree a f) (hg : T.extendedDegree b g) : T.extendedDegree (a + b) (f * g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ b * T.ev x g := hg s x
  show T.ev (s • x) (f * g) = s.1 ^ (a + b) * T.ev x (f * g)
  rw [map_mul, map_mul, h1, h2, pow_add]; ring

theorem isHomogeneous_add {a : ℕ} {f g : T.R} (hf : T.extendedDegree a f) (hg : T.extendedDegree a g) : T.extendedDegree a (f + g) := by
  intro s x
  have h1 : T.ev (s • x) f = s.1 ^ a * T.ev x f := hf s x
  have h2 : T.ev (s • x) g = s.1 ^ a * T.ev x g := hg s x
  show T.ev (s • x) (f + g) = s.1 ^ a * T.ev x (f + g)
  rw [map_add, map_add, h1, h2]; ring

theorem isHomogeneous_zero6 (a : ℕ) : T.extendedDegree a (0 : T.R) := by
  intro s x
  show T.ev (s • x) 0 = s.1 ^ a * T.ev x 0
  simp

theorem isHomogeneous_algebraMap2 (c : AlgNumbers) : T.extendedDegree 0 (algebraMap AlgNumbers T.R c) := by
  intro s x
  show T.ev (s • x) (algebraMap AlgNumbers T.R c) = s.1 ^ 0 * T.ev x (algebraMap AlgNumbers T.R c)
  rw [AlgHom.commutes, AlgHom.commutes, pow_zero, one_mul]

theorem isHomogeneous_one5 : T.extendedDegree 0 (1 : T.R) := by
  intro s x
  show T.ev (s • x) 1 = s.1 ^ 0 * T.ev x 1
  simp

theorem isHomogeneous_pow4 {a : ℕ} {f : T.R} (hf : T.extendedDegree a f) (n : ℕ) : T.extendedDegree (a * n) (f ^ n) := by
  induction n with
  | zero => rw [Nat.mul_zero, pow_zero]; exact isHomogeneous_one5
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact isHomogeneous_mul4 ih hf

theorem isHomogeneous_sum {ι : Type} (s : Finset ι) (F : ι → T.R) (a : ℕ) (h : ∀ i ∈ s, T.extendedDegree a (F i)) :
    T.extendedDegree a (∑ i ∈ s, F i) :=
  Finset.sum_induction F (T.extendedDegree a) (fun _ _ => isHomogeneous_add) (isHomogeneous_zero6 a) h

theorem isHomogeneous_prod_pow (m : T.termModel) (s : Finset m.κ) (e : m.κ → ℕ) :
    T.extendedDegree (∑ i ∈ s, e i) (∏ i ∈ s, m.z i ^ e i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.sum_empty, Finset.prod_empty]; exact isHomogeneous_one5
  · intro i s hi ih
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h := isHomogeneous_pow4 (m.hOneLeZ2 i) (e i)
    rw [one_mul] at h
    exact isHomogeneous_mul4 h ih

theorem isHomogeneous_monomial2 (m : T.termModel) (μ : m.κ →₀ ℕ) : T.extendedDegree μ.degree (μ.prod fun i k => m.z i ^ k) := by
  rw [Finsupp.degree_apply]
  exact isHomogeneous_prod_pow m μ.support μ

theorem isHomogeneous_aeval_homogeneousComponent (m : T.termModel) (P : MvPolynomial m.κ AlgNumbers) (n : ℕ) :
    T.extendedDegree n (aeval m.z (homogeneousComponent n P)) := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine isHomogeneous_sum _ _ n fun μ hμ => ?_
  rw [aeval_monomial]
  have hd : μ.degree = n := (Finset.mem_filter.1 hμ).2
  have h := isHomogeneous_mul4 (isHomogeneous_algebraMap2 (T := T) (P.coeff μ)) (isHomogeneous_monomial2 m μ)
  rwa [zero_add, hd] at h

theorem eq_zero_of_ev_eq_zero4 (T : AuxiliaryBounds) (f : T.R) (h : ∀ x, T.ev x f = 0) : f = 0 := by
  by_contra hf
  have h1 : LinearIndepOn AlgNumbers id ({f} : Set T.R) := (linearIndepOn_singleton_iff AlgNumbers).2 hf
  have h2 := (T.ind _ h1).ne_zero (Set.mem_singleton f)
  exact h2 (funext h)

theorem aeval_eq_aeval_homogeneousComponent (m : T.termModel) (d : ℕ) (P : MvPolynomial m.κ AlgNumbers) (h : T.extendedDegree d (aeval m.z P)) :
    aeval m.z P = aeval m.z (homogeneousComponent d P) := by
  rw [← sub_eq_zero]
  apply eq_zero_of_ev_eq_zero4 T
  intro x
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℂ, ∀ j, c j = T.ev x (aeval m.z (homogeneousComponent j P)) :=
    ⟨_, fun _ => rfl⟩
  have hsum : ∀ y, T.ev y (aeval m.z P) = ∑ j ∈ Finset.range (P.totalDegree + 1),
      T.ev y (aeval m.z (homogeneousComponent j P)) := by
    intro y
    conv_lhs => rw [← sum_homogeneousComponent P]
    rw [map_sum, map_sum]
  have hSumMonomial : (∑ j ∈ Finset.range (P.totalDegree + 1), Polynomial.C (c j) * Polynomial.X ^ j) =
      Polynomial.C (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * Polynomial.X ^ d := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.Infinite.mono ?_ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro s hs
    have hs0 : s ≠ 0 := hs
    have e1 : T.ev (Units.mk0 s hs0 • x) (aeval m.z P) = s ^ d * T.ev x (aeval m.z P) :=
      h (Units.mk0 s hs0) x
    have e2 : ∀ j, T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) = s ^ j * c j := by
      intro j; rw [hc j]; exact isHomogeneous_aeval_homogeneousComponent m P j (Units.mk0 s hs0) x
    have key : ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j =
        (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
      calc ∑ j ∈ Finset.range (P.totalDegree + 1), c j * s ^ j
          = ∑ j ∈ Finset.range (P.totalDegree + 1),
              T.ev (Units.mk0 s hs0 • x) (aeval m.z (homogeneousComponent j P)) := by
            refine Finset.sum_congr rfl fun j _ => ?_; rw [e2 j]; ring
        _ = T.ev (Units.mk0 s hs0 • x) (aeval m.z P) := (hsum _).symm
        _ = s ^ d * T.ev x (aeval m.z P) := e1
        _ = (∑ j ∈ Finset.range (P.totalDegree + 1), c j) * s ^ d := by
            rw [hsum x, mul_comm]
            exact congrArg (· * s ^ d) (Finset.sum_congr rfl fun j _ => (hc j).symm)
    show Polynomial.eval s _ = Polynomial.eval s _
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X] using key
  have hCoeffZero : ∀ j ∈ Finset.range (P.totalDegree + 1), j ≠ d → c j = 0 := by
    intro j hj hjNe
    have h2 := congrArg (fun p => Polynomial.coeff p j) hSumMonomial
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at h2
    rw [Finset.sum_eq_single j (fun b _ hb => if_neg (Ne.symm hb)) (fun h' => absurd hj h'), if_pos rfl,
      if_neg hjNe] at h2
    exact h2
  rw [map_sub, hsum x, Finset.sum_eq_single d, sub_self]
  · intro b hb hbCond; rw [← hc b]; exact hCoeffZero b hb hbCond
  · intro hd'
    rw [homogeneousComponent_eq_zero, map_zero, map_zero]
    simp only [Finset.mem_range, not_lt] at hd'
    omega

def monomialsOfDegree2 (m : T.termModel) (d : ℕ) : Finset T.R := by
  classical exact (Finset.finsuppAntidiag Finset.univ d).image fun μ => μ.prod fun i k => m.z i ^ k

def degreeSpan (m : T.termModel) (d : ℕ) : Submodule AlgNumbers T.R := Submodule.span AlgNumbers (monomialsOfDegree2 m d : Set T.R)

instance finiteDimensional_degreeSpan (m : T.termModel) (d : ℕ) : FiniteDimensional AlgNumbers (degreeSpan m d) := by
  unfold degreeSpan; infer_instance

theorem aeval_homogeneousComponent_mem_degreeSpan (m : T.termModel) (d : ℕ) (P : MvPolynomial m.κ AlgNumbers) :
    aeval m.z (homogeneousComponent d P) ∈ degreeSpan m d := by
  classical
  rw [homogeneousComponent_apply, map_sum]
  refine Submodule.sum_mem _ fun μ hμ => ?_
  rw [aeval_monomial, ← Algebra.smul_def]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hd : μ.degree = d := (Finset.mem_filter.1 hμ).2
  unfold monomialsOfDegree2
  rw [Finset.coe_image]
  exact Set.mem_image_of_mem _ (Finset.mem_coe.2 (Finset.mem_finsuppAntidiag.2
    ⟨(Finsupp.degree_eq_sum μ).symm.trans hd, Finset.subset_univ _⟩))

theorem mem_adjoin_and_homogeneous_of_mem_degreeSpan (m : T.termModel) (d : ℕ) (f : T.R) (hf : f ∈ degreeSpan m d) :
    f ∈ Algebra.adjoin AlgNumbers (Set.range m.z) ∧ T.extendedDegree d f := by
  classical
  induction hf using Submodule.span_induction with
  | mem x hx =>
    simp only [monomialsOfDegree2, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_finsuppAntidiag] at hx
    obtain ⟨μ, ⟨hμ, -⟩, rfl⟩ := hx
    refine ⟨?_, ?_⟩
    · show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ _
      exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _
    · have hDegree : μ.degree = d := (Finsupp.degree_eq_sum μ).trans hμ
      rw [← hDegree]; exact isHomogeneous_monomial2 m μ
  | zero => exact ⟨Subalgebra.zero_mem _, isHomogeneous_zero6 d⟩
  | add x y _ _ hx hy => exact ⟨Subalgebra.add_mem _ hx.1 hy.1, isHomogeneous_add hx.2 hy.2⟩
  | smul c x _ hx =>
    refine ⟨Subalgebra.smul_mem _ hx.1 c, ?_⟩
    rw [Algebra.smul_def]
    have h := isHomogeneous_mul4 (isHomogeneous_algebraMap2 (T := T) c) hx.2
    rwa [zero_add] at h

theorem mem_adjoin_of_mem_integralModel (m : T.termModel) (V : ValuationSubring ℂ) (K : IntermediateField ℚ ℂ) (f : T.R)
    (hf : f ∈ m.A V K) : f ∈ Algebra.adjoin AlgNumbers (Set.range m.z) := by
  have hle : m.A V K ≤ (Algebra.adjoin AlgNumbers (Set.range m.z)).toSubring := by
    refine Subring.closure_le.2 ?_
    rintro y (hy | ⟨i, rfl⟩)
    · obtain ⟨b, -, rfl⟩ := Subring.mem_map.1 hy
      exact Subalgebra.algebraMap_mem _ b
    · exact Algebra.subset_adjoin ⟨i, rfl⟩
  exact hle hf

theorem exists_algebraic_ev_eq (m : T.termModel) (x : T.X) (hx : m.CoordinatesIn AlgNumbers x) (f : T.R)
    (hf : f ∈ Algebra.adjoin AlgNumbers (Set.range m.z)) : ∃ c : AlgNumbers, (c : ℂ) = T.ev x f := by
  induction hf using Algebra.adjoin_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨⟨_, hx i⟩, rfl⟩
  | algebraMap r => exact ⟨r, by rw [AlgHom.commutes]; rfl⟩
  | add y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 + c2, by rw [map_add, ← h1, ← h2]; rfl⟩
  | mul y z _ _ hy hz =>
    obtain ⟨c1, h1⟩ := hy; obtain ⟨c2, h2⟩ := hz
    exact ⟨c1 * c2, by rw [map_mul, ← h1, ← h2]; rfl⟩

theorem ev_mem_algebraicNumbers (m : T.termModel) (x : T.X) (hx : m.CoordinatesIn AlgNumbers x) (f : T.R)
    (hf : f ∈ Algebra.adjoin AlgNumbers (Set.range m.z)) : T.ev x f ∈ AlgNumbers := by
  obtain ⟨c, hc⟩ := exists_algebraic_ev_eq m x hx f hf
  rw [← hc]; exact c.2

theorem mem_degreeSpan_of_homogeneous (m : T.termModel) (d : ℕ) (f : T.R) (hf : f ∈ Algebra.adjoin AlgNumbers (Set.range m.z))
    (hd : T.extendedDegree d f) : f ∈ degreeSpan m d := by
  rw [Algebra.adjoin_range_eq_range_aeval] at hf
  obtain ⟨P, rfl⟩ := (AlgHom.mem_range _).1 hf
  rw [aeval_eq_aeval_homogeneousComponent m d P hd]
  exact aeval_homogeneousComponent_mem_degreeSpan m d P

theorem monomial_mem_integralModel (m : T.termModel) (d : ℕ) (V : ValuationSubring ℂ) (g : T.R) (hg : g ∈ monomialsOfDegree2 m d) :
    g ∈ m.A V ⊤ := by
  classical
  unfold monomialsOfDegree2 at hg
  obtain ⟨μ, -, rfl⟩ := Finset.mem_image.1 hg
  show (∏ i ∈ μ.support, m.z i ^ μ i) ∈ m.A V ⊤
  exact prod_mem fun i _ => pow_mem (show m.z i ∈ m.A V ⊤ from
    Subring.subset_closure (Set.mem_union_right _ (Set.mem_range_self i))) _

theorem mem_ideal_of_small_coeffs (m : T.termModel) (V : ValuationSubring ℂ) (G : Finset T.R) (hG : ∀ g ∈ G, g ∈ m.A V ⊤)
    (c : T.R → AlgNumbers) (hc : ∀ g ∈ G, V.valuation (c g : ℂ) < 1) (a : m.A V ⊤)
    (ha : a.1 = ∑ g ∈ G, c g • g) : a ∈ m.toFamily2 V ⊤ := by
  have hk : ∀ g ∈ G, algebraMap AlgNumbers T.R (c g) ∈ m.A V ⊤ := fun g hg =>
    Subring.subset_closure (Or.inl (Subring.mem_map.2 ⟨c g, Subring.mem_comap.2 (Subring.mem_inf.2
      ⟨(V.valuation_le_one_iff _).1 (le_of_lt (hc g hg)), by simp⟩), rfl⟩))
  have e : a = ∑ g ∈ G.attach, (⟨algebraMap AlgNumbers T.R (c g), hk g.1 g.2⟩ : m.A V ⊤) * ⟨g.1, hG g.1 g.2⟩ := by
    apply Subtype.ext
    rw [ha, AddSubmonoidClass.coe_finsetSum, ← Finset.sum_attach G (fun g => c g • g)]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Algebra.smul_def]; rfl
  rw [e]
  exact Ideal.sum_mem _ fun g _ => Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨c g.1, hc g.1 g.2, rfl⟩)

def evalAtPoint4 (m : T.termModel) (d : ℕ) (y : T.X) : degreeSpan m d →ₗ[AlgNumbers] ℂ :=
  (T.ev y).toLinearMap ∘ₗ (degreeSpan m d).subtype

def commonKernel (m : T.termModel) (d : ℕ) (F : Finset T.X) : Submodule AlgNumbers (degreeSpan m d) :=
  ⨅ y : F, LinearMap.ker (evalAtPoint4 m d y.1)

theorem exists_finite_kernel_trivial (m : T.termModel) (d : ℕ) (S : Set T.X)
    (hinj : ∀ f ∈ T.fixedPoints m.Γ, T.extendedDegree d f → (∀ x ∈ S, T.ev x f = 0) → f = 0) :
    ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ commonKernel m d F = ⊥ := by
  classical
  obtain ⟨K0, ⟨F, hSubset41, rfl⟩, hMinimal⟩ := IsArtinian.set_has_minimal
    {K | ∃ F : Finset T.X, (↑F : Set T.X) ⊆ S ∧ commonKernel m d F = K} ⟨_, ∅, by simp, rfl⟩
  refine ⟨F, hSubset41, (Submodule.eq_bot_iff _).2 fun u hu => ?_⟩
  have hEvZero : ∀ x ∈ S, T.ev x u.1 = 0 := by
    intro x hx
    have hle : commonKernel m d (insert x F) ≤ commonKernel m d F :=
      le_iInf fun y => iInf_le_of_le ⟨y.1, Finset.mem_insert_of_mem y.2⟩ le_rfl
    have heq : commonKernel m d (insert x F) = commonKernel m d F := by
      by_contra hNonzero
      exact hMinimal _ ⟨insert x F, by rw [Finset.coe_insert]; exact Set.insert_subset hx hSubset41, rfl⟩
        (lt_of_le_of_ne hle hNonzero)
    have hu' : u ∈ commonKernel m d (insert x F) := heq ▸ hu
    have h2 := LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 hu' ⟨x, Finset.mem_insert_self x F⟩)
    exact h2
  have hMemData := mem_adjoin_and_homogeneous_of_mem_degreeSpan m d u.1 u.2
  exact (Submodule.coe_eq_zero).1 (hinj u.1 ((m.full u.1).2 hMemData.1) hMemData.2 hEvZero)

theorem monomial_mem_adjoin2 (m : T.termModel) (c : m.κ →₀ ℕ) : m.generatorMonomial c ∈ Algebra.adjoin AlgNumbers (Set.range m.z) := by
  show (∏ i ∈ c.support, m.z i ^ c i) ∈ _
  exact prod_mem fun i _ => pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) _

theorem vanishing_set_reduction_bound : VanishingSetReductionBound := by
  classical
  intro T m d S hS hinj
  obtain ⟨F, hSubset41, hK⟩ := exists_finite_kernel_trivial m d S hinj
  set E : degreeSpan m d →ₗ[AlgNumbers] (F → ℂ) := LinearMap.pi fun y : F => evalAtPoint4 m d y.1 with hE
  have hKerBot : LinearMap.ker E = ⊥ := by rw [hE, LinearMap.ker_pi]; exact hK
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective E hKerBot
  have hCoeffRepr : ∀ j : F, ∃ c : T.R → AlgNumbers, ∑ g ∈ monomialsOfDegree2 m d, c g • g = ((L (Pi.single j 1) : degreeSpan m d) : T.R) := by
    intro j
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.1 (L (Pi.single j 1)).2
    exact ⟨c, hc⟩
  choose cf hcf using hCoeffRepr
  have hNonvanishing : ∀ x : F, ∃ c ∈ m.χ, ∀ i ∈ c.support, T.ev x.1 (m.z i) ≠ 0 := fun x =>
    ((m.periodPoints2 fun i => T.ev x.1 (m.z i)).1 ⟨x.1, rfl⟩).1
  choose hcLe2 hBranchAux hNeZero47 using hNonvanishing
  have hNonzero : ∀ x : F, T.ev x.1 (m.generatorMonomial (hcLe2 x)) ≠ 0 := by
    intro x
    show T.ev x.1 (∏ i ∈ (hcLe2 x).support, m.z i ^ (hcLe2 x) i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i hi => by rw [map_pow]; exact pow_ne_zero _ (hNeZero47 x i hi)
  have hQ : ∀ x : F, T.ev x.1 (m.generatorMonomial (hcLe2 x)) ∈ AlgNumbers := fun x =>
    ev_mem_algebraicNumbers m x.1 (hS x.1 (hSubset41 x.2)) _ (monomial_mem_adjoin2 m (hcLe2 x))
  obtain ⟨commonDenom, hN1, h1⟩ := algebraic_family_mem_valuationSubring (fun q : F × m.κ => T.ev q.1.1 (m.z q.2)) (fun q => hS q.1.1 (hSubset41 q.1.2) q.2)
  obtain ⟨N2, hN2, h2⟩ := algebraic_family_mem_valuationSubring (fun x : F => T.ev x.1 (m.generatorMonomial (hcLe2 x))) hQ
  obtain ⟨invDenom, hInvDenom, h3⟩ := algebraic_family_mem_valuationSubring (fun x : F => (T.ev x.1 (m.generatorMonomial (hcLe2 x)))⁻¹) (fun x => inv_mem (hQ x))
  obtain ⟨coeffDenom, hCoeffDenom, h4⟩ := algebraic_family_mem_valuationSubring (fun q : F × monomialsOfDegree2 m d => ((cf q.1 q.2.1 : AlgNumbers) : ℂ)) (fun q => (cf q.1 q.2.1).2)
  refine ⟨↑F, hSubset41, F.finite_toSet, commonDenom * N2 * invDenom * coeffDenom, by positivity, fun p hp hNotDvd V hV => ?_⟩
  have d1 : ¬ p ∣ commonDenom := fun h => hNotDvd (((h.mul_right N2).mul_right invDenom).mul_right coeffDenom)
  have d2 : ¬ p ∣ N2 := fun h => hNotDvd (((h.mul_left commonDenom).mul_right invDenom).mul_right coeffDenom)
  have d3 : ¬ p ∣ invDenom := fun h => hNotDvd ((h.mul_left (commonDenom * N2)).mul_right coeffDenom)
  have hNotDvdDenom : ¬ p ∣ coeffDenom := fun h => hNotDvd (h.mul_left (commonDenom * N2 * invDenom))
  have g1 := h1 p hp d1 V hV
  have g2 := h2 p hp d2 V hV
  have hValInv := h3 p hp d3 V hV
  have hValCoeff := h4 p hp hNotDvdDenom V hV
  refine ⟨?_, ?_⟩
  · intro a ha haProp
    have hadj := mem_adjoin_of_mem_integralModel m V ⊤ a.1 a.2
    have haU : a.1 ∈ degreeSpan m d := mem_degreeSpan_of_homogeneous m d a.1 hadj ha
    have hq : ∀ y : F, ∃ q : AlgNumbers, (q : ℂ) = T.ev y.1 a.1 := fun y => exists_algebraic_ev_eq m y.1 (hS y.1 (hSubset41 y.2)) a.1 hadj
    choose q hq using hq
    have hEDecomp : E ⟨a.1, haU⟩ = ∑ j : F, q j • Pi.single j (1 : ℂ) := by
      funext k
      have hk : E ⟨a.1, haU⟩ k = T.ev k.1 a.1 := rfl
      rw [hk, ← hq k, Finset.sum_apply, Finset.sum_eq_single k]
      · rw [Pi.smul_apply, Pi.single_eq_same, Algebra.smul_def, mul_one]; rfl
      · intro b _ hb; rw [Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm hb), smul_zero]
      · intro h; exact absurd (Finset.mem_univ k) h
    have hu : (⟨a.1, haU⟩ : degreeSpan m d) = ∑ j : F, q j • L (Pi.single j 1) := by
      have h := LinearMap.congr_fun hL ⟨a.1, haU⟩
      rw [LinearMap.comp_apply, LinearMap.id_apply] at h
      rw [← h, hEDecomp, map_sum]
      simp only [map_smul]
    have ha' : a.1 = ∑ g ∈ monomialsOfDegree2 m d, (∑ j : F, q j * cf j g) • g := by
      calc a.1 = ((⟨a.1, haU⟩ : degreeSpan m d) : T.R) := rfl
        _ = ∑ j : F, q j • ((L (Pi.single j 1) : degreeSpan m d) : T.R) := by
          rw [hu, Submodule.coe_sum]; simp only [Submodule.coe_smul]
        _ = ∑ j : F, q j • ∑ g ∈ monomialsOfDegree2 m d, cf j g • g := by simp only [← hcf]
        _ = ∑ g ∈ monomialsOfDegree2 m d, (∑ j : F, q j * cf j g) • g := by
          simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]; exact Finset.sum_comm
    refine mem_ideal_of_small_coeffs m V (monomialsOfDegree2 m d) (monomial_mem_integralModel m d V) (fun g => ∑ j : F, q j * cf j g) ?_ a ha'
    intro g hg
    push_cast
    refine (V.valuation).map_sum_lt one_ne_zero fun j _ => ?_
    rw [map_mul]
    have hValLtOne : V.valuation (q j : ℂ) < 1 := by rw [hq j]; exact haProp j.1 j.2
    have hcj : V.valuation (cf j g : ℂ) ≤ 1 := (V.valuation_le_one_iff _).2 (hValCoeff (j, ⟨g, hg⟩))
    exact lt_of_le_of_lt (mul_le_of_le_one_right' hcj) hValLtOne
  · intro x hx
    exact ⟨fun i => g1 (⟨x, hx⟩, i), hcLe2 ⟨x, hx⟩, hBranchAux ⟨x, hx⟩,
      valuation_eq_one_of_unit_mem V _ (hNonzero ⟨x, hx⟩) (g2 ⟨x, hx⟩) (hValInv ⟨x, hx⟩)⟩

end PureShimura2.ModPFrobenius
