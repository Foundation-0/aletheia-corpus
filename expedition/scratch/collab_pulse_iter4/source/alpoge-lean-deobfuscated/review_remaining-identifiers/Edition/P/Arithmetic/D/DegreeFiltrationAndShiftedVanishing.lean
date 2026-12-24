/- Reading edition
Bounds total degrees of determinants, derivatives and system polynomials, builds a
weighted coefficient filtration on multivariate polynomials, and proves a polynomial
vanishes when all its shifts over a grid have high-degree support.
-/

import P.Arithmetic.A.AuxiliaryPolynomialChartVanishing
import P.Arithmetic.W.WittChartSubstitutionBounds
import P.Arithmetic.W.WittChartJacobianAndFilteredEvaluation
import P.Arithmetic.W.WittSubstitutionFiltrationLemmas
import P.Arithmetic.W.WittRecursionAndStagedKernelBounds

namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V.FourPointHypotheses ArithmeticCore.UniformSelection.AuxVar WittAuxiliary
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open Fintype (card)

private lemma det_totalDegree_le {R : Type} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) R)) (d : ℕ)
    (hM : ∀ i j, (M i j).totalDegree ≤ d) :
    M.det.totalDegree ≤ n * d := by
  rw [Matrix.det_apply]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun π _ => ?_)
  have hProdDegLe : (∏ i, M (π i) i).totalDegree ≤ n * d :=
    (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => hM (π i) i).trans (by simp))
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> rw [h]
  · rwa [one_smul]
  · rwa [Units.neg_smul, one_smul, totalDegree_neg]

private lemma pderiv_totalDegree_le {R : Type} [CommRing R] {n : ℕ} (i : Fin n)
    (P : MvPolynomial (Fin n) R) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [pderiv_monomial]
  have h1 : ((s - Finsupp.single i 1).sum fun _ => id) ≤ s.sum fun _ e => e := by
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Finsupp.sum_fintype _ _ (fun _ => rfl)]
    exact Finset.sum_le_sum fun k _ => by simp
  exact (totalDegree_monomial_le _ _).trans (h1.trans (le_totalDegree hs))

private lemma map_totalDegree_le {R S ι : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (P : MvPolynomial ι R) : (map f P).totalDegree ≤ P.totalDegree := by
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f P)

private lemma systemMatrix_totalDegree_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n d : ℕ}
    (f : Fin n → MvPolynomial (Fin n) (WittVector p K)) (hf : ∀ i, (f i).totalDegree ≤ d) :
    (reductionDet (p := p) f).totalDegree ≤ n * d := by
  unfold reductionDet
  exact (map_totalDegree_le _ _).trans
    (det_totalDegree_le _ _ fun i j => (pderiv_totalDegree_le _ _).trans (hf i))

private lemma extendedSystem_totalDegree_le {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n δ : ℕ}
    (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K))
    (hρ : ∀ i, (ρ i).totalDegree ≤ 2 ^ δ) (i : Fin n) : (reindexPolynomials e ρ i).totalDegree ≤
        2 ^ δ := by
  unfold reindexPolynomials
  rcases e.symm i with s | k
  · simp only [Sum.elim_inl, totalDegree_X]
    exact Nat.one_le_two_pow
  · simp only [Sum.elim_inr]
    exact (totalDegree_rename_le _ _).trans (hρ k)

private lemma monomialSystem_totalDegree_le {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {n : ℕ}
    (hn : 0 < n) (a : Fin n → ℕ) (i : Fin n) :
    (wittChartLinearForm (p := p) (K := K) hn a i).totalDegree ≤ 1 := by
  unfold wittChartLinearForm
  split_ifs
  · exact (totalDegree_X _).le
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
      exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, totalDegree_X])

private noncomputable def candidateSystem {p : ℕ} [Fact p.Prime] {K σ ν : Type} [Field K] {n B : ℕ}
    (hn : 0 < n) (e : σ ⊕ ν ≃ Fin n) (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) :
    Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K)
  | none => reindexPolynomials e ρ
  | some a => wittChartLinearForm hn fun i => (a i : ℕ) + 1

private lemma degree_count_arith {n g l y : ℕ} (hn : 0 < n) (hg : n ≤ g) (hYAddLe : y + 4 ≤ l) :
    n * (l + 10 * g + 10 + 1) ≤ (l + g * (10 * g + 15 + y)) + (n - 1) * (l - y - 4) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ : ∃ t, l = t + y + 4 := ⟨l - y - 4, by omega⟩
  subst ht
  rw [show t + y + 4 - y - 4 = t by omega]
  nlinarith

theorem nondegenerate_system_bound : ReductionChain5 := by
  intro hLimit hinv p _ K σ ν _ _ _ _ _ _ ρ g δ l y B hν hg hρ hp hB hYAddLe hy
  set n := card (σ ⊕ ν) with hnDef
  set e := Fintype.equivFin (σ ⊕ ν)
  have hn : 0 < n := by
    rw [hnDef, Fintype.card_sum]
    omega
  set D := l + 10 * g + 10 with hD
  set W := g * 2 ^ l * D with hW
  let sys : Option (Fin n → Fin B) → Fin n → MvPolynomial (Fin n) (WittVector p K) :=
    candidateSystem hn e ρ
  have hDegLe3 : ∀ o i, (sys o i).totalDegree ≤ 2 ^ δ := by
    rintro (_ | a) i
    · exact extendedSystem_totalDegree_le e ρ hρ i
    · exact (monomialSystem_totalDegree_le (p := p) (K := K) hn (fun i => (a i : ℕ) + 1) i).trans
        Nat.one_le_two_pow
  choose η hη using fun o => hinv p K n (2 ^ l) (2 ^ δ) (sys o) (hDegLe3 o)
  have hΔ : ∀ o, (reductionDet (p := p) (sys o)).totalDegree ≤ n * 2 ^ δ :=
    fun o => systemMatrix_totalDegree_le _ (hDegLe3 o)
  have hAux := chart_count_le_double_exponential g δ l y n B hg hB (by nlinarith)
  have hCardOption : Fintype.card (Option (Fin n → Fin B)) = B ^ n + 1 := by
    simp [Fintype.card_option]
  obtain ⟨q, hqPos, hc, ht, hw, hProp, hk⟩ := exists_auxiliary_chart_polynomial2 p K hLimit n l y g (2 ^ δ)
    (Option (Fin n → Fin B)) (fun o => reductionDet (p := p) (sys o)) η
    (fun o v => (hη o).1 v) hΔ hn hg hp (by rw [hCardOption]; exact hAux)
  have ht' : ∀ b ∈ q.support, ∀ i, Finsupp.weight (rowPrimePowerWeight p i) b ≤ D * p ^ 2 ^ l :=
    fun b hb i => (ht b hb i).trans (Nat.mul_le_mul_right _ (by omega))
  refine ⟨homogenizedWittLift p K e (2 ^ l) D q, ⟨witt_reduction_statement p K _ _ e _ _ q ht' hqPos,
    positive_char_polynomial_statement p K _ _ e _ _ q hc ht',
    witt_specialization_statement_holds p K σ ν ρ l y _ _ e (η none) (hη none).2 q ht' hw (hk none), ?_⟩,
    ?_, ?_⟩
  · exact witt_specialization_estimate p K ⟨ArithmeticCore.UniformSelection.Approximation3.approximation_field_condition p K ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization,
      ArithmeticCore.UniformSelection.Approximation3.approximation_over_prime_characteristic p K (ArithmeticCore.UniformSelection.Approximation3.truncated_witt_normalization p) ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization,
      ArithmeticCore.UniformSelection.Approximation3.prime_characteristic_approximation_property p K (ArithmeticCore.UniformSelection.Approximation3.truncated_witt_normalization p) ArithmeticCore.UniformSelection.Approximation3.weighted_homogenization⟩
      _ e l g _ _ _ q hg (by omega)
      (le_trans hg (by rw [hW, mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)))
      hc ht' hw hProp
  · exact chart_filtration_of_low_row_vanishing p K σ ν ρ g δ l y e (η none) (hη none).2
      (fun v => (hη none).1 v) hg hρ q hc hw (hk none)
  · intro a ha
    have hpos : ∀ i, 0 < a (e.symm i) := fun i => (ha _).1
    let a' : Fin n → Fin B := fun i => ⟨a (e.symm i) - 1, by have := ha (e.symm i); omega⟩
    have ha' : (fun i => ((a' i : ℕ) + 1)) = a ∘ e.symm := by
      funext i
      simp only [a', Function.comp_apply]
      have := hpos i
      omega
    have hSysSome : sys (some a') = wittChartLinearForm hn (a ∘ e.symm) := by
      simp only [sys, candidateSystem]
      rw [ha']
    have hp2 : 2 ^ l < p := by have := Nat.one_le_two_pow (n := l); omega
    have ha0 : (a (e.symm ⟨0, hn⟩) : K) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff K p]
      intro hdvd
      have h1 := (ha (e.symm ⟨0, hn⟩)).1
      have h2 := (ha (e.symm ⟨0, hn⟩)).2
      have := Nat.le_of_dvd h1 hdvd
      omega
    intro I hI
    have key := witt_chart_cleared_weight_estimate p K (σ ⊕ ν) hn e (2 ^ l) D
      (W * p ^ 2 ^ l) (l - y - 4) a ha0 (η (some a'))
      (by intro A _ _ x v; have := (hη (some a')).2 A x v; rwa [hSysSome] at this) q hc ht' hw
      (by
        intro b hb
        have := hk (some a') b
        rw [hSysSome] at this
        refine this ?_
        obtain ⟨i, hi⟩ := hb
        refine ⟨i, ?_⟩
        have : (l - y - 4) * p ^ 2 ^ l + (y + 4) * p ^ 2 ^ l = l * p ^ 2 ^ l := by
          rw [← add_mul]; congr 1; omega
        omega) I hI
    have hnum := degree_count_arith hn hg hYAddLe
    have h2 := Nat.mul_le_mul_right (p ^ 2 ^ l) hnum
    calc slotDegree p I () ≤ n * ((D + 1) * p ^ 2 ^ l) - (n - 1) * ((l - y - 4) * p ^ 2 ^ l) := by omega
      _ ≤ (l + g * (10 * g + 15 + y)) * p ^ 2 ^ l := by
        rw [← mul_assoc, ← mul_assoc, Nat.sub_le_iff_le_add]
        rw [add_mul] at h2
        simpa [hD, mul_comm, mul_assoc, mul_left_comm] using h2

end ArithmeticCore.FixedDegree2

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials

namespace WittFiltrationCriterion

variable {K S σ : Type} [Field K] [CommRing S] [Algebra K S]

private def weightedCoeffFiltration (Φ : ℤ → Submodule K S) (ω : σ → ℤ) (h1 : (1 : S) ∈ Φ 0)
    (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) : WittAuxiliary.Filtration2 (MvPolynomial σ S) where
  F d :=
    { carrier := {f | ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d)}
      add_mem' := fun {a b} ha hb I => by
        have e : (a + b).coeff I = a.coeff I + b.coeff I := by simp
        rw [e]
        exact add_mem (ha I) (hb I)
      zero_mem' := fun I => by simp
      neg_mem' := fun ha I => by rw [coeff_neg]; exact neg_mem (ha I) }
  one I := by
    classical
    rw [coeff_one]
    split_ifs with h
    · subst h
      simpa using h1
    · exact zero_mem _
  mul {x y a b} ha hb I := by
    classical
    rw [coeff_mul]
    refine sum_mem fun q hq => ?_
    have hq' : q.1 + q.2 = I := Finset.HasAntidiagonal.mem_antidiagonal.mp hq
    have h := hmul _ _ (Submodule.mul_mem_mul (ha q.1) (hb q.2))
    rw [← hq', map_add]
    convert h using 2
    ring

private theorem mem_weightedCoeffFiltration {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {d : ℤ} {f : MvPolynomial σ S} :
    f ∈ (weightedCoeffFiltration Φ ω h1 hmul).F d ↔ ∀ I, f.coeff I ∈ Φ (Finsupp.weight ω I + d) :=
  Iff.rfl

private theorem weightedCoeffFiltration_mono {Φ : ℤ → Submodule K S} (hΦ : Monotone Φ) (ω : σ → ℤ)
    (h1 : (1 : S) ∈ Φ 0) (hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)) :
    Monotone (weightedCoeffFiltration Φ ω h1 hmul).F := fun d e hde f hf I =>
  hΦ (by linarith) (mem_weightedCoeffFiltration.mp hf I)

private theorem prod_mem_filtration {R ι : Type} [CommRing R] (Ψ : WittAuxiliary.Filtration2 R) (t : Finset ι) (f : ι → R)
    (d : ι → ℤ) (h : ∀ i ∈ t, f i ∈ Ψ.F (d i)) : ∏ i ∈ t, f i ∈ Ψ.F (∑ i ∈ t, d i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using Ψ.one
  | insert i t hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact Ψ.mul (h i (Finset.mem_insert_self _ _))
      (ih fun l hl => h l (Finset.mem_insert_of_mem hl))

private theorem wittFiltration_iff_coeff {p : ℕ} {Φ : ℤ → Submodule K S} {ω : σ → ℤ} {h1 : (1 : S) ∈ Φ 0}
    {hmul : ∀ a b, Φ a * Φ b ≤ Φ (a + b)} {m : ℕ} {γ : ℤ} {a : WittVector p (MvPolynomial σ S)} :
    ArithmeticCore.UniformSelection.AuxVar.HasSlopedWittDegreeBound p (weightedCoeffFiltration Φ ω h1 hmul) 2 (-γ) m a ↔
      ∀ j ≤ m, ∀ I, (a.coeff j).coeff I ∈ Φ (Finsupp.weight ω I - p ^ j * (γ - 2 * j)) := by
  refine forall₂_congr fun j _ => ?_
  rw [mem_weightedCoeffFiltration]
  refine forall_congr' fun I => ?_
  rw [show Finsupp.weight ω I + (-γ + ((2 : ℕ) : ℤ) * j) * (p : ℤ) ^ j
      = Finsupp.weight ω I - p ^ j * (γ - 2 * j) by push_cast; ring]

end WittFiltrationCriterion

open WittFiltrationCriterion in
theorem witt_filtration_criterion : WittFiltrationCriterion := by
  intro p _ m K S κ _ _ _ _ Φ ω hΦ h1 hmul N
  rcases subsingleton_or_nontrivial S with hS | hS
  · have hAllMem : ∀ (x : S) d, x ∈ Φ d := fun x d => by
      rw [Subsingleton.elim x 0]
      exact zero_mem _
    exact ⟨fun _ _ _ _ _ => ⟨fun _ _ _ => hAllMem _ _, fun _ _ _ => hAllMem _ _⟩,
      fun _ _ _ _ _ _ => fun _ _ _ => hAllMem _ _, fun _ _ _ _ _ _ => hAllMem _ _⟩
  have : CharP S p := charP_of_injective_algebraMap (algebraMap K S).injective p
  set phiFamily := weightedCoeffFiltration Φ ω h1 hmul
  obtain ⟨Ψ, -, hΨ⟩ := (ArithmeticCore.UniformSelection.AuxVar.sloped_witt_filtration_properties p (CoordPolynomial S fun _ : κ => m + 1) phiFamily 2 m
    (weightedCoeffFiltration_mono hΦ ω h1 hmul)).1
  have hN : ∀ γ a, N γ a ↔ a ∈ Ψ.F (-γ) := fun γ a => by
    rw [hΨ, wittFiltration_iff_coeff]
  refine ⟨fun γ a b ha hb => ⟨?_, ?_⟩, fun γ γ' a b ha hb => ?_, fun ι γ η hη I' I => ?_⟩
  · rw [hN] at ha hb ⊢
    exact add_mem ha hb
  · rw [hN] at ha ⊢
    exact neg_mem ha
  · rw [hN] at ha hb ⊢
    rw [neg_add]
    exact Ψ.mul ha hb
  · have hmem : ∀ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v ∈
        phiFamily.F (I' v * -((p : ℤ) ^ v.1.2 * (γ v.1.1 - 2 * v.1.2))) := by
      intro v _
      refine phiFamily.pow ?_ _
      rw [mem_weightedCoeffFiltration]
      intro J
      have := hη v.1.1 v.1.2 (Nat.lt_succ_iff.mp v.2) J
      convert this using 2
      ring
    have h := mem_weightedCoeffFiltration.mp (prod_mem_filtration phiFamily I'.support _ _ hmem) I
    have e : ev K (fun _ : ι => m + 1) η (monomial I' (1 : K))
        = ∏ v ∈ I'.support, ((η v.1.1).coeff v.1.2) ^ I' v := by
      simp [ev, aeval_monomial, Finsupp.prod]
    rw [e]
    convert h using 2
    rw [sub_eq_add_neg]
    congr 1
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [nsmul_eq_mul]
    ring

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial

variable {K : Type} [Field K]

private abbrev shiftAlgHom {σ : Type} (a : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun l => C (a l) + X l

private def coeffSlice {n : ℕ} (β : Fin n →₀ ℕ) (q : Polynomial (MvPolynomial (Fin n) K)) :
    Polynomial K :=
  ∑ j ∈ q.support, Polynomial.monomial j ((q.coeff j).coeff β)

private theorem coeffSlice_coeff {n : ℕ} (β : Fin n →₀ ℕ)
    (q : Polynomial (MvPolynomial (Fin n) K)) (j : ℕ) :
    (coeffSlice β q).coeff j = (q.coeff j).coeff β := by
  classical
  simp only [coeffSlice, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [Polynomial.mem_support_iff, not_not] at h
    rw [h]
    rfl

private theorem coeffSlice_add {n : ℕ} (β : Fin n →₀ ℕ)
    (p q : Polynomial (MvPolynomial (Fin n) K)) :
    coeffSlice β (p + q) = coeffSlice β p + coeffSlice β q := by
  ext j
  simp [coeffSlice_coeff]

private theorem coeffSlice_monomial {n : ℕ} (β : Fin n →₀ ℕ) (j : ℕ) (r : MvPolynomial (Fin n) K) :
    coeffSlice β (Polynomial.monomial j r) = Polynomial.monomial j (r.coeff β) := by
  ext k
  rw [coeffSlice_coeff, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
  split_ifs <;> simp

private theorem coeffSlice_taylor {n : ℕ} (β : Fin n →₀ ℕ) (c : K)
    (q : Polynomial (MvPolynomial (Fin n) K)) :
    coeffSlice β (Polynomial.taylor (C c) q) = Polynomial.taylor c (coeffSlice β q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, coeffSlice_add, coeffSlice_add, hp, hq, map_add]
  | monomial j r =>
    rw [coeffSlice_monomial, Polynomial.taylor_monomial, Polynomial.taylor_monomial]
    ext k
    have hBinom : (Polynomial.X + Polynomial.C (C c) : Polynomial (MvPolynomial (Fin n) K)) ^ j =
        ((Polynomial.X + Polynomial.C c) ^ j).map (C : K →+* MvPolynomial (Fin n) K) := by
      simp [Polynomial.map_pow]
    rw [coeffSlice_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hBinom,
      Polynomial.coeff_map, mul_comm, MvPolynomial.coeff_C_mul, mul_comm]

private theorem finSuccEquiv_shift_cons {n : ℕ} (f : MvPolynomial (Fin (n + 1)) K) (c : K)
    (a : Fin n → K) :
    finSuccEquiv K n (shiftAlgHom (Fin.cons c a : Fin (n + 1) → K) f) =
      Polynomial.taylor (C c) ((finSuccEquiv K n f).map (shiftAlgHom a).toRingHom) := by
  induction f using MvPolynomial.induction_on with
  | C x => simp [finSuccEquiv_apply, Polynomial.taylor_C, algebraMap_eq]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.taylor_mul, hp]
    refine congrArg (HMul.hMul _) ?_
    induction i using Fin.cases with
    | zero => simp [Polynomial.taylor_X, add_comm, finSuccEquiv_apply]
    | succ j => simp [Polynomial.taylor_C, finSuccEquiv_apply]

private theorem degree_cons {n : ℕ} (k : ℕ) (β : Fin n →₀ ℕ) :
    (Finsupp.cons k β).degree = k + β.degree := by
  rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum, Fin.sum_univ_succ]
  simp

private theorem eq_zero_of_shifted_support_high (A : Finset K) (n : ℕ) : ∀ (d t : ℕ) (f : MvPolynomial (Fin n) K),
    f.totalDegree ≤ d → n * d < A.card * t →
    (∀ a : Fin n → K, (∀ l, a l ∈ A) → ∀ b ∈ (shiftAlgHom a f).support, t ≤ b.degree) → f = 0 := by
  induction n with
  | zero =>
    intro d t f _ hdt hOrdInjective
    have ht : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · simp [h] at hdt
      · exact h
    by_contra hf
    have hx : f.coeff 0 ≠ 0 := by
      intro h0
      apply hf
      rw [eq_C_of_isEmpty f, h0, map_zero]
    have h0 : (0 : Fin 0 →₀ ℕ) ∈ (shiftAlgHom (fun l => l.elim0) f).support := by
      rw [eq_C_of_isEmpty f]
      simpa [shiftAlgHom] using hx
    have := hOrdInjective (fun l => l.elim0) (fun l => l.elim0) 0 h0
    simp at this
    omega
  | succ n ih =>
    intro d t f hIndexWeightEq hdt hOrdInjective
    by_contra hf
    set P := finSuccEquiv K n f with hPDef
    have hP : P ≠ 0 := fun h => hf ((finSuccEquiv K n).injective (by rw [map_zero]; exact h))
    set e := P.natDegree with he
    have hg : P.coeff e ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
    have hDegLe : (P.coeff e).totalDegree + e ≤ f.totalDegree :=
      totalDegree_coeff_finSuccEquiv_add_le f e hg
    have hCardPos : 0 < A.card := by
      rcases Nat.eq_zero_or_pos A.card with h | h
      · simp [h] at hdt
      · exact h
    set q := e / A.card with hq
    apply hg
    refine ih (d - e) (t - q) (P.coeff e) (by omega) ?_ ?_
    · have h1 : A.card * q ≤ e := Nat.mul_div_le e A.card
      have h2 : n * (d - e) ≤ n * d := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : A.card * (t - q) = A.card * t - A.card * q := mul_tsub _ _ _
      have h4 : (n + 1) * d = n * d + d := by ring
      omega
    · intro a ha β hβ
      by_contra hlt
      rw [not_le] at hlt
      set s := β.degree with hs
      set Q := P.map (shiftAlgHom a).toRingHom with hQ
      set h := coeffSlice β Q with hh
      have hcoeff : ∀ j, h.coeff j = (shiftAlgHom a (P.coeff j)).coeff β := by
        intro j
        rw [hh, coeffSlice_coeff, hQ, Polynomial.coeff_map]
        rfl
      have hHNeZero : h ≠ 0 := by
        intro h0
        have := hcoeff e
        rw [h0, Polynomial.coeff_zero] at this
        exact (mem_support_iff.mp hβ) this.symm
      have hDegLe2 : h.natDegree ≤ e := by
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro N hN
        rw [hcoeff, Polynomial.coeff_eq_zero_of_natDegree_lt (by exact_mod_cast hN), map_zero]
        rfl
      have hRootMult : ∀ c ∈ A, t - s ≤ h.rootMultiplicity c := by
        intro c hc
        rw [Polynomial.rootMultiplicity_eq_natTrailingDegree, ← Polynomial.taylor_apply]
        refine Polynomial.le_natTrailingDegree ((Polynomial.taylor_eq_zero _ _).not.mpr hHNeZero) ?_
        intro k hk
        rw [hh, ← coeffSlice_taylor, coeffSlice_coeff, hQ, ← finSuccEquiv_shift_cons,
          finSuccEquiv_coeff_coeff]
        by_contra hkPos24
        have hConsMem : ∀ l, (Fin.cons c a : Fin (n + 1) → K) l ∈ A := by
          intro l
          induction l using Fin.cases with
          | zero => simpa using hc
          | succ j => simpa using ha j
        have := hOrdInjective _ hConsMem (Finsupp.cons k β) (mem_support_iff.mpr hkPos24)
        rw [degree_cons] at this
        omega
      have hroots : (t - s) • A.val ≤ h.roots := by
        classical
        rw [Multiset.le_iff_count]
        intro c
        rw [Multiset.count_nsmul, Polynomial.count_roots]
        by_cases hc : c ∈ A
        · rw [Multiset.count_eq_one_of_mem A.nodup hc, mul_one]
          exact hRootMult c hc
        · rw [Multiset.count_eq_zero.mpr hc, mul_zero]
          exact Nat.zero_le _
      have hcard := (Multiset.card_le_card hroots).trans (Polynomial.card_roots' h)
      rw [Multiset.card_nsmul, Finset.card_val] at hcard
      have hle : t - s ≤ q := (Nat.le_div_iff_mul_le hCardPos).mpr (by omega)
      omega

theorem shifted_vanishing_theorem : ShiftedGridVanishingCriterion := by
  intro K ι _ _ A d t f hIndexWeightEq hdt hOrdInjective
  classical
  let σ := Fintype.equivFin ι
  have key := eq_zero_of_shifted_support_high A (Fintype.card ι) d t (rename σ f)
    ((totalDegree_rename_le _ _).trans hIndexWeightEq) hdt ?_
  · exact rename_injective σ σ.injective (by rw [key, map_zero])
  · intro a ha b hb
    have hshift : shiftAlgHom a (rename σ f) = rename σ (shiftAlgHom (fun l => a (σ l)) f) := by
      simp only [shiftAlgHom, aeval_rename]
      rw [← AlgHom.comp_apply, comp_aeval]
      exact congrArg (fun g => aeval g f) (funext fun l => by simp [rename_X])
    rw [hshift, support_rename_of_injective σ.injective] at hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hb
    rw [Finsupp.degree_mapDomain]
    exact hOrdInjective _ (fun l => ha _) b' hb'

end ArithmeticCore.FixedDegree2

end
