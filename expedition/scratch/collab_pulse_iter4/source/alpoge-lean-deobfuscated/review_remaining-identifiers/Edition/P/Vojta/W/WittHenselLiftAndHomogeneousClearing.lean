/- Reading edition
Defines model-point, approximate-fixed-point and clearing statements, proves nonnegativity
of p-power perturbation weights, and constructs Hensel lifts of simple roots over Witt
vectors via iterated Verschiebung–Teichmüller corrections.
-/

import P.Vojta.A.AuxiliaryTowerHeightBounds
import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs
import P.CoordinateModels.D.DepthReductionViaFrobeniusEmbedding
import P.CoordinateModels.W.WittTaylorOperatorsAndTranslation
import Q.AdditionalResults.T.TeichmullerScalingAndFilteredWitt

section

noncomputable section
namespace ArithmeticCore.V.Lifts3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.V.Finite2
open ArithmeticCore.UniformSelection.Core (ImportedModel WittCoeffAgreement2)
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial QuantitativeInputs)

def IsPoint2 {γ Φ B S : Type} {s : ℕ} [CommRing S] (𝓜 : ImportedModel γ s Φ B) (c : γ → S) (T : Fin s → S)
    (Θ : S) (v : Φ → S) :
    Prop := IsUnit (evalParamsVars c T 𝓜.dl) ∧ evalCoeffPoly c T Θ 𝓜.W = 0 ∧ ∀ f, evalParamsVars c T 𝓜.dl * v f =
        evalCoeffPoly c T Θ (𝓜.el f)

def ApproxFixedPointExists : Prop := ∀ (p : ℕ) [Fact p.Prime] (S ν κ : Type) [CommRing S] [Fintype ν]
    [Fintype κ] [DecidableEq κ]
  (Φ : WittAuxiliary.Filtration2 S) (m c t : ℕ) (N : ν → MvPolynomial (ν ⊕ κ) (WittVector p S)), Monotone Φ.F →
  (∀ i a, WittAuxiliary.HasWittDegreeBound Φ c m ((N i).coeff a)) →
  (∀ i, ∀ a ∈ (N i).support, (∃ k, a (.inr k) ≠ 0) ∨ 2 ≤ ∑ l, a (.inl l)) →
    ∃ η : CoordinateFamily p ν (CoordPolynomial S fun _ : κ => m + 1), ∀ i, ∀ j ≤ m,
      (η i).coeff j ∈ weightAtLeast p _ S 1 ((p : ℝ) ^ j / p ^ m) ∧
      (∀ J, ((η i).coeff j).coeff J ∈ Φ.F (2 * c * ∑ k, (slotDegree p J k : ℤ))) ∧
      (η i - eval₂ (WittVector.map C) (Sum.elim η (wittVariables p _ S)) (N i)).coeff j ∈ weightAtLeast p _ S 1 t

def WittHenselLemma : Prop := ∀ (p : ℕ) [Fact p.Prime] (A : Type) [CommRing A] [CharP A p] (n : ℕ)
  (g : Polynomial (WittVector p A)) (θ : WittVector p A), 0 < n → WittCoeffAgreement2 n (g.eval θ) 0 →
  IsUnit (((Polynomial.derivative g).eval θ).coeff 0) → ∃ θ', g.eval θ' = 0 ∧ WittCoeffAgreement2 n θ' θ

def HomogeneousClearing : Prop := ∀ (p : ℕ) [Fact p.Prime] (K ζ : Type) [Field K] [CharP K p] [Fintype ζ]
    (n k : ℕ)
  (R : WittCoordinatePolynomial K n ζ), 0 < n → R ∈ weightAtMost p _ K 1 k → ∃ R' : WittCoordinatePolynomial K n (Option ζ),
      R' ∈ exactWeight p _ K 1 (n * k : ℕ) ∧
    ∀ (S : Type) [CommRing S] [Algebra K S] (x : WittVector p S) (y : CoordinateFamily p ζ S),
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' =
          (x.coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R

def ClearingFromInputs : Prop := QuantitativeInputs → HomogeneousClearing

end ArithmeticCore.V.Lifts3

end

end

section

noncomputable section
namespace ArithmeticCore.V.Lifts3.TruncCongr
open AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial)

section weights

def perturbationWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} (v : CoordIndex dep) : ℤ := (p : ℤ) ^ v.1.2

theorem weight_const_mul3 {σ : Type} (γ : ℤ) (w : σ → ℤ) (a : σ →₀ ℕ) :
    Finsupp.weight (fun v => γ * w v) a = γ * Finsupp.weight w a := by
  simp only [Finsupp.weight_apply, Finsupp.sum, Finset.mul_sum, nsmul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ => by ring

variable {p : ℕ} [Fact p.Prime]

theorem perturbationWeight_nonneg {ι : Type} {dep : ι → ℕ} (a : WittMultiIndex dep) :
    0 ≤ Finsupp.weight (perturbationWeight p) a := by
  rw [Finsupp.weight_apply, Finsupp.sum]
  exact Finset.sum_nonneg fun v _ => by simp only [perturbationWeight, nsmul_eq_mul]; positivity

theorem one_le_weight_of_ne_zero {ι : Type} {dep : ι → ℕ} {a : WittMultiIndex dep} (ha : a ≠ 0) :
    1 ≤ Finsupp.weight (perturbationWeight p) a := by
  obtain ⟨v, hmem⟩ := Finsupp.support_nonempty_iff.2 ha
  have hCoeffNe := Finsupp.mem_support_iff.1 hmem
  rw [Finsupp.weight_apply, Finsupp.sum]
  have hnn : ∀ w ∈ a.support, 0 ≤ a w • perturbationWeight p w := fun w _ => by
    simp only [perturbationWeight, nsmul_eq_mul]; positivity
  refine le_trans ?_ (Finset.single_le_sum hnn hmem)
  simp only [perturbationWeight, nsmul_eq_mul]
  have h1 : (1 : ℤ) ≤ a v := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hCoeffNe
  have h2 : (1 : ℤ) ≤ (p : ℤ) ^ v.1.2 :=
      one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  nlinarith

theorem indexWeight_mul_pow_eq_pPowWeight {ι : Type} {n : ℕ} (hn : 0 < n) (a : WittMultiIndex fun _ : ι => n) :
    indexWeight p 1 a * (p : ℝ) ^ (n - 1) = (Finsupp.weight (perturbationWeight p) a : ℝ) := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have hpn : (p : ℝ) ^ n = p * p ^ (n - 1) := by rw [← pow_succ']; congr 1; omega
  induction a using Finsupp.induction_linear with
  | zero => simp [indexWeight]
  | add a b ha hb => rw [multiIndexWeight_add, add_mul, ha, hb, map_add, Int.cast_add]
  | single v k =>
    rw [indexWeight, Finsupp.weight_single, Finsupp.weight_single]
    simp only [Pi.one_apply, one_mul, coordWeight, perturbationWeight, nsmul_eq_mul]
    push_cast
    rw [hpn, pow_succ]
    field_simp

theorem weight_le_of_indexWeight_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : WittMultiIndex fun _ : ι => n} {c : ℕ}
    (h : indexWeight p 1 a ≤ c) : Finsupp.weight (perturbationWeight p) a ≤ c * (p : ℤ) ^ (n - 1) := by
  have h1 := indexWeight_mul_pow_eq_pPowWeight (p := p) hn a
  have hp : (0 : ℝ) ≤ (p : ℝ) ^ (n - 1) := by positivity
  have h2 : (Finsupp.weight (perturbationWeight p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    rw [← h1]; exact mul_le_mul_of_nonneg_right h hp
  exact_mod_cast h2

theorem indexWeight_le_of_weight_le {ι : Type} {n : ℕ} (hn : 0 < n) {a : WittMultiIndex fun _ : ι => n} {c : ℕ}
    (h : Finsupp.weight (perturbationWeight p) a ≤ c * (p : ℤ) ^ (n - 1)) : indexWeight p 1 a ≤ c := by
  have h1 := indexWeight_mul_pow_eq_pPowWeight (p := p) hn a
  have hp : (0 : ℝ) < (p : ℝ) ^ (n - 1) := by have := (Fact.out : p.Prime).pos; positivity
  have h2 : (Finsupp.weight (perturbationWeight p) a : ℝ) ≤ (c : ℝ) * (p : ℝ) ^ (n - 1) := by
    exact_mod_cast h
  rw [← h1] at h2
  exact le_of_mul_le_mul_right h2 hp

theorem coeff_mem_weightAtMost {K : Type} [Field K] {ι : Type} {n : ℕ} (hn : 0 < n)
    {f : WittCoordinatePolynomial K n ι} {x : ℤ}
    {c : ℕ} (hf : f ∈ (WittAuxiliary.weightFiltration2 K (perturbationWeight p)).F x) (hx : x ≤ c * (p : ℤ) ^ (n - 1)) :
    f ∈ weightAtMost p _ K 1 c :=
  mem_weightAtMost_iff.2 fun a ha => indexWeight_le_of_weight_le hn ((WittAuxiliary.mem_weightFiltration_iff.1 hf a ha).trans hx)

end weights

section coeffwiseFiltration
variable {σ τ : Type} (K : Type) [CommRing K] (wz : τ → ℤ) (ws : σ → ℤ)

def coeffwiseFiltration : WittAuxiliary.Filtration2 (MvPolynomial σ (MvPolynomial τ K)) where
  F x :=
    { carrier := {f | ∀ b, f.coeff b ∈ (WittAuxiliary.weightFiltration2 K wz).F (x - Finsupp.weight ws b)}
      zero_mem' := by
        intro b
        have h0 : (0 : MvPolynomial σ (MvPolynomial τ K)).coeff b = 0 := rfl
        rw [h0]
        exact zero_mem _
      add_mem' := by
        intro f g hf hg b
        rw [MvPolynomial.coeff_add]
        exact add_mem (hf b) (hg b)
      neg_mem' := by
        intro f hf b
        rw [coeff_neg]
        exact neg_mem (hf b) }
  one := by
    intro b
    classical
    rw [coeff_one]
    split_ifs with h
    · rw [← h, map_zero, sub_zero]
      exact (WittAuxiliary.weightFiltration2 K wz).one
    · exact zero_mem _
  mul := by
    intro x y f g hf hg b
    classical
    rw [coeff_mul]
    refine sum_mem fun c hc => ?_
    have e : x + y - Finsupp.weight ws b =
        (x - Finsupp.weight ws c.1) + (y - Finsupp.weight ws c.2) := by
      have hb : c.1 + c.2 = b := Finset.HasAntidiagonal.mem_antidiagonal.1 hc
      rw [← hb, map_add]
      ring
    rw [e]
    exact (WittAuxiliary.weightFiltration2 K wz).mul (hf c.1) (hg c.2)

variable {K wz ws}

theorem weightedFiltration_mono3 : Monotone (coeffwiseFiltration K wz ws).F := by
  intro x y hxy f hf b
  exact WittAuxiliary.weightFiltration_monotone wz (sub_le_sub_right hxy _) (hf b)

theorem C_mem_filtration {x : ℤ} {a : MvPolynomial τ K} (ha : a ∈ (WittAuxiliary.weightFiltration2 K wz).F x) :
    (C a : MvPolynomial σ (MvPolynomial τ K)) ∈ (coeffwiseFiltration K wz ws).F x := by
  intro b
  classical
  rw [coeff_C]
  split_ifs with h
  · rw [← h, map_zero, sub_zero]
    exact ha
  · exact zero_mem _

theorem X_mem_coeffwiseFiltration (v : σ) : (X v : MvPolynomial σ (MvPolynomial τ K)) ∈ (coeffwiseFiltration K wz ws).F
    (ws v) := by
  intro b
  classical
  rw [coeff_X']
  split_ifs with h
  · rw [← h, Finsupp.weight_single, one_smul, sub_self]
    exact (WittAuxiliary.weightFiltration2 K wz).one
  · exact zero_mem _

end coeffwiseFiltration

section taylor
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

theorem ev_map_C {ι σ : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B] (x : CoordinateFamily p ι B)
    (R : CoordPolynomial K dep) : ev K dep (CoordinateFamily.map (C : B →+* MvPolynomial σ B) x) R = C (ev K dep x R) := by
  have h := ev_map_eq (IsScalarTower.toAlgHom K B (MvPolynomial σ B)) x R
  rw [IsScalarTower.coe_toAlgHom, algebraMap_eq, IsScalarTower.toAlgHom_apply, algebraMap_eq] at h
  exact h.symm

theorem ev_wittVariables_monomial {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (I : WittMultiIndex dep) :
    ev K dep (wittVariables p dep B) (monomial I (1 : K)) = monomial I 1 := by
  have h := ev_witt_variables (p := p) (K := B) (dep := dep) (monomial I (1 : B))
  simp only [ev, aeval_monomial, map_one, one_mul] at h ⊢
  exact h

theorem coeff_ev_add_wittVariables {ι : Type} {dep : ι → ℕ} {B : Type} [CommRing B] [Algebra K B]
    (x : CoordinateFamily p ι B)
    (R : CoordPolynomial K dep) (I : WittMultiIndex dep) :
    (ev K dep (CoordinateFamily.map (C : B →+* CoordPolynomial B dep) x + wittVariables p dep B) R).coeff I = ev K dep x (D p K I R) := by
  classical
  rw [ev_add_taylor (CoordinateFamily.map C x) (wittVariables p dep B) R (s := insert I (wittAdditionPullback p dep K R).support)
      (Finset.subset_insert _ _),
    coeff_sum, Finset.sum_eq_single I]
  · rw [ev_map_C, ev_wittVariables_monomial, coeff_C_mul, coeff_monomial, if_pos rfl, mul_one]
  · intro J _ hJNe
    rw [ev_map_C, ev_wittVariables_monomial, coeff_C_mul, coeff_monomial, if_neg hJNe, mul_zero]
  · intro h
    exact absurd (Finset.mem_insert_self _ _) h

theorem witt_variable_degree_bound {ι : Type} {dep : ι → ℕ} {R : Type} [CommRing R] (Φ : WittAuxiliary.Filtration2 (CoordPolynomial R dep))
    {γ : ℤ} (l : ι)
    (m : ℕ) (h : ∀ v : CoordIndex dep, v.1.1 = l → X v ∈ Φ.F (γ * (p : ℤ) ^ v.1.2)) :
    WittAuxiliary.HasWittDegreeBound Φ γ m (wittVariables p dep R l) := by
  intro j _
  by_cases hj : j < dep l
  · have hc : (wittVariables p dep R l).coeff j = X ⟨(l, j), hj⟩ := by simp [wittVariables, hj]
    rw [hc]
    exact h ⟨(l, j), hj⟩ rfl
  · have hc : (wittVariables p dep R l).coeff j = 0 := by simp [wittVariables, hj]
    rw [hc]
    exact zero_mem _

theorem ev_monomial_mem_filtration {ι S : Type} {n : ℕ} [CommRing S] [Algebra K S] (Φ : WittAuxiliary.Filtration2 S)
    (hm : Monotone Φ.F)
    (hK : ∀ c : K, algebraMap K S c ∈ Φ.F 0) {z : CoordinateFamily p ι S} {γ : ℤ}
    (hz : ∀ l, WittAuxiliary.HasWittDegreeBound Φ γ (n - 1) (z l))
    (a : WittMultiIndex fun _ : ι => n) :
    ev K _ z (monomial a (1 : K)) ∈ Φ.F (γ * Finsupp.weight (perturbationWeight p) a) := by
  unfold ev
  refine Φ.aeval_mem_of_weight_le hm hK (fun v => γ * perturbationWeight p v) _ _ _
    (fun v _ => hz v.1.1 v.1.2 (Nat.le_sub_one_of_lt v.2)) ?_
  intro b hb
  rw [Finset.mem_singleton.1 (support_monomial_subset hb), weight_const_mul3]

end taylor

end ArithmeticCore.V.Lifts3.TruncCongr

end

end

section

noncomputable section
namespace ArithmeticCore.V.Lifts3
namespace WittHenselLemma

open ArithmeticCore.UniformSelection.Core (WittCoeffAgreement2)

variable {p : ℕ} [Fact p.Prime] {A : Type} [CommRing A]

theorem truncEq_iff {n : ℕ} {a b : WittVector p A} :
    WittCoeffAgreement2 n a b ↔ WittVector.truncate n a = WittVector.truncate n b := by
  constructor
  · intro h
    exact TruncatedWittVector.ext fun i => by
      rw [WittVector.coeff_truncate, WittVector.coeff_truncate]; exact h i i.isLt
  · intro h i hi
    have := congrArg (fun x => TruncatedWittVector.coeff ⟨i, hi⟩ x) h
    simpa only [WittVector.coeff_truncate] using this

theorem eval_congr_of_truncEq (f : Polynomial (WittVector p A)) {m : ℕ} {a b : WittVector p A} (h : WittCoeffAgreement2 m a b) :
    WittCoeffAgreement2 m (f.eval a) (f.eval b) := by
  rw [truncEq_iff] at h ⊢
  rw [← Polynomial.eval₂_hom, ← Polynomial.eval₂_hom, h]

theorem iterate_verschiebung_add (j : ℕ) (u w : WittVector p A) :
    (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (u + w) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] u +
        (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] w := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ih, map_add]

theorem coeff_zero_iterate_frobenius3 [CharP A p] (j : ℕ) (d : WittVector p A) :
    ((⇑(WittVector.frobenius (p := p) (R := A)))^[j] d).coeff 0 = d.coeff 0 ^ p ^ j := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', WittVector.coeff_frobenius_charP, ih, ← pow_mul,
                   pow_succ]

theorem exists_eval_shift_correction (g : Polynomial (WittVector p A)) (j : ℕ)
    (θ t : WittVector p A)
    (h0 : ∀ i < j, (g.eval θ).coeff i = 0) : ∃ k : WittVector p A,
    g.eval (θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) =
      (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] ((g.eval θ).shift j +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j] ((Polynomial.derivative g).eval θ) +
        t * (⇑(WittVector.frobenius (p := p) (R := A)))^[j]
          ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[j] k) := by
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion g θ
      ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] t)
  refine ⟨k, ?_⟩
  rw [hk, iterate_verschiebung_add, iterate_verschiebung_add,
      ← WittVector.eq_iterate_verschiebung h0,
    ← WittVector.iterate_verschiebung_mul_left, ← WittVector.iterate_verschiebung_mul_left,
    ← WittVector.iterate_verschiebung_mul_left]
  ring

def henselStep (g : Polynomial (WittVector p A)) (j : ℕ) (θ : WittVector p A) : WittVector p A :=
  θ + (⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))

theorem henselStep_spec [CharP A p] (g : Polynomial (WittVector p A)) {j : ℕ} (hj : 0 < j)
    {θ : WittVector p A}
    (h0 : WittCoeffAgreement2 j (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) :
    WittCoeffAgreement2 (j + 1) (g.eval (henselStep g j θ)) 0 ∧ WittCoeffAgreement2 j (henselStep g j θ) θ := by
  have hCoeffZero2 : ∀ i < j, (g.eval θ).coeff i = 0 := fun i hi => (h0 i hi).trans (by simp)
  obtain ⟨k, hk⟩ := exists_eval_shift_correction g j θ (WittVector.teichmuller p
    (-(g.eval θ).coeff j * Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j)) hCoeffZero2
  refine ⟨fun i hi => ?_, ?_⟩
  · rw [henselStep, hk, WittVector.zero_coeff]
    rcases Nat.lt_or_ge i j with hij | hij
    · exact WittVector.iterate_verschiebung_coeff_eq_zero _ hij
    · obtain rfl : i = j := by omega
      have hc := WittVector.iterate_verschiebung_coeff (p := p) (R := A) ((g.eval θ).shift i +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] ((Polynomial.derivative g).eval θ) +
        WittVector.teichmuller p (-(g.eval θ).coeff i *
          Ring.inverse (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i]
            ((⇑(WittVector.verschiebung (p := p) (R := A)))^[i] (WittVector.teichmuller p
              (-(g.eval θ).coeff i * Ring.inverse
                  (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ i))) *
          (⇑(WittVector.frobenius (p := p) (R := A)))^[i] k) i 0
      rw [zero_add] at hc
      rw [hc, WittVector.add_coeff_zero, WittVector.add_coeff_zero, WittVector.mul_coeff_zero,
        WittVector.mul_coeff_zero, WittVector.mul_coeff_zero, WittVector.shift_coeff, add_zero,
        WittVector.teichmuller_coeff_zero, coeff_zero_iterate_frobenius3,
            coeff_zero_iterate_frobenius3,
        WittVector.iterate_verschiebung_coeff_eq_zero _ hj,
            zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero),
        mul_zero, zero_mul, add_zero, mul_assoc, ← mul_pow, Ring.inverse_mul_cancel _ hu, one_pow]
      ring
  · have hz : WittCoeffAgreement2 j ((⇑(WittVector.verschiebung (p := p) (R := A)))^[j] (WittVector.teichmuller p
        (-(g.eval θ).coeff j * Ring.inverse
            (((Polynomial.derivative g).eval θ).coeff 0) ^ p ^ j))) 0 :=
      fun i hi => by rw [WittVector.iterate_verschiebung_coeff_eq_zero _ hi, WittVector.zero_coeff]
    rw [truncEq_iff] at hz ⊢
    rw [henselStep, map_add, hz, map_zero, add_zero]

def ultrafilterProd (g : Polynomial (WittVector p A)) (n : ℕ) (θ : WittVector p A) : ℕ → WittVector p A
  | 0 => θ
  | k + 1 => henselStep g (n + k) (ultrafilterProd g n θ k)

theorem hensel_iterate_spec [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : WittCoeffAgreement2 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) (k : ℕ) :
    WittCoeffAgreement2 (n + k) (g.eval (ultrafilterProd g n θ k)) 0 ∧ WittCoeffAgreement2 n (ultrafilterProd g n θ k) θ ∧
      ((Polynomial.derivative g).eval (ultrafilterProd g n θ k)).coeff 0 =
          ((Polynomial.derivative g).eval θ).coeff 0 := by
  induction k with
  | zero => exact ⟨h0, fun _ _ => rfl, rfl⟩
  | succ k ih =>
    obtain ⟨ih1, ih2, ih3⟩ := ih
    obtain ⟨s1, s2⟩ := henselStep_spec g (j := n + k) (by omega) ih1 (ih3 ▸ hu)
    refine ⟨by rw [← add_assoc]; exact s1, fun i hi => (s2 i (by omega)).trans (ih2 i hi), ?_⟩
    rw [← ih3]
    exact eval_congr_of_truncEq (Polynomial.derivative g) (fun i hi => s2 i (by omega)) 0 Nat.one_pos

theorem hensel_iterate_congruent [CharP A p] (g : Polynomial (WittVector p A)) {n : ℕ} (hn : 0 < n)
    {θ : WittVector p A}
    (h0 : WittCoeffAgreement2 n (g.eval θ) 0) (hu : IsUnit (((Polynomial.derivative g).eval θ).coeff 0)) {k l : ℕ}
    (hkLe30 : k ≤ l) : WittCoeffAgreement2 (n + k) (ultrafilterProd g n θ l) (ultrafilterProd g n θ k) := by
  induction l, hkLe30 using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ l hkLe30 ih =>
    have s := (henselStep_spec g (j := n + l) (by omega) (hensel_iterate_spec g hn h0 hu l).1
      ((hensel_iterate_spec g hn h0 hu l).2.2 ▸ hu)).2
    exact fun i hi => (s i (by omega)).trans (ih i hi)

theorem wittHensel_holds : ArithmeticCore.V.Lifts3.WittHenselLemma := by
  intro p _ A _ _ n g θ hn h0 hu
  refine ⟨WittVector.mk p fun i => (ultrafilterProd g n θ (i + 1)).coeff i, ?_, fun i hi => ?_⟩
  · have hθ : ∀ m, WittCoeffAgreement2 (m + 1) (WittVector.mk p fun i => (ultrafilterProd g n θ (i + 1)).coeff i)
        (ultrafilterProd g n θ (m + 1)) :=
      fun m i hi => ((hensel_iterate_congruent g hn h0 hu (k := i + 1) (l := m + 1) (by omega)) i
          (by omega)).symm
    refine WittVector.ext fun i => ?_
    rw [eval_congr_of_truncEq g (hθ i) i (Nat.lt_succ_self i), (hensel_iterate_spec g hn h0 hu (i + 1)).1 i (by omega)]
  · exact (hensel_iterate_spec g hn h0 hu (i + 1)).2.1 i hi

end WittHenselLemma
end ArithmeticCore.V.Lifts3

end

end

section

noncomputable section
namespace ArithmeticCore.V.Lifts3
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial QuantitativeInputs HomogenizationProperty)

theorem clearing_of_quantitative_inputs : ClearingFromInputs := by
  intro hHomogenize p _ K ζ _ _ _ n k R hn hR
  obtain ⟨R', hRPrime, -, hRelBound⟩ := (hHomogenize p K n).2.2.2.2 k R hn hR
  refine ⟨R', hRPrime, ?_⟩
  let u : CoordinateFamily p (Option ζ) (WittCoordinatePolynomial K n (Option ζ)) := wittVariables p (fun _ : Option ζ => n) K
  let Y : CoordinateFamily p ζ (WittCoordinatePolynomial K n (Option ζ)) := fun w => u (some w)
  let x' : CoordinateFamily p (Option ζ) (WittCoordinatePolynomial K n (Option ζ)) := fun o => o.elim 1 Y * u none
  have hxn : x' none = u none := one_mul _
  have hu0 : (u none).coeff 0 = X (⟨(none, 0), hn⟩ : CoordIndex fun _ : Option ζ => n) := by
    simp [u, wittVariables, WittVector.coeff_mk, hn]
    rfl
  have key : ev K _ x' R' = ((u none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ Y R := by
    letI : Algebra K (FractionRing (WittCoordinatePolynomial K n (Option ζ))) :=
      ((algebraMap (WittCoordinatePolynomial K n (Option ζ)) (FractionRing (WittCoordinatePolynomial K n (Option ζ)))).comp
        (algebraMap K (WittCoordinatePolynomial K n (Option ζ)))).toAlgebra
    let φ : WittCoordinatePolynomial K n (Option ζ) →ₐ[K] FractionRing (WittCoordinatePolynomial K n (Option ζ)) :=
      { algebraMap (WittCoordinatePolynomial K n (Option ζ)) (FractionRing (WittCoordinatePolynomial K n (Option ζ))) with commutes' :=
          fun _ => rfl }
    have hφ : Function.Injective φ := fun a b h =>
      IsFractionRing.injective (WittCoordinatePolynomial K n (Option ζ)) (FractionRing (WittCoordinatePolynomial K n (Option ζ))) h
    have e0 :
        (CoordinateFamily.map (φ : WittCoordinatePolynomial K n (Option ζ) →+* FractionRing (WittCoordinatePolynomial K n (Option ζ))) x' none).coeff 0 =
          φ ((u none).coeff 0) := by
      show (WittVector.map (φ : WittCoordinatePolynomial K n (Option ζ) →+* FractionRing (WittCoordinatePolynomial K n (Option ζ)))
          (x' none)).coeff 0 = _
      rw [WittVector.map_coeff, hxn]
      rfl
    have h0 : (CoordinateFamily.map (φ : WittCoordinatePolynomial K n (Option ζ) →+* FractionRing (WittCoordinatePolynomial K n (Option ζ))) x' none).coeff
        0 ≠ 0 := by
      rw [e0, hu0]
      exact fun h => X_ne_zero _ (hφ (h.trans (map_zero φ).symm))
    have hx : ∀ w, CoordinateFamily.map (φ : WittCoordinatePolynomial K n (Option ζ) →+* FractionRing (WittCoordinatePolynomial K n (Option ζ))) x'
        (some w) =
        CoordinateFamily.map (φ : WittCoordinatePolynomial K n (Option ζ) →+* FractionRing (WittCoordinatePolynomial K n (Option ζ))) x' none *
          CoordinateFamily.map (φ : WittCoordinatePolynomial K n (Option ζ) →+* FractionRing (WittCoordinatePolynomial K n (Option ζ))) Y w := by
      intro w
      show WittVector.map (φ : WittCoordinatePolynomial K n (Option ζ) →+* FractionRing (WittCoordinatePolynomial K n (Option ζ)))
          (Y w * u none) =
        WittVector.map (φ : WittCoordinatePolynomial K n (Option ζ) →+* FractionRing (WittCoordinatePolynomial K n (Option ζ))) (x' none) *
          WittVector.map (φ : WittCoordinatePolynomial K n (Option ζ) →+* FractionRing (WittCoordinatePolynomial K n (Option ζ))) (Y w)
      rw [hxn, map_mul, mul_comm]
    apply hφ
    rw [ev_map_eq, hRelBound _ _ _ h0 hx, e0, map_mul, map_pow, map_pow, ev_map_eq]
  intro S _ _ x y
  let z : CoordinateFamily p (Option ζ) S := fun o => o.elim x y
  let ψ := ev K (fun _ : Option ζ => n) z
  have hu : ∀ o, WittVector.truncate n (WittVector.map (ψ : WittCoordinatePolynomial K n (Option ζ) →+* S) (u o)) =
      WittVector.truncate n (z o) :=
    fun o => by exact truncate_map_ev_genericWitt (K := K) (S := S) (dep := fun _ : Option ζ => n) z o
  have h1 := congrArg ψ key
  rw [ev_map_eq, map_mul, map_pow, map_pow, ev_map_eq] at h1
  have e1 : ev K _ (CoordinateFamily.map (ψ : WittCoordinatePolynomial K n (Option ζ) →+* S) x') R' =
      ev K _ (fun o : Option ζ => o.elim 1 y * x) R' := by
    refine congrArg (fun f : WittCoordinatePolynomial K n (Option ζ) →ₐ[K] S => f R') (ev_eq_of_truncate_eq fun o => ?_)
    cases o with
    | none =>
      show WittVector.truncate n (WittVector.map (ψ : WittCoordinatePolynomial K n (Option ζ) →+* S) (x' none)) =
        WittVector.truncate n (1 * x)
      rw [hxn, one_mul]
      exact hu none
    | some w =>
      show WittVector.truncate n (WittVector.map (ψ : WittCoordinatePolynomial K n (Option ζ) →+* S)
          (u (some w) * u none)) =
        WittVector.truncate n (y w * x)
      rw [map_mul, map_mul, map_mul, hu (some w), hu none]
      rfl
  have e2 : ev K _ (CoordinateFamily.map (ψ : WittCoordinatePolynomial K n (Option ζ) →+* S) Y) R = ev K _ y R :=
    congrArg (fun f : WittCoordinatePolynomial K n ζ →ₐ[K] S => f R) (ev_eq_of_truncate_eq fun w => hu (some w))
  have hCoeffZero : ψ ((u none).coeff 0) = x.coeff 0 := by
    rw [hu0]
    exact ev_X z _
  rw [e1, e2, hCoeffZero] at h1
  exact h1

end ArithmeticCore.V.Lifts3

end

end
