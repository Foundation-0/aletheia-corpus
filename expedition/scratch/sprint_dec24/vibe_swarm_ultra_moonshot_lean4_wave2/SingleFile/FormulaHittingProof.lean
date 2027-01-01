import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Rat.Defs
import Mathlib

/- uncompiled_source
   Single-file edition, Apache-2.0, openai/math. The lower modules are
   in dependency order with their original namespace boundaries. -/

-- openai/math, lean/OAI/Algebra/FormulaHitting/Wronskian.lean
namespace OAI

noncomputable section

namespace NCHitting

open PowerSeries Matrix

variable {F : Type*} [Field F]

def derivativeIter : ℕ → PowerSeries F → PowerSeries F
  | 0, f => f
  | j + 1, f => PowerSeries.derivative (R := F) (derivativeIter j f)

@[simp] theorem derivativeIter_zero (f : PowerSeries F) : derivativeIter 0 f = f := rfl

@[simp] theorem derivativeIter_add (j : ℕ) (f g : PowerSeries F) :
    derivativeIter j (f + g) = derivativeIter j f + derivativeIter j g := by
  induction j with
  | zero => rfl
  | succ j ih => simp [derivativeIter, ih]

@[simp] theorem derivativeIter_smul (j : ℕ) (c : F) (f : PowerSeries F) :
    derivativeIter j (c • f) = c • derivativeIter j f := by
  induction j with
  | zero => rfl
  | succ j ih => simp [derivativeIter, ih]

theorem derivativeIter_sum {ι : Type*} (j : ℕ) (s : Finset ι) (f : ι → PowerSeries F) :
    derivativeIter j (∑ i ∈ s, f i) = ∑ i ∈ s, derivativeIter j (f i) := by
  induction j with
  | zero => rfl
  | succ j ih => simp [derivativeIter, ih]

theorem coeff_derivativeIter (j r : ℕ) (f : PowerSeries F) :
    PowerSeries.coeff r (derivativeIter j f) =
      PowerSeries.coeff (r+j) f * ((r+j).descFactorial j : F) := by
  induction j generalizing r with
  | zero => simp [derivativeIter]
  | succ j ih =>
    rw [derivativeIter, PowerSeries.coeff_derivative, ih]
    have he : r + 1 + j = r + (j + 1) := by omega
    have hs : r + (j + 1) - j = r + 1 := by omega
    rw [he, Nat.descFactorial_succ, hs, Nat.cast_mul]
    push_cast
    ring

theorem coeff_X_pow_derivativeIter (j r : ℕ) (f : PowerSeries F) :
    PowerSeries.coeff r (PowerSeries.X ^ j * derivativeIter j f) =
      PowerSeries.coeff r f * (r.descFactorial j : F) := by
  rw [PowerSeries.coeff_X_pow_mul']
  split_ifs with h
  · rw [coeff_derivativeIter, Nat.sub_add_cancel h]
  · rw [Nat.descFactorial_of_lt (by omega), Nat.cast_zero, mul_zero]

def derivativeTail (f : PowerSeries F) (a j : ℕ) : PowerSeries F :=
  PowerSeries.mk fun r => PowerSeries.coeff (r+a) f * ((r+a).descFactorial j : F)

@[simp] theorem coeff_derivativeTail (f : PowerSeries F) (a j r : ℕ) :
    PowerSeries.coeff r (derivativeTail f a j) =
      PowerSeries.coeff (r+a) f * ((r+a).descFactorial j : F) := by
  simp [derivativeTail]

theorem X_pow_derivativeIter_eq (f : PowerSeries F) (a j : ℕ)
    (h : ∀ r < a, PowerSeries.coeff r f = 0) :
    PowerSeries.X ^ j * derivativeIter j f =
      PowerSeries.X ^ a * derivativeTail f a j := by
  ext r
  rw [coeff_X_pow_derivativeIter, PowerSeries.coeff_X_pow_mul']
  split_ifs with ha
  · rw [coeff_derivativeTail, Nat.sub_add_cancel ha]
  · rw [h r (by omega), zero_mul]

def wronskianMatrix {k : ℕ} (b : Fin k → PowerSeries F) :
    Matrix (Fin k) (Fin k) (PowerSeries F) :=
  fun j l => derivativeIter j.val (b l)

def wronskian {k : ℕ} (b : Fin k → PowerSeries F) : PowerSeries F :=
  (wronskianMatrix b).det

theorem wronskian_linearCombination {k : ℕ} (b : Fin k → PowerSeries F)
    (C : Matrix (Fin k) (Fin k) F) :
    wronskian (fun l => ∑ i : Fin k, C i l • b i) =
      wronskian b * PowerSeries.C C.det := by
  have he : wronskianMatrix (fun l => ∑ i : Fin k, C i l • b i) =
      wronskianMatrix b * (PowerSeries.C : F →+* PowerSeries F).mapMatrix C := by
    funext j l
    change derivativeIter j.val (∑ i : Fin k, C i l • b i) =
      ∑ i : Fin k, derivativeIter j.val (b i) * PowerSeries.C (C i l)
    rw [derivativeIter_sum]
    simp only [derivativeIter_smul]
    simp only [PowerSeries.smul_eq_C_mul]
    apply Finset.sum_congr rfl
    intro i _
    exact mul_comm _ _
  rw [wronskian, he, Matrix.det_mul, ← RingHom.map_det]
  rfl

def normalizedWronskianMatrix {k : ℕ} (b : Fin k → PowerSeries F)
    (a : Fin k → ℕ) : Matrix (Fin k) (Fin k) (PowerSeries F) :=
  fun j l => derivativeTail (b l) (a l) j.val

theorem wronskianMatrix_scaling {k : ℕ} (b : Fin k → PowerSeries F)
    (a : Fin k → ℕ) (h : ∀ l r, r < a l → PowerSeries.coeff r (b l) = 0) :
    Matrix.diagonal (fun j : Fin k => (PowerSeries.X : PowerSeries F)^j.val) *
      wronskianMatrix b =
    normalizedWronskianMatrix b a *
      Matrix.diagonal (fun l => (PowerSeries.X : PowerSeries F)^(a l)) := by
  ext j l
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, wronskianMatrix,
    normalizedWronskianMatrix]
  rw [X_pow_derivativeIter_eq (b l) (a l) j.val (h l), mul_comm]

theorem wronskian_det_scaling {k : ℕ} (b : Fin k → PowerSeries F)
    (a : Fin k → ℕ) (h : ∀ l r, r < a l → PowerSeries.coeff r (b l) = 0) :
    ((∏ j : Fin k, (PowerSeries.X : PowerSeries F)^j.val) * wronskian b) =
      (normalizedWronskianMatrix b a).det *
        ∏ l : Fin k, (PowerSeries.X : PowerSeries F)^(a l) := by
  have hd := congrArg Matrix.det (wronskianMatrix_scaling b a h)
  simpa only [Matrix.det_mul, Matrix.det_diagonal, wronskian] using hd

theorem det_descFactorial {k : ℕ} (a : Fin k → ℕ) :
    (Matrix.of fun j l : Fin k => ((a l).descFactorial j.val : F)).det =
      (Matrix.vandermonde fun l => (a l : F)).det := by
  have hh := Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde
    (fun l : Fin k => (a l : F)) (fun j : Fin k => descPochhammer F j.val)
    (fun j => descPochhammer_natDegree F j.val)
    (fun j => monic_descPochhammer F j.val)
  rw [← Matrix.det_transpose]
  change (Matrix.of fun i j : Fin k => ((a i).descFactorial j.val : F)).det = _
  simpa only [descPochhammer_eval_eq_descFactorial] using hh.symm

theorem det_descFactorial_ne_zero [CharZero F] {k : ℕ} (a : Fin k → ℕ)
    (ha : Function.Injective a) :
    (Matrix.of fun j l : Fin k => ((a l).descFactorial j.val : F)).det ≠ 0 := by
  rw [det_descFactorial]
  apply Matrix.det_vandermonde_ne_zero_iff.mpr
  exact (Nat.cast_injective (R := F)).comp ha

theorem normalizedWronskian_constant_ne_zero [CharZero F] {k : ℕ} (b : Fin k → PowerSeries F)
    (a : Fin k → ℕ) (ha : Function.Injective a)
    (hb : ∀ l, PowerSeries.coeff (a l) (b l) ≠ 0) :
    PowerSeries.constantCoeff (normalizedWronskianMatrix b a).det ≠ 0 := by
  have he : (PowerSeries.constantCoeff : PowerSeries F →+* F).mapMatrix
      (normalizedWronskianMatrix b a) =
      (Matrix.of fun j l : Fin k => ((a l).descFactorial j.val : F)) *
        Matrix.diagonal (fun l => PowerSeries.coeff (a l) (b l)) := by
    funext j l
    rw [Matrix.mul_diagonal]
    change PowerSeries.constantCoeff (derivativeTail (b l) (a l) j.val) =
      ((a l).descFactorial j.val : F) * PowerSeries.coeff (a l) (b l)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_derivativeTail, Nat.zero_add]
    exact mul_comm _ _
  rw [RingHom.map_det, he, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (det_descFactorial_ne_zero a ha) (Finset.prod_ne_zero_iff.mpr (fun l _ => hb l))

theorem wronskian_order_sum [CharZero F] {k : ℕ} (b : Fin k → PowerSeries F)
    (a : Fin k → ℕ) (ha : Function.Injective a)
    (hb : ∀ l, PowerSeries.coeff (a l) (b l) ≠ 0)
    (hz : ∀ l r, r < a l → PowerSeries.coeff r (b l) = 0) :
    wronskian b ≠ 0 ∧
      (wronskian b).order.toNat + (∑ j : Fin k, j.val) = ∑ l : Fin k, a l := by
  have hc := normalizedWronskian_constant_ne_zero b a ha hb
  have hn : (normalizedWronskianMatrix b a).det ≠ 0 := by
    intro h
    exact hc (by rw [h, map_zero])
  have ho : (normalizedWronskianMatrix b a).det.order = 0 := by
    apply PowerSeries.order_eq_nat.mpr
    exact ⟨by simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using hc,
      fun r hr => (Nat.not_lt_zero r hr).elim⟩
  have he := wronskian_det_scaling b a hz
  simp only [Finset.prod_pow_eq_pow_sum] at he
  have hw : wronskian b ≠ 0 := by
    intro h
    rw [h, mul_zero] at he
    exact (mul_ne_zero hn (pow_ne_zero _ PowerSeries.X_ne_zero)) he.symm
  refine ⟨hw, ?_⟩
  have hord := congrArg PowerSeries.order he
  rw [PowerSeries.order_mul, PowerSeries.order_mul, ho, zero_add,
    PowerSeries.order_X_pow, PowerSeries.order_X_pow,
    ← PowerSeries.coe_toNat_order hw] at hord
  have heq : (∑ j : Fin k, j.val) + (wronskian b).order.toNat = ∑ l : Fin k, a l := by
    exact_mod_cast hord
  omega

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/NumeratorRows.lean
namespace OAI

noncomputable section

namespace NCHitting

open Polynomial

variable {F : Type*} [Field F]

def numeratorRow {I : Type*} [Fintype I] (q : F[X]) (P : Matrix I I F[X])
    (u : I → F) : ℕ → I → F[X]
  | 0, l => C (u l)
  | j + 1, l => q * (numeratorRow q P u j l).derivative -
      C (j : F) * q.derivative * numeratorRow q P u j l +
      ∑ t : I, numeratorRow q P u j t * P t l

private theorem degree_q_derivative {q p : F[X]} {n b : ℕ}
    (hn : 0 < n) (hq : q.natDegree ≤ n) (hp : p.natDegree ≤ b) :
    (q * p.derivative).natDegree ≤ b + (n-1) := by
  by_cases hzero : p.natDegree = 0
  · simp [Polynomial.derivative_of_natDegree_zero hzero]
  · have hb : 0 < b := by omega
    have hd := p.natDegree_derivative_le
    have hm : (q * p.derivative).natDegree ≤ q.natDegree + p.derivative.natDegree :=
      Polynomial.natDegree_mul_le
    omega

theorem numeratorRow_degree {I : Type*} [Fintype I] {n : ℕ} (hn : 0 < n)
    (q : F[X]) (P : Matrix I I F[X]) (u : I → F)
    (hq : q.natDegree ≤ n) (hP : ∀ t l, (P t l).natDegree ≤ n-1)
    (j : ℕ) (l : I) :
    (numeratorRow q P u j l).natDegree ≤ j * (n-1) := by
  induction j generalizing l with
  | zero => simp [numeratorRow]
  | succ j ih =>
    have ihall : ∀ l, (numeratorRow q P u j l).natDegree ≤ j * (n-1) := by
      intro l'
      exact ih l'
    have ha := degree_q_derivative hn hq (ihall l)
    have hb : (C (j : F) * q.derivative * numeratorRow q P u j l).natDegree ≤
        j * (n-1) + (n-1) := by
      have hq' : q.derivative.natDegree ≤ n-1 :=
        q.natDegree_derivative_le.trans (Nat.sub_le_sub_right hq 1)
      have hC := Polynomial.natDegree_C_mul_le (j : F) q.derivative
      have hmul : (C (j : F) * q.derivative * numeratorRow q P u j l).natDegree ≤
          (C (j : F) * q.derivative).natDegree + (numeratorRow q P u j l).natDegree :=
        Polynomial.natDegree_mul_le
      have hp := ihall l
      omega
    have hc : (∑ t : I, numeratorRow q P u j t * P t l).natDegree ≤
        j * (n-1) + (n-1) := by
      apply Polynomial.natDegree_sum_le_of_forall_le
      intro t _
      exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (ihall t) (hP t l))
    rw [numeratorRow, Nat.add_mul, one_mul]
    apply Polynomial.natDegree_add_le_of_degree_le _ hc
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le ha hb)

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/ScaledDerivatives.lean
namespace OAI

noncomputable section

namespace NCHitting

open PowerSeries Polynomial Matrix

variable {F : Type*} [Field F]
variable {I : Type*} [Fintype I]

theorem derivative_scaled_power (q f : PowerSeries F) (j : ℕ) :
    q * PowerSeries.derivative (R := F) (q^j * f) =
      (j : PowerSeries F) * PowerSeries.derivative (R := F) q * (q^j * f) +
        q^(j+1) * PowerSeries.derivative (R := F) f := by
  rw [Derivation.leibniz]
  cases j with
  | zero => simp
  | succ j =>
    rw [PowerSeries.derivative_pow]
    simp only [Nat.add_sub_cancel, smul_eq_mul, pow_succ]
    ring

theorem coePolynomial_sum (Z : I → F[X]) :
    ((∑ t : I, Z t : F[X]) : PowerSeries F) = ∑ t : I, (Z t : PowerSeries F) :=
  map_sum Polynomial.coeToPowerSeries.ringHom Z Finset.univ

theorem coePolynomial_sub (p q : F[X]) :
    ((p - q : F[X]) : PowerSeries F) = (p : PowerSeries F) - (q : PowerSeries F) :=
  map_sub Polynomial.coeToPowerSeries.ringHom p q

theorem coePolynomial_natCast (k : ℕ) :
    ((k : F[X]) : PowerSeries F) = (k : PowerSeries F) :=
  map_natCast Polynomial.coeToPowerSeries.ringHom k

theorem derivative_polynomial_row (q : F[X]) (P : Matrix I I F[X])
    (G : Matrix I I (PowerSeries F))
    (hG : ∀ t l, (q : PowerSeries F) * PowerSeries.derivative (R := F) (G t l) =
      ∑ a : I, (P t a : PowerSeries F) * G a l)
    (Z : I → F[X]) (l : I) :
    (q : PowerSeries F) * PowerSeries.derivative (R := F)
        (∑ t : I, (Z t : PowerSeries F) * G t l) =
      ∑ t : I, ((q * (Z t).derivative + ∑ a : I, Z a * P a t : F[X]) :
        PowerSeries F) * G t l := by
  classical
  calc
    _ = ∑ t : I, (((q : PowerSeries F) * ((Z t).derivative : PowerSeries F)) * G t l +
          (Z t : PowerSeries F) * ((q : PowerSeries F) * PowerSeries.derivative (R := F) (G t l))) := by
      rw [map_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      rw [Derivation.leibniz, PowerSeries.derivative_coe]
      simp only [smul_eq_mul]
      ring
    _ = ∑ t : I, (((q : PowerSeries F) * ((Z t).derivative : PowerSeries F)) * G t l +
          ∑ a : I, (Z t : PowerSeries F) * (P t a : PowerSeries F) * G a l) := by
      simp_rw [hG, Finset.mul_sum, mul_assoc]
    _ = _ := by
      simp only [Polynomial.coe_add, Polynomial.coe_mul, coePolynomial_sum,
        add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_comm]

theorem scaled_derivative_row (q : F[X]) (P : Matrix I I F[X]) (u : I → F)
    (G : Matrix I I (PowerSeries F))
    (hG : ∀ t l, (q : PowerSeries F) * PowerSeries.derivative (R := F) (G t l) =
      ∑ a : I, (P t a : PowerSeries F) * G a l)
    (j : ℕ) (l : I) :
    (q : PowerSeries F)^j * derivativeIter j
        (∑ t : I, PowerSeries.C (u t) * G t l) =
      ∑ t : I, (numeratorRow q P u j t : PowerSeries F) * G t l := by
  classical
  induction j with
  | zero => simp [derivativeIter, numeratorRow]
  | succ j ih =>
    have hd := congrArg (fun f : PowerSeries F =>
      (q : PowerSeries F) * PowerSeries.derivative (R := F) f) ih
    rw [derivative_scaled_power, derivative_polynomial_row q P G hG] at hd
    have he := eq_sub_of_add_eq' hd
    change (q : PowerSeries F)^(j+1) * PowerSeries.derivative (R := F)
      (derivativeIter j (∑ t : I, PowerSeries.C (u t) * G t l)) = _
    rw [he, ih]
    simp only [numeratorRow, Polynomial.coe_add, coePolynomial_sub,
      Polynomial.coe_mul, coePolynomial_sum,
      PowerSeries.derivative_coe, Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, add_mul, sub_mul, map_natCast, coePolynomial_natCast]
    simp only [mul_comm, mul_left_comm, mul_assoc]
    ring

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/OrderBasis.lean
namespace OAI

noncomputable section

namespace NCHitting

open PowerSeries Submodule

variable {F : Type*} [Field F] [CharZero F]

def HasOrderBasis (V : Submodule F (PowerSeries F)) : Prop :=
  ∃ (k : ℕ) (b : Fin k → PowerSeries F) (a : Fin k → ℕ),
    LinearIndependent F b ∧ Submodule.span F (Set.range b) = V ∧
      Function.Injective a ∧
      (∀ i, PowerSeries.coeff (a i) (b i) ≠ 0) ∧
      (∀ i r, r < a i → PowerSeries.coeff r (b i) = 0)

omit [CharZero F] in
theorem hasOrderBasis_bot : HasOrderBasis (⊥ : Submodule F (PowerSeries F)) := by
  refine ⟨0, Fin.elim0, Fin.elim0, ?_, ?_, ?_, ?_, ?_⟩
  · exact linearIndependent_empty_type
  · simp
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i
  · intro i; exact Fin.elim0 i

omit [CharZero F] in
theorem hasOrderBasis_of_finrank_le (N : ℕ) :
    ∀ (V : Submodule F (PowerSeries F)) [FiniteDimensional F V],
      Module.finrank F V ≤ N → HasOrderBasis V := by
  classical
  induction N with
  | zero =>
    intro V _ hV
    have he : V = ⊥ := Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero hV)
    rw [he]
    exact hasOrderBasis_bot
  | succ N ih =>
    intro V _ hV
    by_cases he : V = ⊥
    · rw [he]; exact hasOrderBasis_bot
    have hex : ∃ a : ℕ, ∃ v : PowerSeries F, v ∈ V ∧ PowerSeries.coeff a v ≠ 0 := by
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot he
      have hc : ∃ a, PowerSeries.coeff a v ≠ 0 := by
        by_contra h
        push Not at h
        apply hv0
        ext a
        simpa using h a
      obtain ⟨a, ha⟩ := hc
      exact ⟨a, v, hv, ha⟩
    let a := Nat.find hex
    obtain ⟨v, hv, hva⟩ := Nat.find_spec hex
    have hlow : ∀ x ∈ V, ∀ r < a, PowerSeries.coeff r x = 0 := by
      intro x hx r hr
      by_contra hc
      have hh := Nat.find_min' hex ⟨x, hx, hc⟩
      omega
    let W : Submodule F (PowerSeries F) := V ⊓ LinearMap.ker (PowerSeries.coeff a)
    have hWlt : W < V := by
      refine lt_of_le_of_ne inf_le_left ?_
      intro h
      have hvW : v ∈ W := h.symm ▸ hv
      exact hva ((LinearMap.mem_ker.mp hvW.2))
    have hdim : Module.finrank F W ≤ N := by
      have hlt := Submodule.finrank_lt_finrank_of_lt hWlt
      omega
    obtain ⟨k, b, aa, hli, hspan, hinj, hlead, hzero⟩ := ih W hdim
    have hbW : ∀ i, b i ∈ W := by
      intro i
      rw [← hspan]
      exact Submodule.subset_span ⟨i, rfl⟩
    have hvnot : v ∉ Submodule.span F (Set.range b) := by
      rw [hspan]
      intro h
      exact hva (LinearMap.mem_ker.mp h.2)
    have hneq : ∀ i, a ≠ aa i := by
      intro i hi
      exact hlead i (hi ▸ LinearMap.mem_ker.mp (hbW i).2)
    refine ⟨k+1, Fin.cons v b, Fin.cons a aa, hli.finCons hvnot, ?_, ?_, ?_, ?_⟩
    · apply le_antisymm
      · apply Submodule.span_le.mpr
        rintro x ⟨i, rfl⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using hv
        · simpa using (hbW j).1
      · intro x hx
        let c : F := PowerSeries.coeff a x / PowerSeries.coeff a v
        have hy : x - c • v ∈ W := by
          constructor
          · exact V.sub_mem hx (V.smul_mem c hv)
          · apply LinearMap.mem_ker.mpr
            simp only [map_sub, map_smul, smul_eq_mul, c]
            rw [div_mul_cancel₀ _ hva, sub_self]
        have hvm : v ∈ Submodule.span F (Set.range (Fin.cons v b)) :=
          Submodule.subset_span ⟨0, rfl⟩
        have hym : x - c • v ∈ Submodule.span F (Set.range (Fin.cons v b)) := by
          apply (Submodule.span_mono (s := Set.range b) ?_)
          · rwa [hspan]
          · rintro y ⟨j, rfl⟩
            exact ⟨j.succ, rfl⟩
        have := Submodule.add_mem (Submodule.span F (Set.range (Fin.cons v b)))
          hym (Submodule.smul_mem _ c hvm)
        simpa using this
    · intro i j
      refine Fin.cases ?_ (fun i' => ?_) i
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro _; rfl
        · intro hij; exact (hneq j' (by simpa using hij)).elim
      · refine Fin.cases ?_ (fun j' => ?_) j
        · intro hij; exact (hneq i' (by simpa using hij.symm)).elim
        · intro hij
          have hij' : aa i' = aa j' := by simpa using hij
          exact congrArg Fin.succ (hinj hij')
    · intro i
      exact Fin.cases hva hlead i
    · intro i
      exact Fin.cases (hlow v hv) hzero i

omit [CharZero F] in
theorem hasOrderBasis (V : Submodule F (PowerSeries F)) [FiniteDimensional F V] :
    HasOrderBasis V := hasOrderBasis_of_finrank_le (Module.finrank F V) V le_rfl

theorem wronskian_ne_zero_of_linearIndependent {k : ℕ}
    (f : Fin k → PowerSeries F) (hf : LinearIndependent F f) : wronskian f ≠ 0 := by
  classical
  let := FiniteDimensional.span_of_finite F (Set.finite_range f)
  obtain ⟨l, b, a, hb, hspan, ha, hlead, hzero⟩ := hasOrderBasis (Submodule.span F (Set.range f))
  have hdimf : Module.finrank F (Submodule.span F (Set.range f)) = k := by
    simpa using finrank_span_eq_card hf
  have hdimb : Module.finrank F (Submodule.span F (Set.range b)) = l := by
    simpa using finrank_span_eq_card hb
  rw [hspan, hdimf] at hdimb
  subst l
  have hm : ∀ j, ∃ c : Fin k → F, ∑ i : Fin k, c i • f i = b j := by
    intro j
    apply (Submodule.mem_span_range_iff_exists_fun F).mp
    rw [← hspan]
    exact Submodule.subset_span ⟨j, rfl⟩
  choose c hc using hm
  have hfn : (fun j => ∑ i : Fin k, c j i • f i) = b := funext hc
  have he := wronskian_linearCombination f (fun i j => c j i)
  rw [hfn] at he
  have hbn := (wronskian_order_sum b a ha hlead hzero).1
  intro h
  rw [h, zero_mul] at he
  exact hbn he

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/Minors.lean
namespace OAI

noncomputable section

namespace NCHitting

open Matrix Finset Polynomial

variable {R : Type*} [CommRing R]
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

theorem det_rectangular_mul (A : Matrix I J R) (B : Matrix J I R) :
    (A * B).det = ∑ f : I → J, (A.submatrix id f).det * ∏ i, B (f i) i := by
  classical
  calc
    (A * B).det = ∑ f : I → J, ∑ σ : Equiv.Perm I,
        (Equiv.Perm.sign σ : R) * ∏ i, A (σ i) (f i) * B (f i) i := by
      simp only [Matrix.det_apply', Matrix.mul_apply, Finset.prod_univ_sum,
        Finset.mul_sum, Fintype.piFinset_univ]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [Matrix.det_apply', Matrix.submatrix_apply, id_eq,
        Finset.prod_mul_distrib, Finset.sum_mul, mul_assoc]

theorem dvd_det_rectangular_mul (A : Matrix I J R) (B : Matrix J I R)
    (p : R) (h : ∀ f : I → J, p ∣ (A.submatrix id f).det) :
    p ∣ (A * B).det := by
  rw [det_rectangular_mul]
  exact Finset.dvd_sum (fun f _ => dvd_mul_of_dvd_left (h f) _)

theorem exists_minor_ne_zero_of_mul_det_ne_zero (A : Matrix I J R)
    (B : Matrix J I R) (h : (A * B).det ≠ 0) :
    ∃ f : I → J, (A.submatrix id f).det ≠ 0 := by
  classical
  by_contra hn
  push Not at hn
  apply h
  simp [det_rectangular_mul, hn]

theorem dvd_det_of_column_dvd (A : Matrix I I R) (c : I) (p : R)
    (h : ∀ i, p ∣ A i c) : p ∣ A.det := by
  classical
  rw [Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  exact (h (σ c)).trans (Finset.dvd_prod_of_mem (fun i => A (σ i) i) (Finset.mem_univ c))

theorem natDegree_det_le_sum {F : Type*} [Field F]
    (A : Matrix I I F[X]) (d : I → ℕ)
    (h : ∀ i j, (A i j).natDegree ≤ d i) :
    A.det.natDegree ≤ ∑ i, d i := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_mul_le).trans
  have hsign : (↑(Equiv.Perm.sign σ) : F[X]).natDegree = 0 := by
    exact Polynomial.natDegree_intCast _
  rw [hsign, zero_add]
  calc
    (∏ i, A (σ i) i).natDegree ≤ ∑ i, d (σ i) :=
      (Polynomial.natDegree_prod_le Finset.univ (fun i => A (σ i) i)).trans (Finset.sum_le_sum (fun i _ => h (σ i) i))
    _ = ∑ i, d i := Equiv.sum_comp σ d

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/WronskianBound.lean
namespace OAI

noncomputable section

namespace NCHitting

open PowerSeries Matrix Submodule

variable {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
theorem derivativeIter_X_dvd (f : PowerSeries F) {a j : ℕ}
    (h : a+j ≤ f.order.toNat) :
    PowerSeries.X^a ∣ derivativeIter j f := by
  rw [PowerSeries.X_pow_dvd_iff]
  intro r hr
  rw [coeff_derivativeIter, PowerSeries.coeff_of_lt_order_toNat _ (by omega), zero_mul]

omit [CharZero F] in
theorem derivativeIter_column_X_dvd (f : PowerSeries F) {k : ℕ}
    (j : Fin k) :
    PowerSeries.X^(f.order.toNat+1-k) ∣ derivativeIter j.val f := by
  by_cases hk : k ≤ f.order.toNat+1
  · apply derivativeIter_X_dvd
    have hj := j.isLt
    omega
  · have ha : f.order.toNat+1-k = 0 := by omega
    simp [ha]

omit [CharZero F] in
theorem order_le_wronskian_add {k : ℕ} (b : Fin k → PowerSeries F)
    (hb : wronskian b ≠ 0) (y : PowerSeries F) (hy : y ≠ 0)
    (hspan : y ∈ Submodule.span F (Set.range b)) :
    y.order.toNat ≤ (wronskian b).order.toNat + k - 1 := by
  classical
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hspan
  have hex : ∃ l, c l ≠ 0 := by
    by_contra h
    push Not at h
    apply hy
    rw [← hc]
    simp [h]
  obtain ⟨l, hl⟩ := hex
  let W := (wronskianMatrix b).updateCol l (fun j => derivativeIter j.val y)
  have he : W.det = PowerSeries.C (c l) * wronskian b := by
    have hcol : (fun j : Fin k => derivativeIter j.val y) =
        fun j => ∑ i : Fin k, PowerSeries.C (c i) • wronskianMatrix b j i := by
      funext j
      rw [← hc, derivativeIter_sum]
      simp only [derivativeIter_smul]
      simp only [wronskianMatrix, PowerSeries.smul_eq_C_mul, smul_eq_mul]
    change ((wronskianMatrix b).updateCol l _).det = _
    rw [hcol, Matrix.det_updateCol_sum]
    rfl
  have hd : PowerSeries.X^(y.order.toNat+1-k) ∣ W.det := by
    apply dvd_det_of_column_dvd W l
    intro j
    simpa [W] using derivativeIter_column_X_dvd y j
  have hco : (PowerSeries.C (c l)).order = 0 := by
    apply PowerSeries.order_eq_nat.mpr
    exact ⟨by simpa using hl, fun r hr => (Nat.not_lt_zero r hr).elim⟩
  have hlow : ((y.order.toNat+1-k : ℕ) : ℕ∞) ≤ (wronskian b).order := by
    have hx := PowerSeries.nat_le_order W.det (y.order.toNat+1-k)
      (PowerSeries.X_pow_dvd_iff.mp hd)
    rwa [he, PowerSeries.order_mul, hco, zero_add] at hx
  rw [← PowerSeries.coe_toNat_order hb] at hlow
  have hn : y.order.toNat+1-k ≤ (wronskian b).order.toNat := by exact_mod_cast hlow
  have hk := l.isLt
  omega

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/MinorFactor.lean
namespace OAI

noncomputable section

namespace NCHitting

open Matrix

variable {R : Type*} [CommRing R] [IsDomain R]
variable {K I : Type*} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

theorem exists_nonzero_divisible_minor
    (Z H : Matrix K I R) (G : Matrix I I R) (D W : Matrix K K R)
    (C : Matrix K I R) (E : Matrix I K R)
    (hG : IsUnit G) (hD : D.det ≠ 0) (hW : W.det ≠ 0)
    (hZG : Z * G = D * H) (hHC : H = W * C) (hHE : W = H * E) :
    ∃ f : K → I, (Z.submatrix id f).det ≠ 0 ∧ W.det ∣ (Z.submatrix id f).det := by
  classical
  have hprod : Z * (G * E) = D * W := by
    rw [← Matrix.mul_assoc, hZG, Matrix.mul_assoc, ← hHE]
  have hprod0 : (Z * (G * E)).det ≠ 0 := by
    rw [hprod, Matrix.det_mul]
    exact mul_ne_zero hD hW
  obtain ⟨f, hf⟩ := exists_minor_ne_zero_of_mul_det_ne_zero Z (G * E) hprod0
  refine ⟨f, hf, ?_⟩
  have hGdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).mp hG
  have hZ : Z = (D * W) * (C * G⁻¹) := by
    calc
      Z = (Z * G) * G⁻¹ := (Matrix.mul_nonsing_inv_cancel_right G Z hGdet).symm
      _ = (D * W) * (C * G⁻¹) := by rw [hZG, hHC]; simp only [Matrix.mul_assoc]
  have hsub : Z.submatrix id f = (D * W) * ((C * G⁻¹).submatrix id f) := by
    rw [hZ]
    rfl
  rw [hsub, Matrix.det_mul, Matrix.det_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/Multiplicity.lean
namespace OAI

noncomputable section

namespace NCHitting

open PowerSeries Polynomial Matrix Submodule

variable {F : Type*} [Field F] [CharZero F]

def derivativeMatrix {I : Type*} (k : ℕ) (h : I → PowerSeries F) :
    Matrix (Fin k) I (PowerSeries F) := fun j t => derivativeIter j.val (h t)

omit [CharZero F] in
theorem derivativeMatrix_combination {I J : Type*} [Fintype I]
    (k : ℕ) (h : I → PowerSeries F) (C : Matrix I J F) :
    derivativeMatrix k (fun l => ∑ t : I, C t l • h t) =
      derivativeMatrix k h * C.map PowerSeries.C := by
  classical
  funext j l
  change derivativeIter j.val (∑ t : I, C t l • h t) =
    ∑ t : I, derivativeIter j.val (h t) * PowerSeries.C (C t l)
  rw [derivativeIter_sum]
  simp only [derivativeIter_smul]
  simp only [PowerSeries.smul_eq_C_mul]
  apply Finset.sum_congr rfl
  intro t _
  exact mul_comm _ _

omit [CharZero F] in
theorem order_le_natDegree_of_dvd (f : PowerSeries F) (p : F[X])
    (hp : p ≠ 0) (h : f ∣ (p : PowerSeries F)) : f.order.toNat ≤ p.natDegree := by
  by_contra hn
  have hd : PowerSeries.X^f.order.toNat ∣ (p : PowerSeries F) :=
    PowerSeries.X_pow_order_dvd.trans h
  have hz := (PowerSeries.X_pow_dvd_iff.mp hd) p.natDegree (by omega)
  exact (Polynomial.leadingCoeff_ne_zero.mpr hp) (by simpa using hz)

theorem sum_fin_eq_choose (k : ℕ) : (∑ j : Fin k, j.val) = k.choose 2 := by
  calc
    (∑ j : Fin k, j.val) = ∑ j ∈ Finset.range k, j :=
      Fin.sum_univ_eq_sum_range (fun j => j) k
    _ = k.choose 2 := by rw [Finset.sum_range_id, Nat.choose_two_right]

variable {I : Type*} [Fintype I] [DecidableEq I]

def systemScalarOutput (u v : I → F) (G : Matrix I I (PowerSeries F)) :
    PowerSeries F := ∑ l : I, (∑ t : I, PowerSeries.C (u t) * G t l) * PowerSeries.C (v l)

theorem system_multiplicity (n : ℕ) (hn : 0 < n)
    (q : F[X]) (P : Matrix I I F[X]) (u v : I → F)
    (G : Matrix I I (PowerSeries F))
    (hq : q.natDegree ≤ n) (hqn : q ≠ 0)
    (hP : ∀ t l, (P t l).natDegree ≤ n-1) (hG : IsUnit G)
    (hD : ∀ t l, (q : PowerSeries F) * PowerSeries.derivative (R := F) (G t l) =
      ∑ a : I, (P t a : PowerSeries F) * G a l)
    (hy : systemScalarOutput u v G ≠ 0) :
    (systemScalarOutput u v G).order.toNat <
      (n-1) * (Fintype.card I).choose 2 + Fintype.card I := by
  classical
  let h : I → PowerSeries F := fun l => ∑ t : I, PowerSeries.C (u t) * G t l
  let V := Submodule.span F (Set.range h)
  let : FiniteDimensional F V := FiniteDimensional.span_of_finite F (Set.finite_range h)
  obtain ⟨k, b, a, hbi, hspan, ha, hlead, hzero⟩ := hasOrderBasis V
  have hbn : wronskian b ≠ 0 := (wronskian_order_sum b a ha hlead hzero).1
  have hk : k ≤ Fintype.card I := by
    have hkdim : Module.finrank F (Submodule.span F (Set.range b)) = k := by
      simpa using finrank_span_eq_card hbi
    rw [hspan] at hkdim
    rw [← hkdim]
    exact finrank_range_le_card h
  have hhmem : ∀ l, h l ∈ Submodule.span F (Set.range b) := by
    intro l
    rw [hspan]
    exact Submodule.subset_span ⟨l, rfl⟩
  have hbmem : ∀ l, b l ∈ Submodule.span F (Set.range h) := by
    intro l
    change b l ∈ V
    rw [← hspan]
    exact Submodule.subset_span ⟨l, rfl⟩
  have hc : ∀ l : I, ∃ c : Fin k → F, ∑ j : Fin k, c j • b j = h l := by
    intro l
    exact (Submodule.mem_span_range_iff_exists_fun F).mp (hhmem l)
  have he : ∀ l : Fin k, ∃ c : I → F, ∑ j : I, c j • h j = b l := by
    intro l
    exact (Submodule.mem_span_range_iff_exists_fun F).mp (hbmem l)
  choose c hc using hc
  choose e he using he
  let H := derivativeMatrix k h
  let W := wronskianMatrix b
  let C : Matrix (Fin k) I (PowerSeries F) :=
    fun j l => PowerSeries.C (c l j)
  let E : Matrix I (Fin k) (PowerSeries F) :=
    fun j l => PowerSeries.C (e l j)
  let D : Matrix (Fin k) (Fin k) (PowerSeries F) :=
    Matrix.diagonal (fun j => (q : PowerSeries F)^j.val)
  let Zp : Matrix (Fin k) I F[X] := fun j t => numeratorRow q P u j.val t
  let Z : Matrix (Fin k) I (PowerSeries F) :=
    fun j t => (Zp j t : PowerSeries F)
  have hHC : H = W * C := by
    funext j l
    change derivativeIter j.val (h l) =
      ∑ t : Fin k, derivativeIter j.val (b t) * PowerSeries.C (c l t)
    rw [← hc l, derivativeIter_sum]
    simp only [derivativeIter_smul]
    simp only [PowerSeries.smul_eq_C_mul]
    apply Finset.sum_congr rfl
    intro t _
    exact mul_comm _ _
  have hHE : W = H * E := by
    funext j l
    change derivativeIter j.val (b l) =
      ∑ t : I, derivativeIter j.val (h t) * PowerSeries.C (e l t)
    rw [← he l, derivativeIter_sum]
    simp only [derivativeIter_smul]
    simp only [PowerSeries.smul_eq_C_mul]
    apply Finset.sum_congr rfl
    intro t _
    exact mul_comm _ _
  have hZG : Z * G = D * H := by
    funext j l
    rw [Matrix.diagonal_mul]
    exact (scaled_derivative_row q P u G hD j.val l).symm
  have hDn : D.det ≠ 0 := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact pow_ne_zero _ (Polynomial.coe_eq_zero_iff.not.mpr hqn)
  obtain ⟨f, hfn, hdiv⟩ := exists_nonzero_divisible_minor Z H G D W C E hG hDn hbn hZG hHC hHE
  let p : F[X] := (Zp.submatrix id f).det
  have hpcoe : (p : PowerSeries F) = (Z.submatrix id f).det := by
    exact RingHom.map_det Polynomial.coeToPowerSeries.ringHom (Zp.submatrix id f)
  have hpn : p ≠ 0 := by
    intro hp
    apply hfn
    rw [← hpcoe, hp, Polynomial.coe_zero]
  have hdegree : p.natDegree ≤ (n-1) * k.choose 2 := by
    calc
      p.natDegree ≤ ∑ j : Fin k, j.val * (n-1) := by
        apply natDegree_det_le_sum
        intro j l
        exact numeratorRow_degree hn q P u hq hP j.val (f l)
      _ = (n-1) * k.choose 2 := by
        rw [← Finset.sum_mul, sum_fin_eq_choose, mul_comm]
  have horder : (wronskian b).order.toNat ≤ (n-1) * k.choose 2 := by
    apply (order_le_natDegree_of_dvd (wronskian b) p hpn ?_).trans hdegree
    rwa [hpcoe]
  have hymem : systemScalarOutput u v G ∈ Submodule.span F (Set.range b) := by
    apply Submodule.sum_mem
    intro l _
    change h l * PowerSeries.C (v l) ∈ _
    rw [mul_comm, ← PowerSeries.smul_eq_C_mul]
    exact Submodule.smul_mem _ _ (hhmem l)
  have hybound := order_le_wronskian_add b hbn (systemScalarOutput u v G) hy hymem
  have hkpos : 0 < k := by
    by_contra hn
    have hk0 : k = 0 := by omega
    subst k
    have : systemScalarOutput u v G = 0 := by simpa using hymem
    exact hy this
  have hchoose : k.choose 2 ≤ (Fintype.card I).choose 2 := Nat.choose_le_choose 2 hk
  have hmul := Nat.mul_le_mul_left (n-1) hchoose
  omega

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/DimensionBound.lean
namespace OAI

namespace NCHitting

theorem choose_twice_add {s : ℕ} (hs : 0 < s) :
    (2*s).choose 2 + s = 2*s^2 := by
  rw [Nat.choose_two_right]
  have he : (2*s)*(2*s-1) = (s*(2*s-1))*2 := by ring
  rw [he, Nat.mul_div_left _ (by decide)]
  calc
    s*(2*s-1)+s = s*((2*s-1)+1) := by ring
    _ = s*(2*s) := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 2*s)]
    _ = 2*s^2 := by ring

theorem multiplicity_dimension_bound {n s m : ℕ}
    (hn : 0 < n) (hs : 0 < s) (hm : m ≤ 2*s) :
    (n-1)*m.choose 2 + m ≤ 2*n*s^2 := by
  by_cases h1 : n = 1
  · subst n
    simp only [Nat.sub_self, zero_mul, zero_add, mul_one]
    have hsq : s ≤ s*s := Nat.le_mul_of_pos_right s hs
    calc
      m ≤ 2*s := hm
      _ ≤ 2*(s*s) := Nat.mul_le_mul_left 2 hsq
      _ = 2*s^2 := by ring
  · have hn2 : 2 ≤ n := by omega
    have hc : m.choose 2 ≤ (2*s).choose 2 := Nat.choose_le_choose 2 hm
    calc
      (n-1)*m.choose 2 + m ≤ n*((2*s).choose 2)+2*s :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.sub_le _ _) hc) hm
      _ ≤ n*((2*s).choose 2)+n*s :=
        Nat.add_le_add_left (Nat.mul_le_mul_right s hn2) _
      _ = n*((2*s).choose 2+s) := by ring
      _ = n*(2*s^2) := by rw [choose_twice_add hs]
      _ = 2*n*s^2 := by ring

end NCHitting

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/Model.lean
namespace OAI

namespace NCHitting

abbrev Word (n : ℕ) := List (Fin n)
abbrev WordSeries (F : Type*) (n : ℕ) := Word n → F

def convolution {F : Type*} {n : ℕ} [Semiring F]
    (f g : WordSeries F n) : Word n → F
  | [] => f [] * g []
  | i :: w => f [] * g (i :: w) + convolution (fun v => f (i :: v)) g w

inductive Formula (F : Type*) (n : ℕ) where
  | scalar : F → Formula F n
  | var : Fin n → Formula F n
  | add : Formula F n → Formula F n → Formula F n
  | mul : Formula F n → Formula F n → Formula F n

namespace Formula

def size {F : Type*} {n : ℕ} : Formula F n → ℕ
  | scalar _ => 1
  | var _ => 1
  | add f g => f.size + g.size + 1
  | mul f g => f.size + g.size + 1

noncomputable def coeff {F : Type*} {n : ℕ} [Semiring F] :
    Formula F n → WordSeries F n
  | scalar a => fun w => if w = [] then a else 0
  | var i => fun w => if w = [i] then 1 else 0
  | add f g => fun w => coeff f w + coeff g w
  | mul f g => convolution (coeff f) (coeff g)

def eval {F A : Type*} {n : ℕ} [Semiring A]
    (scalarMap : F → A) (T : Fin n → A) : Formula F n → A
  | scalar a => scalarMap a
  | var i => T i
  | add f g => eval scalarMap T f + eval scalarMap T g
  | mul f g => eval scalarMap T f * eval scalarMap T g

end Formula

def dimension (n s : ℕ) : ℕ := if n = 1 ∧ s = 1 then 1 else 2 * n * s ^ 2

def matrixEntry (i r q : ℕ) : ℚ :=
  if q < r then (-1 : ℚ) ^ (r - q - 1) / ((r : ℚ) * (i : ℚ) ^ (r - q))
  else 0

def generator (n s : ℕ) : Fin n → Matrix (Fin (dimension n s)) (Fin (dimension n s)) ℚ :=
  fun i r q => if n = 1 ∧ s = 1 then 1 else matrixEntry (i.val + 1) r.val q.val

end NCHitting

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/Formula.lean
namespace OAI

namespace NCHitting

theorem convolution_eq_sum {F : Type*} {n : ℕ} [Semiring F]
    (f g : WordSeries F n) (w : Word n) :
    convolution f g w =
      ∑ k ∈ Finset.range (w.length + 1), f (w.take k) * g (w.drop k) := by
  induction w generalizing f with
  | nil => simp [convolution]
  | cons i w ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.take_zero, List.drop_zero, List.take_succ_cons,
      List.drop_succ_cons]
    rw [convolution, ih]
    exact add_comm _ _

namespace Formula

theorem size_pos {F : Type*} {n : ℕ} (f : Formula F n) : 0 < f.size := by
  cases f <;> simp [size]

theorem size_le_one_iff {F : Type*} {n : ℕ} (f : Formula F n) :
    f.size ≤ 1 ↔ (∃ a, f = scalar a) ∨ (∃ i, f = var i) := by
  cases f with
  | scalar a => simp [size]
  | var i => simp [size]
  | add f g =>
    have hf := size_pos f
    have hg := size_pos g
    constructor
    · intro h
      simp only [size] at h
      omega
    · rintro (⟨a, h⟩ | ⟨i, h⟩) <;> cases h
  | mul f g =>
    have hf := size_pos f
    have hg := size_pos g
    constructor
    · intro h
      simp only [size] at h
      omega
    · rintro (⟨a, h⟩ | ⟨i, h⟩) <;> cases h

theorem eval_one_ne_zero_of_size_le_one {F : Type*} {n : ℕ}
    [Semiring F] [Nontrivial F] (f : Formula F n) (hs : f.size ≤ 1)
    (hf : f.coeff ≠ 0) : f.eval id (fun _ => 1) ≠ 0 := by
  rcases (size_le_one_iff f).mp hs with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · intro ha
    apply hf
    funext w
    simp only [eval, id_eq] at ha
    simp [coeff, ha]
  · simp [eval]

theorem coeff_eq_zero_of_length_gt {F : Type*} {n : ℕ} [Semiring F]
    (f : Formula F n) (w : Word n) (hw : f.size < w.length) :
    f.coeff w = 0 := by
  induction f generalizing w with
  | scalar a =>
    simp only [size] at hw
    have : w ≠ [] := by intro h; simp [h] at hw
    simp [coeff, this]
  | var i =>
    simp only [size] at hw
    have : w ≠ [i] := by intro h; simp [h] at hw
    simp [coeff, this]
  | add f g ihf ihg =>
    simp only [size] at hw
    have hf : f.size < w.length := by omega
    have hg : g.size < w.length := by omega
    simp [coeff, ihf w hf, ihg w hg]
  | mul f g ihf ihg =>
    simp only [size] at hw
    rw [coeff, convolution_eq_sum]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' : k ≤ w.length := by
      have hk'' := Finset.mem_range.mp hk
      omega
    by_cases hf : f.size < (w.take k).length
    · rw [ihf _ hf, zero_mul]
    · have hg : g.size < (w.drop k).length := by
        simp only [List.length_take, List.length_drop, Nat.min_eq_left hk'] at hf ⊢
        omega
      rw [ihg _ hg, mul_zero]

end Formula

def wordsOfLength (n : ℕ) : ℕ → Finset (Word n)
  | 0 => {[]}
  | k + 1 => Finset.univ.biUnion fun i => (wordsOfLength n k).image (List.cons i)

theorem mem_wordsOfLength {n k : ℕ} (w : Word n) :
    w ∈ wordsOfLength n k ↔ w.length = k := by
  induction k generalizing w with
  | zero => simp [wordsOfLength]
  | succ k ih =>
    cases w with
    | nil => simp [wordsOfLength]
    | cons i w => simp [wordsOfLength, ih]

theorem sum_wordsOfLength_succ {M : Type*} [AddCommMonoid M]
    {n : ℕ} (k : ℕ) (f : Word n → M) :
    (∑ w ∈ wordsOfLength n (k + 1), f w) =
      ∑ i : Fin n, ∑ w ∈ wordsOfLength n k, f (i :: w) := by
  rw [wordsOfLength, Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_image (by
      intro a _ b _ h
      exact (List.cons.inj h).2)
  · intro i _ j _ hij
    apply Finset.disjoint_left.mpr
    intro w hi hj
    rcases Finset.mem_image.mp hi with ⟨v, _, hv⟩
    rcases Finset.mem_image.mp hj with ⟨v', _, hv'⟩
    exact hij (List.cons.inj (hv.trans hv'.symm)).1

theorem Formula.coeff_support_finite {F : Type*} {n : ℕ} [Semiring F]
    (f : Formula F n) : (Function.support f.coeff).Finite := by
  classical
  let bound := (Finset.range (f.size + 1)).biUnion (wordsOfLength n)
  apply Set.Finite.subset bound.finite_toSet
  intro w hw
  have hlen : w.length ≤ f.size := by
    by_contra h
    exact hw (f.coeff_eq_zero_of_length_gt w (by omega))
  exact Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (by omega),
    (mem_wordsOfLength w).mpr rfl⟩

noncomputable def Formula.polynomial {F : Type*} {n : ℕ} [Semiring F]
    (f : Formula F n) : Word n →₀ F :=
  Finsupp.ofSupportFinite f.coeff f.coeff_support_finite

@[simp] theorem Formula.polynomial_apply {F : Type*} {n : ℕ} [Semiring F]
    (f : Formula F n) (w : Word n) : f.polynomial w = f.coeff w := rfl

end NCHitting

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/Representation.lean
namespace OAI

namespace NCHitting

open Matrix

def automatonValue {F I : Type*} {n : ℕ} [Semiring F] [Fintype I]
    (B : Fin n → Matrix I I F) (u v : I → F) : Word n → F
  | [] => u ⬝ᵥ v
  | i :: w => automatonValue B (u ᵥ* B i) v w

theorem automatonValue_add {F I : Type*} {n : ℕ} [Semiring F] [Fintype I]
    (B : Fin n → Matrix I I F) (u u' v : I → F) (w : Word n) :
    automatonValue B (u + u') v w =
      automatonValue B u v w + automatonValue B u' v w := by
  induction w generalizing u u' with
  | nil => simp [automatonValue, add_dotProduct]
  | cons i w ih => simp [automatonValue, add_vecMul, ih]

theorem automatonValue_smul {F I : Type*} {n : ℕ} [CommSemiring F] [Fintype I]
    (B : Fin n → Matrix I I F) (a : F) (u v : I → F) (w : Word n) :
    automatonValue B (a • u) v w = a * automatonValue B u v w := by
  induction w generalizing u with
  | nil => simp [automatonValue, smul_dotProduct]
  | cons i w ih => simp [automatonValue, smul_vecMul, ih]

theorem automatonValue_zero {F I : Type*} {n : ℕ} [Semiring F] [Fintype I]
    (B : Fin n → Matrix I I F) (v : I → F) (w : Word n) :
    automatonValue B 0 v w = 0 := by
  induction w with
  | nil => simp [automatonValue]
  | cons i w ih => simp [automatonValue, ih]

def wordMatrix {F I : Type*} {n : ℕ} [Semiring F] [Fintype I] [DecidableEq I]
    (B : Fin n → Matrix I I F) (w : Word n) : Matrix I I F :=
  (w.map B).prod

theorem automatonValue_eq_matrix {F I : Type*} {n : ℕ}
    [Semiring F] [Fintype I] [DecidableEq I]
    (B : Fin n → Matrix I I F) (u v : I → F) (w : Word n) :
    automatonValue B u v w = u ⬝ᵥ (wordMatrix B w *ᵥ v) := by
  induction w generalizing u with
  | nil => simp [automatonValue, wordMatrix]
  | cons i w ih =>
    simp only [automatonValue, ih, wordMatrix, List.map_cons, List.prod_cons]
    rw [← dotProduct_mulVec, mulVec_mulVec]

theorem automatonValue_sumBlocks {F I J : Type*} {n : ℕ}
    [Semiring F] [Fintype I] [Fintype J]
    (A : Fin n → Matrix I I F) (B : Fin n → Matrix J J F)
    (u v : I → F) (u' v' : J → F) (w : Word n) :
    automatonValue (fun i => fromBlocks (A i) 0 0 (B i))
        (Sum.elim u u') (Sum.elim v v') w =
      automatonValue A u v w + automatonValue B u' v' w := by
  induction w generalizing u u' with
  | nil => simp [automatonValue, sumElim_dotProduct_sumElim]
  | cons i w ih =>
    simpa [automatonValue, vecMul_fromBlocks, Function.comp_def] using
      ih (u ᵥ* A i) (u' ᵥ* B i)

def productTransition {F I J : Type*} {n : ℕ}
    [Semiring F] [Fintype J]
    (A : Fin n → Matrix I I F) (B : Fin n → Matrix J J F)
    (v : I → F) (u' : J → F) (i : Fin n) : Matrix (I ⊕ J) (I ⊕ J) F :=
  fromBlocks (A i) (vecMulVec v (u' ᵥ* B i)) 0 (B i)

theorem automatonValue_productBlocks_general {F I J : Type*} {n : ℕ}
    [CommSemiring F] [Fintype I] [Fintype J]
    (A : Fin n → Matrix I I F) (B : Fin n → Matrix J J F)
    (u v : I → F) (u' b v' : J → F) (w : Word n) :
    automatonValue (productTransition A B v u') (Sum.elim u b)
        (Sum.elim ((u' ⬝ᵥ v') • v) v') w =
      convolution (automatonValue A u v) (automatonValue B u' v') w +
        automatonValue B b v' w := by
  induction w generalizing u b with
  | nil =>
    simp [automatonValue, convolution, sumElim_dotProduct_sumElim,
      dotProduct_smul, mul_comm]
  | cons i w ih =>
    rw [automatonValue]
    simp only [productTransition, vecMul_fromBlocks, Function.comp_def,
      Sum.elim_inl, Sum.elim_inr, vecMul_zero, add_zero, vecMul_vecMulVec]
    rw [ih, automatonValue_add, automatonValue_smul]
    simp only [convolution, automatonValue]
    ac_rfl

theorem automatonValue_productBlocks {F I J : Type*} {n : ℕ}
    [CommSemiring F] [Fintype I] [Fintype J]
    (A : Fin n → Matrix I I F) (B : Fin n → Matrix J J F)
    (u v : I → F) (u' v' : J → F) (w : Word n) :
    automatonValue (productTransition A B v u') (Sum.elim u 0)
        (Sum.elim ((u' ⬝ᵥ v') • v) v') w =
      convolution (automatonValue A u v) (automatonValue B u' v') w := by
  rw [automatonValue_productBlocks_general, automatonValue_zero, add_zero]

structure AcyclicRepresentation (F : Type*) (n : ℕ) [CommSemiring F] where
  State : Type
  [fintype : Fintype State]
  [decidableEq : DecidableEq State]
  u : State → F
  v : State → F
  B : Fin n → Matrix State State F
  rank : State → ℕ
  rank_lt : ∀ a, rank a < Fintype.card State
  upper : ∀ i a b, rank b ≤ rank a → B i a b = 0

attribute [instance] AcyclicRepresentation.fintype AcyclicRepresentation.decidableEq

namespace AcyclicRepresentation

variable {F : Type*} {n : ℕ} [CommSemiring F]

def value (R : AcyclicRepresentation F n) : WordSeries F n :=
  automatonValue R.B R.u R.v

theorem wordMatrix_entry_zero (R : AcyclicRepresentation F n)
    (w : Word n) (a b : R.State) (h : R.rank b < R.rank a + w.length) :
    wordMatrix R.B w a b = 0 := by
  induction w generalizing a with
  | nil =>
    have hne : a ≠ b := by intro he; subst b; simp at h
    simp [wordMatrix, hne]
  | cons i w ih =>
    simp only [wordMatrix, List.map_cons, List.prod_cons, Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : R.rank c ≤ R.rank a
    · rw [R.upper i a c hc, zero_mul]
    · have hbc : R.rank b < R.rank c + w.length := by
        simp only [List.length_cons] at h
        omega
      rw [show (List.map R.B w).prod c b = 0 from ih c hbc, mul_zero]

theorem wordMatrix_eq_zero (R : AcyclicRepresentation F n)
    (w : Word n) (h : Fintype.card R.State ≤ w.length) : wordMatrix R.B w = 0 := by
  ext a b
  apply R.wordMatrix_entry_zero w a b
  have hb := R.rank_lt b
  omega

theorem value_eq_matrix (R : AcyclicRepresentation F n) (w : Word n) :
    R.value w = R.u ⬝ᵥ (wordMatrix R.B w *ᵥ R.v) :=
  automatonValue_eq_matrix R.B R.u R.v w

def sumRank (R S : AcyclicRepresentation F n) : R.State ⊕ S.State → ℕ :=
  Sum.elim R.rank (fun a => Fintype.card R.State + S.rank a)

theorem sumRank_lt (R S : AcyclicRepresentation F n) (a : R.State ⊕ S.State) :
    sumRank R S a < Fintype.card (R.State ⊕ S.State) := by
  cases a with
  | inl a =>
    have h := R.rank_lt a
    simp only [sumRank, Sum.elim_inl, Fintype.card_sum]
    omega
  | inr a =>
    have h := S.rank_lt a
    simp only [sumRank, Sum.elim_inr, Fintype.card_sum]
    omega

theorem block_upper (R S : AcyclicRepresentation F n)
    (C : Fin n → Matrix R.State S.State F) (i : Fin n)
    (a b : R.State ⊕ S.State) (h : sumRank R S b ≤ sumRank R S a) :
    fromBlocks (R.B i) (C i) 0 (S.B i) a b = 0 := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact R.upper i a b h
    | inr b =>
      have ha := R.rank_lt a
      simp only [sumRank, Sum.elim_inl, Sum.elim_inr] at h
      omega
  | inr a =>
    cases b with
    | inl b => rfl
    | inr b =>
      apply S.upper i a b
      simp only [sumRank, Sum.elim_inr] at h
      omega

def add (R S : AcyclicRepresentation F n) : AcyclicRepresentation F n where
  State := R.State ⊕ S.State
  fintype := inferInstance
  decidableEq := inferInstance
  u := Sum.elim R.u S.u
  v := Sum.elim R.v S.v
  B i := fromBlocks (R.B i) 0 0 (S.B i)
  rank := sumRank R S
  rank_lt := sumRank_lt R S
  upper := block_upper R S (fun _ => 0)

theorem add_value (R S : AcyclicRepresentation F n) (w : Word n) :
    (R.add S).value w = R.value w + S.value w :=
  automatonValue_sumBlocks R.B S.B R.u R.v S.u S.v w

def mul (R S : AcyclicRepresentation F n) : AcyclicRepresentation F n where
  State := R.State ⊕ S.State
  fintype := inferInstance
  decidableEq := inferInstance
  u := Sum.elim R.u 0
  v := Sum.elim ((S.u ⬝ᵥ S.v) • R.v) S.v
  B := productTransition R.B S.B R.v S.u
  rank := sumRank R S
  rank_lt := sumRank_lt R S
  upper := block_upper R S (fun i => vecMulVec R.v (S.u ᵥ* S.B i))

theorem mul_value (R S : AcyclicRepresentation F n) (w : Word n) :
    (R.mul S).value w = convolution R.value S.value w :=
  automatonValue_productBlocks R.B S.B R.u R.v S.u S.v w

def scalar (a : F) : AcyclicRepresentation F n where
  State := Unit
  fintype := inferInstance
  decidableEq := inferInstance
  u _ := a
  v _ := 1
  B _ := 0
  rank _ := 0
  rank_lt _ := by simp
  upper _ _ _ _ := rfl

theorem scalar_value (a : F) (w : Word n) :
    (scalar (n := n) a).value w = if w = [] then a else 0 := by
  cases w with
  | nil =>
    change (∑ _ : Unit, a * 1) = a
    simp
  | cons i w =>
    change automatonValue (fun _ : Fin n => (0 : Matrix Unit Unit F))
      ((fun _ : Unit => a) ᵥ* 0) (fun _ => 1) w = 0
    rw [vecMul_zero, automatonValue_zero]

def ofVariable (i : Fin n) : AcyclicRepresentation F n where
  State := Fin 2
  fintype := inferInstance
  decidableEq := inferInstance
  u a := if a = 0 then 1 else 0
  v a := if a = 1 then 1 else 0
  B j a b := if a = 0 ∧ b = 1 ∧ j = i then 1 else 0
  rank a := a.val
  rank_lt a := by simp
  upper j a b h := by
    by_cases hab : a = 0 ∧ b = 1 ∧ j = i
    · rcases hab with ⟨rfl, rfl, _⟩
      simp at h
    · simp [hab]

theorem variable_value (i : Fin n) (w : Word n) :
    (ofVariable (F := F) i).value w = if w = [i] then 1 else 0 := by
  change automatonValue
    (fun j (a b : Fin 2) => if a = 0 ∧ b = 1 ∧ j = i then (1 : F) else 0)
    (fun a : Fin 2 => if a = 0 then 1 else 0)
    (fun a : Fin 2 => if a = 1 then 1 else 0) w = _
  cases w with
  | nil => simp [automatonValue, dotProduct]
  | cons j w =>
    cases w with
    | nil =>
      simp [automatonValue, vecMul, dotProduct, Fin.sum_univ_two]
    | cons k w =>
      have hz : ((ofVariable (F := F) i).u ᵥ* (ofVariable i).B j) ᵥ*
          (ofVariable i).B k = 0 := by
        change ((fun a : Fin 2 => if a = 0 then (1 : F) else 0) ᵥ*
          (fun a b : Fin 2 => if a = 0 ∧ b = 1 ∧ j = i then 1 else 0)) ᵥ*
          (fun a b : Fin 2 => if a = 0 ∧ b = 1 ∧ k = i then 1 else 0) = 0
        ext a
        change _ = (0 : F)
        fin_cases a <;>
          simp [vecMul, dotProduct, Fin.sum_univ_two]
      rw [ite_eq_right (show (j :: k :: w : Word n) ≠ [i] by simp)]
      change automatonValue (ofVariable (F := F) i).B
        (((ofVariable i).u ᵥ* (ofVariable i).B j) ᵥ* (ofVariable i).B k)
        (ofVariable i).v w = 0
      rw [hz, automatonValue_zero]

@[simp] theorem scalar_card (a : F) : Fintype.card (scalar (n := n) a).State = 1 := rfl

@[simp] theorem variable_card (i : Fin n) :
    Fintype.card (ofVariable (F := F) i).State = 2 := rfl

@[simp] theorem add_card (R S : AcyclicRepresentation F n) :
    Fintype.card (R.add S).State = Fintype.card R.State + Fintype.card S.State :=
  Fintype.card_sum

@[simp] theorem mul_card (R S : AcyclicRepresentation F n) :
    Fintype.card (R.mul S).State = Fintype.card R.State + Fintype.card S.State :=
  Fintype.card_sum

end AcyclicRepresentation

noncomputable def Formula.representation {F : Type*} {n : ℕ} [CommSemiring F] :
    Formula F n → AcyclicRepresentation F n
  | .scalar a => .scalar a
  | .var i => .ofVariable i
  | .add f g => f.representation.add g.representation
  | .mul f g => f.representation.mul g.representation

theorem Formula.representation_card_le {F : Type*} {n : ℕ} [CommSemiring F]
    (f : Formula F n) : Fintype.card f.representation.State ≤ 2 * f.size := by
  induction f with
  | scalar a => change 1 ≤ 2 * 1; decide
  | var i => change 2 ≤ 2 * 1; decide
  | add f g ihf ihg =>
    change Fintype.card (f.representation.State ⊕ g.representation.State) ≤
      2 * (f.size + g.size + 1)
    rw [Fintype.card_sum]
    omega
  | mul f g ihf ihg =>
    change Fintype.card (f.representation.State ⊕ g.representation.State) ≤
      2 * (f.size + g.size + 1)
    rw [Fintype.card_sum]
    omega

theorem Formula.representation_card_pos {F : Type*} {n : ℕ} [CommSemiring F]
    (f : Formula F n) : 0 < Fintype.card f.representation.State := by
  induction f with
  | scalar a => change 0 < 1; decide
  | var i => change 0 < 2; decide
  | add f g ihf ihg =>
    change 0 < Fintype.card (f.representation.State ⊕ g.representation.State)
    rw [Fintype.card_sum]
    omega
  | mul f g ihf ihg =>
    change 0 < Fintype.card (f.representation.State ⊕ g.representation.State)
    rw [Fintype.card_sum]
    omega

theorem Formula.representation_correct {F : Type*} {n : ℕ} [CommSemiring F]
    (f : Formula F n) (w : Word n) : f.representation.value w = f.coeff w := by
  induction f generalizing w with
  | scalar a => exact AcyclicRepresentation.scalar_value a w
  | var i => exact AcyclicRepresentation.variable_value i w
  | add f g ihf ihg =>
    simp only [Formula.representation, AcyclicRepresentation.add_value,
      Formula.coeff, ihf, ihg]
  | mul f g ihf ihg =>
    simp only [Formula.representation, AcyclicRepresentation.mul_value, Formula.coeff]
    congr 1 <;> funext w <;> first | exact ihf w | exact ihg w

theorem Formula.coeff_zero_of_representation_dimension_le
    {F : Type*} {n : ℕ} [CommSemiring F] (f : Formula F n) (w : Word n)
    (h : Fintype.card f.representation.State ≤ w.length) : f.coeff w = 0 := by
  rw [← f.representation_correct w, f.representation.value_eq_matrix,
    f.representation.wordMatrix_eq_zero w h]
  simp

end NCHitting

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/Series.lean
namespace OAI

noncomputable section
open PowerSeries
namespace NCHitting

variable {F : Type*} [Field F] [CharZero F]

def integral (a : PowerSeries F) : PowerSeries F :=
  PowerSeries.mk fun r => match r with
    | 0 => 0
    | r + 1 => PowerSeries.coeff r a / (r + 1 : F)

omit [CharZero F] in
@[simp] theorem coeff_integral_zero (a : PowerSeries F) :
    PowerSeries.coeff 0 (integral a) = 0 := by simp [integral]

omit [CharZero F] in
@[simp] theorem coeff_integral_succ (a : PowerSeries F) (r : ℕ) :
    PowerSeries.coeff (r+1) (integral a) = PowerSeries.coeff r a / (r+1 : F) := by
  simp [integral]

omit [CharZero F] in
@[simp] theorem constantCoeff_integral (a : PowerSeries F) :
    PowerSeries.constantCoeff (integral a) = 0 := by
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff] using coeff_integral_zero a

@[simp] theorem derivative_integral (a : PowerSeries F) :
    PowerSeries.derivative (R := F) (integral a) = a := by
  ext r
  rw [PowerSeries.coeff_derivative, coeff_integral_succ]
  exact div_mul_cancel₀ _ (by simpa using (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r) : ((r + 1 : ℕ) : F) ≠ 0))

theorem integral_unique (a b : PowerSeries F)
    (hd : PowerSeries.derivative (R := F) b = a) (hc : PowerSeries.constantCoeff b = 0) :
    b = integral a := by
  apply PowerSeries.derivative.ext
  · simpa using hd
  · simpa using hc

omit [CharZero F] in
@[simp] theorem integral_zero : integral (0 : PowerSeries F) = 0 := by
  ext r
  cases r <;> simp [integral]

omit [CharZero F] in
@[simp] theorem integral_add (a b : PowerSeries F) :
    integral (a+b) = integral a + integral b := by
  ext r
  cases r with
  | zero => simp
  | succ r => simp [add_div]

omit [CharZero F] in
@[simp] theorem integral_smul (c : F) (a : PowerSeries F) :
    integral (c • a) = c • integral a := by
  ext r
  cases r with
  | zero => simp
  | succ r => simp [smul_eq_mul, mul_div_assoc]

def kernel (i : ℕ) : PowerSeries F :=
  PowerSeries.mk fun r => (-1 : F)^r / (i : F)^(r+1)

omit [CharZero F] in
@[simp] theorem coeff_kernel (i r : ℕ) :
    PowerSeries.coeff r (kernel (F := F) i) = (-1 : F)^r / (i : F)^(r+1) := by
  simp [kernel]

def J (i : ℕ) (a : PowerSeries F) : PowerSeries F := integral (a * kernel i)

@[simp] theorem derivative_J (i : ℕ) (a : PowerSeries F) :
    PowerSeries.derivative (R := F) (J i a) = a * kernel i := by simp [J]

omit [CharZero F] in
@[simp] theorem constantCoeff_J (i : ℕ) (a : PowerSeries F) :
    PowerSeries.constantCoeff (J i a) = 0 := by simp [J]

omit [CharZero F] in
@[simp] theorem J_zero (i : ℕ) : J i (0 : PowerSeries F) = 0 := by simp [J]

omit [CharZero F] in
@[simp] theorem J_add (i : ℕ) (a b : PowerSeries F) :
    J i (a+b) = J i a + J i b := by simp [J, add_mul]

omit [CharZero F] in
@[simp] theorem J_smul (i : ℕ) (c : F) (a : PowerSeries F) :
    J i (c • a) = c • J i a := by simp [J]

def JLinear (i : ℕ) : PowerSeries F →ₗ[F] PowerSeries F where
  toFun := J i
  map_add' := J_add i
  map_smul' := J_smul i

omit [CharZero F] in
@[simp] theorem J_sum {ι : Type*} (i : ℕ) (s : Finset ι) (a : ι → PowerSeries F) :
    J i (∑ j ∈ s, a j) = ∑ j ∈ s, J i (a j) :=
  map_sum (JLinear i) a s

omit [CharZero F] in
theorem coeff_J (i r : ℕ) (a : PowerSeries F) :
    PowerSeries.coeff r (J i a) =
      ∑ q ∈ Finset.range r,
        ((-1 : F)^(r-q-1) / ((r : F) * (i : F)^(r-q))) * PowerSeries.coeff q a := by
  cases r with
  | zero => simp [J]
  | succ r =>
    rw [J, coeff_integral_succ, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, div_eq_mul_inv, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro q hq
    have hqr : q ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hsub' : r+1-q = r-q+1 := by omega
    simp only [coeff_kernel, hsub', Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

omit [CharZero F] in
theorem coeff_J_eq_zero (i r : ℕ) (a : PowerSeries F)
    (h : ∀ q < r, PowerSeries.coeff q a = 0) :
    PowerSeries.coeff r (J i a) = 0 := by
  rw [coeff_J]
  apply Finset.sum_eq_zero
  intro q hq
  rw [h q (Finset.mem_range.mp hq), mul_zero]

theorem kernel_mul_linear (i : ℕ) (hi : i ≠ 0) :
    kernel (F := F) i * (PowerSeries.X + PowerSeries.C (i : F)) = 1 := by
  have hiF : (i : F) ≠ 0 := Nat.cast_ne_zero.mpr hi
  ext r
  cases r with
  | zero => simp [mul_add, kernel, hiF]
  | succ r =>
    rw [mul_add, map_add, PowerSeries.coeff_mul_C]
    have hx : PowerSeries.coeff (r+1) (kernel (F := F) i * PowerSeries.X) =
        PowerSeries.coeff r (kernel (F := F) i) := by
      simp
    rw [hx]
    simp only [coeff_kernel, PowerSeries.coeff_one, Nat.succ_ne_zero, ite_false,
      pow_succ]
    field_simp
    ring

def wordSeries {n : ℕ} : List (Fin n) → PowerSeries F
  | [] => 1
  | i :: w => J (i.val + 1) (wordSeries w)

omit [CharZero F] in
@[simp] theorem wordSeries_nil {n : ℕ} : wordSeries (F := F) (n := n) [] = 1 := rfl
omit [CharZero F] in
@[simp] theorem wordSeries_cons {n : ℕ} (i : Fin n) (w : List (Fin n)) :
    wordSeries (F := F) (i :: w) = J (i.val + 1) (wordSeries w) := rfl

@[simp] theorem derivative_wordSeries_cons {n : ℕ} (i : Fin n) (w : List (Fin n)) :
    PowerSeries.derivative (R := F) (wordSeries (i :: w)) = wordSeries w * kernel (i.val + 1) := by simp

omit [CharZero F] in
@[simp] theorem constantCoeff_wordSeries_cons {n : ℕ} (i : Fin n) (w : List (Fin n)) :
    PowerSeries.constantCoeff (wordSeries (F := F) (i :: w)) = 0 := by simp

omit [CharZero F] in
theorem coeff_wordSeries_below {n : ℕ} (w : List (Fin n)) (r : ℕ) (hr : r < w.length) :
    PowerSeries.coeff r (wordSeries (F := F) w) = 0 := by
  induction w generalizing r with
  | nil => simp at hr
  | cons i w ih =>
    rw [wordSeries_cons]
    apply coeff_J_eq_zero
    intro q hq
    apply ih q
    simp only [List.length_cons] at hr
    omega

omit [CharZero F] in
theorem length_le_order_wordSeries {n : ℕ} (w : List (Fin n)) :
    (w.length : ℕ∞) ≤ (wordSeries (F := F) w).order :=
  PowerSeries.nat_le_order _ _ (coeff_wordSeries_below w)

section Map
variable {K : Type*} [Field K] [CharZero K]

omit [CharZero F] [CharZero K] in
theorem map_integral (f : F →+* K) (a : PowerSeries F) :
    PowerSeries.map f (integral a) = integral (PowerSeries.map f a) := by
  ext r
  cases r with
  | zero => simp
  | succ r => simp [map_div₀]

omit [CharZero F] [CharZero K] in
theorem map_kernel (f : F →+* K) (i : ℕ) :
    PowerSeries.map f (kernel (F := F) i) = kernel (F := K) i := by
  ext r
  simp [map_div₀]

omit [CharZero F] [CharZero K] in
theorem map_J (f : F →+* K) (i : ℕ) (a : PowerSeries F) :
    PowerSeries.map f (J i a) = J i (PowerSeries.map f a) := by
  simp [J, map_integral, map_kernel]

omit [CharZero F] [CharZero K] in
theorem map_wordSeries (f : F →+* K) {n : ℕ} (w : List (Fin n)) :
    PowerSeries.map f (wordSeries (F := F) w) = wordSeries (F := K) w := by
  induction w with
  | nil => simp
  | cons i w ih => simp [map_J, ih]

end Map

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/System.lean
namespace OAI

noncomputable section
namespace NCHitting
namespace AcyclicRepresentation

open Matrix
variable {F : Type*} {n : ℕ} [Field F] [CharZero F]

omit [CharZero F] in
theorem J_sum {I : Type*} (i : ℕ) (s : Finset I) (f : I → PowerSeries F) :
    J i (∑ a ∈ s, f a) = ∑ a ∈ s, J i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [ha, J_add, ih]

omit [CharZero F] in
theorem J_C_mul (i : ℕ) (c : F) (f : PowerSeries F) :
    J i (PowerSeries.C c * f) = PowerSeries.C c * J i f := by
  simpa only [PowerSeries.smul_eq_C_mul] using J_smul i c f

def systemLevel (R : AcyclicRepresentation F n) :
    ℕ → Matrix R.State R.State (PowerSeries F)
  | 0 => 1
  | k + 1 => fun a b => ∑ i : Fin n, ∑ c : R.State,
      PowerSeries.C (R.B i a c) * J (i.val + 1) (systemLevel R k c b)

def systemMatrix (R : AcyclicRepresentation F n) :
    Matrix R.State R.State (PowerSeries F) :=
  fun a b => ∑ i : Fin n, PowerSeries.C (R.B i a b) * kernel (i.val + 1)

def fundamentalMatrix (R : AcyclicRepresentation F n) :
    Matrix R.State R.State (PowerSeries F) :=
  fun a b => ∑ k ∈ Finset.range (Fintype.card R.State), R.systemLevel k a b

def denominator (n : ℕ) : Polynomial F :=
  ∏ i : Fin n, (Polynomial.X + Polynomial.C ((i.val + 1 : ℕ) : F))

def cofactor (i : Fin n) : Polynomial F :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X + Polynomial.C ((j.val + 1 : ℕ) : F))

def systemNumerator (R : AcyclicRepresentation F n) :
    Matrix R.State R.State (Polynomial F) :=
  fun a b => ∑ i : Fin n, Polynomial.C (R.B i a b) * cofactor i

omit [CharZero F] in
theorem denominator_eq (i : Fin n) : denominator (F := F) n =
    (Polynomial.X + Polynomial.C ((i.val + 1 : ℕ) : F)) * cofactor i := by
  exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

omit [CharZero F] in
theorem denominator_degree : (denominator (F := F) n).natDegree ≤ n := by
  apply (Polynomial.natDegree_prod_le _ _).trans
  simp only [Polynomial.natDegree_X_add_C]
  simp

omit [CharZero F] in
theorem cofactor_degree (i : Fin n) : (cofactor (F := F) i).natDegree ≤ n - 1 := by
  apply (Polynomial.natDegree_prod_le _ _).trans
  simp only [Polynomial.natDegree_X_add_C]
  simp

omit [CharZero F] in
theorem systemNumerator_degree (R : AcyclicRepresentation F n) (a b : R.State) :
    (R.systemNumerator a b).natDegree ≤ n - 1 := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  exact (Polynomial.natDegree_C_mul_le _ _).trans (cofactor_degree i)

theorem denominator_eval_zero_ne : (denominator (F := F) n).eval 0 ≠ 0 := by
  simp only [denominator, Polynomial.eval_prod, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, zero_add]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i.val)

theorem denominator_mul_kernel (i : Fin n) :
    (denominator (F := F) n : PowerSeries F) * kernel (i.val + 1) =
      (cofactor (F := F) i : PowerSeries F) := by
  rw [denominator_eq i]
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_X, Polynomial.coe_C]
  calc
    (PowerSeries.X + PowerSeries.C ((i.val + 1 : ℕ) : F)) *
        (cofactor (F := F) i : PowerSeries F) * kernel (i.val + 1) =
        (cofactor (F := F) i : PowerSeries F) *
          (kernel (i.val + 1) * (PowerSeries.X + PowerSeries.C ((i.val + 1 : ℕ) : F))) := by ring
    _ = _ := by rw [kernel_mul_linear _ (Nat.succ_ne_zero _)]; simp

omit [CharZero F] in
theorem polynomial_coe_sum {I : Type*} [Fintype I] (p : I → Polynomial F) :
    ((∑ i, p i : Polynomial F) : PowerSeries F) = ∑ i, (p i : PowerSeries F) :=
  map_sum Polynomial.coeToPowerSeries.ringHom p Finset.univ

theorem denominator_mul_systemMatrix (R : AcyclicRepresentation F n) (a b : R.State) :
    (denominator (F := F) n : PowerSeries F) * R.systemMatrix a b =
      (R.systemNumerator a b : PowerSeries F) := by
  simp only [systemMatrix, systemNumerator, polynomial_coe_sum, Polynomial.coe_mul,
    Polynomial.coe_C, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_left_comm, denominator_mul_kernel]

omit [CharZero F] in
theorem systemLevel_wordSum (R : AcyclicRepresentation F n)
    (k : ℕ) (a b : R.State) :
    R.systemLevel k a b = ∑ w ∈ wordsOfLength n k,
      PowerSeries.C (wordMatrix R.B w a b) * wordSeries w := by
  induction k generalizing a b with
  | zero =>
    by_cases h : a = b <;>
      simp [systemLevel, wordsOfLength, wordMatrix, Matrix.one_apply, h]
  | succ k ih =>
    rw [sum_wordsOfLength_succ]
    simp only [systemLevel, ih, J_sum, J_C_mul, wordSeries_cons,
      wordMatrix, List.map_cons, List.prod_cons, Matrix.mul_apply,
      map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm

def contract (R : AcyclicRepresentation F n) :
    Matrix R.State R.State (PowerSeries F) →ₗ[PowerSeries F] PowerSeries F where
  toFun M := (fun a => PowerSeries.C (R.u a)) ⬝ᵥ
    (M *ᵥ (fun b => PowerSeries.C (R.v b)))
  map_add' M N := by simp [add_mulVec, dotProduct_add]
  map_smul' c M := by simp [smul_mulVec, dotProduct_smul]

omit [CharZero F] in
theorem contract_eq_sum (R : AcyclicRepresentation F n)
    (M : Matrix R.State R.State (PowerSeries F)) :
    R.contract M = ∑ b : R.State, PowerSeries.C (R.v b) *
      ∑ a : R.State, PowerSeries.C (R.u a) * M a b := by
  simp only [contract, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

omit [CharZero F] in
theorem contract_wordMatrix (R : AcyclicRepresentation F n) (w : Word n) :
    R.contract ((wordMatrix R.B w).map PowerSeries.C) = PowerSeries.C (R.value w) := by
  rw [R.value_eq_matrix]
  simp [contract, dotProduct, Matrix.mulVec, Matrix.map_apply, map_sum, map_mul]

omit [CharZero F] in
theorem systemLevel_eq_sum (R : AcyclicRepresentation F n) (k : ℕ) :
    R.systemLevel k = ∑ w ∈ wordsOfLength n k,
      wordSeries (F := F) w • (wordMatrix R.B w).map PowerSeries.C := by
  apply Matrix.ext
  intro a b
  simpa [Matrix.sum_apply, Matrix.map_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using
    R.systemLevel_wordSum k a b

omit [CharZero F] in
theorem fundamentalMatrix_eq_sum (R : AcyclicRepresentation F n) :
    R.fundamentalMatrix =
      ∑ k ∈ Finset.range (Fintype.card R.State), R.systemLevel k := by
  apply Matrix.ext
  intro a b
  simp [fundamentalMatrix, Matrix.sum_apply]

omit [CharZero F] in
theorem contract_fundamentalMatrix (R : AcyclicRepresentation F n) :
    R.contract R.fundamentalMatrix =
      ∑ k ∈ Finset.range (Fintype.card R.State), ∑ w ∈ wordsOfLength n k,
        PowerSeries.C (R.value w) * wordSeries w := by
  rw [fundamentalMatrix_eq_sum]
  simp [systemLevel_eq_sum, contract_wordMatrix, smul_eq_mul, mul_comm]

omit [CharZero F] in
theorem systemLevel_constant_zero (R : AcyclicRepresentation F n)
    (k : ℕ) (a b : R.State) :
    PowerSeries.constantCoeff (R.systemLevel (k + 1) a b) = 0 := by
  simp [systemLevel]

omit [CharZero F] in
theorem systemLevel_entry_zero (R : AcyclicRepresentation F n)
    (k : ℕ) (a b : R.State) (h : R.rank b < R.rank a + k) :
    R.systemLevel k a b = 0 := by
  induction k generalizing a with
  | zero =>
    have hne : a ≠ b := by intro he; subst b; simp at h
    simp [systemLevel, hne]
  | succ k ih =>
    simp only [systemLevel]
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : R.rank c ≤ R.rank a
    · simp [R.upper i a c hc]
    · have hbc : R.rank b < R.rank c + k := by omega
      rw [ih c hbc]
      simp

omit [CharZero F] in
theorem systemLevel_eq_zero (R : AcyclicRepresentation F n)
    (k : ℕ) (h : Fintype.card R.State ≤ k) : R.systemLevel k = 0 := by
  apply Matrix.ext
  intro a b
  apply R.systemLevel_entry_zero k a b
  have hb := R.rank_lt b
  omega

theorem derivative_systemLevel (R : AcyclicRepresentation F n)
    (k : ℕ) (a b : R.State) :
    PowerSeries.derivative (R := F) (R.systemLevel (k + 1) a b) =
      (R.systemMatrix * R.systemLevel k) a b := by
  simp only [systemLevel, map_sum, Derivation.leibniz, smul_eq_mul, derivative_J,
    PowerSeries.derivative_C, systemMatrix, Matrix.mul_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro i _
  ring

omit [CharZero F] in
theorem fundamentalMatrix_constant (R : AcyclicRepresentation F n)
    (hm : 0 < Fintype.card R.State) :
    R.fundamentalMatrix.map PowerSeries.constantCoeff = 1 := by
  apply Matrix.ext
  intro a b
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  simp only [Matrix.map_apply, fundamentalMatrix, hk,
    Finset.sum_range_succ']
  simp [systemLevel, Matrix.one_apply]

omit [CharZero F] in
theorem fundamentalMatrix_isUnit (R : AcyclicRepresentation F n)
    (hm : 0 < Fintype.card R.State) : IsUnit R.fundamentalMatrix := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply (PowerSeries.isUnit_iff_constantCoeff).mpr
  have hc : PowerSeries.constantCoeff R.fundamentalMatrix.det = 1 := by
    rw [RingHom.map_det]
    change (R.fundamentalMatrix.map PowerSeries.constantCoeff).det = 1
    rw [R.fundamentalMatrix_constant hm, Matrix.det_one]
  rw [hc]
  exact isUnit_one

theorem fundamentalMatrix_derivative (R : AcyclicRepresentation F n) :
    R.fundamentalMatrix.map (PowerSeries.derivative (R := F)) =
      R.systemMatrix * R.fundamentalMatrix := by
  apply Matrix.ext
  intro a b
  let D : ℕ → PowerSeries F := fun k => PowerSeries.derivative (R := F) (R.systemLevel k a b)
  have hD0 : D 0 = 0 := by
    by_cases h : a = b <;> simp [D, systemLevel, h]
  have hDm : D (Fintype.card R.State) = 0 := by
    simp [D, R.systemLevel_eq_zero _ (le_refl _)]
  have hshift : (∑ k ∈ Finset.range (Fintype.card R.State), D k) =
      ∑ k ∈ Finset.range (Fintype.card R.State), D (k + 1) := by
    have hleft := Finset.sum_range_succ D (Fintype.card R.State)
    have hright := Finset.sum_range_succ' D (Fintype.card R.State)
    simpa [hD0, hDm] using hleft.symm.trans hright
  simp only [Matrix.map_apply, fundamentalMatrix, map_sum]
  change (∑ k ∈ Finset.range (Fintype.card R.State), D k) = _
  rw [hshift]
  simp only [D, derivative_systemLevel, Matrix.mul_apply, fundamentalMatrix,
    Finset.mul_sum]
  exact Finset.sum_comm

theorem fundamentalMatrix_polynomial_system (R : AcyclicRepresentation F n)
    (a b : R.State) :
    (denominator (F := F) n : PowerSeries F) *
        PowerSeries.derivative (R := F) (R.fundamentalMatrix a b) =
      ∑ c : R.State, (R.systemNumerator a c : PowerSeries F) *
        R.fundamentalMatrix c b := by
  have hder := congrFun (congrFun R.fundamentalMatrix_derivative a) b
  change PowerSeries.derivative (R := F) (R.fundamentalMatrix a b) =
    ∑ c : R.State, R.systemMatrix a c * R.fundamentalMatrix c b at hder
  rw [hder, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c _
  rw [← mul_assoc, denominator_mul_systemMatrix]

end AcyclicRepresentation

theorem Formula.system_output {F : Type*} {n : ℕ} [Field F] [CharZero F]
    (f : Formula F n) :
    f.representation.contract f.representation.fundamentalMatrix =
      ∑ k ∈ Finset.range (Fintype.card f.representation.State),
        ∑ w ∈ wordsOfLength n k, PowerSeries.C (f.coeff w) * wordSeries w := by
  simp only [AcyclicRepresentation.contract_fundamentalMatrix, Formula.representation_correct]

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/Evaluation.lean
namespace OAI

namespace NCHitting

local instance {n : ℕ} : DecidableEq (FreeMonoid (Fin n)) :=
  inferInstanceAs (DecidableEq (List (Fin n)))

private def wordCuts {n : ℕ} (w : Word n) :
    Finset (FreeMonoid (Fin n) × FreeMonoid (Fin n)) :=
  (Finset.range (w.length + 1)).image fun k =>
    (FreeMonoid.ofList (w.take k), FreeMonoid.ofList (w.drop k))

private theorem mem_wordCuts {n : ℕ} (w : Word n)
    (p : FreeMonoid (Fin n) × FreeMonoid (Fin n)) :
    p ∈ wordCuts w ↔ p.1 * p.2 = FreeMonoid.ofList w := by
  unfold wordCuts
  constructor
  · rintro h
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp h
    change w.take k ++ w.drop k = w
    exact List.take_append_drop k w
  · intro h
    apply Finset.mem_image.mpr
    have hp : p.1.toList ++ p.2.toList = w := h
    refine ⟨p.1.toList.length, Finset.mem_range.mpr ?_, ?_⟩
    · rw [← hp, List.length_append]
      omega
    · apply Prod.ext <;> apply FreeMonoid.toList.injective
      · simp [← hp]
      · simp [← hp]

private theorem cuts_injective {n : ℕ} (w : Word n) :
    Set.InjOn (fun k => (FreeMonoid.ofList (w.take k), FreeMonoid.ofList (w.drop k)))
      (Finset.range (w.length + 1)) := by
  intro k hk l hl h
  have he := congrArg (fun p : FreeMonoid (Fin n) × FreeMonoid (Fin n) =>
    p.1.toList.length) h
  simp only [FreeMonoid.toList_ofList, List.length_take] at he
  have hk' : k ≤ w.length := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hl' : l ≤ w.length := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hl)
  simpa [Nat.min_eq_left hk', Nat.min_eq_left hl'] using he

theorem monoidAlgebra_coeff_mul {F : Type*} {n : ℕ} [Semiring F]
    (f g : MonoidAlgebra F (FreeMonoid (Fin n))) (w : Word n) :
    (f * g).coeff (FreeMonoid.ofList w) =
      convolution (fun v => f.coeff (FreeMonoid.ofList v))
        (fun v => g.coeff (FreeMonoid.ofList v)) w := by
  rw [MonoidAlgebra.coeff_mul_antidiag f g _ (wordCuts w) (fun {_} => mem_wordCuts w _),
    convolution_eq_sum]
  exact Finset.sum_image (cuts_injective w)

theorem sum_eq_sum_wordsOfLength {F M : Type*} {n d : ℕ}
    [Zero F] [AddCommMonoid M] (p : Word n →₀ F)
    (hcut : ∀ w, d ≤ w.length → p w = 0)
    (h : Word n → F → M) (hzero : ∀ w, h w 0 = 0) :
    p.sum h = ∑ k ∈ Finset.range d, ∑ w ∈ wordsOfLength n k, h w (p w) := by
  classical
  let S := (Finset.range d).biUnion (wordsOfLength n)
  have hsupport : p.support ⊆ S := by
    intro w hw
    have hne : p w ≠ 0 := Finsupp.mem_support_iff.mp hw
    have hlen : w.length < d := by
      by_contra hn
      exact hne (hcut w (by omega))
    exact Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr hlen,
      (mem_wordsOfLength w).mpr rfl⟩
  rw [Finsupp.sum_of_support_subset p hsupport h (fun w _ => hzero w)]
  apply Finset.sum_biUnion
  intro k hk l hl hkl
  apply Finset.disjoint_left.mpr
  intro w hwk hwl
  exact hkl (((mem_wordsOfLength w).mp hwk).symm.trans ((mem_wordsOfLength w).mp hwl))

namespace Formula

noncomputable def monoidPolynomial {F : Type*} {n : ℕ} [Semiring F] :
    Formula F n → MonoidAlgebra F (FreeMonoid (Fin n))
  | scalar a => MonoidAlgebra.single 1 a
  | var i => MonoidAlgebra.single (FreeMonoid.of i) 1
  | add f g => monoidPolynomial f + monoidPolynomial g
  | mul f g => monoidPolynomial f * monoidPolynomial g

@[simp] theorem monoidPolynomial_coeff {F : Type*} {n : ℕ} [Semiring F]
    (f : Formula F n) (w : Word n) :
    f.monoidPolynomial.coeff (FreeMonoid.ofList w) = f.coeff w := by
  classical
  induction f generalizing w with
  | scalar a =>
    simp only [monoidPolynomial, coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    change (if ([] : Word n) = w then a else 0) = (if w = [] then a else 0)
    simp [eq_comm]
  | var i =>
    simp only [monoidPolynomial, coeff, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    change (if [i] = w then 1 else 0) = (if w = [i] then 1 else (0 : F))
    simp [eq_comm]
  | add f g ihf ihg => simp [monoidPolynomial, coeff, ihf, ihg]
  | mul f g ihf ihg =>
    rw [monoidPolynomial, monoidAlgebra_coeff_mul]
    simp only [ihf, ihg, coeff]

theorem eval_eq_lift {F A : Type*} {n : ℕ} [CommSemiring F] [Semiring A]
    [Algebra F A] (f : Formula F n) (T : Fin n → A) :
    f.eval (algebraMap F A) T =
      MonoidAlgebra.lift F A (FreeMonoid (Fin n)) (FreeMonoid.lift T) f.monoidPolynomial := by
  induction f with
  | scalar a => simp [eval, monoidPolynomial, Algebra.smul_def]
  | var i => simp [eval, monoidPolynomial]
  | add f g ihf ihg => simp [eval, monoidPolynomial, ihf, ihg]
  | mul f g ihf ihg => simp [eval, monoidPolynomial, ihf, ihg]

theorem eval_eq_sum {F A : Type*} {n : ℕ} [CommSemiring F] [Semiring A]
    [Algebra F A] (f : Formula F n) (T : Fin n → A) :
    f.eval (algebraMap F A) T =
      f.polynomial.sum (fun w a => algebraMap F A a * (w.map T).prod) := by
  rw [eval_eq_lift, MonoidAlgebra.lift_apply']
  have hcoeff : f.monoidPolynomial.coeff = f.polynomial := by
    ext w
    exact monoidPolynomial_coeff f w
  rw [hcoeff]
  apply Finset.sum_congr rfl
  intro w hw
  change algebraMap F A (f.coeff w) * FreeMonoid.lift T w =
    algebraMap F A (f.coeff w) * (w.toList.map T).prod
  rw [FreeMonoid.lift_apply]

theorem eval_eq_sum_of_cutoff {F A : Type*} {n d : ℕ}
    [CommSemiring F] [Semiring A] [Algebra F A]
    (f : Formula F n) (T : Fin n → A)
    (hcut : ∀ w, d ≤ w.length → f.coeff w = 0) :
    f.eval (algebraMap F A) T =
      ∑ k ∈ Finset.range d, ∑ w ∈ wordsOfLength n k,
        algebraMap F A (f.coeff w) * (w.map T).prod := by
  rw [eval_eq_sum]
  exact sum_eq_sum_wordsOfLength f.polynomial hcut _ (by intro w; simp)

theorem eval_eq_sum_wordsOfLength {F A : Type*} {n s : ℕ}
    [CommSemiring F] [Semiring A] [Algebra F A]
    (f : Formula F n) (T : Fin n → A) (hs : f.size ≤ s) :
    f.eval (algebraMap F A) T =
      ∑ k ∈ Finset.range (s + 1), ∑ w ∈ wordsOfLength n k,
        algebraMap F A (f.coeff w) * (w.map T).prod := by
  classical
  rw [eval_eq_sum]
  let S := (Finset.range (s + 1)).biUnion (wordsOfLength n)
  have hsupport : f.polynomial.support ⊆ S := by
    intro w hw
    have hne : f.coeff w ≠ 0 := Finsupp.mem_support_iff.mp hw
    have hlen : w.length ≤ s := by
      by_contra h
      exact hne (f.coeff_eq_zero_of_length_gt w (by omega))
    exact Finset.mem_biUnion.mpr ⟨w.length, Finset.mem_range.mpr (by omega),
      (mem_wordsOfLength w).mpr rfl⟩
  rw [Finsupp.sum_of_support_subset f.polynomial hsupport _ (by intros; simp)]
  change (∑ w ∈ S, algebraMap F A (f.coeff w) * (w.map T).prod) = _
  apply Finset.sum_biUnion
  intro k hk l hl hkl
  apply Finset.disjoint_left.mpr
  intro w hwk hwl
  exact hkl (((mem_wordsOfLength w).mp hwk).symm.trans ((mem_wordsOfLength w).mp hwl))

end Formula
end NCHitting

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/FormulaSeries.lean
namespace OAI

noncomputable section
namespace NCHitting
namespace Formula

variable {F : Type*} {n : ℕ} [Field F]

def series (f : Formula F n) : PowerSeries F :=
  f.polynomial.sum (fun w a => PowerSeries.C a * wordSeries w)

theorem series_eq_smul_sum (f : Formula F n) :
    f.series = f.polynomial.sum (fun w a => a • wordSeries w) := by
  simp only [series, PowerSeries.smul_eq_C_mul]

theorem series_eq_sum_of_cutoff (f : Formula F n) (d : ℕ)
    (hcut : ∀ w, d ≤ w.length → f.coeff w = 0) :
    f.series = ∑ k ∈ Finset.range d, ∑ w ∈ wordsOfLength n k,
      PowerSeries.C (f.coeff w) * wordSeries w := by
  exact sum_eq_sum_wordsOfLength f.polynomial hcut _ (by intro w; simp)

theorem series_eq_sum_wordsOfLength (f : Formula F n) {s : ℕ} (hs : f.size ≤ s) :
    f.series = ∑ k ∈ Finset.range (s + 1), ∑ w ∈ wordsOfLength n k,
      PowerSeries.C (f.coeff w) * wordSeries w := by
  apply f.series_eq_sum_of_cutoff
  intro w hw
  exact f.coeff_eq_zero_of_length_gt w (by omega)

end Formula
end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/SystemOutput.lean
namespace OAI

namespace NCHitting

theorem Formula.system_output_eq_series {F : Type*} {n : ℕ}
    [Field F] [CharZero F] (f : Formula F n) :
    f.representation.contract f.representation.fundamentalMatrix = f.series := by
  rw [f.system_output, f.series_eq_sum_of_cutoff
    (Fintype.card f.representation.State) f.coeff_zero_of_representation_dimension_le]

end NCHitting

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/Independence.lean
namespace OAI

noncomputable section
open Polynomial
namespace NCHitting

variable {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
theorem wronskian_mul_common (g p q : F[X]) :
    Polynomial.wronskian (g*p) (g*q) = g^2 * Polynomial.wronskian p q := by
  simp only [Polynomial.wronskian, Polynomial.derivative_mul]
  ring

theorem eq_smul_of_wronskian_eq_zero (p q : F[X]) (hp : p ≠ 0)
    (hw : Polynomial.wronskian p q = 0) : ∃ c : F, q = c • p := by
  classical
  let : GCDMonoid F[X] := IsBezout.toGCDDomain _
  obtain ⟨a, b, ha, hb, hab⟩ := extract_gcd p q
  let g := gcd p q
  change p = g * a at ha
  change q = g * b at hb
  have hg : g ≠ 0 := by
    intro h
    apply hp
    simpa [h] using ha
  have ha0 : a ≠ 0 := by
    intro h
    apply hp
    simpa [h] using ha
  have hwab : Polynomial.wronskian a b = 0 := by
    have hfactor : Polynomial.wronskian p q = g^2 * Polynomial.wronskian a b :=
      (congrArg₂ Polynomial.wronskian ha hb).trans (wronskian_mul_common g a b)
    rw [hfactor] at hw
    exact (mul_eq_zero.mp hw).resolve_left (pow_ne_zero _ hg)
  have hcop : IsCoprime a b := (gcd_isUnit_iff a b).mp hab
  obtain ⟨had, hbd⟩ := hcop.wronskian_eq_zero_iff.mp hwab
  have hac : a = C (a.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero had
  have hbc : b = C (b.coeff 0) := Polynomial.eq_C_of_derivative_eq_zero hbd
  have hac0 : a.coeff 0 ≠ 0 := by
    intro h
    apply ha0
    simpa [h] using hac
  refine ⟨b.coeff 0 / a.coeff 0, ?_⟩
  rw [Polynomial.smul_eq_C_mul]
  calc
    q = g * C (b.coeff 0) := hb.trans (congrArg (g * ·) hbc)
    _ = C (b.coeff 0 / a.coeff 0) * (g * C (a.coeff 0)) := by
      rw [mul_left_comm, ← C_mul, div_mul_cancel₀ _ hac0]
    _ = C (b.coeff 0 / a.coeff 0) * p :=
      congrArg (C (b.coeff 0 / a.coeff 0) * ·) (ha.trans (congrArg (g * ·) hac)).symm

section FormalResidue
open PowerSeries

theorem coeff_X_mul_derivative (v : PowerSeries F) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * PowerSeries.derivative (R := F) v) =
      (k : F) * PowerSeries.coeff k v := by
  cases k with
  | zero => simp
  | succ k =>
    have hs := PowerSeries.coeff_X_pow_mul (PowerSeries.derivative (R := F) v) 1 k
    simp only [pow_one] at hs
    rw [hs, PowerSeries.coeff_derivative]
    simp only [Nat.cast_add, Nat.cast_one]
    ring

theorem X_mul_derivative_X_pow (k : ℕ) :
    PowerSeries.X * PowerSeries.derivative (R := F) ((PowerSeries.X : PowerSeries F)^k) =
      PowerSeries.C (k : F) * PowerSeries.X^k := by
  ext r
  rw [coeff_X_mul_derivative, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  split_ifs with hr
  · subst r; rfl
  · simp

private theorem formal_wronskian_factor (A v Q S : PowerSeries F) (k : ℕ) :
    (PowerSeries.X * Q) *
        ((PowerSeries.X^k * A) * PowerSeries.derivative (R := F) (A*v) -
          PowerSeries.derivative (R := F) (PowerSeries.X^k * A) * (A*v)) +
        (PowerSeries.X^k * A)^2 * S =
      PowerSeries.X^k * A^2 *
        (Q * (PowerSeries.X * PowerSeries.derivative (R := F) v - PowerSeries.C (k : F) * v) +
          PowerSeries.X^k * S) := by
  simp only [Derivation.leibniz, smul_eq_mul]
  calc
    _ = PowerSeries.X^k * A^2 * (Q * (PowerSeries.X * PowerSeries.derivative (R := F) v) +
          PowerSeries.X^k * S) -
        (PowerSeries.X * PowerSeries.derivative (R := F) (PowerSeries.X^k)) * A^2 * Q * v := by
          ring
    _ = _ := by rw [X_mul_derivative_X_pow]; ring

theorem formal_residue_obstruction (p0 p Q S : PowerSeries F)
    (hp0 : p0 ≠ 0) (hQ : PowerSeries.constantCoeff Q ≠ 0)
    (h : (PowerSeries.X * Q) *
        (p0 * PowerSeries.derivative (R := F) p - PowerSeries.derivative (R := F) p0 * p) +
        p0^2 * S = 0) : PowerSeries.constantCoeff S = 0 := by
  let k := p0.order.toNat
  let A := p0.divXPowOrder
  let v := A⁻¹ * p
  have hA : PowerSeries.constantCoeff A ≠ 0 := by
    exact mt PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp hp0
  have hA0 : A ≠ 0 := by
    intro he
    exact hA (by simp [he])
  have hpa : PowerSeries.X^k * A = p0 := PowerSeries.X_pow_order_mul_divXPowOrder
  have hav : A*v = p := by
    dsimp [v]
    rw [← mul_assoc, MvPowerSeries.mul_inv_cancel A hA, one_mul]
  have hf : PowerSeries.X^k * A^2 *
      (Q * (PowerSeries.X * PowerSeries.derivative (R := F) v - PowerSeries.C (k : F) * v) +
        PowerSeries.X^k * S) = 0 := by
    rw [← formal_wronskian_factor]
    simpa only [hpa, hav] using h
  have hn : PowerSeries.X^k * A^2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ PowerSeries.X_ne_zero) (pow_ne_zero _ hA0)
  have he := (mul_eq_zero.mp hf).resolve_left hn
  have he' :
      (PowerSeries.X * PowerSeries.derivative (R := F) v - PowerSeries.C (k : F) * v) +
        PowerSeries.X^k * (Q⁻¹*S) = 0 := by
    calc
      _ = Q⁻¹ *
          (Q * (PowerSeries.X * PowerSeries.derivative (R := F) v - PowerSeries.C (k : F) * v) +
            PowerSeries.X^k * S) := by
        simp only [mul_add, ← mul_assoc, MvPowerSeries.inv_mul_cancel Q hQ, one_mul]
        ring
      _ = 0 := by rw [he, mul_zero]
  have hk := congrArg (PowerSeries.coeff k) he'
  have heuler : PowerSeries.coeff k
      (PowerSeries.X * PowerSeries.derivative (R := F) v - PowerSeries.C (k : F) * v) = 0 := by
    rw [map_sub, coeff_X_mul_derivative, PowerSeries.coeff_C_mul, sub_self]
  have hshift : PowerSeries.coeff k (PowerSeries.X^k * (Q⁻¹*S)) =
      PowerSeries.constantCoeff (Q⁻¹*S) := by
    simpa only [zero_add, PowerSeries.coeff_zero_eq_constantCoeff] using
      PowerSeries.coeff_X_pow_mul (Q⁻¹*S) k 0
  rw [map_add, heuler, zero_add, hshift, map_zero] at hk
  rw [map_mul] at hk
  change (MvPowerSeries.constantCoeff Q⁻¹) * PowerSeries.constantCoeff S = 0 at hk
  rw [MvPowerSeries.constantCoeff_inv] at hk
  exact (mul_eq_zero.mp hk).resolve_left (inv_ne_zero hQ)

theorem polynomial_residue_obstruction (a : F) (p0 p Q S : F[X])
    (hp0 : p0 ≠ 0) (hQ : Q.eval a ≠ 0)
    (h : ((Polynomial.X - Polynomial.C a) * Q) *
        (p0 * p.derivative - p0.derivative * p) + p0^2 * S = 0) : S.eval a = 0 := by
  let shift := Polynomial.X + Polynomial.C a
  have hzero : (p0.comp shift : PowerSeries F) ≠ 0 := by
    simpa [shift, Polynomial.comp_X_add_C_eq_zero_iff] using hp0
  have hQzero : PowerSeries.constantCoeff (Q.comp shift : PowerSeries F) ≠ 0 := by
    simpa [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
      shift, Polynomial.eval_comp] using hQ
  have heq : (PowerSeries.X * (Q.comp shift : PowerSeries F)) *
      ((p0.comp shift : PowerSeries F) * PowerSeries.derivative (R := F) (p.comp shift : PowerSeries F) -
        PowerSeries.derivative (R := F) (p0.comp shift : PowerSeries F) * (p.comp shift : PowerSeries F)) +
      (p0.comp shift : PowerSeries F)^2 * (S.comp shift : PowerSeries F) = 0 := by
    have hh := congrArg (fun r : F[X] => (r.comp shift : PowerSeries F)) h
    simpa [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.pow_comp,
      PowerSeries.derivative_coe, Polynomial.derivative_comp, shift] using hh
  have hs := formal_residue_obstruction _ _ _ _ hzero hQzero heq
  simpa [Polynomial.constantCoeff_coe, Polynomial.coeff_zero_eq_eval_zero,
    shift, Polynomial.eval_comp] using hs

end FormalResidue

section DistinctPoles
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def poleProduct (a : ι → F) : F[X] := ∏ i, (Polynomial.X - Polynomial.C (a i))

def puncturedPoleProduct (a : ι → F) (i : ι) : F[X] :=
  ∏ j ∈ Finset.univ.erase i, (Polynomial.X - Polynomial.C (a j))

omit [CharZero F] in
theorem poleProduct_eq (a : ι → F) (i : ι) :
    poleProduct a = (Polynomial.X - Polynomial.C (a i)) * puncturedPoleProduct a i := by
  exact (Finset.mul_prod_erase Finset.univ (fun j => Polynomial.X - Polynomial.C (a j))
    (Finset.mem_univ i)).symm

omit [CharZero F] in
theorem eval_puncturedPoleProduct_self_ne_zero (a : ι → F) (ha : Function.Injective a) (i : ι) :
    (puncturedPoleProduct a i).eval (a i) ≠ 0 := by
  simp only [puncturedPoleProduct, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj
  apply sub_ne_zero.mpr
  intro he
  have hji := (Finset.mem_erase.mp hj).1
  exact hji (ha he).symm

omit [CharZero F] in
theorem eval_puncturedPoleProduct_other (a : ι → F) (i j : ι) (hij : i ≠ j) :
    (puncturedPoleProduct a j).eval (a i) = 0 := by
  simp only [puncturedPoleProduct, Polynomial.eval_prod, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  apply Finset.prod_eq_zero (i := i)
  · simp [hij]
  · simp

theorem no_polynomial_log_primitive (a : ι → F) (ha : Function.Injective a)
    (p0 p : F[X]) (hp0 : p0 ≠ 0) (c : ι → F)
    (h : poleProduct a * (p0 * p.derivative - p0.derivative * p) +
      p0^2 * (∑ i, Polynomial.C (c i) * puncturedPoleProduct a i) = 0) :
    ∀ i, c i = 0 := by
  intro i
  have hr := polynomial_residue_obstruction (a i) p0 p (puncturedPoleProduct a i)
    (∑ j, Polynomial.C (c j) * puncturedPoleProduct a j) hp0
    (eval_puncturedPoleProduct_self_ne_zero a ha i) (by simpa [poleProduct_eq a i] using h)
  have heval : (∑ j, Polynomial.C (c j) * puncturedPoleProduct a j).eval (a i) =
      c i * (puncturedPoleProduct a i).eval (a i) := by
    rw [Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    apply Finset.sum_eq_single i
    · intro j hj hji
      simp [eval_puncturedPoleProduct_other a i j (Ne.symm hji)]
    · simp
  rw [heval] at hr
  exact (mul_eq_zero.mp hr).resolve_right (eval_puncturedPoleProduct_self_ne_zero a ha i)

end DistinctPoles

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/WordIndependence.lean
namespace OAI

noncomputable section
open Polynomial PowerSeries
namespace NCHitting

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

abbrev PolyWords (F : Type*) [Field F] (n : ℕ) := List (Fin n) →₀ F[X]

def polynomialEncode : PolyWords F n →+ PowerSeries F :=
  Finsupp.liftAddHom fun w =>
    { toFun := fun p => (p : PowerSeries F) * wordSeries w
      map_zero' := by simp
      map_add' := by intro p q; simp [add_mul] }

omit [CharZero F] in
@[simp] theorem polynomialEncode_single (w : List (Fin n)) (p : F[X]) :
    polynomialEncode (Finsupp.single w p) = (p : PowerSeries F) * wordSeries w := by
  simp [polynomialEncode]

def stripLetter (i : Fin n) : PolyWords F n →+ PolyWords F n :=
  Finsupp.comapDomain.addMonoidHom (List.cons_injective (a := i))

omit [CharZero F] in
@[simp] theorem stripLetter_apply (i : Fin n) (c : PolyWords F n) (w : List (Fin n)) :
    stripLetter i c w = c (i :: w) := rfl

omit [CharZero F] in
@[simp] theorem stripLetter_single_nil (i : Fin n) (p : F[X]) :
    stripLetter i (Finsupp.single [] p) = 0 := by
  ext w
  simp [stripLetter_apply]

omit [CharZero F] in
@[simp] theorem stripLetter_single_cons (i j : Fin n) (w : List (Fin n)) (p : F[X]) :
    stripLetter i (Finsupp.single (j :: w) p) =
      if i = j then Finsupp.single w p else 0 := by
  classical
  by_cases h : i = j
  · subst j
    ext v
    simp [stripLetter_apply, Finsupp.single_apply]
  · ext v
    simp [stripLetter_apply, h]

def polynomialDifferential (q p0 : F[X]) : F[X] →+ F[X] where
  toFun p := q * (p0 * p.derivative - p0.derivative * p)
  map_zero' := by simp
  map_add' p r := by simp [Polynomial.derivative_add]; ring

def polynomialMul (q : F[X]) : F[X] →+ F[X] where
  toFun p := q * p
  map_zero' := mul_zero q
  map_add' := mul_add q

def polynomialTransform (q p0 : F[X]) (Q : Fin n → F[X]) : PolyWords F n →+ PolyWords F n :=
  Finsupp.mapRange.addMonoidHom (polynomialDifferential q p0) +
    ∑ i, (Finsupp.mapRange.addMonoidHom (polynomialMul (p0 * Q i))).comp (stripLetter i)

omit [CharZero F] in
@[simp] theorem polynomialTransform_apply (q p0 : F[X]) (Q : Fin n → F[X])
    (c : PolyWords F n) (w : List (Fin n)) :
    polynomialTransform q p0 Q c w =
      q * (p0 * (c w).derivative - p0.derivative * c w) +
        ∑ i, (p0 * Q i) * c (i :: w) := by
  classical
  simp [polynomialTransform, polynomialDifferential, polynomialMul]

omit [CharZero F] in
@[simp] theorem polynomialTransform_single_nil (q p0 : F[X]) (Q : Fin n → F[X])
    (p : F[X]) :
    polynomialTransform q p0 Q (Finsupp.single [] p) =
      Finsupp.single [] (q * (p0 * p.derivative - p0.derivative * p)) := by
  classical
  simp [polynomialTransform, polynomialDifferential, polynomialMul]

omit [CharZero F] in
@[simp] theorem polynomialTransform_single_cons (q p0 : F[X]) (Q : Fin n → F[X])
    (i : Fin n) (w : List (Fin n)) (p : F[X]) :
    polynomialTransform q p0 Q (Finsupp.single (i :: w) p) =
      Finsupp.single (i :: w) (q * (p0 * p.derivative - p0.derivative * p)) +
        Finsupp.single w ((p0 * Q i) * p) := by
  classical
  simp [polynomialTransform, polynomialDifferential, polynomialMul, apply_ite]

omit [CharZero F] in
theorem polynomialEncode_transform (q p0 : F[X]) (Q : Fin n → F[X])
    (hq : ∀ (i : Fin n) (w : List (Fin n)),
      (q : PowerSeries F) * PowerSeries.derivative (R := F) (wordSeries (i :: w)) =
        (Q i : PowerSeries F) * wordSeries w)
    (c : PolyWords F n) :
    polynomialEncode (polynomialTransform q p0 Q c) =
      (q : PowerSeries F) * ((p0 : PowerSeries F) *
        PowerSeries.derivative (R := F) (polynomialEncode c) -
          (p0.derivative : PowerSeries F) * polynomialEncode c) := by
  classical
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd =>
    simp only [map_add, hc, hd]
    ring
  | single w p =>
    cases w with
    | nil => simp [PowerSeries.derivative_coe]
    | cons i w =>
      rw [polynomialTransform_single_cons, map_add, polynomialEncode_single,
        polynomialEncode_single, polynomialEncode_single]
      simp only [Polynomial.coe_mul, Polynomial.coe_sub]
      symm
      calc
        _ = ((q : PowerSeries F) * ((p0 : PowerSeries F) *
              (p.derivative : PowerSeries F) - (p0.derivative : PowerSeries F) *
                (p : PowerSeries F))) *
              wordSeries (i :: w) +
            ((p0 : PowerSeries F) * (p : PowerSeries F)) *
              ((q : PowerSeries F) * PowerSeries.derivative (R := F) (wordSeries (i :: w))) := by
          rw [Derivation.leibniz, PowerSeries.derivative_coe]
          simp only [smul_eq_mul]
          ring
        _ = _ := by rw [hq]; ring

def naturalPoles (i : Fin n) : F := -((i.val + 1 : ℕ) : F)

theorem naturalPoles_injective : Function.Injective (naturalPoles (F := F) (n := n)) := by
  intro i j h
  apply Fin.ext
  have he : ((i.val + 1 : ℕ) : F) = ((j.val + 1 : ℕ) : F) := neg_injective h
  have hn := Nat.cast_injective he
  omega

omit [CharZero F] in
theorem natural_poleProduct_ne_zero : poleProduct (naturalPoles (F := F) (n := n)) ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  exact Polynomial.X_sub_C_ne_zero _

theorem natural_poleProduct_mul_kernel (i : Fin n) :
    (poleProduct (naturalPoles (F := F) (n := n)) : PowerSeries F) * kernel (i.val + 1) =
      (puncturedPoleProduct (naturalPoles (F := F)) i : PowerSeries F) := by
  rw [poleProduct_eq _ i]
  simp only [Polynomial.coe_mul, Polynomial.coe_add,
    Polynomial.coe_X, Polynomial.coe_C,
    naturalPoles, map_neg, sub_neg_eq_add]
  calc
    _ = (puncturedPoleProduct (naturalPoles (F := F)) i : PowerSeries F) *
          (kernel (i.val + 1) * (PowerSeries.X + PowerSeries.C (((i.val + 1 : ℕ) : F)))) := by ring
    _ = _ := by rw [kernel_mul_linear _ (Nat.succ_ne_zero _)]; simp

theorem natural_poleProduct_derivative (i : Fin n) (w : List (Fin n)) :
    (poleProduct (naturalPoles (F := F) (n := n)) : PowerSeries F) *
      PowerSeries.derivative (R := F) (wordSeries (i :: w)) =
        (puncturedPoleProduct (naturalPoles (F := F)) i : PowerSeries F) * wordSeries w := by
  rw [derivative_wordSeries_cons]
  rw [mul_left_comm, natural_poleProduct_mul_kernel, mul_comm]

def LengthBound (D : ℕ) (c : PolyWords F n) : Prop :=
  ∀ w, c w ≠ 0 → w.length ≤ D

def topSupport (D : ℕ) (c : PolyWords F n) : Finset (List (Fin n)) :=
  c.support.filter fun w => w.length = D

omit [CharZero F] in
@[simp] theorem mem_topSupport (D : ℕ) (c : PolyWords F n) (w : List (Fin n)) :
    w ∈ topSupport D c ↔ c w ≠ 0 ∧ w.length = D := by
  simp [topSupport]

omit [CharZero F] in
theorem transform_lengthBound (D : ℕ) (c : PolyWords F n) (hc : LengthBound D c)
    (q p0 : F[X]) (Q : Fin n → F[X]) : LengthBound D (polynomialTransform q p0 Q c) := by
  intro w hw
  by_contra hlen
  have hcw : c w = 0 := by
    by_contra hne
    exact hlen (hc w hne)
  have hchild : ∀ i, c (i :: w) = 0 := by
    intro i
    by_contra hne
    have hb := hc (i :: w) hne
    simp only [List.length_cons] at hb
    omega
  apply hw
  simp [hcw, hchild]

omit [CharZero F] in
theorem transform_top_coefficient (D : ℕ) (c : PolyWords F n) (hc : LengthBound D c)
    (q p0 : F[X]) (Q : Fin n → F[X]) (w : List (Fin n)) (hw : w.length = D) :
    polynomialTransform q p0 Q c w = q * (p0 * (c w).derivative - p0.derivative * c w) := by
  have hchild : ∀ i, c (i :: w) = 0 := by
    intro i
    by_contra hne
    have hb := hc (i :: w) hne
    simp only [List.length_cons, hw] at hb
    omega
  simp [hchild]

omit [CharZero F] in
private theorem topSupport_transform_ssubset (D : ℕ) (c : PolyWords F n)
    (hc : LengthBound D c) (q : F[X]) (Q : Fin n → F[X])
    (w0 : List (Fin n)) (hw0 : w0 ∈ topSupport D c) :
    topSupport D (polynomialTransform q (c w0) Q c) ⊂ topSupport D c := by
  have hsub : topSupport D (polynomialTransform q (c w0) Q c) ⊆ topSupport D c := by
    intro w hw
    obtain ⟨hne, hlen⟩ := (mem_topSupport _ _ _).mp hw
    apply (mem_topSupport _ _ _).mpr
    refine ⟨?_, hlen⟩
    intro hz
    apply hne
    rw [transform_top_coefficient D c hc q (c w0) Q w hlen, hz]
    simp
  apply Finset.ssubset_iff_subset_ne.mpr
  refine ⟨hsub, ?_⟩
  intro heq
  have hm : w0 ∈ topSupport D (polynomialTransform q (c w0) Q c) := by rwa [heq]
  have hz : polynomialTransform q (c w0) Q c w0 = 0 := by
    rw [transform_top_coefficient D c hc q (c w0) Q w0
      ((mem_topSupport _ _ _).mp hw0).2]
    ring
  exact ((mem_topSupport _ _ _).mp hm).1 hz

theorem polynomialEncode_eq_zero (D : ℕ) (c : PolyWords F n)
    (hc : LengthBound D c) (he : polynomialEncode c = 0) : c = 0 := by
  classical
  induction D generalizing c with
  | zero =>
    have hs : c = Finsupp.single [] (c []) := by
      ext w
      cases w with
      | nil => simp
      | cons i w =>
        have hz : c (i :: w) = 0 := by
          by_contra hne
          have hh := hc (i :: w) hne
          simp [List.length_cons] at hh
        simp [hz]
    have hz : c [] = 0 := by
      have hh := he
      rw [hs, polynomialEncode_single, wordSeries_nil, mul_one] at hh
      exact Polynomial.coe_eq_zero_iff.mp hh
    rw [hs, hz, Finsupp.single_zero]
  | succ D ih =>
    by_contra hcne
    have top_exists : ∀ b : PolyWords F n, LengthBound (D+1) b →
        polynomialEncode b = 0 → b ≠ 0 → (topSupport (D+1) b).Nonempty := by
      intro b hb hbe hbne
      by_contra hn
      apply hbne
      apply ih b ?_ hbe
      intro w hw
      have hbnd := hb w hw
      have hneq : w.length ≠ D+1 := by
        intro hlen
        exact hn ⟨w, (mem_topSupport _ _ _).mpr ⟨hw, hlen⟩⟩
      omega
    let P : ℕ → Prop := fun k => ∃ b : PolyWords F n,
      LengthBound (D+1) b ∧ polynomialEncode b = 0 ∧ b ≠ 0 ∧
        (topSupport (D+1) b).card = k
    have hex : ∃ k, P k := ⟨(topSupport (D+1) c).card, c, hc, he, hcne, rfl⟩
    obtain ⟨b, hb, hbe, hbne, hbcard⟩ := Nat.find_spec hex
    obtain ⟨w0, hw0⟩ := top_exists b hb hbe hbne
    have hp0 : b w0 ≠ 0 := ((mem_topSupport _ _ _).mp hw0).1
    have hwlen : w0.length = D+1 := ((mem_topSupport _ _ _).mp hw0).2
    let q := poleProduct (naturalPoles (F := F) (n := n))
    let Q := puncturedPoleProduct (naturalPoles (F := F) (n := n))
    let p0 := b w0
    let b' := polynomialTransform q p0 Q b
    have hb' : LengthBound (D+1) b' := transform_lengthBound _ b hb q p0 Q
    have hb'e : polynomialEncode b' = 0 := by
      rw [polynomialEncode_transform q p0 Q natural_poleProduct_derivative, hbe]
      simp
    have hcard : (topSupport (D+1) b').card < (topSupport (D+1) b).card :=
      Finset.card_lt_card (topSupport_transform_ssubset (D+1) b hb q Q w0 hw0)
    have hb'zero : b' = 0 := by
      by_contra hne
      have hmin : Nat.find hex ≤ (topSupport (D+1) b').card :=
        Nat.find_min' hex ⟨b', hb', hb'e, hne, rfl⟩
      omega
    have htop : ∀ w, w.length = D+1 →
        Polynomial.wronskian p0 (b w) = 0 := by
      intro w hw
      have hh : polynomialTransform q p0 Q b w = 0 := by
        exact DFunLike.congr_fun hb'zero w
      rw [transform_top_coefficient (D+1) b hb q p0 Q w hw] at hh
      have hq : q ≠ 0 := natural_poleProduct_ne_zero
      exact (mul_eq_zero.mp hh).resolve_left hq
    cases w0 with
    | nil => simp at hwlen
    | cons i v =>
      have hvl : v.length = D := by simpa using hwlen
      have hprop : ∀ j : Fin n, ∃ a : F, b (j :: v) = a • p0 := by
        intro j
        apply eq_smul_of_wronskian_eq_zero p0 (b (j :: v)) hp0
        apply htop
        simp [hvl]
      choose a ha using hprop
      have hraw : q * (p0 * (b v).derivative - p0.derivative * b v) +
          ∑ j, (p0 * Q j) * b (j :: v) = 0 := by
        rw [← polynomialTransform_apply]
        exact DFunLike.congr_fun hb'zero v
      have hsum : (∑ j, (p0 * Q j) * b (j :: v)) =
          p0^2 * (∑ j, Polynomial.C (a j) * Q j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j hj
        rw [ha j, Polynomial.smul_eq_C_mul]
        ring
      rw [hsum] at hraw
      have ha0 := no_polynomial_log_primitive (naturalPoles (F := F) (n := n))
        naturalPoles_injective p0 (b v) hp0 a hraw i
      apply hp0
      rw [ha i, ha0, zero_smul]

omit [CharZero F] in
private theorem linearCombination_eq_polynomialEncode (c : PolyWords F n) :
    Finsupp.linearCombination F[X] (wordSeries (F := F) (n := n)) c = polynomialEncode c := by
  simp [Finsupp.linearCombination_apply, polynomialEncode, Finsupp.liftAddHom_apply,
    Algebra.smul_def, PowerSeries.algebraMap_apply']

theorem wordSeries_polynomial_independent :
    LinearIndependent F[X] (wordSeries (F := F) (n := n)) := by
  rw [linearIndependent_iff]
  intro c hc
  apply polynomialEncode_eq_zero (c.support.sup List.length) c
  · intro w hw
    exact Finset.le_sup (Finsupp.mem_support_iff.mpr hw)
  · rwa [linearCombination_eq_polynomialEncode] at hc

theorem wordSeries_independent : LinearIndependent F (wordSeries (F := F) (n := n)) :=
  wordSeries_polynomial_independent.restrict_scalars' F

end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/SeriesFaithfulness.lean
namespace OAI

namespace NCHitting
namespace Formula

variable {F : Type*} {n : ℕ} [Field F] [CharZero F]

theorem series_eq_zero_iff (f : Formula F n) : f.series = 0 ↔ f.coeff = 0 := by
  constructor
  · intro h
    have hc : Finsupp.linearCombination F (wordSeries (F := F) (n := n))
        f.polynomial = 0 := by
      simpa only [Finsupp.linearCombination_apply] using
        (f.series_eq_smul_sum.symm.trans h)
    have hp : f.polynomial = 0 :=
      (linearIndependent_iff.mp (wordSeries_independent (F := F) (n := n))) f.polynomial hc
    funext w
    exact congrArg (fun p : Word n →₀ F => p w) hp
  · intro h
    have hp : f.polynomial = 0 := by
      ext w
      exact congrFun h w
    simp [series, hp]

theorem series_ne_zero (f : Formula F n) (hf : f.coeff ≠ 0) : f.series ≠ 0 :=
  mt f.series_eq_zero_iff.mp hf

end Formula
end NCHitting

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/RationalTransfer.lean
namespace OAI

noncomputable section
open PowerSeries
namespace NCHitting

variable {F : Type*} [Field F]

def jet (d : ℕ) : PowerSeries F →ₗ[F] (Fin d → F) where
  toFun a r := PowerSeries.coeff r.val a
  map_add' a b := by ext r; simp
  map_smul' c a := by ext r; simp

@[simp] theorem jet_apply (d : ℕ) (a : PowerSeries F) (r : Fin d) :
    jet d a r = PowerSeries.coeff r.val a := rfl

section FiniteFamily
variable {ι : Type*} [Fintype ι]

def jetKernel (a : ι → PowerSeries F) (d : ℕ) : Submodule F (ι → F) :=
  LinearMap.ker ((jet d).comp (Fintype.linearCombination F a))

@[simp] theorem mem_jetKernel (a : ι → PowerSeries F) (d : ℕ) (c : ι → F) :
    c ∈ jetKernel a d ↔ ∀ r < d,
      PowerSeries.coeff r (Fintype.linearCombination F a c) = 0 := by
  simp only [jetKernel, LinearMap.mem_ker, LinearMap.comp_apply]
  constructor
  · intro h r hr
    exact congrFun h ⟨r, hr⟩
  · intro h
    ext r
    exact h r.val r.isLt

theorem jetKernel_antitone (a : ι → PowerSeries F) : Antitone (jetKernel a) := by
  intro d e hde c hc
  rw [mem_jetKernel] at hc ⊢
  exact fun r hr => hc r (lt_of_lt_of_le hr hde)

theorem exists_independent_jet (a : ι → PowerSeries F) (ha : LinearIndependent F a) :
    ∃ d : ℕ, LinearIndependent F (fun i => jet d (a i)) := by
  classical
  obtain ⟨d, hd⟩ := IsArtinian.monotone_stabilizes
    (R := F) (M := ι → F) ⟨jetKernel a, jetKernel_antitone a⟩
  refine ⟨d, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc i
  have hcd : c ∈ jetKernel a d := by
    simp only [jetKernel, LinearMap.mem_ker, LinearMap.comp_apply,
      Fintype.linearCombination_apply, map_sum, map_smul]
    exact hc
  have hcz : Fintype.linearCombination F a c = 0 := by
    apply PowerSeries.ext
    intro r
    have hce : c ∈ jetKernel a (max d (r+1)) := by
      have hstab := hd (max d (r+1)) (le_max_left _ _)
      change jetKernel a d = jetKernel a (max d (r+1)) at hstab
      rwa [← hstab]
    exact (mem_jetKernel a _ c).mp hce r (by omega)
  have he : c = 0 := ha.fintypeLinearCombination_injective (by simpa using hcz)
  exact congrFun he i

theorem rational_series_independent [CharZero F] (a : ι → PowerSeries ℚ)
    (ha : LinearIndependent ℚ a) :
    LinearIndependent F (fun i => PowerSeries.map (algebraMap ℚ F) (a i)) := by
  classical
  obtain ⟨d, hd⟩ := exists_independent_jet a ha
  have ht : LinearIndependent F (fun i =>
      (algebraMap ℚ F) ∘ (jet d (a i))) :=
    linearIndependent_algebraMap_comp_iff.mpr hd
  apply LinearIndependent.of_comp (jet d)
  simpa [Function.comp_def, jet] using ht

theorem rational_minor_ne_zero [DecidableEq ι] [CharZero F]
    (A : Matrix ι ι ℚ) (hA : A.det ≠ 0) :
    (A.map (algebraMap ℚ F)).det ≠ 0 := by
  change ((algebraMap ℚ F).mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero (algebraMap ℚ F)).mpr hA

theorem independent_of_rational_minor [DecidableEq ι] [CharZero F]
    (a : ι → PowerSeries ℚ) (rows : ι → ℕ)
    (hA : Matrix.det (fun r i => PowerSeries.coeff (rows r) (a i) : Matrix ι ι ℚ) ≠ 0) :
    LinearIndependent F (fun i => PowerSeries.map (algebraMap ℚ F) (a i)) := by
  classical
  let A : Matrix ι ι ℚ := fun r i => PowerSeries.coeff (rows r) (a i)
  have hunit : IsUnit (A.map (algebraMap ℚ F)) := by
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    exact isUnit_iff_ne_zero.mpr (rational_minor_ne_zero A hA)
  have hinj := Matrix.mulVec_injective_iff_isUnit.mpr hunit
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c hc i
  have he : (A.map (algebraMap ℚ F)).mulVec c = 0 := by
    ext r
    change (∑ i, (algebraMap ℚ F) (PowerSeries.coeff (rows r) (a i)) * c i) = 0
    have hr := congrArg (PowerSeries.coeff (rows r)) hc
    simpa [mul_comm] using hr
  have hz : c = 0 := hinj (by simpa using he)
  exact congrFun hz i

end FiniteFamily
end NCHitting

end

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/Generator.lean
namespace OAI

namespace NCHitting

theorem dimension_pos {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    0 < dimension n s := by
  unfold dimension
  split_ifs <;> positivity

theorem dimension_le {n s : ℕ} (hn : 0 < n) (hs : 0 < s) :
    dimension n s ≤ 2 * n * s ^ 2 := by
  unfold dimension
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    norm_num
  · exact le_rfl

theorem dimension_eq {n s : ℕ} (hns : 2 ≤ n * s) :
    dimension n s = 2 * n * s ^ 2 := by
  unfold dimension
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    norm_num at hns
  · rfl

@[simp] theorem dimension_one : dimension 1 1 = 1 := by decide

theorem generator_one (i : Fin 1) (r q : Fin (dimension 1 1)) :
    generator 1 1 i r q = 1 := by simp [generator]

theorem generator_entry {n s : ℕ} (hns : 2 ≤ n * s)
    (i : Fin n) (r q : Fin (dimension n s)) :
    generator n s i r q = matrixEntry (i.val + 1) r.val q.val := by
  have h : ¬(n = 1 ∧ s = 1) := by rintro ⟨rfl, rfl⟩; norm_num at hns
  simp [generator, h]

theorem matrixEntry_of_lt {i r q : ℕ} (h : q < r) :
    matrixEntry i r q = (-1 : ℚ) ^ (r - q - 1) / ((r : ℚ) * i ^ (r - q)) := by
  simp [matrixEntry, h]

theorem matrixEntry_of_le {i r q : ℕ} (h : r ≤ q) :
    matrixEntry i r q = 0 := by simp [matrixEntry, Nat.not_lt.mpr h]

def entryBitBound (n d : ℕ) : ℕ := 3 + d.size + d * n.size

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_lt (Nat.lt_size_self a) (Nat.lt_size_self b)

theorem size_pow_le (a k : ℕ) : (a ^ k).size ≤ 1 + k * a.size := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc
      (a ^ (k + 1)).size = (a ^ k * a).size := by rw [pow_succ]
      _ ≤ (a ^ k).size + a.size := size_mul_le _ _
      _ ≤ 1 + (k + 1) * a.size := by rw [Nat.add_mul]; omega

theorem denominator_pos {i r q : ℕ} (hi : 0 < i) (hq : q < r) :
    0 < r * i ^ (r - q) := Nat.mul_pos (by omega) (pow_pos hi _)

theorem denominator_size_le {n d i r q : ℕ}
    (hi : i ≤ n) (hr : r < d) :
    (r * i ^ (r - q)).size ≤ entryBitBound n d := by
  have hs := Nat.size_le_size hi
  have ht := Nat.size_le_size (Nat.le_of_lt hr)
  have hk : r - q ≤ d := by omega
  calc
    (r * i ^ (r - q)).size ≤ r.size + (i ^ (r - q)).size := size_mul_le _ _
    _ ≤ r.size + (1 + (r - q) * i.size) := Nat.add_le_add_left (size_pow_le _ _) _
    _ ≤ entryBitBound n d := by
      have hm := Nat.mul_le_mul hk hs
      unfold entryBitBound
      omega

theorem size_le_self (a : ℕ) : a.size ≤ a := by
  apply Nat.size_le.mpr
  exact Nat.lt_two_pow_self

theorem entryBitBound_le (n d : ℕ) : entryBitBound n d ≤ 3 + d + d * n := by
  unfold entryBitBound
  exact Nat.add_le_add (Nat.add_le_add_left (size_le_self _) _) (Nat.mul_le_mul_left _ (size_le_self _))

end NCHitting

end OAI

-- openai/math, lean/OAI/Algebra/FormulaHitting/JetMatrix.lean
namespace OAI

noncomputable section
namespace NCHitting

open Matrix

variable {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
theorem jet_eq_zero_iff (d : ℕ) (a : PowerSeries F) :
    jet d a = 0 ↔ ∀ r < d, PowerSeries.coeff r a = 0 := by
  constructor
  · intro h r hr
    exact congrFun h ⟨r, hr⟩
  · intro h
    ext r
    exact h r.val r.isLt

omit [CharZero F] in
theorem jet_ne_zero_of_order_lt (d : ℕ) (a : PowerSeries F)
    (horder : a.order < (d : ℕ∞)) : jet d a ≠ 0 := by
  intro h
  exact (not_le_of_gt horder)
    (PowerSeries.nat_le_order a d ((jet_eq_zero_iff d a).mp h))

def integrationMatrix (d i : ℕ) : Matrix (Fin d) (Fin d) F :=
  fun r q => (matrixEntry i r.val q.val : F)

theorem integrationMatrix_apply (d i : ℕ) (r q : Fin d) :
    integrationMatrix (F := F) d i r q =
      if q.val < r.val then
        (-1 : F) ^ (r.val - q.val - 1) /
          ((r.val : F) * (i : F) ^ (r.val - q.val))
      else 0 := by
  by_cases h : q.val < r.val <;> simp [integrationMatrix, matrixEntry, h]

theorem jet_J (d i : ℕ) (a : PowerSeries F) :
    jet d (J i a) = integrationMatrix d i *ᵥ jet d a := by
  ext r
  rw [jet_apply, coeff_J]
  simp only [Matrix.mulVec, dotProduct, integrationMatrix_apply, jet_apply]
  let term := fun q =>
    (if q < r.val then (-1 : F) ^ (r.val - q - 1) /
      ((r.val : F) * (i : F) ^ (r.val - q)) else 0) * PowerSeries.coeff q a
  change _ = ∑ q : Fin d, term q.val
  rw [Fin.sum_univ_eq_sum_range term d]
  calc
    _ = ∑ q ∈ Finset.range r.val, term q := by
      apply Finset.sum_congr rfl
      intro q hq
      simp only [term, ite_eq_left (Finset.mem_range.mp hq)]
    _ = ∑ q ∈ Finset.range d, term q := by
      apply Finset.sum_subset (Finset.range_mono (Nat.le_of_lt r.isLt))
      intro q hqd hqr
      have h : ¬q < r.val := by simpa using hqr
      simp [term, h]

theorem jet_wordSeries {n : ℕ} (d : ℕ) (w : Word n) :
    jet d (wordSeries (F := F) w) =
      (w.map (fun i => integrationMatrix (F := F) d (i.val + 1))).prod *ᵥ
        jet d (1 : PowerSeries F) := by
  induction w with
  | nil => simp
  | cons i w ih =>
    rw [wordSeries_cons, jet_J, ih]
    simp only [List.map_cons, List.prod_cons, Matrix.mulVec_mulVec]

omit [CharZero F] in
theorem generator_cast_eq_integrationMatrix {n s : ℕ} (hns : 2 ≤ n * s)
    (i : Fin n) :
    (fun r q => (generator n s i r q : F)) =
      integrationMatrix (F := F) (dimension n s) (i.val + 1) := by
  ext r q
  simp only [integrationMatrix, generator_entry hns]

theorem Formula.jet_wordSum_eq_eval_mulVec {n : ℕ} (f : Formula F n) (d : ℕ) :
    jet d (f.polynomial.sum fun w a => a • wordSeries (F := F) w) =
      f.eval (algebraMap F (Matrix (Fin d) (Fin d) F))
        (fun i => integrationMatrix (F := F) d (i.val + 1)) *ᵥ
          jet d (1 : PowerSeries F) := by
  rw [Formula.eval_eq_sum]
  simp only [Finsupp.sum, map_sum, map_smul, Matrix.sum_mulVec,
    ← Algebra.smul_def, Matrix.smul_mulVec, jet_wordSeries]

theorem Formula.eval_ne_zero_of_jet_wordSum_ne_zero {n : ℕ}
    (f : Formula F n) (d : ℕ)
    (hjet : jet d (f.polynomial.sum fun w a => a • wordSeries (F := F) w) ≠ 0) :
    f.eval (algebraMap F (Matrix (Fin d) (Fin d) F))
      (fun i => integrationMatrix (F := F) d (i.val + 1)) ≠ 0 := by
  intro h
  apply hjet
  rw [f.jet_wordSum_eq_eval_mulVec d, h, Matrix.zero_mulVec]

theorem Formula.jet_series_eq_eval_mulVec {n : ℕ} (f : Formula F n) (d : ℕ) :
    jet d f.series =
      f.eval (algebraMap F (Matrix (Fin d) (Fin d) F))
        (fun i => integrationMatrix (F := F) d (i.val + 1)) *ᵥ
          jet d (1 : PowerSeries F) := by
  rw [f.series_eq_smul_sum, f.jet_wordSum_eq_eval_mulVec]

theorem Formula.eval_ne_zero_of_jet_series_ne_zero {n : ℕ} (f : Formula F n) (d : ℕ)
    (hjet : jet d f.series ≠ 0) :
    f.eval (algebraMap F (Matrix (Fin d) (Fin d) F))
      (fun i => integrationMatrix (F := F) d (i.val + 1)) ≠ 0 := by
  apply f.eval_ne_zero_of_jet_wordSum_ne_zero d
  rwa [← f.series_eq_smul_sum]

theorem Formula.eval_generator_ne_zero_of_jet_series_ne_zero {n s : ℕ}
    (f : Formula F n) (hns : 2 ≤ n * s)
    (hjet : jet (dimension n s) f.series ≠ 0) :
    f.eval (Matrix.scalar (Fin (dimension n s)))
      (fun i r q => (generator n s i r q : F)) ≠ 0 := by
  have hT : (fun (i : Fin n) r q => (generator n s i r q : F)) =
      (fun i => integrationMatrix (F := F) (dimension n s) (i.val + 1)) := by
    funext i
    exact generator_cast_eq_integrationMatrix hns i
  rw [hT]
  exact f.eval_ne_zero_of_jet_series_ne_zero (dimension n s) hjet

end NCHitting

end

end OAI

/- uncompiled_source
   openai/math, lean/ComparatorChallenges/FormulaHitting.lean:1-61.
   Model.lean provides the identical definitions at lines 1-53.
   Adapted from openai/math, lean/OAI/Algebra/FormulaHitting/Hitting.lean:16-84.
   Changes include an exact scalar leaf count and the smaller order bound.
   This file imports the supporting modules only, excluding Hitting.lean. -/

namespace OAI

namespace NCHitting

universe u_2

/-- Scalars save one state compared with variables in the acyclic representation. -/
def Formula.scalarLeaves {F : Type*} {n : ℕ} : Formula F n → ℕ
  | .scalar _ => 1
  | .var _ => 0
  | .add f g => f.scalarLeaves + g.scalarLeaves
  | .mul f g => f.scalarLeaves + g.scalarLeaves

theorem Formula.representation_card_add_scalarLeaves {F : Type*} {n : ℕ}
    [CommSemiring F] (f : Formula F n) :
    Fintype.card f.representation.State + f.scalarLeaves = f.size + 1 := by
  induction f with
  | scalar a =>
    change 1 + 1 = 1 + 1
    rfl
  | var i =>
    change 2 + 0 = 1 + 1
    rfl
  | add f g ihf ihg =>
    change Fintype.card (f.representation.State ⊕ g.representation.State) +
      (f.scalarLeaves + g.scalarLeaves) = f.size + g.size + 1 + 1
    rw [Fintype.card_sum]
    omega
  | mul f g ihf ihg =>
    change Fintype.card (f.representation.State ⊕ g.representation.State) +
      (f.scalarLeaves + g.scalarLeaves) = f.size + g.size + 1 + 1
    rw [Fintype.card_sum]
    omega

/-- Pass from the strict multiplicity estimate to an inclusive row bound. -/
theorem order_le_of_state_bound {n s m h : ℕ} (hn : 0 < n) (hs : 0 < s)
    (hm : m ≤ s + 1) (hh : h < (n - 1) * m.choose 2 + m) :
    h ≤ n * s ^ 2 := by
  have hsq : s ≤ s * s := Nat.le_mul_of_pos_right s hs
  have hc : m.choose 2 ≤ s ^ 2 := by
    apply (Nat.choose_le_choose 2 hm).trans
    rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.add_mul, Nat.one_mul, Nat.pow_two]
    omega
  have hs2 : s ≤ s ^ 2 := by rw [Nat.pow_two]; exact hsq
  have hp := Nat.mul_le_mul_left (n - 1) hc
  have he : (n - 1) * s ^ 2 + s ^ 2 = n * s ^ 2 := by
    calc
      _ = (n - 1 + 1) * s ^ 2 := by rw [Nat.add_mul, Nat.one_mul]
      _ = n * s ^ 2 := by rw [Nat.sub_add_cancel hn]
  omega

noncomputable section

open Matrix PowerSeries

variable {F : Type*} [Field F] [CharZero F]

omit [CharZero F] in
theorem AcyclicRepresentation.contract_identity {n : ℕ}
    (R : AcyclicRepresentation F n) :
    systemScalarOutput R.u R.v R.fundamentalMatrix =
      R.contract R.fundamentalMatrix := by
  simp only [systemScalarOutput, AcyclicRepresentation.contract,
    LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [mul_assoc]

theorem Formula.order_lt_state_bound {n : ℕ} (f : Formula F n) (hn : 0 < n)
    (hf : f.coeff ≠ 0) :
    f.series.order.toNat <
      (n-1) * (Fintype.card f.representation.State).choose 2 +
        Fintype.card f.representation.State := by
  let R := f.representation
  have hq : AcyclicRepresentation.denominator (F := F) n ≠ 0 := by
    intro hz
    have he := AcyclicRepresentation.denominator_eval_zero_ne (F := F) (n := n)
    exact he (by rw [hz, Polynomial.eval_zero])
  have ho : systemScalarOutput R.u R.v R.fundamentalMatrix = f.series :=
    R.contract_identity.trans f.system_output_eq_series
  have hbound := system_multiplicity n hn
    (AcyclicRepresentation.denominator (F := F) n) R.systemNumerator R.u R.v
    R.fundamentalMatrix (AcyclicRepresentation.denominator_degree (F := F) (n := n))
    hq R.systemNumerator_degree
    (R.fundamentalMatrix_isUnit f.representation_card_pos)
    R.fundamentalMatrix_polynomial_system
    (by rw [ho]; exact f.series_ne_zero hf)
  rwa [ho] at hbound

theorem Formula.series_order_le {n s : ℕ} (f : Formula F n)
    (hn : 0 < n) (hs : 0 < s) (hsize : f.size ≤ s) (hf : f.coeff ≠ 0) :
    f.series.order.toNat ≤ n * s ^ 2 := by
  have hm : Fintype.card f.representation.State ≤ s + 1 := by
    have he := f.representation_card_add_scalarLeaves
    omega
  exact order_le_of_state_bound hn hs hm (f.order_lt_state_bound hn hf)

theorem Formula.hit_single_leaf (f : Formula F 1)
    (hs : f.size ≤ 1) (hf : f.coeff ≠ 0) :
    f.eval (Matrix.scalar (Fin (dimension 1 1)))
      (fun i r q => (generator 1 1 i r q : F)) ≠ 0 := by
  let r : Fin (dimension 1 1) := ⟨0, by decide⟩
  rcases (Formula.size_le_one_iff f).mp hs with ⟨a, rfl⟩ | ⟨i, rfl⟩
  · intro hz
    have ha : a = 0 := by
      have he := congrFun (congrFun hz r) r
      simpa [Formula.eval, Matrix.scalar_apply] using he
    apply hf
    funext w
    simp [Formula.coeff, ha]
  · intro hz
    have he := congrFun (congrFun hz r) r
    simp [Formula.eval, generator_one] at he

end

theorem universal_hitting (n s : ℕ) (hn : 1 ≤ n) (hs : 1 ≤ s)
    (F : Type u_2) [Field F] [CharZero F] (f : Formula F n)
    (hsize : f.size ≤ s) (hf : ∃ w, f.coeff w ≠ 0) :
    f.eval (Matrix.scalar (Fin (dimension n s)))
      (fun i r q => (generator n s i r q : F)) ≠ 0 := by
  have hcoeff : f.coeff ≠ 0 := by
    intro hz
    obtain ⟨w, hw⟩ := hf
    exact hw (congrFun hz w)
  by_cases he : n = 1 ∧ s = 1
  · rcases he with ⟨rfl, rfl⟩
    exact f.hit_single_leaf hsize hcoeff
  · have hns : 2 ≤ n * s := by
      have hnle : n ≤ n * s := by simpa using Nat.mul_le_mul_left n hs
      have hsle : s ≤ n * s := by simpa using Nat.mul_le_mul_right s hn
      omega
    have hbound : f.series.order.toNat < dimension n s := by
      apply lt_of_le_of_lt (f.series_order_le hn hs hsize hcoeff)
      rw [dimension_eq hns, Nat.mul_assoc 2 n]
      have hp : 0 < n * s ^ 2 := Nat.mul_pos hn (pow_pos hs 2)
      omega
    apply f.eval_generator_ne_zero_of_jet_series_ne_zero hns
    apply jet_ne_zero_of_order_lt
    rw [← PowerSeries.coe_toNat_order (f.series_ne_zero hcoeff), ENat.natCast_lt_natCast]
    exact hbound

end NCHitting

end OAI
