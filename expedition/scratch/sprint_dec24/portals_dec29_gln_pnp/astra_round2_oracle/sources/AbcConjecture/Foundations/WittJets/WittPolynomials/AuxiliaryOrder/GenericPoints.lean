module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialClass
public import AbcConjecture.Foundations.WittJets.WittPolynomials.AuxiliaryOrder.LocalOrder

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.AuxiliaryOrder
open MvPolynomial
open scoped Polynomial

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ}

def frame' (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, -1; 0, 1]]

def frame (A : Type) [CommRing A] : Fin 3 → Matrix (Fin 2) (Fin 2) A :=
  ![1, !![0, 1; 1, 0], !![1, 1; 0, 1]]

theorem frame'_mul_frame (A : Type) [CommRing A] (v : Fin 3) : frame' A v * frame A v = 1 := by
  fin_cases v
  · simp [frame', frame]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [frame', frame]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [frame', frame]

theorem act_frame' {S : Type} [CommRing S] [Algebra K S] (v : Fin 3) (a b : WittVector p S) :
    WittJetsTheory.act (frame' (WittVector p K) v) ![a, b] = ![![a, b, a - b] v, ![b, a, b] v] := by
  funext i
  fin_cases v <;> fin_cases i <;>
    simp [frame', WittJetsTheory.act, Matrix.mulVec, dotProduct, Matrix.one_apply, sub_eq_add_neg]

theorem map_genericPoint {S : Type} [CommRing S] [Algebra K S] (φ : O K (constDepth 3 (m + 1)) →+* S) (v : Fin 3) (e : ℕ) :
    Pt.map φ (xo p K m v e) = WittJetsTheory.act (frame' (WittVector p K) v)
      ![Pt.map φ (uni p _ K) 1 ^ e * Pt.map φ (uni p _ K) 2, Pt.map φ (uni p _ K) 0] := by
  rw [act_frame']
  funext i
  fin_cases v <;> fin_cases i <;> simp [xo, sig, Pt.map]

variable (K m) in
def sep : O K (constDepth 3 (m + 1)) →ₐ[K] (O K (constDepth 3 (m + 1)))[X] :=
  aeval fun v => if v = u0 m then Polynomial.X else Polynomial.C (X v)

theorem eval_sep (Q : O K (constDepth 3 (m + 1))) : (sep K m Q).eval (X (u0 m)) = Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [sep]
  | add Q R hQ hR => rw [map_add, Polynomial.eval_add, hQ, hR]
  | mul_X Q v hQ =>
    rw [map_mul, Polynomial.eval_mul, hQ, sep, aeval_X]
    split_ifs with h
    · rw [h, Polynomial.eval_X]
    · rw [Polynomial.eval_C]

theorem le_of_X_pow_dvd_sep {Q : O K (constDepth 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ sep K m Q)
    {a : Mon (constDepth 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (u0 m) := by
  obtain ⟨R, hR⟩ := h
  have hQ : Q = X (u0 m) ^ M * R.eval (X (u0 m)) := by
    rw [← eval_sep Q, hR, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  rw [mem_support_iff, hQ, X_pow_eq_monomial, coeff_monomial_mul'] at ha
  have hle : Finsupp.single (u0 m) M ≤ a := by
    by_contra hn
    exact ha (ite_eq_right hn)
  exact Finsupp.single_le_iff.1 hle

variable (K m) in
abbrev Par : Type := FractionRing (O K (constDepth 3 (m + 1)))

variable (K m) in
def toParamFieldPoly : O K (constDepth 3 (m + 1)) →ₐ[K] (Par K m)[X] :=
  (Polynomial.mapAlgHom (IsScalarTower.toAlgHom K (O K (constDepth 3 (m + 1))) (Par K m))).comp (sep K m)

theorem toParamFieldPoly_apply (Q : O K (constDepth 3 (m + 1))) : toParamFieldPoly K m Q = (sep K m Q).map (algebraMap _ (Par K m)) := rfl

theorem le_of_X_pow_dvd_toParamFieldPoly {Q : O K (constDepth 3 (m + 1))} {M : ℕ} (h : Polynomial.X ^ M ∣ toParamFieldPoly K m Q)
    {a : Mon (constDepth 3 (m + 1))} (ha : a ∈ Q.support) : M ≤ a (u0 m) := by
  refine le_of_X_pow_dvd_sep ?_ ha
  rw [← Polynomial.map_dvd_map (algebraMap _ (Par K m)) (IsFractionRing.injective _ _) (Polynomial.monic_X_pow M),
    Polynomial.map_pow, Polynomial.map_X]
  exact h

theorem coeff_zero_map_uni {S : Type} [CommRing S] (φ : O K (constDepth 3 (m + 1)) →+* S) (l : Fin 3) :
    (Pt.map φ (uni p (constDepth 3 (m + 1)) K) l).coeff 0 = φ (X ⟨(l, 0), Nat.succ_pos m⟩) := by
  rw [Pt.map, WittVector.map_coeff, uni, WittVector.coeff_mk, dite_eq_left (Nat.succ_pos m)]

theorem toParamFieldPoly_X_eq_X : toParamFieldPoly K m (X (u0 m)) = Polynomial.X := by
  rw [toParamFieldPoly_apply, sep, aeval_X, ite_eq_left rfl, Polynomial.map_X]

theorem eval_toParamFieldPoly_X_ne_zero {v : Var (constDepth 3 (m + 1))} (hv : v ≠ u0 m) : (toParamFieldPoly K m (X v)).eval 0 ≠ 0 := by
  rw [toParamFieldPoly_apply, sep, aeval_X, ite_eq_right hv, Polynomial.map_C, Polynomial.eval_C]
  exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 (X_ne_zero v)

theorem le_exponent [CharP K p] [Infinite K] {μ₁ μ₂ T : ℕ} {Q : O K (constDepth 2 (m + 1))}
    (hP : WittJetsTheory.Aux (frame' (WittVector p K)) m μ₁ μ₂ T (rename (fun v : Var (constDepth 2 (m + 1)) => v.1) Q))
    (v : Fin 3) {e : ℕ} (he : ¬ p ∣ e) (I : Mon (constDepth 2 (m + 1))) {a : Mon (constDepth 3 (m + 1))}
    (ha : a ∈ (ev K _ (xo p K m v e) (D p K I Q)).support) :
    μ₁ * e - (μ₂ + 2 * T * e) - (e + m + 1) * wt p I ≤ a (u0 m) := by
  have : Infinite (Par K m) := Infinite.of_injective _ (algebraMap K (Par K m)).injective
  refine le_of_X_pow_dvd_toParamFieldPoly ?_ ha
  have hne : ∀ l : Fin 3, l ≠ 1 → (⟨(l, 0), Nat.succ_pos m⟩ : Var (constDepth 3 (m + 1))) ≠ u0 m :=
    fun l hl h => hl (congrArg (fun w : Var (constDepth 3 (m + 1)) => w.1.1) h)
  rw [map_ev, map_genericPoint]
  refine X_pow_dvd_D hP v (frame'_mul_frame _ v) he ?_ ?_ ?_ I
  · rw [coeff_zero_map_uni]; exact toParamFieldPoly_X_eq_X
  · rw [coeff_zero_map_uni]; exact eval_toParamFieldPoly_X_ne_zero (hne 2 (by decide))
  · rw [coeff_zero_map_uni]; exact eval_toParamFieldPoly_X_ne_zero (hne 0 (by decide))

theorem deg_one_eq {d : ℕ} (I : Mon (constDepth d (m + 1))) : deg p 1 I = (wt p I : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  simp only [deg, wt, dv, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [smul_eq_mul, nsmul_eq_mul, Pi.one_apply, Nat.cast_mul, Nat.cast_pow, pow_succ]
  field_simp

theorem deg_towerIndicator_eq_weight_div {d : ℕ} (i : Fin d) (a : Mon (constDepth d (m + 1))) :
    deg p (towerIndicator {i}) a =
      (Finsupp.weight (WittJetsTheory.jetTowerWeight p i) (a.mapDomain fun v : Var (constDepth d (m + 1)) => v.1) : ℝ) / (p : ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
  simp only [deg, dv, Finsupp.weight_apply, Finsupp.sum, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : v.1.1 = i
  · simp only [towerIndicator, WittJetsTheory.jetTowerWeight, h, Finset.mem_singleton, ite_true, smul_eq_mul, nsmul_eq_mul, Nat.cast_mul,
      Nat.cast_pow, pow_succ]
    field_simp
  · simp [towerIndicator, WittJetsTheory.jetTowerWeight, h]

end AbcFoundations.WittJets.WittPolynomials.AuxiliaryOrder
