module
public import AbcConjecture.Foundations.WittJets.WittPolynomials.PolynomialRepresentations.StructureConstants

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.WittPolynomials.PolyRep
open MvPolynomial WittJetsTheory.RFil

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {A : Type} [CommRing A]

def axis (v : Var dep) : O A dep →ₐ[A] Polynomial A := aeval fun u => if u = v then Polynomial.X else 0

theorem coeff_axis (v : Var dep) (T : O A dep) (s : ℕ) : (axis v T).coeff s = T.coeff (Finsupp.single v s) := by
  induction T using MvPolynomial.induction_on generalizing s with
  | C a =>
    rw [axis, aeval_C, coeff_C, Polynomial.algebraMap_apply, Polynomial.coeff_C]
    simp [eq_comm]
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P u hP =>
    rw [map_mul, coeff_mul_X', axis, aeval_X, ← axis]
    by_cases hu : u = v
    · subst hu
      cases s with
      | zero => simp
      | succ s => simp [hP, Finsupp.single_add]
    · simp [hu]

def vpt (p : ℕ) [Fact p.Prime] {S : Type} [CommRing S] (l : ι) (i : ℕ) (τ : S) : Pt p ι S := Pi.single l (vt p i τ)

theorem coeff_verschiebungPoint {S : Type} [CommRing S] (l l' : ι) (i j : ℕ) (τ : S) :
    (vpt p l i τ l').coeff j = if l' = l ∧ j = i then τ else 0 := by
  unfold vpt
  by_cases h : l' = l
  · subst h
    simp [coeff_wittSingle]
  · simp [h]

theorem nsmul_verschiebungPoint {S : Type} [CommRing S] [CharP S p] (l : ι) (i : ℕ) (τ : S) :
    p • vpt p l i τ = vpt p l (i + 1) (τ ^ p) := by
  funext l'
  rw [Pi.smul_apply, nsmul_eq_mul, mul_comm]
  ext j
  cases j with
  | zero => simp [WittVector.mul_charP_coeff_zero, coeff_verschiebungPoint]
  | succ j =>
    rw [WittVector.mul_charP_coeff_succ, coeff_verschiebungPoint, coeff_verschiebungPoint]
    simp [(Fact.out : p.Prime).ne_zero]

theorem ev_verschiebungPoint (v : Var dep) (m : ℕ) (T : O A dep) :
    ev A dep (vpt p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) T = Polynomial.expand A m (axis v T) := by
  have : ev A dep (vpt p v.1.1 v.1.2 (Polynomial.X ^ m : Polynomial A)) =
      (Polynomial.expand A m).comp (axis v) := by
    refine algHom_ext fun u => ?_
    have hu : (u.1.1 = v.1.1 ∧ u.1.2 = v.1.2) ↔ u = v := by
      rw [← Prod.ext_iff]
      exact Subtype.ext_iff.symm
    rw [ev_X, coeff_verschiebungPoint, AlgHom.comp_apply, axis, aeval_X]
    simp only [hu]
    split_ifs <;> simp
  rw [this, AlgHom.comp_apply]

omit [DecidableEq ι] in
theorem ev_nsmul {S : Type} [CommRing S] [Algebra A S] {T : O A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : Pt p ι S, ev A dep (x + y) T = ev A dep x T * ev A dep y T) (x : Pt p ι S) (k : ℕ) :
    ev A dep (k • x) T = ev A dep x T ^ k := by
  induction k with
  | zero => rw [zero_smul, ev_zero_point, h0, map_one, pow_zero]
  | succ k ih => rw [succ_nsmul, h, ih, pow_succ]

theorem coeff_ev_verschiebungPoint_succ [CharP A p] {T : O A dep} (h0 : constantCoeff T = 1)
    (h : ∀ x y : Pt p ι (Polynomial A), ev A dep (x + y) T = ev A dep x T * ev A dep y T) (v : Var dep) (s : ℕ) :
    (ev A dep (vpt p v.1.1 (v.1.2 + 1) (Polynomial.X ^ p : Polynomial A)) T).coeff (s * p) =
      T.coeff (Finsupp.single v s) ^ p := by
  have h1 := ev_verschiebungPoint (p := p) v 1 T
  rw [pow_one, Polynomial.expand_one] at h1
  rw [← nsmul_verschiebungPoint, ev_nsmul h0 h, h1, ← Polynomial.map_frobenius_expand, Polynomial.coeff_map,
    Polynomial.coeff_expand_mul (Fact.out : p.Prime).pos, coeff_axis, frobenius_def]

theorem ev_verschiebungPoint_top {S : Type} [CommRing S] [Algebra A S] (l : ι) (τ : S) (T : O A dep) :
    ev A dep (vpt p l (dep l) τ) T = algebraMap A S (constantCoeff T) := by
  have : ev A dep (vpt p l (dep l) τ) = ev A dep (0 : Pt p ι S) := by
    refine algHom_ext fun u => ?_
    rw [ev_X, ev_X, coeff_verschiebungPoint, ite_eq_right]
    · simp
    · rintro ⟨rfl, h⟩
      exact u.2.ne h
  rw [this, ev_zero_point]

end AbcFoundations.WittJets.WittPolynomials.PolyRep
