module

public import AbcConjecture.Foundations.WittJets.LengthDimension.Defs
public import AbcConjecture.Foundations.WittJets.LengthDimension.TranslationCoefficients.VectorPolynomials

@[expose] public section

noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.TranslationCoeffs
open FiniteLengthSystem PP MvPolynomial

section grading
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K} {ι : Type} (G : Grd M ι)

theorem eq_sum_blocks (t : M.toPP.defEnd) : t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, G.π h' * t * G.π h := by
  have h1 : ∑ h ∈ G.π.support, G.π h = 1 := G.total
  simp only [← Finset.mul_sum, ← Finset.sum_mul, h1, mul_one, one_mul]

theorem eq_zero_of_blocks {t : M.toPP.defEnd} (h : ∀ h' h, G.π h' * t * G.π h = 0) : t = 0 := by
  rw [eq_sum_blocks G t]
  simp only [h, Finset.sum_const_zero]

theorem exists_middle {a b : M.toPP.defEnd} {h' h : ι} (hne : G.π h' * (a * b) * G.π h ≠ 0) :
    ∃ k, G.π h' * a * G.π k ≠ 0 ∧ G.π k * b * G.π h ≠ 0 := by
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e : G.π h' * (a * b) * G.π h = ∑ k ∈ G.π.support, (G.π h' * a * G.π k) * (G.π k * b * G.π h) := by
    have : ∀ k, (G.π h' * a * G.π k) * (G.π k * b * G.π h) = G.π h' * a * (G.π k * G.π k) * (b * G.π h) :=
      fun k => by simp only [mul_assoc]
    simp only [this, G.idem, ← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]
    simp only [mul_assoc]
  rw [e] at hne
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact ⟨k, left_ne_zero_of_mul hk, right_ne_zero_of_mul hk⟩

theorem mul_proj_eq_proj_mul {t : M.toPP.defEnd} {S S' : Set ι} (hS : ∀ h' h, G.π h' * t * G.π h ≠ 0 → (h ∈ S ↔ h' ∈ S')) :
    t * G.pr S = G.pr S' * t := by
  classical
  have h1 : ∑ k ∈ G.π.support, G.π k = 1 := G.total
  have e₁ : t * G.pr S = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h ∈ S then G.π h' * t * G.π h else 0 := by
    rw [← one_mul (t * _), ← h1, Finset.sum_mul]
    refine Finset.sum_congr rfl fun h' _ => ?_
    simp only [Grd.pr, Finsupp.sum, Finset.mul_sum, mul_ite, mul_zero, mul_assoc]
  have e₂ : G.pr S' * t = ∑ h' ∈ G.π.support, ∑ h ∈ G.π.support, if h' ∈ S' then G.π h' * t * G.π h else 0 := by
    rw [← mul_one (_ * t), ← h1, Finset.mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun h _ => ?_
    simp only [Grd.pr, Finsupp.sum, Finset.sum_mul, ite_mul, zero_mul]
  rw [e₁, e₂]
  refine Finset.sum_congr rfl fun h' _ => Finset.sum_congr rfl fun h _ => ?_
  by_cases h0 : G.π h' * t * G.π h = 0
  · simp only [h0, ite_self]
  · simp only [hS h' h h0]
end grading

variable {B : Type} [DecidableEq B] {p : ℕ} [Fact p.Prime] {j : B → ℕ} {M : FiniteLengthSystem.{0} (PrimeFieldClosure₂ p)} {c : ℕ}
  (w : Window M j c)

abbrev cut (l r : M.toPP.defEnd) : M.toPP.defEnd →ₗ[PrimeFieldClosure₂ p] M.toPP.defEnd :=
  LinearMap.mulRight (PrimeFieldClosure₂ p) r ∘ₗ LinearMap.mulLeft (PrimeFieldClosure₂ p) l

theorem cut_apply (l r a : M.toPP.defEnd) : cut l r a = l * a * r := rfl

theorem le_of_inv_ne {ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)} {h h' : B → ℕ} (hne : w.G.π h' * (w.U ε)⁻¹.1 * w.G.π h ≠ 0) (β : B) :
    h β ≤ h' β := by
  by_contra hlt
  rw [w.inv_eq] at hne
  refine hne (map_vectorEval_mem (N := ⊥) (cut (w.G.π h') (w.G.π h)) (x := w.co') (fun a => ?_) ε)
  by_contra ha
  have e := w.hom a h h' (Or.inr ha) β
  have := Nat.mul_lt_mul_of_pos_right (not_le.1 hlt) (pow_pos (Fact.out : p.Prime).pos (j β))
  omega

def col (I : WittPolynomials.Mon (blockDepth₂ j)) : WittPolynomials.Mon (blockDepth₂ j) →₀ WittPolynomials.Mon (blockDepth₂ j) →₀ M.toPP.defEnd :=
  ∑ a ∈ w.co'.support, ∑ b ∈ w.co.support, shift p a (monomial (b + I) (1 : PrimeFieldClosure₂ p)) (w.co' a * w.co b)

theorem value_value_column (I : WittPolynomials.Mon (blockDepth₂ j)) (ξ ε : WittPolynomials.Pt p B (PrimeFieldClosure₂ p)) :
    vl ξ (vl ε (col w I)) = mv (ξ + ε) I • ((w.U ξ)⁻¹ * w.U (ξ + ε)).1 := by
  rw [Units.val_mul, w.inv_eq, w.U_eq]
  simp only [col, map_sum, vectorPolyValue_shift, pv, WittPolynomials.val, Finsupp.sum, Finset.sum_mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have e : (monomial (b + I) 1 : WittPolynomials.O (PrimeFieldClosure₂ p) (blockDepth₂ j)) = monomial b 1 * monomial I 1 := by
    rw [monomial_mul_monomial, one_mul]
  rw [smul_mul_smul_comm, smul_smul, e, map_mul]
  congr 1
  ring

theorem col_hom {I J I' : WittPolynomials.Mon (blockDepth₂ j)} {h h' : B → ℕ} (hne : w.G.π h' * col w I J I' * w.G.π h ≠ 0) (β : B) :
    h' β * p ^ j β + WittPolynomials.tw p I β = h β * p ^ j β + WittPolynomials.tw p I' β + WittPolynomials.tw p J β := by
  simp only [col, Finsupp.coe_finsetSum, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul] at hne
  obtain ⟨a, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  obtain ⟨b, -, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have e := congrFun (tw_shift fun h0 => hne (by rw [h0, mul_zero, zero_mul])) β
  have hab : w.G.π h' * (w.co' a * w.co b) * w.G.π h ≠ 0 := fun h0 => hne (by
    rw [shift_apply, mul_smul_comm, smul_mul_assoc, h0, smul_zero])
  obtain ⟨k, hk', hk⟩ := exists_middle w.G hab
  have e₁ := w.hom a k h' (Or.inr hk') β
  have e₂ := w.hom b h k (Or.inl hk) β
  simp only [tw_add, Pi.add_apply] at e
  omega

theorem col_eq_zero {I I' : WittPolynomials.Mon (blockDepth₂ j)} {β : B} (hI : WittPolynomials.tw p I β + c * p ^ j β < WittPolynomials.tw p I' β)
    (J : WittPolynomials.Mon (blockDepth₂ j)) : col w I J I' = 0 := by
  refine coeff_eq_zero (p := p) (Finsupp.lapply (R := PrimeFieldClosure₂ p) I') (fun ε => ?_) J
  suffices hz : (w.U ε)⁻¹.1 * vl ε (col w I) I' = 0 from (Units.mul_right_eq_zero _).1 hz
  refine eq_zero_of_blocks w.G fun h' h => ?_
  rw [← mul_assoc]
  by_cases hc : h β + c < h' β
  ·
    refine coeff_eq_zero (p := p) (cut (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h)) (fun ξ => ?_) I'
    have e := w.cocycleProjectionEqZero ξ ε h h' β hc
    rw [value_value_column, map_smul]
    refine smul_eq_zero_of_right _ ?_
    simpa only [cut_apply, Units.val_mul, mul_assoc] using e
  ·
    refine map_vectorEval_mem (N := ⊥) (cut (w.G.π h' * (w.U ε)⁻¹.1) (w.G.π h) ∘ₗ Finsupp.lapply I') (fun J => ?_) ε
    by_contra hne
    have hne' : w.G.π h' * ((w.U ε)⁻¹.1 * col w I J I') * w.G.π h ≠ 0 := by rwa [← mul_assoc]
    obtain ⟨k, hk', hk⟩ := exists_middle w.G hne'
    have e := col_hom w hk β
    have hle := Nat.mul_le_mul_right (p ^ j β) ((le_of_inv_ne w hk' β).trans (not_lt.1 hc))
    rw [add_mul] at hle
    omega

end AbcFoundations.WittJets.AutomorphicFormDictionary.TranslationCoeffs
