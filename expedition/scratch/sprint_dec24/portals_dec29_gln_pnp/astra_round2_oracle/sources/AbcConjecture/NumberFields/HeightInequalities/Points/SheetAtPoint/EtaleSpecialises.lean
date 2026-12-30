import AbcConjecture.NumberFields.HeightInequalities.Points.SheetAtPoint.Statements.Generic
import AbcConjecture.NumberFields.HeightInequalities.Towers.NormalFields.SheetAtPointGeneric

noncomputable section
namespace AbcNumberFields.Extra.Points.ComponentAtPointOf
open MvPolynomial AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four AbcNumberFields.V.Four.SheetAtPointGeneric
open AbcNumberFields.V.EffSharp.Adjunction (subst)

namespace EtaleSpecialises

theorem evalAt_algebraMap_eq_aeval_subst {F γ ι S : Type} [Field F] [CommRing S] [Algebra F S] (c : γ → F) (t : ι → S)
    (f : MvPolynomial (γ ⊕ ι) ℤ) : evalAt (algebraMap F S ∘ c) t f = aeval t (subst c f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [evalAt, subst]
  | add p q hp hq => simp only [subst, map_add] at *; rw [hp, hq]
  | mul_X p k hp =>
    rcases k with k | k <;> simp [evalAt, subst] at hp ⊢ <;> rw [hp]

end EtaleSpecialises

open EtaleSpecialises in
theorem etaleSpecialises : EtaleSpecialises := by
  intro F γ ι K _ _ _ _ _ A φ c cA hcA hφc T ρ xA x hφx hzero hx
  classical
  let J : {i // i ∉ T} → {i // i ∉ T} → A := fun i l => evalAt cA xA (pderiv (.inr l.1) (ρ i.1))
  have hval : ∀ {S : Type} [Field S] [Algebra F S] (y : ι → S) (i l : ι),
      aeval y (pderiv l (subst c (ρ i))) = evalAt (algebraMap F S ∘ c) y (pderiv (.inr l) (ρ i)) := by
    intro S _ _ y i l; rw [evalAt_algebraMap_eq_aeval_subst, subst_pderiv]
  have hK : ∀ i l, (A.subtype (J i l) : K) = aeval (fun l => (xA l : K)) (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hval, map_evalAt]
    have e1 : (A.subtype ∘ cA) = algebraMap F K ∘ c := funext hcA
    rw [e1]; rfl
  have hQ : ∀ i l, φ (J i l) = aeval x (pderiv l.1 (subst c (ρ i.1))) := by
    intro i l
    simp only [J]; rw [hval, map_evalAt]
    have e1 : (φ ∘ cA) = algebraMap F F ∘ c := funext fun k => by simp [hφc k]
    have e2 : (φ ∘ xA) = x := funext hφx
    rw [e1, e2]
  have hsum : ∀ (v : {i // i ∉ T} → F) (a : ι → F),
      ∑ l, (if h : l ∈ T then 0 else v ⟨l, h⟩) * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [dite_eq_left i.2, zero_mul]), zero_add]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [dite_eq_right l.2]
  have hsumK : ∀ (v : ι → K) (a : ι → K), (∀ l ∈ T, v l = 0) →
      ∑ l, v l * a l = ∑ l : {i // i ∉ T}, v l * a l := by
    intro v a hvT
    rw [← Fintype.sum_subtype_add_sum_subtype (· ∈ T)]
    rw [Finset.sum_eq_zero (fun i _ => by rw [hvT i i.2, zero_mul]), zero_add]
  have hdet : (Matrix.of fun i l => φ (J i l)).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, hJv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    have hv0 := hx.2 (fun l => if h : l ∈ T then 0 else v ⟨l, h⟩) (fun l hl => by simp [hl]) (fun i hi => by
      rw [hsum]
      have h1 := congrFun hJv ⟨i, hi⟩
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, hQ, Pi.zero_apply] at h1
      rw [← h1]; exact Finset.sum_congr rfl fun l _ => mul_comm _ _)
    apply hv; funext l
    simpa [dite_eq_right l.2] using congrFun hv0 l.1
  have hdetK : (Matrix.of fun i l => (J i l : K)).det ≠ 0 := by
    have e : (Matrix.of fun i l => (J i l : K)).det = A.subtype (Matrix.of J).det := by
      rw [RingHom.map_det]; rfl
    have e' : φ (Matrix.of J).det = (Matrix.of fun i l => φ (J i l)).det := by
      rw [RingHom.map_det]; rfl
    rw [e]; intro h0; apply hdet; rw [← e']
    have : (Matrix.of J).det = 0 := Subtype.ext (by simpa using h0)
    rw [this, map_zero]
  refine ⟨hzero, fun v hvT hv => ?_⟩
  have hw := Matrix.eq_zero_of_mulVec_eq_zero hdetK (v := fun l : {i // i ∉ T} => v l) (funext fun i => by
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    have h1 := hv i.1 i.2
    rw [hsumK v _ hvT] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_comm, ← hK]; rfl)
  funext l
  by_cases hl : l ∈ T
  · exact hvT l hl
  · exact congrFun hw ⟨l, hl⟩

end AbcNumberFields.Extra.Points.ComponentAtPointOf
