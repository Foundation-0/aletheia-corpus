module
public import AbcConjecture.NumberFields.Vojta.Cover.Statement
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.Polynomial.Vieta

@[expose] public section

noncomputable section
namespace AbcNumberFields.V.Cover.WeightSum
open Polynomial

theorem map_weight {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A) (i : Fin N) :
    f (weight ε i) = weight (fun j => f (ε j)) i := by
  have hg : (∏ j, (X - C (ε j))).map f = ∏ j, (X - C (f (ε j))) := by
    simp [Polynomial.map_prod]
  simp only [weight, map_mul, ← hg, derivative_map, eval_map, eval₂_hom]

theorem map_coeff_prod_X_sub_C {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {N : ℕ} (ε : Fin N → A)
    (j : ℕ) : f ((∏ i, (X - C (ε i))).coeff j) = (∏ i, (X - C (f (ε i)))).coeff j := by
  rw [← coeff_map]
  simp [Polynomial.map_prod]

theorem weight_comp_perm {S : Type} [CommRing S] {N : ℕ} (ε : Fin N → S) (σ : Equiv.Perm (Fin N)) (i : Fin N) :
    weight (fun j => ε (σ j)) i = weight ε (σ i) := by
  have h : ∏ j, (X - C (ε (σ j))) = ∏ j, (X - C (ε j)) := Equiv.prod_comp σ fun j => X - C (ε j)
  simp only [weight, h]

theorem coeff_prod_X_sub_X {N : ℕ} (j : ℕ) (hj : j ≤ N) :
    (∏ i : Fin N, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j =
      (-1) ^ (N - j) * MvPolynomial.esymm (Fin N) ℤ (N - j) := by
  have h := Multiset.prod_X_sub_C_coeff
    (Finset.univ.val.map (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ)) (k := j) (by simpa using hj)
  simp only [Multiset.map_map, Multiset.card_map, Finset.card_val, Finset.card_univ, Fintype.card_fin] at h
  rw [MvPolynomial.esymm_eq_multiset_esymm, ← h]
  rfl

end AbcNumberFields.V.Cover.WeightSum

namespace AbcNumberFields.V.Cover
open Polynomial WeightSum

theorem weightSum : WeightSum := by
  intro N E
  let P : MvPolynomial (Fin N) ℤ := ∑ i, weight MvPolynomial.X i ^ E
  have hsymm : P ∈ MvPolynomial.symmetricSubalgebra (Fin N) ℤ := by
    rw [MvPolynomial.mem_symmetricSubalgebra]
    intro σ
    have hw : ∀ i, MvPolynomial.rename ⇑σ (weight (MvPolynomial.X : Fin N → MvPolynomial (Fin N) ℤ) i) =
        weight MvPolynomial.X (σ i) := by
      intro i
      have h := map_weight (MvPolynomial.rename ⇑σ : MvPolynomial (Fin N) ℤ →ₐ[ℤ] MvPolynomial (Fin N) ℤ).toRingHom
        MvPolynomial.X i
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.rename_X] at h
      rw [h]
      exact weight_comp_perm MvPolynomial.X σ i
    simp only [P, map_sum, map_pow, hw]
    exact Equiv.sum_comp σ fun i => weight MvPolynomial.X i ^ E
  obtain ⟨ρ, hρ⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin N) (R := ℤ) (n := N) (by simp) ⟨P, hsymm⟩
  have hval : (MvPolynomial.symmetricSubalgebra (Fin N) ℤ).val.comp (MvPolynomial.esymmAlgHom (Fin N) ℤ N) =
      MvPolynomial.aeval fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    ext i
    simp [MvPolynomial.esymmAlgHom]
  have hρ' : MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1)) ρ = P := by
    rw [← hval, AlgHom.comp_apply, hρ]
    rfl
  let c : Fin N → MvPolynomial (Fin N) ℤ := fun j =>
    (∏ i, (X - C (MvPolynomial.X i : MvPolynomial (Fin N) ℤ))).coeff j
  have hc : ∀ i : Fin N, (-1) ^ ((i : ℕ) + 1) * c (Fin.rev i) = MvPolynomial.esymm (Fin N) ℤ ((i : ℕ) + 1) := by
    intro i
    have h1 : N - (Fin.rev i : ℕ) = (i : ℕ) + 1 := by
      rw [Fin.val_rev]
      omega
    simp only [c, coeff_prod_X_sub_X _ (Fin.rev i).isLt.le, h1, ← mul_assoc, ← mul_pow]
    simp
  let τ : MvPolynomial (Fin N) ℤ :=
    MvPolynomial.aeval (fun i : Fin N => (-1) ^ ((i : ℕ) + 1) * MvPolynomial.X (Fin.rev i)) ρ
  have hτ : MvPolynomial.aeval c τ = P := by
    rw [← hρ', ← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    simp only [map_mul, map_pow, map_neg, map_one, MvPolynomial.aeval_X, hc]
  refine ⟨τ, fun S _ ε => ?_⟩
  have hcε : (fun j : Fin N => (∏ i, (X - C (ε i))).coeff j) = fun j => MvPolynomial.aeval ε (c j) := by
    funext j
    have h := map_coeff_prod_X_sub_C (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom
      MvPolynomial.X j
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
    exact h.symm
  rw [hcε, ← MvPolynomial.comp_aeval, AlgHom.comp_apply, hτ]
  simp only [P, map_sum, map_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h := map_weight (MvPolynomial.aeval ε : MvPolynomial (Fin N) ℤ →ₐ[ℤ] S).toRingHom MvPolynomial.X i
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_X] at h
  rw [h]

end AbcNumberFields.V.Cover
