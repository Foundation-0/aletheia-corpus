/- Reading edition
Establishes the Galois property of the algebraic closure, identifies invariant algebraic
integers, and proves transitivity on prime ideals above the same base prime.
-/

import P.AdditionalResults.A.AlgebraicNumberInertiaPredicates

namespace Hypotheses.GaloisActionOnAlgIntegers

open NumberField IntermediateField AbelianVarietyArithmetic
section
variable (k : Type) [Field k] [NumberField k] [Algebra k AlgNumbers]

theorem twoVarietyResultProof : IsGalois k AlgNumbers := by
  have : Algebra.IsAlgebraic ℚ AlgNumbers := AlgebraicClosure.isAlgebraic ℚ
  have : IsAlgClosure k AlgNumbers := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := ℚ) k⟩
  exact IsAlgClosure.isGalois k AlgNumbers

instance : SMulCommClass (AlgNumbers ≃ₐ[k] AlgNumbers) (𝓞 k) (𝓞 AlgNumbers) := ⟨fun g a x => RingOfIntegers.ext (by
  rw [Algebra.smul_def, Algebra.smul_def]
  change g (algebraMap k AlgNumbers a * x) = algebraMap k AlgNumbers a * g x
  rw [map_mul, g.commutes])⟩

theorem invariant : Algebra.IsInvariant (𝓞 k) (𝓞 AlgNumbers) (AlgNumbers ≃ₐ[k] AlgNumbers) := ⟨fun x hx => by
  have := twoVarietyResultProof k
  have h1 : (x : AlgNumbers) ∈ (⊥ : IntermediateField k AlgNumbers) := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup ⊥, mem_fixedField_iff]
    exact fun g _ => congrArg Subtype.val (hx g)
  obtain ⟨q, hq⟩ := mem_bot.1 h1
  have h2 : IsIntegral ℤ q :=
    (isIntegral_algHom_iff (algebraMap k AlgNumbers).toIntAlgHom (algebraMap k AlgNumbers).injective).1
      (hq ▸ x.isIntegral_coe : IsIntegral ℤ (algebraMap k AlgNumbers q))
  exact ⟨⟨q, h2⟩, RingOfIntegers.ext hq⟩⟩

theorem exists_galois_conj_of_under_eq (P Q : Ideal (𝓞 AlgNumbers)) [P.IsPrime] [Q.IsPrime]
    (h : P.under (𝓞 k) = Q.under (𝓞 k)) :
    ∃ g : AlgNumbers ≃ₐ[k] AlgNumbers, ∀ x : 𝓞 AlgNumbers, x ∈ Q ↔ g • x ∈ P := by
  have := twoVarietyResultProof k
  have := invariant k
  let _ : TopologicalSpace (𝓞 AlgNumbers) := ⊥
  have : DiscreteTopology (𝓞 AlgNumbers) := ⟨rfl⟩
  have : ContinuousSMul (AlgNumbers ≃ₐ[k] AlgNumbers) (𝓞 AlgNumbers) := continuousSMul_iff_stabilizer_isOpen.2 fun x => by
    convert stabilizer_isOpen_of_isIntegral (K := k) (x : AlgNumbers) using 2
    ext g
    exact RingOfIntegers.ext_iff
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq_of_profinite
    (G := AlgNumbers ≃ₐ[k] AlgNumbers) P Q h
  exact ⟨g⁻¹, fun x => by rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem]⟩

variable {p : ℕ} [hp : Fact p.Prime] (e : AlgNumbers →+* PadicAlgCl p)
end

variable {p p' : ℕ} [Fact p.Prime] [Fact p'.Prime] {e : AlgNumbers →+* PadicAlgCl p} {e' : AlgNumbers →+* PadicAlgCl p'}
end Hypotheses.GaloisActionOnAlgIntegers
