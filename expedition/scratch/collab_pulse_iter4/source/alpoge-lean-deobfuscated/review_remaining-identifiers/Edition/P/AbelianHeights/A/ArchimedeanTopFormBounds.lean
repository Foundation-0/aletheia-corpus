/- Reading edition
Handles the dimension-zero embedding case, transports archimedean top-form values and
regularity along field embeddings, and derives a top-form bound for regular models on
abelian varieties.
-/

module
public import P.AbelianHeights.T.TopFormFinitenessReductions
public import P.AbelianHeights.I.IntegralFunctionsAreConstants

@[expose] public section

noncomputable section
namespace ArithmeticCore.AbelianHeights2.Dual
open Module NumberField Neron2

namespace ArchimedeanTopFormBound

variable {K E : Type} [Field K] [Field E] [Algebra K E]

theorem exists_embedding_of_dim_zero (a : K →+* AlgebraicNumbers3) (hs : Function.Surjective (algebraMap K E)) {g : ℕ} (hg : g = 0)
    (φ : E) (x : Fin g → E) (hφ : φ ≠ 0) :
    ∃ ψ : E →+* AlgebraicNumbers3, IsScalarExtensionCompositum a ψ ∧ isEverywhereRegular (ψ φ) (ψ ∘ x) := by
  subst hg
  let e : K ≃+* E := RingEquiv.ofBijective (algebraMap K E) ⟨(algebraMap K E).injective, hs⟩
  let ψ : E →+* AlgebraicNumbers3 := a.comp e.symm.toRingHom
  have hPsiAlg : ∀ k, ψ (algebraMap K E k) = a k := fun k => by
    simp only [ψ, RingHom.comp_apply]
    congr 1
    exact e.symm_apply_apply k
  have hPsiNe : ψ φ ≠ 0 := (map_ne_zero ψ).mpr hφ
  refine ⟨ψ, ⟨RingHom.ext fun k => hPsiAlg k, ?_, ?_⟩, ?_⟩
  · have h₁ : (algebraMap K E).toAlgebra = ‹Algebra K E› := Algebra.algebra_ext _ _ fun _ => rfl
    have heq : (letI := (algebraMap K E).toAlgebra; letI := (algebraMap AlgebraicNumbers3 AlgebraicNumbers3).toAlgebra
        ∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent AlgebraicNumbers3 (ψ ∘ y)) =
        (∀ (n : ℕ) (y : Fin n → E), LinearIndependent K y → LinearIndependent AlgebraicNumbers3 (ψ ∘ y)) := by
      rw [h₁]
    refine heq.mpr fun n y hy => ?_
    have hfin : finrank K E = 1 :=
      (LinearEquiv.finrank_eq (AlgEquiv.ofBijective (Algebra.ofId K E)
        ⟨(algebraMap K E).injective, hs⟩).toLinearEquiv).symm.trans (Module.finrank_self K)
    haveI : Module.Finite K E := Module.finite_of_finrank_pos (by rw [hfin]; norm_num)
    have hn : n ≤ 1 := by simpa [hfin] using hy.fintype_card_le_finrank
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hn with rfl | rfl
    · exact linearIndependent_empty_type
    · rw [linearIndependent_unique_iff] at hy ⊢
      exact (map_ne_zero ψ).mpr hy
  · exact eq_top_iff.mpr fun z _ => Subfield.subset_closure (Or.inl ⟨z, rfl⟩)
  · refine ⟨(ψ φ)⁻¹, {{1}}, inv_ne_zero hPsiNe, fun O => ⟨{1}, Finset.mem_singleton_self _, by simp⟩,
      fun S hS => ?_⟩
    rw [Finset.mem_singleton] at hS
    subst hS
    refine ⟨1, fun _ => 1, fun _ => ψ ∘ x, fun _ => ⟨by simp, fun i => i.elim0⟩, ?_⟩
    simp [tripleForm, inv_mul_cancel₀ hPsiNe]

section Smoothing

variable {L K F : Type} [Field L] [NumberField L] [Field K] [Algebra L K] [Field F] [Algebra AlgebraicNumbers3 F]
  {a : L →+* AlgebraicNumbers3} {ψ : K →+* F} {g : ℕ}

theorem arch_term_eq_embedded (hL : ModelNormCompat) (hB : CompositumDescent) (hψ : IsScalarExtensionCompositum a ψ) (m : ImportedTopFormModel L K g)
    (σ : AlgebraicNumbers3 →+* ℂ) : m.archSqNorm2 (σ.comp a) = archimedeanFormNorm σ (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  obtain ⟨hbasis, hnorm⟩ := (hL L K g).1 m
  have hNonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  rw [← hnorm (σ.comp a)]
  exact ((hB L K F a ψ hψ g _ _).2 hbasis hNonzero σ).symm

theorem embedded_regular_of_regular (hL : ModelNormCompat) (hB : CompositumDescent) (hψ : IsScalarExtensionCompositum a ψ) (m : ImportedTopFormModel L K g)
    (hm : m.Regular2) : HasPositiveFiniteArchNorms (ψ m.coeff) (fun j => ψ (m.coord j)) := by
  have hNonzero : (m.coeff : K) ≠ 0 := by simpa using m.coeff_ne_zero
  refine ⟨(hB L K F a ψ hψ g (m.coeff : K) _).1.mp ((hL L K g).1 m).1, (map_ne_zero ψ).mpr hNonzero, fun σ => ?_⟩
  rw [← arch_term_eq_embedded hL hB hψ m σ]
  exact hm _

end Smoothing

end ArchimedeanTopFormBound

public theorem archimedean_top_form_bound : ArchimedeanTopFormBoundReduction := by
  intro hAL hAB hCMul hN hS2 hEval hBAux R C C' hFibreInterp hLog K _ A m hm
  obtain ⟨S, hS⟩ := (hS2 K A).2
  have hLogZero := hLog 0 K A S hS m hm
  have hcov : ∃ (F : Type) (_ : Field F) (_ : Algebra AlgebraicNumbers3 F) (ψ : A.functionField2 →+* F),
      IsScalarExtensionCompositum (algebraMap K AlgebraicNumbers3) ψ ∧ isEverywhereRegular (ψ m.coeff) (fun j => ψ (m.coord j)) := by
    rcases Nat.eq_zero_or_pos A.dim with h0 | hg
    · have hs := ((hS2 K A).1 h0).2
      have hNonzero : (m.coeff : A.functionField2) ≠ 0 := by simpa using m.coeff_ne_zero
      obtain ⟨ψ, hψ, hc⟩ := ArchimedeanTopFormBound.exists_embedding_of_dim_zero (algebraMap K AlgebraicNumbers3) hs h0 _
        (fun j => (m.coord j : A.functionField2)) hNonzero
      exact ⟨AlgebraicNumbers3, inferInstance, inferInstance, ψ, hψ, hc⟩
    · obtain ⟨_, τ, μ, u, W, T, hμ, hτ, hW, hu, hzar, -⟩ := hFibreInterp 0 K A
      obtain ⟨F, Ψ, _, _, _, _, ψ, φ₀, x₀, hX0Aux, hPsiSpec, hBaseProp, _c, hψ, hPsiAux, -⟩ :=
        hN A.dim μ 2 two_pos K A (algebraMap K AlgebraicNumbers3) τ u W T hg hμ even_two hτ hW hu hzar
      have hreg := ArchimedeanTopFormBound.embedded_regular_of_regular hAL hAB hψ m hm
      obtain ⟨c₁, hc₁⟩ := (hPsiAux.2.2 _ _).1 hreg
      exact ⟨F, inferInstance, inferInstance, ψ, hψ,
        hCMul.1 F F (AlgHom.id AlgebraicNumbers3 F) A.dim φ₀ x₀ _ _ c₁ hPsiAux.2.1 hc₁⟩
  obtain ⟨F, _, _, ψ, hψ, hc⟩ := hcov
  have hbot := hEval K A.functionField2 F (algebraMap K AlgebraicNumbers3) ψ hψ A.dim m hm hc
  have hd : (0 : ℝ) < finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have htop : m.relFaltingsHeight2 ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top _) hLogZero
  refine ⟨m.relFaltingsHeight2.toReal / finrank ℚ K, ?_, fun H hH => ?_⟩
  · have h : (finrank ℚ K : ℝ) * (m.relFaltingsHeight2.toReal / finrank ℚ K) = m.relFaltingsHeight2.toReal := by
      field_simp
    rw [h, EReal.coe_toReal htop hbot]
  · have hlb := hBAux A.dim K A.functionField2 m H
      (fun y hy => integral_mem_range_algebraMap K A y hy.isIntegral) hm hH
    rw [← EReal.coe_toReal htop hbot, EReal.coe_le_coe_iff] at hlb
    rw [div_le_iff₀ hd]
    linarith

end ArithmeticCore.AbelianHeights2.Dual
