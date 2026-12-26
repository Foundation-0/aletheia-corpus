/- Reading edition
Proves lattice translation laws for sections, inverse conjugation symmetry, stability of
matching under torsion shifts and uniqueness modulo torsion, assembling packed mask
compatibility from a theta span embedding.
-/

import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.A.ArithmeticThetaSystemHomomorphisms

namespace PeriodLatticeRealization.ConcreteEstimates.PackedMaskCompatible

open Transcendence.K Torsion5 Matrix ArithmeticThetaSystem

variable {g k q r : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {σ : Γ} {F F' : V (Fin g) → ℂ}

theorem map_sub3 (Ω : Matrix (Fin g) (Fin g) ℂ) (x y : V (Fin g)) : remaining_condition Ω (x - y) = remaining_condition Ω x - remaining_condition Ω y := by
  have c (u v : Fin g → ℝ) : hcLe2 (u - v) = hcLe2 u - hcLe2 v := funext fun i => by simp [hcLe2]
  simp only [remaining_condition, Prod.fst_sub, Prod.snd_sub, c, mulVec_sub]
  abel

theorem section_lattice_translate (h : IsLatticeSection X.Ω X.lattice q F) {l : RatCharSpace (Fin g)} (hl : l ∈ X.lattice)
    (x : V (Fin g)) : F (x + withTensor l) = (ex ((q : ℝ) * sym (withTensor l) x))⁻¹ * F x := by
  rw [← congrFun (h.2 l hl) x, translateWitt, inv_mul_cancel_left₀ (PiIExponential.ex_ne_zero _)]

theorem conjugate_inverse_symm (r₀ : r ≠ 0) (hr : Even r) (h : IsLatticeSection X.Ω X.lattice (r ^ 2) F)
    (h' : IsLatticeSection X.Ω X.lattice (r ^ 2) F') (c : ConjugateOnRationalClasses (σ⁻¹).1 (X.action σ⁻¹) F F') :
    ConjugateOnRationalClasses σ.1 (X.action σ) F' F := by
  obtain ⟨F'', h'', c'⟩ := exists_conjugate_section σ r₀ hr h'
  have t := conjugate_comp2 h' h'' c c'
  rw [mul_inv_cancel] at t
  rwa [conjugate_unique_of_section h'' h t (conjugate_one h)] at c'

theorem exists_preimage_galois_value (r₀ : r ≠ 0) (hr : Even r) (h : IsLatticeSection X.Ω X.lattice (r ^ 2) F') :
    ∃ F, IsLatticeSection X.Ω X.lattice (r ^ 2) F ∧ ConjugateOnRationalClasses σ.1 (X.action σ) F F' := by
  obtain ⟨F, hF, c⟩ := exists_conjugate_section σ⁻¹ r₀ hr h
  exact ⟨F, hF, conjugate_inverse_symm r₀ hr h hF c⟩

theorem packed_masks_add_periods {a a' p p' : V (Fin g)} (h : X.ValuesConjugate σ a a') (hp : p ∈ X.periodLattice3)
    (hp' : p' ∈ X.periodLattice3) : X.ValuesConjugate σ (a + p) (a' + p') := by
  obtain ⟨l, hl, rfl⟩ := PeriodLatticeRealization.ArithmeticThetaSystem.mem_periodLattice_iff5.1 hp
  obtain ⟨l', hl', rfl⟩ := PeriodLatticeRealization.ArithmeticThetaSystem.mem_periodLattice_iff5.1 hp'
  intro r r₀ hr
  obtain ⟨κ, hKappaNe6, hκ⟩ := h r r₀ hr
  refine ⟨σ.1 (ex (((r ^ 2 : ℕ) : ℝ) * sym (withTensor l) a))⁻¹ * κ * ex (((r ^ 2 : ℕ) : ℝ) * sym (withTensor l') a'),
    mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero (PiIExponential.ex_ne_zero _))) hKappaNe6) (PiIExponential.ex_ne_zero _),
    fun F F' hF hF' c => ?_⟩
  rw [section_lattice_translate hF hl, section_lattice_translate hF' hl', map_mul, hκ F F' hF hF' c, map_inv₀,
    mul_assoc _ (ex _) _, mul_inv_cancel_left₀ (PiIExponential.ex_ne_zero _), mul_assoc]

theorem packed_masks_diff_mem_torsion (hE : ThetaSpanEmbedding) {b a' b' : V (Fin g)} (h : X.ValuesConjugate σ b a') (h' : X.ValuesConjugate σ b b') :
    b' - a' ∈ X.periodLattice3 := by
  obtain ⟨m, ψ, f, Λ, span, emb, hEmb2, hψ⟩ := hE _ _ _ X
  obtain ⟨κ, hKappaNe6, hκ⟩ := h 16 (by norm_num) (by decide)
  obtain ⟨μ, μ₀, hμ⟩ := h' 16 (by norm_num) (by decide)
  have form (i : Fin m) : IsLatticeSection X.Ω X.lattice (16 ^ 2) (ψ i) := by
    have : ψ i ∈ latticeSectionSpace X.Ω X.lattice (16 ^ 2) := span ▸ Submodule.subset_span ⟨i, rfl⟩
    exact this
  have prop : (ψ · a') = (μ / κ) • (ψ · b') := funext fun i => by
    obtain ⟨F, hF, c⟩ := exists_preimage_galois_value (r := 16) (σ := σ) (by norm_num) (by decide) (form i)
    have e := (hκ F (ψ i) hF (form i) c).symm.trans (hμ F (ψ i) hF (form i) c)
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
    linear_combination e
  obtain ⟨ν, hNuMem, hν⟩ := hψ a'
  obtain ⟨ν', hNuMem4, hν'⟩ := hψ b'
  have fib : remaining_condition X.Ω a' - remaining_condition X.Ω b' ∈ Λ := (emb.fibre _ _).1 ⟨ν⁻¹ * (μ / κ) * ν', by
    rw [mul_smul, mul_smul, ← hν', ← prop, hν, inv_smul_smul₀ hNuMem]⟩
  rw [← map_sub3, hEmb2] at fib
  simpa using neg_mem fib

theorem exists_triangular_factorization {a a' : RatCharSpace (Fin g)} (q : ℕ) (ha : X.action σ a = a') : ∃ c : ℂ, c ≠ 0 ∧ ∀ F F',
    IsLatticeSection X.Ω X.lattice q F' → ConjugateOnRationalClasses σ.1 (X.action σ) F F' → σ.1 (F (withTensor a)) = c * F' (withTensor a') := by
  obtain ⟨n, n₀, hn⟩ := X.exists_nsmul_mem a
  have m₁ : 2 * n ≠ 0 := mul_ne_zero two_ne_zero n₀
  obtain ⟨a'', h⟩ := exists_labelSymmetry (X := X) σ m₁ a
  have h₁ := HasLabelSymmetry.of_dvd3 m₁ (one_dvd _) h
  rw [HasLabelSymmetry, Nat.cast_one, inv_one, one_smul, one_smul, ha] at h₁
  obtain ⟨l, hl, rfl⟩ : ∃ l ∈ X.lattice, a'' = a' + l := ⟨_, QuotientAddGroup.eq.1 h₁, (add_neg_cancel_left _ _).symm⟩
  refine ⟨(ex ((q : ℝ) * sym (withTensor l) (withTensor a')))⁻¹, inv_ne_zero (PiIExponential.ex_ne_zero _), fun F F' h' c => ?_⟩
  rw [conj_eval_of_section h' c n₀ hn h, withTensor_add2, section_lattice_translate h' hl]

end PeriodLatticeRealization.ConcreteEstimates.PackedMaskCompatible

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K ArithmeticThetaSystem PackedMaskCompatible

theorem packed_mask_compatible : ThetaSpanEmbedding → PackedMaskCompatible := by
  intro hE g k Γ X σ
  refine ⟨fun a a' b b' h hb => ⟨fun h' => ?_, fun hp => ?_⟩, fun a a' e r r₀ hr => ?_, fun a a' h r r₀ hr => ?_⟩
  · have s := packed_masks_add_periods h hb (zero_mem _)
    rw [add_sub_cancel, add_zero] at s
    exact packed_masks_diff_mem_torsion hE s h'
  · have s := packed_masks_add_periods h hb hp
    rwa [add_sub_cancel, add_sub_cancel] at s
  · obtain ⟨c, c₀, hc⟩ := exists_triangular_factorization (r ^ 2) e
    exact ⟨c, c₀, fun F F' _ h' hFF => hc F F' h' hFF⟩
  · obtain ⟨κ, hKappaNe6, hκ⟩ := h r r₀ hr
    refine ⟨(σ⁻¹).1 κ⁻¹, (map_ne_zero _).2 (inv_ne_zero hKappaNe6), fun F F' hF hF' c => ?_⟩
    have e := hκ F' F hF' hF (conjugate_inverse_symm r₀ hr hF hF' c)
    have e' : F a' = κ⁻¹ * σ.1 (F' a) := by rw [e, inv_mul_cancel_left₀ hKappaNe6]
    rw [e', map_mul]
    congr 1
    show σ.1.symm (σ.1 (F' a)) = F' a
    exact σ.1.symm_apply_apply _

end PeriodLatticeRealization.ConcreteEstimates
