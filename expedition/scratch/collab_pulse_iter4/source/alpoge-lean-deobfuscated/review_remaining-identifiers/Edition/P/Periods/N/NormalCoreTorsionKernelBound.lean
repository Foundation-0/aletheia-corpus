/- Reading edition
Relates scaled theta functions to characteristic coordinates, proves lattice invariance
properties, and bounds the index of a normal subgroup fixing torsion via the factorial
bound on normal cores.
-/

import P.Periods.A.ArithmeticThetaSystemHomomorphisms
import P.Periods.C.ConcreteEstimateInterfaces
import P.Periods.S.SemilinearGaloisActionOnThetaSections
import P.Periods.T.TorsionFieldDegreeBounds

namespace PeriodLatticeRealization.ConcreteEstimates

open Transcendence.K Torsion5 Module ArithmeticThetaSystem

namespace NormalTorsionKernel

variable {g k N : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ}

theorem scaled_theta_eq_coord_index (b : LayeredIndex (Fin g) N) : scaledThetaCoordinate N X.Ω b = scaledTranslatedTheta X.Ω N (hpq2 b) := by
  funext a
  have e : withTensor (hpq2 b) = point2 b := by ext <;> simp [withTensor, hpq2, point2]
  rw [scaledThetaCoordinate, theta_const_eq_translate X.siegelProof, scaledTranslatedTheta, e]

theorem torsion_char_integral_pairing (N₀ : N ≠ 0) (b : LayeredIndex (Fin g) N) : IsScaledDualVector X.lattice N (hpq2 b) := fun l hl => by
  obtain ⟨z, hz⟩ := LatticeResidues.symplectic_pairing_integral (LatticeResidues.nsmul_torsion_rep_mem N₀ b) (X.le hl)
  exact ⟨z, by
    rw [← hz, hyPolar, hyPolar, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_dotProduct, ← smul_sub, nsmul_eq_mul]⟩

theorem scaled_theta_invariant_form (N₀ : N ≠ 0) (hN : Even N) (b : LayeredIndex (Fin g) N) :
    IsLatticeSection X.Ω X.lattice (N ^ 2) (scaledThetaCoordinate N X.Ω b) :=
  scaled_theta_eq_coord_index b ▸ scaled_theta_is_lattice_section hN (torsion_char_integral_pairing N₀ b)

theorem exists_subgroup_fixing_torsion (X : ArithmeticThetaSystem g k Γ) {n : ℕ} (n₀ : n ≠ 0) :
    ∃ H : Subgroup Γ, H.index ≠ 0 ∧ H.index ≤ ((n * k) ^ (2 * g)).factorial ∧
      ∀ σ ∈ H, ∀ y, n • y = 0 → X.action σ y = y := by
  let T := {y : RatCharSpace (Fin g) ⧸ X.lattice | n • y = 0}
  have : Finite T := Set.finite_of_encard_le_coe (X.torsion_encard_le n₀)
  have card : Nat.card T ≤ (n * k) ^ (2 * g) := by
    have := X.torsion_encard_le n₀
    rw [← Set.Finite.cast_ncard_eq ‹Finite T›] at this
    exact_mod_cast this
  let : MulAction Γ T :=
    { smul σ y := ⟨X.action σ y.1, (map_nsmul _ _ _).symm.trans (by rw [y.2, map_zero])⟩
      one_smul y := Subtype.ext congr($(map_one X.action) y.1)
      mul_smul σ τ y := Subtype.ext congr($(map_mul X.action σ τ) y.1) }
  refine ⟨(MulAction.toPermHom Γ T).ker, ?_, ?_, fun σ h y hy => congr(($h ⟨y, hy⟩).1)⟩
  · rw [Subgroup.index_ker]
    exact Nat.card_pos.ne'
  · rw [Subgroup.index_ker]
    exact (Subgroup.card_le_card_group _).trans (Nat.card_perm.trans_le (Nat.factorial_le card))

theorem normal_core_index_dvd_factorial {G : Type*} [Group G] (H : Subgroup G) (h : H.index ≠ 0) :
    H.normalCore.index ∣ H.index.factorial := by
  have : Finite (G ⧸ H) := Nat.finite_of_card_ne_zero h
  rw [Subgroup.normalCore_eq_ker, Subgroup.index_ker, Subgroup.index_eq_card, ← Nat.card_perm]
  exact Subgroup.card_subgroup_dvd_card _

end NormalTorsionKernel

open NormalTorsionKernel in
theorem exists_normal_torsion_kernel : NormalTorsionKernel := by
  unfold NormalTorsionKernel forallSystems
  intro g k Γ X N N₀ hN
  have k₀ := X.ne_zero
  obtain ⟨H, H₀, H₁, fix⟩ := exists_subgroup_fixing_torsion X (n := 2 * (N ^ 2 * k ^ 2) ^ 2) (by positivity)
  have hScalar : ∀ σ ∈ H, ∃ c : ℂ, c ≠ 0 ∧
      ∀ b, ConjugateOnRationalClasses σ.1 (X.action σ) (scaledThetaCoordinate N X.Ω b) (c • scaledThetaCoordinate N X.Ω b) := fun σ hσ => by
    obtain ⟨c, c₀, hc⟩ := exists_eigenvalue_of_fixing_torsion (σ := σ) N₀ hN (fix σ hσ)
    exact ⟨c, c₀, fun b => by rw [scaled_theta_eq_coord_index]; exact hc _ (torsion_char_integral_pairing N₀ b)⟩
  have ne : ∀ a, ∃ b, scaledThetaCoordinate N X.Ω b a ≠ 0 := fun a => by
    by_contra! h
    exact trivialAbelianVariety_ne_zero X.siegelProof hN N₀ ((N : ℝ) • a) (funext h)
  refine ⟨⟨N₀, hN, scaled_theta_invariant_form N₀ hN, H, H₀, hScalar⟩, ne, fun d Γ₀ hd => ?_⟩
  have i₀ : (H.map Γ.subtype).index ≠ 0 := by
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero H₀ Γ₀
  have dvd := normal_core_index_dvd_factorial _ i₀
  have c₀ : (H.map Γ.subtype).normalCore.index ≠ 0 := ne_zero_of_dvd_ne_zero (Nat.factorial_ne_zero _) dvd
  have c₁ : (H.map Γ.subtype).normalCore.index ≤ (d * fixedClassDegreeFactorial g k N).factorial := by
    refine (Nat.le_of_dvd (Nat.factorial_pos _) dvd).trans (Nat.factorial_le ?_)
    rw [Subgroup.index_map_subtype, mul_comm]
    exact Nat.mul_le_mul hd H₁
  obtain ⟨L, _, _, -, i, hcLe, mem, -⟩ := exists_galois_field_of_normal_subgroup _ c₀
  refine ⟨L, _, ‹_›, i, hcLe.trans c₁, fun a ha => ?_⟩
  obtain ⟨b₀, h₀⟩ := ne a
  have fixed (b) : ∀ τ ∈ (H.map Γ.subtype).normalCore,
      τ (scaledThetaCoordinate N X.Ω b a / scaledThetaCoordinate N X.Ω b₀ a) = scaledThetaCoordinate N X.Ω b a / scaledThetaCoordinate N X.Ω b₀ a := by
    intro τ hτ
    obtain ⟨σ, hσ, rfl⟩ := Subgroup.mem_map.1 (Subgroup.normalCore_le _ hτ)
    obtain ⟨c, c₀, hc⟩ := hScalar σ hσ
    obtain ⟨κ, hKappaNe, hκ⟩ := ha σ N N₀ hN
    have e (b') : σ.1 (scaledThetaCoordinate N X.Ω b' a) = κ * (c • scaledThetaCoordinate N X.Ω b') a :=
      hκ _ _ (scaled_theta_invariant_form N₀ hN b')
        ((latticeSectionSpace X.Ω X.lattice (N ^ 2)).smul_mem c (scaled_theta_invariant_form N₀ hN b')) (hc b')
    rw [Subgroup.coe_subtype, map_div₀, e, e, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      mul_div_mul_left _ _ hKappaNe, mul_div_mul_left _ _ c₀]
  choose y hy using fun b => mem _ (fixed b)
  refine ⟨y, scaledThetaCoordinate N X.Ω b₀ a, h₀, funext fun b => ?_⟩
  rw [Pi.smul_apply, Function.comp_apply, hy, smul_eq_mul]
  field_simp

end PeriodLatticeRealization.ConcreteEstimates
