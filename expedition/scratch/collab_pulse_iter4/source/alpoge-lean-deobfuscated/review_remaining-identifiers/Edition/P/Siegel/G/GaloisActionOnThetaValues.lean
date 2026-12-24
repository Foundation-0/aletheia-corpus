/- Reading edition
Extends field embeddings to complex automorphisms, shows theta values depend on
characteristics modulo a level, and describes automorphism images of theta values via
root-of-unity twisted characteristic changes.
-/

import P.Siegel.T.ThetaCharacteristicCongruences
import P.Siegel.S.SymplecticPairingAndLogRatio

set_option autoImplicit false
noncomputable section
namespace Siegel2.FrobeniusInputs
open Matrix Complex Siegel2.CongruenceAndGaloisLifting
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open Siegel2.uniformHeightOrSubspace
open Siegel2.FrobeniusProjectiveFiltration (baseKernel)

theorem finrank_le_card_of_embedding_labels {E L D : Type} [Field E] [Field L] [Algebra E L] [CharZero E] [IsAlgClosed L] [Fintype D]
    (K : IntermediateField E L) [FiniteDimensional E K] (P : (K →ₐ[E] L) → D → Prop) (h1 : ∀ ι, ∃ d, P ι d)
    (h2 : ∀ ι ι' d, P ι d → P ι' d → ι = ι') : Module.finrank E K ≤ Fintype.card D := by
  choose f hf using h1
  rw [← AlgHom.card E K L]
  exact Fintype.card_le_of_injective f fun a b e => h2 a b _ (hf a) (e ▸ hf b)
theorem exists_complex_aut_extending (aut : F.domainAutomorphismProperties) {K : Type} [Field K] [Countable K] (a b : K →+* ℂ) :
    ∃ s : ℂ ≃+* ℂ, ∀ x, s (a x) = b x := by
  obtain ⟨s, hs⟩ := (aut a.fieldRange a.rangeRestrictFieldEquiv.symm.injective.countable).1
    (b.comp a.rangeRestrictFieldEquiv.symm.toRingHom)
  exact ⟨s, fun x => (hs (a.rangeRestrictFieldEquiv x)).trans
    (congrArg b (a.rangeRestrictFieldEquiv.symm_apply_apply x))⟩
theorem theta_value_congr_of_dvd_sub (t0 : ThetaTranslationAndLevelMonotonicity) {M l : ℕ} (relativeMass : 0 < l) (c₀ : LayeredIndex g M) (τ : CoordinateFamily g) {a b : AuxVar2 g}
    (h : ∀ i, ((32 * l ^ 2 : ℕ) : ℤ) ∣ a i - b i) : modular_uniform_below_budget l c₀ τ a = modular_uniform_below_budget l c₀ τ b := by
  rw [modular_uniform_below_budget, modular_uniform_below_budget, shifted_eq_eval_div, shifted_eq_eval_div, thetaValue_congr_two_mul_sq t0 (by omega) fun i => Dvd.dvd.trans ⟨1, by push_cast; ring⟩ (h i)]
theorem rootOfUnity_eq_ex_pow {l : ℕ} (n : ℤ) : intToComplex (2 * l) n = ex (1 / (32 * l ^ 2 : ℕ)) ^ n := by
  rw [intToComplex, ex, ex, ← exp_int_mul]
  congr 1; push_cast; ring
abbrev Datum2 (g M l : ℕ) := Fin (8 * M ^ 2) × (SymplecticIndex g × SymplecticIndex g → Fin (32 * l ^ 2))
def slotDegree {M l : ℕ} (c₀ : LayeredIndex g M) (τ : CoordinateFamily g) (d : Datum2 g M l) (a : AuxVar2 g) : ℂ :=
  ex (1 / (8 * M ^ 2)) ^ d.1.1 * modular_uniform_below_budget l c₀ τ ((Matrix.of fun i j => ((d.2 (i, j)).1 : ℤ)) *ᵥ a)
theorem exists_galois_slot_formula (theta_values_galois_transform : GaloisConjugationStatement) (t0 : ThetaTranslationAndLevelMonotonicity) {M l : ℕ} (lv : logT g M) (relativeMass : 0 < l) {c₀ : LayeredIndex g M} {τ : CoordinateFamily g}
    (h : τ ∈ siegelProof g) (n0 : thetaConstantAtLevel M τ c₀ ≠ 0) {σ : ℂ ≃+* ℂ} (z : σ (ex (1 / (8 * M ^ 2))) = ex (1 / (8 * M ^ 2)))
    (r : ∀ c, σ (valueRatio M c₀ τ c) = valueRatio M c₀ τ c) : ∃ d : Datum2 g M l, ∀ a, σ (modular_uniform_below_budget l c₀ τ a) = slotDegree c₀ τ d a := by
  have M0 : 0 < M := lv.2.1.elim fun _ h => h.1.1
  have hExpPos : 0 < 8 * M ^ 2 := by positivity
  have hPlaceLPos : 0 < 32 * l ^ 2 := by positivity
  obtain ⟨u, -, -, k, hk⟩ := theta_values_galois_transform g M lv σ c₀ τ h τ h n0 z r
  have hExpPowEqOne : ex (1 / (8 * M ^ 2)) ^ (8 * M ^ 2) = 1 := by exact_mod_cast (isPrimitiveRoot_ex_inv hExpPos).pow_eq_one
  replace hk := hk l _ hPlaceLPos dvd_rfl
  generalize u _ = A at hk
  have hEmodNonneg : ∀ x : ℤ, 0 ≤ x % (32 * l ^ 2 : ℕ) := fun x => Int.emod_nonneg _ (by positivity)
  refine ⟨(⟨_, Nat.mod_lt k hExpPos⟩, fun p => ⟨(A p.1 p.2 % (32 * l ^ 2 : ℕ)).toNat,
    (Int.toNat_lt (hEmodNonneg _)).2 (Int.emod_lt_of_pos _ (by positivity))⟩), fun a => ?_⟩
  rw [hk, slotDegree, ← pow_eq_pow_mod k hExpPowEqOne]
  refine congrArg _ (theta_value_congr_of_dvd_sub t0 relativeMass _ _ (dvd_mulVec_sub_of_congr (fun i j => ?_) a))
  rw [Matrix.sub_apply, of_apply, Int.toNat_of_nonneg (hEmodNonneg _)]
  exact Int.dvd_self_sub_emod

theorem exists_theta_constant_bound (theta_values_galois_transform : GaloisConjugationStatement) (aut : F.domainAutomorphismProperties) (t0 : ThetaTranslationAndLevelMonotonicity) : BoundedDegreeAlgebraicRelations := by
  intro g M m n lv
  refine ⟨1 + (7 + ((8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)) + (8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)))), ?_⟩
  intro L _ _ _ I c₀ S X Z T ξ ev N l G weightedMonomial hTwoLeX relativeMass ⟨⟨s1, s2, n1, hSupEqMax, hSplit, hSumEq⟩, hMemRoots, hSymp⟩
  have hPlaceLPos : 0 < 32 * l ^ 2 := by positivity
  have : NeZero (32 * l ^ 2) := ⟨hPlaceLPos.ne'⟩
  have pr := isPrimitiveRoot_ex_inv hPlaceLPos
  have al : Algebra.IsAlgebraic (baseKernel T) L := weightedMonomial.basis.isAlgebraic_field
  have hFieldCountable : Countable (baseKernel T) := Cardinal.mk_le_aleph0_iff.1 ((IntermediateField.cardinalMk_adjoin_le ℚ _).trans
    (sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range T).le_aleph0) le_rfl))
  have hCountable : Countable L := Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max (baseKernel T) L).trans
    (max_le Cardinal.mk_le_aleph0 le_rfl))
  have f1 : (Set.range G.ζ).Finite := (Set.finite_range fun i : Fin (32 * l ^ 2) => G.ζ i.1).subset (by
    rintro _ ⟨k, rfl⟩
    obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := ex (1 / (32 * l ^ 2 : ℕ)) ^ k) (by
      rw [← zpow_natCast, ← _root_.zpow_mul, mul_comm k, _root_.zpow_mul, zpow_natCast, pr.pow_eq_one, _root_.one_zpow])
    exact ⟨⟨i, hi⟩, G.j.injective (by rw [hMemRoots, hMemRoots, rootOfUnity_eq_ex_pow, rootOfUnity_eq_ex_pow, zpow_natCast, e])⟩)
  have f2 : ∀ (U : AuxVar2 g → L) τ, (∀ a, G.j (U a) = modular_uniform_below_budget l c₀ τ a) → (Set.range U).Finite := fun U τ h =>
    ValuationGaloisDescent.range_finite_of_periodic U (N := (32 * l ^ 2 : ℕ)) (by positivity) fun a b => G.j.injective (by
      rw [h, h]; exact theta_value_congr_of_dvd_sub t0 relativeMass _ _ fun i => ⟨b i, by simp⟩)
  have hFiniteUnion := ((f1.union (f2 _ _ fun a => (hSymp a).1)).union (f2 _ _ fun a => (hSymp a).2)).to_subtype
  let E := IntermediateField.adjoin (baseKernel T) (Set.range ξ)
  let K := IntermediateField.adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have e : G.K T ξ = K.restrictScalars (baseKernel T) := by
    rw [IntermediateField.adjoin_adjoin_left, GeneralPosition2.K, ← Set.union_assoc, ← Set.union_assoc]
  have hFiniteDimE : FiniteDimensional (baseKernel T) E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral
  have hFiniteDimK : FiniteDimensional E K :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (al.isAlgebraic x).isIntegral.tower_top
  have sub := IntermediateField.subset_adjoin E (Set.range G.ζ ∪ Set.range G.U ∪ Set.range G.U')
  have rk := finrank_le_card_of_embedding_labels (D := Fin (32 * l ^ 2) × Datum2 g M l × Datum2 g M l) K (fun ι d =>
      (∀ k h, G.j (ι ⟨G.ζ k, h⟩) = (ex (1 / (32 * l ^ 2 : ℕ)) ^ d.1.1) ^ k) ∧
      (∀ a h, G.j (ι ⟨G.U a, h⟩) = slotDegree c₀ G.τ d.2.1 a) ∧ ∀ a h, G.j (ι ⟨G.U' a, h⟩) = slotDegree c₀ G.τ' d.2.2 a)
    (fun ι => by
      obtain ⟨s, hs⟩ := exists_complex_aut_extending aut (G.j.comp K.val.toRingHom) (G.j.comp ι.toRingHom)
      replace hs : ∀ x h, G.j (ι ⟨x, h⟩) = s (G.j x) := fun x h => (hs ⟨x, h⟩).symm
      have fx : ∀ i, s (G.j (ξ i)) = G.j (ξ i) := fun i => by
        have m : ξ i ∈ E := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
        exact (hs _ (K.algebraMap_mem ⟨_, m⟩)).symm.trans (congrArg G.j (ι.commutes ⟨_, m⟩))
      obtain ⟨d, hd⟩ := exists_galois_slot_formula theta_values_galois_transform t0 lv relativeMass s1 n1 (σ := s) (hSplit ▸ fx _) fun c => (hSumEq c).1 ▸ fx _
      obtain ⟨d', hd'⟩ := exists_galois_slot_formula theta_values_galois_transform t0 lv relativeMass s2 hSupEqMax (σ := s) (hSplit ▸ fx _) fun c => (hSumEq c).2 ▸ fx _
      obtain ⟨i, hi, e⟩ := pr.eq_pow_of_pow_eq_one (ξ := s (ex (1 / (32 * l ^ 2 : ℕ)))) (by
        rw [← map_pow, pr.pow_eq_one, map_one])
      exact ⟨(⟨i, hi⟩, d, d'), fun k h => by rw [hs, hMemRoots, rootOfUnity_eq_ex_pow, map_zpow₀, e],
        fun a h => by rw [hs, (hSymp a).1, hd], fun a h => by rw [hs, (hSymp a).2, hd']⟩)
    fun ι ι' d h h' => IntermediateField.algHom_ext_of_eq_adjoin E rfl (by
      rintro _ ((⟨k, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      exacts [G.j.injective ((h.1 _ _).trans (h'.1 _ _).symm), G.j.injective ((h.2.1 _ _).trans (h'.2.1 _ _).symm),
        G.j.injective ((h.2.2 _ _).trans (h'.2.2 _ _).symm)])
  rw [e]
  refine ⟨FiniteDimensional.trans (baseKernel T) E K, (Module.finrank_mul_finrank (baseKernel T) E K).ge.trans ?_⟩
  have hSqLePowSeven : 32 * l ^ 2 ≤ (X + l) ^ 7 := by
    rw [show (X + l) ^ 7 = (X + l) ^ 5 * (X + l) ^ 2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (show 2 ≤ X + l by omega) 5) (Nat.pow_le_pow_left (by omega) 2)
  have hCardBound : Fintype.card (Datum2 g M l) ≤ (X + l) ^ (8 * M ^ 2 + 7 * Fintype.card (SymplecticIndex g × SymplecticIndex g)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, pow_add, pow_mul _ 7]
    exact Nat.mul_le_mul (Nat.lt_pow_self (by omega)).le (Nat.pow_le_pow_left hSqLePowSeven _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_prod] at rk
  rw [pow_add, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul (weightedMonomial.rank.trans (by omega)) (rk.trans (Nat.mul_le_mul hSqLePowSeven (Nat.mul_le_mul hCardBound hCardBound)))

end Siegel2.FrobeniusInputs
