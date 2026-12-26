/- Reading edition
Proves monotonicity of approximation predicates, the zero-weight case, invariance under
renaming groups and reindexing, scale enlargement, and derivation of the existence
statement from integer lift data.
-/

module
public import P.AuxiliaryBounds.N.NumberFieldWeightedApproximationConditions
public import P.AuxiliaryBounds.C.ConePointAlgebraicIdentities
public import P.AuxiliaryBounds.C.ConeSumMomentsAndDistances
public import P.AuxiliaryBounds.U.UniformPrimeProfileBounds
import P.Auxiliary.F.FiniteBoxSumsAndGramPairings
import P.AuxiliaryBounds.N.NondegenerateFamiliesAndWeightedSupport

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem Setup2.HasWeightedApproxAtRadius.mono {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → SampleDomain → 𝓞 L} {R R' B B' e e' : ℝ} (h : w.HasWeightedApproxAtRadius ω S n a V R B e) (hR : R ≤ R') (hB : B ≤ B')
    (he : e ≤ e') : w.HasWeightedApproxAtRadius ω S n a V R' B' e' := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  exact ⟨y, f, hy.mono hR hB, hf, hs.trans he, hd⟩

theorem Setup2.HasWeightedApprox.mono {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    {V : σ → SampleDomain → 𝓞 L} {B B' e e' : ℝ} (h : w.HasWeightedApprox ω S n a V B e) (hB : B ≤ B') (he : e ≤ e') :
    w.HasWeightedApprox ω S n a V B' e' := by
  exact ZeroEstimates.Field.Quantitative2.Setup2.HasWeightedApproxAtRadius.mono (w := w) h le_rfl hB he

theorem Setup2.approx_zero_weights (w : Setup2 L) (ω : PrimeWeights2) {S : ℝ} (hS : 0 ≤ S) (n : ℕ) (V : σ → SampleDomain → 𝓞 L) :
    w.HasWeightedApprox ω S n 0 V 0 0 := by
  refine ⟨0, fun _ => 0, (show w.IsRat (0 : w.W.M.F) 0 0 from Ext.IsRat.topPath ..).mono (pow_nonneg hS 3) le_rfl,
    fun _ => le_rfl, by simp, ?_⟩
  intro P hP E hE
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hz : w.toBase5.coneSum2 P n ((0 : Nat.Primes → σ → ℕ → ℝ → ℝ≥0) P) E = 0 := w.toBase5.conePoint_zero_profile P h7 hE.1
  rw [hz]
  show norm2 (w.reduce2 P 0) ≤ 0
  unfold Setup2.reduce2
  split_ifs with hSp
  · rw [(w.degree_reduce _ 0).2, normOf_zero]
  · rw [normOf_zero]

private theorem bounds_rename_inv (w : Setup2 L) {P : Nat.Primes} {n : ℕ} {τ : ℝ}
    {E : σ → SampleDomain → ZMod ((P : ℕ) ^ n)} {V : σ → SampleDomain → 𝓞 L} (hV : ∀ α, Loc (V α)) (g : RenamingGroup)
    (h : w.Bounds5 P n τ E fun α => rename2 g (V α)) : w.Bounds5 P n τ (fun α => rename2 g⁻¹ (E α)) V := by
  refine ⟨h.1.rename2 g⁻¹, fun α => ?_⟩
  have hE : Loc (E α) := Loc.comp h.1.1 fun v => v α
  have hA : Loc fun o => E α o ≠ w.primePowerReduction P n (rename2 g (V α) o) := by
    obtain ⟨I, hI⟩ := hE
    obtain ⟨J, hJ⟩ := (hV α).rename2 g
    refine ⟨I ∪ J, fun o o' ho => ?_⟩
    have h1 : E α o = E α o' := hI fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inl hi)
    have h2 : rename2 g (V α) o = rename2 g (V α) o' :=
      hJ fun i hi => ho i (by simp only [Finset.coe_union, Set.mem_union]; exact Or.inr hi)
    simp only [h1, h2]
  have e : (fun o => rename2 g⁻¹ (E α) o ≠ w.primePowerReduction P n (V α o)) =
      rename2 g⁻¹ (fun o => E α o ≠ w.primePowerReduction P n (rename2 g (V α) o)) := by
    conv_lhs => rw [← Locality.rename_rename_inv g⁻¹ (V α), inv_inv]
    rfl
  rw [e, prob_rename g⁻¹ hA]
  exact h.2 α

theorem Setup2.HasWeightedApprox.move {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) (hω : w.Support2 ω) {V : σ → SampleDomain → 𝓞 L} (hV : ∀ α, Loc (V α)) {B e : ℝ}
    (h : w.HasWeightedApprox ω S n a V B e) (g : RenamingGroup) : w.HasWeightedApprox ω S n a (fun α => rename2 g (V α)) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨w.W.modularAction g y, f, hy.modularAction g, hf, hs, fun P hP E hE => ?_⟩
  have hSp : P ∈ w.SubFamily := hω hP
  have hRenameE := bounds_rename_inv w hV g hE
  have hm : g • w.toBase5.coneSum2 P n (a P) (fun α => rename2 g⁻¹ (E α)) = w.toBase5.coneSum2 P n (a P) E := by
    rw [w.toBase5.smul_conePoint_eq_rename P (ω.primeGe P hP) (hst.1 P hP).1 g hRenameE.1]
    simp only [Locality.rename_rename_inv]
  have hr : w.reduce2 P (w.W.modularAction g y) = g • w.reduce2 P y := by
    unfold Setup2.reduce2
    rw [dif_pos hSp, dif_pos hSp, LocalExpansionData.reduce_action]
    rfl
  rw [hr, ← hm]
  exact (_root_.dist_smul g _ _).trans_le (hd P hP _ hRenameE)

theorem Setup2.has_of_integer_lift_approx {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) (hω : w.Support2 ω) {β : L ≃ₐ[ℚ] L} {q : σ → ℕ} [∀ α, NeZero (q α)]
    {X : (α : σ) → SampleDomain → ResidueVector w.D (q α)} (hX : Uniform2 fun o α => X α o) {B e : ℝ}
    (h : w.HasWeightedApprox ω S n a (fun α => w.galoisIntegerLift β (X α)) B e) : w.Has2 ω S n a β q B e := by
  intro X' hX'
  obtain ⟨g, hg⟩ := Uniform2.conj hX hX'
  have hV : ∀ α, Loc (w.galoisIntegerLift β (X α)) := fun α => by
    obtain ⟨I, hI⟩ := Loc.comp hX.1 fun v => v α
    exact ⟨I, fun o o' ho => by
      have h' : X α o = X α o' := hI ho
      show lift2 (w.galoisConjugateBasis β) (X α o) = lift2 (w.galoisConjugateBasis β) (X α o')
      rw [h']⟩
  have key := Setup2.HasWeightedApprox.move hst hω hV h g
  have e : (fun α o => lift2 (w.galoisConjugateBasis β) (X' α o)) = fun α => rename2 g (w.galoisIntegerLift β (X α)) := by
    funext α
    have hx : X' α = fun o => (rename2 g fun o α => X α o) o α := by rw [hg]
    rw [hx]
    rfl
  rw [e]
  exact key

theorem Setup2.HasWeightedApprox.reindex3 {w : Setup2 L} {ω : PrimeWeights2} {S : ℝ} {n : ℕ} {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0}
    (hst : HasUniformProfileBounds ω S n a) {V : σ → SampleDomain → 𝓞 L} {B e : ℝ} (h : w.HasWeightedApprox ω S n a V B e) {σ' : Type} [Fintype σ']
    [DecidableEq σ'] (eq : σ ≃ σ') :
    w.HasWeightedApprox ω S n (fun P => a P ∘ eq.symm) (V ∘ eq.symm) B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  refine ⟨y, f, hy, hf, hs, fun P hP E hE => ?_⟩
  have h7 : 7 ≤ (P : ℕ) := ω.primeGe P hP
  have hReindexE : w.Bounds5 P n (tau2 S) (fun α => E (eq α)) V :=
    ⟨Uniform2.reindex3 hE.1 eq.injective, fun α => by simpa using hE.2 (eq α)⟩
  have hm : w.toBase5.coneSum2 P n (a P ∘ eq.symm) E = w.toBase5.coneSum2 P n (a P) fun α => E (eq α) := by
    rw [w.toBase5.conePoint_eq_core_shift P h7, w.toBase5.conePoint_eq_core_shift P h7]
    congr 1
    obtain ⟨ℒ, hLProp, hmem, -, -⟩ := (w.toBase5.sys P h7).exists_flat_subcone_orthogonal_cones (E := fun α o => E α o) hE.1
    have hu : ∀ α', layeredDigitSum (w.toBase5.sys P h7) n ((a P ∘ eq.symm) α') (fun o => E α' o) ∈ ℒ :=
      fun α' => hmem α' _ (Cone.layered_digit_sum_mem_cone _ ((hst.1 P hP).1 _))
    unfold Cone.coneSum2
    rw [← Finset.map_univ_equiv eq, hLProp.cone_sum_map eq.toEmbedding fun i _ => hu _]
    simp
  rw [hm]
  exact hd P hP _ hReindexE

theorem Setup2.HasWeightedApprox.mono_of_one_le {w : Setup2 L} {ω : PrimeWeights2} {S₁ S : ℝ} (h₁ : 1 ≤ S₁) (hSOneLe : S₁ ≤ S) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → SampleDomain → 𝓞 L} {B e : ℝ} (h : w.HasWeightedApprox ω S₁ n a V B e) :
    w.HasWeightedApprox ω S n a V B e := by
  obtain ⟨y, f, hy, hf, hs, hd⟩ := h
  have hS0 : 0 ≤ S₁ := by linarith
  have hτ : tau2 S ≤ tau2 S₁ := by
    unfold tau2
    have h1 : S⁻¹ ≤ S₁⁻¹ := inv_anti₀ (by linarith) hSOneLe
    exact pow_le_pow_left₀ (inv_nonneg.2 (by linarith)) h1 20
  refine ⟨y, f, hy.mono (pow_le_pow_left₀ hS0 hSOneLe 3) le_rfl, hf, hs, fun P hP E hE => ?_⟩
  exact hd P hP E ⟨hE.1, fun α => (hE.2 α).trans hτ⟩

end ZeroEstimates.Field.Quantitative2
