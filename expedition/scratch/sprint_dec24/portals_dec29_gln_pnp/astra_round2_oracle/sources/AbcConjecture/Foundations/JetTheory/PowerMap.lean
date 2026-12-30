module

public import AbcConjecture.Foundations.JetTheory.Digits
public import AbcConjecture.Foundations.JetTheory.PowerMap.Rotation
import AbcConjecture.Foundations.JetTheory.PowerMap.HaarMeasure
import AbcConjecture.Foundations.JetTheory.PowerMap.Main
import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p} [W.IsDense]

omit [W.IsDense] in
private theorem exists_chart (D : Digits W) {σ : Type} [Fintype σ] [DecidableEq σ] {E : σ → NameSampleSpace → ZMod p}
    (hE : Unif fun ω α => E α ω) {n : σ → ℕ} (hn : Function.Injective n) :
    ∃ g : Ren, ∀ γ, IsBoundedBorelProfile p γ → ∀ α, g • D.band γ (coord p (n α)) = D.band γ (E α) := by
  have names := unif_coord (Fact.out : p.Prime).two_le ⟨n, hn⟩
  obtain ⟨g, hg⟩ := conj' names.1 hE.1 fun c => (names.2 c).trans (hE.2 c).symm
  exact ⟨g, fun γ hγ α => (D.eqv γ hγ g _ ((unif_pi_iff.1 names).1 α)).trans
    (congrArg _ (funext fun ω => congrFun (congrFun hg ω) α))⟩

set_option linter.unusedSectionVars false in
theorem Digits.power (D : Digits W) {σ : Type} [Fintype σ] [DecidableEq σ] (q : σ → ℕ) (hq : ∀ α, 0 < q α)
    {E : σ → NameSampleSpace → ZMod p} {E' : (Σ α, Fin (q α)) → NameSampleSpace → ZMod p} (hE : Unif fun ω α => E α ω)
    (hE' : Unif fun ω a => E' a ω) : ∃ (M₀ : FiniteLengthSystem.{0} (Kb p)) (φ ψ : M₀.toPP.Hom W.M.toPP)
      (hφ : ∀ S : M₀.Sub Unit, FiniteLengthSystem.lg (M := W.M) (φ.app Unit S) = FiniteLengthSystem.lg S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteLengthSystem.lg (M := W.M) (ψ.app Unit S) = FiniteLengthSystem.lg S)
      (x x' : σ × {γ : ℝ → ℝ≥0 // IsBoundedBorelProfile p γ} → M₀.F), Fil.Comm x x' ∧ ∀ α γ,
        FiniteLengthSystem.mapFiltration₂ φ hφ (x (α, γ)) = D.band γ.1 (E α) ∧ FiniteLengthSystem.mapFiltration₂ ψ hψ (x (α, γ)) =
          (NNReal.sqrt (q α))⁻¹ • finsetBoxSum Finset.univ fun l => D.band (γ.1 ∘ rot p √(q α)) (E' ⟨α, l⟩) := by
  obtain ⟨s, hs⟩ := PowerMap.exists_apart σ
  obtain ⟨t, ht⟩ := PowerMap.exists_apart (Σ α, Fin (q α))
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, x', comm, h⟩ := PowerMap.powerMap_band_names hq hs ht D
  obtain ⟨g, hg⟩ := exists_chart D hE hs.injective
  obtain ⟨g', hg'⟩ := exists_chart D hE' ht.injective
  refine ⟨M₀, (W.act.hom g).comp φ, (W.act.hom g').comp ψ, fun S => (W.act_length g Unit _).trans (hφ S),
    fun S => (W.act_length g' Unit _).trans (hψ S), x, x', comm, fun α γ => ⟨?_, ?_⟩⟩
  · exact (congrArg (g • ·) (h α γ).1).trans (hg _ γ.2 α)
  · refine (congrArg (g' • ·) (h α γ).2).trans ?_
    have pos : 0 < √(q α) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hq α))
    simp only [smul_comm g', renaming_smul_finsetBoxSum, hg' _ (PowerMap.isProfile₂_rot γ.2 pos)]
theorem eq_logMeasure_of_rotation (hp : 3 ≤ p) (m : Measure ℝ) [IsFiniteMeasure m] (h0 : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
    (h1 : m.real Set.univ = Real.log p) (h : m.map (rot p √2) = m) : m = logMeasure₂ p :=
  PowerMap.eq_logMeasure hp m h0 h1 h

private theorem unif_digit (n : ℕ) : Unif (coord p n) :=
  (unif_pi_iff.1 (unif_coord (Fact.out : p.Prime).two_le ⟨fun _ : Unit => n, fun _ _ _ => rfl⟩)).1 ()
private theorem unif_two : Unif fun ω (l : Fin 2) => coord p l ω :=
  unif_coord (Fact.out : p.Prime).two_le Fin.valEmbedding

private theorem nrm_two (D : Digits W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) :
    nrm (finsetBoxSum Finset.univ fun l : Fin 2 => D.band γ (coord p l)) ^ 2 = 2 * ∫ μ, (γ μ * γ μ : ℝ) ∂D.m := by
  obtain ⟨𝒦, flat, mem, -⟩ := D.flat unif_two
  have orth : ip (D.band γ (coord p 0)) (D.band γ (coord p 1)) = 0 := by
    have := (D.B PowerMap.all).inner_F_F_eq_zero_of_linearIndependent hγ hγ (PowerMap.indep_e zero_ne_one)
    rwa [D.link _ _ _ hγ (e_ne_zero _), D.link _ _ _ hγ (e_ne_zero _), e, e, form_single, form_single] at this
  have rest : ((Finset.univ : Finset (Fin 2)).erase 0).erase 1 = ∅ := by decide
  rw [flat.finsetBoxSum_two₂ zero_ne_one fun l => mem γ l hγ, rest, finsetBoxSum_empty₃, box_zero, nrm_box_sq, ← coneInner_self, ← coneInner_self,
    D.inner_band_eq_integral hγ hγ (unif_digit _), D.inner_band_eq_integral hγ hγ (unif_digit _)]
  exact (congrArg (_ + 2 * ·) orth).trans (by ring)

private theorem integral_rot (D : Digits W) {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) :
    ∫ μ, (γ μ * γ μ : ℝ) ∂D.m = ∫ μ, (γ (rot p √2 μ) * γ (rot p √2 μ) : ℝ) ∂D.m := by
  obtain ⟨M₀, φ, ψ, hφ, hψ, x, -, -, h⟩ := D.power (fun _ : Unit => 2) (fun _ => two_pos) (E := fun _ => coord p 0)
    (E' := fun a => coord p a.2) ((unif_digit 0).comp (balanced_equiv (Equiv.funUnique Unit _).symm))
    (unif_two.comp (balanced_equiv ((Equiv.uniqueSigma fun _ : Unit => Fin 2).symm.arrowCongr (Equiv.refl _))))
  have e := congrArg (· ^ 2) ((norm_mapFiltration₂ φ hφ (x ((), ⟨γ, hγ⟩))).trans (norm_mapFiltration₂ ψ hψ _).symm)
  rw [(h () ⟨γ, hγ⟩).1, (h () ⟨γ, hγ⟩).2] at e
  simp only [Nat.cast_ofNat] at e
  rw [← coneInner_self, D.inner_band_eq_integral hγ hγ (unif_digit 0), nrm_smul, mul_pow, nrm_two D (PowerMap.isProfile₂_rot hγ (by positivity))] at e
  simpa using e

theorem Digits.m_log (D : Digits W) (hp : 3 ≤ p) : D.m = logMeasure₂ p := by
  obtain ⟨fin, supp, mass⟩ := D.m_mass
  refine eq_logMeasure_of_rotation hp D.m supp mass (Measure.ext fun A hA => ?_)
  have sq : ∀ μ, ((A.indicator fun _ => (1 : ℝ≥0)) μ * (A.indicator fun _ => (1 : ℝ≥0)) μ : ℝ) =
      A.indicator 1 μ := fun μ => by by_cases h : μ ∈ A <;> simp [h]
  have := integral_rot D ((IsBoundedBorelProfile.const 1).indicator hA)
  simp only [sq] at this
  rw [integral_indicator_one hA] at this
  rw [Measure.map_apply (PowerMap.measurable_rot _) hA, ← measureReal_eq_measureReal_iff, this,
    ← integral_indicator_one (PowerMap.measurable_rot _ hA)]
  rfl

end AbcFoundations.JetTheory
