module

public import AbcConjecture.Foundations.JetTheory.PowerMap.FiniteSums
public import AbcConjecture.Foundations.JetTheory.Bands.Profile
public import AbcConjecture.Foundations.Preliminaries.ConeSums.FiniteSums

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.PowerMap
open HCone Member
variable {p : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} {L : Type}

theorem mapF_finsetBoxSum {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K} (φ : M.toPP.Hom N.toPP) (h) (s : Finset L) (u : L → M.F) :
    FiniteLengthSystem.mapFiltration₂ φ h (finsetBoxSum s u) = finsetBoxSum s fun l => FiniteLengthSystem.mapFiltration₂ φ h (u l) := by
  unfold finsetBoxSum
  induction s.toList with
  | nil => exact mapFiltration_zero₃ φ h
  | cons a l ih => rw [List.map_cons, List.foldr_cons, mapFiltration_box₂, ih, List.map_cons, List.foldr_cons]

theorem bands_F (B : Bands p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (d : Vec p) :
    B.F γ d = FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) ((B.B.prof ⟨γ, hγ⟩).F d) := dite_eq_left hγ
theorem bands_H (B : Bands p M) {γ : ℝ → ℝ≥0} (hγ : IsBoundedBorelProfile p γ) (φ : Form p) :
    B.H γ φ = FiniteLengthSystem.mapFiltration₂ B.φ (B.lg Unit) ((B.B.prof ⟨γ, hγ⟩).H φ) := dite_eq_left hγ

theorem exists_res (B : Bands p M) (ι : ℕ ↪ ℕ) : ∃ B' : Bands p M, ∀ γ, IsBoundedBorelProfile p γ →
    (∀ d, B'.F γ d = B.F γ (upV ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (upF ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, _, B.B.res B.mass ι, B.φ, B.lg⟩, fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩
  · rw [bands_F _ hγ, bands_F _ hγ]
    exact congrArg (fun X : Member _ => FiniteLengthSystem.mapFiltration₂ B.φ _ (X.F d)) (B.B.res_profile_eq_res B.mass ι ⟨γ, hγ⟩)
  · rw [bands_H _ hγ, bands_H _ hγ]
    exact congrArg (fun X : Member _ => FiniteLengthSystem.mapFiltration₂ B.φ _ (X.H φ)) (B.B.res_profile_eq_res B.mass ι ⟨γ, hγ⟩)

def turn {c : ℝ≥0} (hc : 0 < c) (γ : BoundedBorelProfile (p := p)) : BoundedBorelProfile (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ rot p c), (isProfile₂_rot (p := p) γ.2 hc).smul _⟩

theorem turn_zpow {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : BoundedBorelProfile (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (turn hc γ).1 μ = 0 ∨ ∃ n : ℤ, (turn hc γ).1 μ = μ * (p : ℝ) ^ n := by
  have e : (turn hc γ).1 μ = c⁻¹ * I.indicator Real.toNNReal (rot p c μ) := congrArg (c⁻¹ * ·) (h _)
  by_cases hI : rot p c μ ∈ I
  · refine .inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have : (c : ℝ) ≠ 0 := NNReal.coe_ne_zero.2 hc.ne'
    rw [e, Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv,
      Real.coe_toNNReal _ (zero_le_one.trans (rot_mem_of_mem (NNReal.coe_pos.2 hc) hμ).1), rot, zpow_neg]
    field_simp
  · exact .inl (by rw [e, Set.indicator_of_notMem hI, mul_zero])

theorem integral_turn {c : ℝ≥0} (hc : 0 < c) (γ γ' : BoundedBorelProfile (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (rot p c) =
      n * ∫ μ, ((turn hc γ).1 μ * (turn hc γ').1 μ : ℝ) ∂m := by
  have meas : Measurable fun μ => (γ.1 μ * γ'.1 μ : ℝ) := γ.2.1.coe_nnreal_real.mul γ'.2.1.coe_nnreal_real
  rw [integral_smul_nnreal_measure, integral_map (measurable_rot _).aemeasurable meas.aestronglyMeasurable,
    NNReal.smul_def, smul_eq_mul, NNReal.coe_mul, mul_assoc, ← integral_const_mul]
  refine congrArg _ (integral_congr_ae (.of_forall fun μ => ?_))
  simp only [turn, Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_pow, Function.comp_apply]
  ring

theorem exists_power (B : Bands p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : Apart t) {c : ℝ≥0}
    (hc : 0 < c) :
    ∃ B' : Bands p M, ∀ γ, IsBoundedBorelProfile p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • finsetBoxSum Finset.univ fun l => B.F (γ ∘ rot p c) (upV (t l) d)) ∧
      ∀ φ, FinForm p φ → B'.H γ φ = c⁻¹ • finsetBoxSum Finset.univ fun l => B.H (γ ∘ rot p c) (upF (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := exists_diag (p := p) ht Finset.univ
  let Y : BoundedBorelProfile → L → Member (B.a.comp δ) := fun γ => block ht hδ (B.B.prof (turn hc γ))
  have compat : ∀ γ γ' l l', Compat (Y γ l) (Y γ' l') := fun γ γ' => compat_block_block ht hδ (B.B.compat _ _)
  have prod : ∀ γ γ' l l', ipL (Y γ l) (Y γ' l') =
      if l = l' then ∫ μ, ((turn hc γ).1 μ * (turn hc γ').1 μ : ℝ) ∂B.B.m else 0 := fun γ γ' l l' => by
    rw [lineInner_block ht hδ (B.B.compat _ _), B.B.ip_eq]
  choose Z hF hH hV hU using fun γ => exists_sum B.mass (Y γ (Classical.arbitrary L)) (Y γ) (compat γ γ)
  have half : ∀ γ γ' l, Compat (Y γ l) (Z γ') := fun γ γ' l => (hV γ' _ fun l' => compat γ' γ l' l).1.symm
  have := B.B.fin
  let S := bandSystemOfInnerProducts Z (((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • B.B.m.map (rot p c))
    (by rw [Measure.smul_apply, map_rot_compl B.B.supp (NNReal.coe_pos.2 hc), _root_.smul_zero])
    (fun γ γ' => (hV γ _ (half γ γ')).1) (fun γ γ' => ?_)
    fun I γ hγ => hU γ (fun l l' ne => by rw [prod, ite_eq_right ne]) fun l => ?_
  · refine ⟨⟨B.M₀, B.mass, _, _, S, B.φ, B.lg⟩, fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩
    · rw [bands_F _ hγ, smul_finsetBoxSum]
      refine (congrArg _ (hF ⟨γ, hγ⟩ d)).trans ((mapF_finsetBoxSum _ _ _ _).trans (finsetBoxSum_congr₃ fun l _ => ?_))
      exact (bands_F B (turn hc ⟨γ, hγ⟩).2 _).symm.trans (B.F_smul (isProfile₂_rot hγ hc) _ (up_ne_zero hd))
    · rw [bands_H _ hγ, smul_finsetBoxSum]
      refine (congrArg _ (hH ⟨γ, hγ⟩ φ)).trans ((mapF_finsetBoxSum _ _ _ _).trans (finsetBoxSum_congr₃ fun l _ => ?_))
      exact (bands_H B (turn hc ⟨γ, hγ⟩).2 _).symm.trans (B.H_smul (isProfile₂_rot hγ hc) _ (hφ.upF _))
  · have one : ∀ l, ipL (Y γ l) (Z γ') = ∫ μ, ((turn hc γ).1 μ * (turn hc γ').1 μ : ℝ) ∂B.B.m := fun l => by
      rw [ipL, coneInner_comm]
      refine (hV γ' _ fun l' => compat γ' γ l' l).2.trans ?_
      simp only [prod, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_comm]
    rw [(hV γ _ (half γ γ')).2, integral_turn hc]
    simp only [one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, NNReal.coe_natCast]
  · exact (B.B.unstable_of_zpow B.mass _ fun μ => turn_zpow hc hγ).res B.mass (t l)

end AbcFoundations.JetTheory.PowerMap
