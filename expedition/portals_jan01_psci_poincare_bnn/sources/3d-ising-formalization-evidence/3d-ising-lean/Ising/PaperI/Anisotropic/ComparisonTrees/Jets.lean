import Ising.PaperI.Anisotropic.Transfer.Jets

/-!
# The jets of `𝓕` against those of `𝒫`, `𝒢` and `𝒵` (audit entries CP1, CP2)

`manuscript/ising_obstructions_combined.tex`, l.980-1001 (completion of the proof of Theorem
`aniso:main`). Throughout, `L = Frac ℂ⟦q, u⟧` (`combQA_JetField`), `K = ℂ(q, u)`
(`combQA_ratSubfield`), and `D₁, D₂` are derivations of `L` extending `δ = u ∂_u` and `∂_q`
(hypotheses `h1`, `h2`; such derivations exist by `combQA_jetField_derivations`). For a series
`x`, `x̄` denotes its image in `L`. The germs are `𝓕` (the complexified `equalTransverse`),
`𝒢 = e^𝓕`, `𝒵 = comb_anisoPartition`, `h₀ = elementaryPart₂` and `𝒫 = 𝓕 + h₀`.

* `combQ2A_jets_F_mem_G`, `combQ2A_jets_F_mem_Z` (CP2): every positive-order jet of `𝓕̄` is a
  rational function over `K` of the jets of `𝒢̄` (resp. `𝒵̄`) of no greater order.
* `combQ2A_jets_trdeg_F_le_G`, `combQ2A_jets_trdeg_F_le_Z` (CP2): the bounds
  `trdeg_K K(J_N(𝓕̄)) ≤ trdeg_K K(J_N(𝒢̄)) + 1` and the same with `𝒵̄` (the bound with `𝒫̄` is
  `combQA_trdeg_F_le_P`).
* `combQ2A_jets_quadratic`: the quadratic count `trdeg_K K(J_N(𝓕̄)) = (N + 1)(N + 2)/2`.
* `combQ2A_jets_bound_of_P`, `combQ2A_jets_bound_of_G`, `combQ2A_jets_bound_of_Z`: a
  differential relation for `𝒫`, `𝒢` or `𝒵` gives `trdeg_K K(J_N(𝓕̄)) ≤ C (N + 1) + 1`.
* `combQ2A_jets_P_no_ADE`, `combQ2A_jets_G_no_ADE`, `combQ2A_jets_Z_no_ADE`: the assembled
  contradictions, from `equalTransverse_no_ADE` (no relation for `𝓕`) through
  `combQA_not_PDE_add`, `combQA_not_PDE_exp` and `combQA_not_PDE_exp_add`.

The abstract lemmas of `CombQAJets.lean` are stated for the canonical `ℤ`-algebra structure of a
field; they are applied to `combQA_jet_aux_ofLeibniz D (map_add D) (combQA_jet_aux_leibniz D)`,
which has the same underlying function as `D`.
-/

set_option autoImplicit false

namespace Ising3D

/-- Derivations of `L` extending `δ = u ∂_u` and `∂_q` commute: they commute on `ℂ⟦q, u⟧`. -/
theorem combQ2A_jets_comm (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) (y : combQA_JetField) :
    D₁ (D₂ y) = D₂ (D₁ y) :=
  combQA_jet_aux_comm_of_comm (R := MvPowerSeries (Fin 2) ℂ)
    (combQA_jet_aux_ofLeibniz D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁))
    (combQA_jet_aux_ofLeibniz D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂)) (fun r ↦ by
      change D₁ (D₂ (algebraMap _ combQA_JetField r)) = D₂ (D₁ (algebraMap _ combQA_JetField r))
      rw [h2, h1, h1, h2, combQA_jet_aux_euler_dq_comm]) y

/-- A derivation of `L` extending `δ = u ∂_u` maps `K = ℂ(q, u)` into itself. -/
theorem combQ2A_jets_stable_euler (D₁ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (k : combQA_ratSubfield) :
    D₁ (algebraMap combQA_ratSubfield combQA_JetField k) ∈
      Set.range (algebraMap combQA_ratSubfield combQA_JetField) :=
  combQA_jet_aux_ratSubfield_stable D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁)
    (combQA_jet_aux_euler_poly D₁ h1) k

/-- A derivation of `L` extending `∂_q` maps `K = ℂ(q, u)` into itself. -/
theorem combQ2A_jets_stable_dq (D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G))
    (k : combQA_ratSubfield) :
    D₂ (algebraMap combQA_ratSubfield combQA_JetField k) ∈
      Set.range (algebraMap combQA_ratSubfield combQA_JetField) :=
  combQA_jet_aux_ratSubfield_stable D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂)
    (combQA_jet_aux_dq_poly D₂ h2) k

/-- The first derivatives `δ h₀` and `∂_q h₀` of the elementary part lie in `K = ℂ(q, u)`. -/
theorem combQ2A_jets_elementary_mem (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) :
    D₁ (algebraMap _ combQA_JetField elementaryPart₂) ∈
        Set.range (algebraMap combQA_ratSubfield combQA_JetField) ∧
      D₂ (algebraMap _ combQA_JetField elementaryPart₂) ∈
        Set.range (algebraMap combQA_ratSubfield combQA_JetField) := by
  constructor
  · rw [combQA_jet_aux_mem_range_iff, h1]
    exact combQA_jet_aux_mem_of_isRat (combQA_elementary_jet_rational 1 0 (by norm_num))
  · rw [combQA_jet_aux_mem_range_iff, h2]
    exact combQA_jet_aux_mem_of_isRat (combQA_elementary_jet_rational 0 1 (by norm_num))

/-- The image of `𝒢 = e^𝓕` in `L` is nonzero (its constant coefficient is `1`). -/
theorem combQ2A_jets_G_ne_zero :
    algebraMap _ combQA_JetField
      ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPowerSeries (Fin 2) ℂ) combQA_JetField)]
  intro h
  have h1 := PowerSeries.constantCoeff_subst_of_constantCoeff_zero
    combQA_jet_aux_constantCoeff_F (PowerSeries.exp ℂ)
  rw [h, map_zero, PowerSeries.constantCoeff_exp, map_one] at h1
  exact zero_ne_one h1

/-- The image of `𝒵 = 2 exp(𝓕 + h₀ - log 2)` in `L` is nonzero (its constant coefficient is
`2`). -/
theorem combQ2A_jets_Z_ne_zero : algebraMap _ combQA_JetField comb_anisoPartition ≠ 0 := by
  rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (MvPowerSeries (Fin 2) ℂ) combQA_JetField)]
  intro h
  have hl : ∀ j : Fin 2, MvPowerSeries.constantCoeff ((PowerSeries.log ℂ).subst
      (-(MvPowerSeries.X j : MvPowerSeries (Fin 2) ℂ))) = 0 := fun j ↦
    PowerSeries.constantCoeff_subst_eq_zero (by simp) _ PowerSeries.constantCoeff_log
  have hc : MvPowerSeries.constantCoeff
      (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂ -
        MvPowerSeries.C (Real.log 2 : ℂ)) = 0 := by
    rw [elementaryPart₂, MvPowerSeries.smul_eq_C_mul]
    simp only [map_sub, map_add, map_mul, hl, combQA_jet_aux_constantCoeff_F,
      MvPowerSeries.constantCoeff_C]
    ring
  have h1 := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hc (PowerSeries.exp ℂ)
  rw [PowerSeries.constantCoeff_exp, map_one] at h1
  have h2 := congrArg MvPowerSeries.constantCoeff h
  rw [comb_anisoPartition, map_mul, MvPowerSeries.constantCoeff_C, h1, map_zero] at h2
  norm_num at h2

/-- `𝓕 = log 𝒢` in `L`: `D_i 𝓕̄ · 𝒢̄ = D_i 𝒢̄` for both derivations
(`combQA_pderiv_exp`). -/
theorem combQ2A_jets_log_G (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) :
    D₁ (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) *
          algebraMap _ combQA_JetField
            ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) =
        D₁ (algebraMap _ combQA_JetField
          ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse))) ∧
      D₂ (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) *
          algebraMap _ combQA_JetField
            ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) =
        D₂ (algebraMap _ combQA_JetField
          ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse))) := by
  constructor
  · rw [h1, h1, ← map_mul, combQA_pderiv_exp]
    congr 1
    ring
  · rw [h2, h2, ← map_mul, combQA_pderiv_exp]
    congr 1
    ring

/-- `𝓕 + h₀ = log 𝒵` in `L`: `D_i (𝓕̄ + h̄₀) · 𝒵̄ = D_i 𝒵̄` for both derivations
(`combQA_pderiv_partition`). -/
theorem combQ2A_jets_log_Z (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) :
    D₁ (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) +
          algebraMap _ combQA_JetField elementaryPart₂) *
          algebraMap _ combQA_JetField comb_anisoPartition =
        D₁ (algebraMap _ combQA_JetField comb_anisoPartition) ∧
      D₂ (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) +
          algebraMap _ combQA_JetField elementaryPart₂) *
          algebraMap _ combQA_JetField comb_anisoPartition =
        D₂ (algebraMap _ combQA_JetField comb_anisoPartition) := by
  constructor
  · rw [← map_add, h1, h1, ← map_mul, combQA_pderiv_partition, mul_comm comb_anisoPartition,
      mul_assoc]
  · rw [← map_add, h2, h2, ← map_mul, combQA_pderiv_partition, mul_comm comb_anisoPartition]

/-- `𝓕̄` satisfies no nonzero algebraic partial differential equation over `K = ℂ(q, u)` in `L`
(`equalTransverse_no_ADE` through `combQA_PDE_iff`). -/
theorem combQ2A_jets_F_no_PDE (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) :
    ¬ combA_SatisfiesPDE combQA_ratSubfield D₁ D₂
      (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) :=
  fun h ↦ equalTransverse_no_ADE ((combQA_PDE_iff D₁ D₂ h1 h2 _).mp h)

/-- The jet-growth dichotomy of `aniso:jet-growth` (`combA_main_jetGrowth`) in
`L = Frac ℂ⟦q, u⟧` over `K = ℂ(q, u)`, for derivations `D₁, D₂` of `L` extending `δ = u ∂_u`
and `∂_q`: a relation gives `trdeg_K K(J_N(x)) ≤ C (N + 1)`, its absence
`trdeg_K K(J_N(x)) = (N + 1)(N + 2)/2`. -/
theorem combQ2A_jets_growth (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) (x : combQA_JetField) :
    (combA_SatisfiesPDE combQA_ratSubfield D₁ D₂ x → ∃ C : ℕ, ∀ N : ℕ,
        Algebra.trdeg combQA_ratSubfield
            (IntermediateField.adjoin combQA_ratSubfield (combA_jetSet D₁ D₂ x N)) ≤
          ((C * (N + 1) : ℕ) : Cardinal)) ∧
      (¬ combA_SatisfiesPDE combQA_ratSubfield D₁ D₂ x → ∀ N : ℕ,
        Algebra.trdeg combQA_ratSubfield
            (IntermediateField.adjoin combQA_ratSubfield (combA_jetSet D₁ D₂ x N)) =
          (((N + 1) * (N + 2) / 2 : ℕ) : Cardinal)) :=
  combA_main_jetGrowth
    (combQA_jet_aux_ofLeibniz D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁))
    (combQA_jet_aux_ofLeibniz D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂))
    (combQ2A_jets_comm D₁ D₂ h1 h2) (combQ2A_jets_stable_euler D₁ h1)
    (combQ2A_jets_stable_dq D₂ h2) x

/-! ### The jets of `𝓕` as rational functions of the jets of `𝒢` and `𝒵` -/

/-- **CP2** (l.994-995): every positive-order jet `δ^a ∂_q^b 𝓕̄`, `a + b > 0`, of `𝓕 = log 𝒢` is
a rational function over `K = ℂ(q, u)` of the jets of `𝒢 = e^𝓕` of order at most `a + b`. -/
theorem combQ2A_jets_F_mem_G (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) (a b : ℕ) (hab : 0 < a + b) :
    combA_jet D₁ D₂
        (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) a b ∈
      IntermediateField.adjoin combQA_ratSubfield (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
        ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)))
          (a + b)) :=
  combQA_jet_log_mem
    (combQA_jet_aux_ofLeibniz D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁))
    (combQA_jet_aux_ofLeibniz D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂))
    (combQ2A_jets_comm D₁ D₂ h1 h2) (combQ2A_jets_stable_euler D₁ h1)
    (combQ2A_jets_stable_dq D₂ h2) combQ2A_jets_G_ne_zero
    (combQ2A_jets_log_G D₁ D₂ h1 h2).1 (combQ2A_jets_log_G D₁ D₂ h1 h2).2 a b hab

/-- **CP2** (l.996-997): every positive-order jet `δ^a ∂_q^b 𝓕̄`, `a + b > 0`, of
`𝓕 = log 𝒵 - h₀` is a rational function over `K = ℂ(q, u)` of the jets of `𝒵` of order at most
`a + b` (the positive-order jets of `h₀` lie in `K`). -/
theorem combQ2A_jets_F_mem_Z (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) (a b : ℕ) (hab : 0 < a + b) :
    combA_jet D₁ D₂
        (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) a b ∈
      IntermediateField.adjoin combQA_ratSubfield
        (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField comb_anisoPartition) (a + b)) := by
  have hE := combQ2A_jets_elementary_mem D₁ D₂ h1 h2
  have hlog := combQ2A_jets_log_Z D₁ D₂ h1 h2
  have hsum := combQA_jet_log_mem
    (combQA_jet_aux_ofLeibniz D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁))
    (combQA_jet_aux_ofLeibniz D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂))
    (combQ2A_jets_comm D₁ D₂ h1 h2) (combQ2A_jets_stable_euler D₁ h1)
    (combQ2A_jets_stable_dq D₂ h2) combQ2A_jets_Z_ne_zero hlog.1 hlog.2 a b hab
  obtain ⟨k, hk⟩ := combQA_jet_mem_range D₁ D₂ (combQ2A_jets_stable_euler D₁ h1)
    (combQ2A_jets_stable_dq D₂ h2) hE.1 hE.2 a b hab
  have hsub : combA_jet D₁ D₂
      (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) a b =
      combA_jet D₁ D₂
        (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse) +
          algebraMap _ combQA_JetField elementaryPart₂) a b -
        combA_jet D₁ D₂ (algebraMap _ combQA_JetField elementaryPart₂) a b := by
    simp only [combA_jet, iterate_map_add, add_sub_cancel_right]
  rw [hsub, ← hk]
  exact sub_mem hsum (IntermediateField.algebraMap_mem _ _)

/-! ### Transcendence degrees of the jet fields -/

/-- **CP2** (l.994-998): `trdeg_K K(J_N(𝓕̄)) ≤ trdeg_K K(J_N(𝒢̄)) + 1` for every `N`. -/
theorem combQ2A_jets_trdeg_F_le_G (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) (N : ℕ) :
    Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
        (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
          (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) N)) ≤
      Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
        (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
          ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)))
            N)) + 1 :=
  combQA_trdeg_jet_log_le
    (combQA_jet_aux_ofLeibniz D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁))
    (combQA_jet_aux_ofLeibniz D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂))
    (combQ2A_jets_comm D₁ D₂ h1 h2) (combQ2A_jets_stable_euler D₁ h1)
    (combQ2A_jets_stable_dq D₂ h2) combQ2A_jets_G_ne_zero
    (combQ2A_jets_log_G D₁ D₂ h1 h2).1 (combQ2A_jets_log_G D₁ D₂ h1 h2).2 N

/-- **CP2** (l.996-998): `trdeg_K K(J_N(𝓕̄)) ≤ trdeg_K K(J_N(𝒵̄)) + 1` for every `N`. -/
theorem combQ2A_jets_trdeg_F_le_Z (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) (N : ℕ) :
    Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
        (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
          (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) N)) ≤
      Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
        (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField comb_anisoPartition) N)) + 1 := by
  refine combQA_jet_aux_trdeg_le_succ _ _
    (algebraMap _ combQA_JetField (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) ?_
  rintro _ ⟨a, b, hab, rfl⟩
  rcases Nat.eq_zero_or_pos (a + b) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    exact IntermediateField.subset_adjoin _ _ (Or.inr rfl)
  · refine IntermediateField.adjoin.mono _ _ _ ?_ (combQ2A_jets_F_mem_Z D₁ D₂ h1 h2 a b hpos)
    rintro _ ⟨c, d, hcd, rfl⟩
    exact Or.inl ⟨c, d, hcd.trans hab, rfl⟩

/-- The quadratic count for `𝓕` (l.991): `trdeg_K K(J_N(𝓕̄)) = (N + 1)(N + 2)/2` for every `N`,
since `𝓕` satisfies no algebraic differential equation (`equalTransverse_no_ADE`). -/
theorem combQ2A_jets_quadratic (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) :
    ∀ N : ℕ, Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
        (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
          (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) N)) =
      (((N + 1) * (N + 2) / 2 : ℕ) : Cardinal) :=
  (combQ2A_jets_growth D₁ D₂ h1 h2 _).2 (combQ2A_jets_F_no_PDE D₁ D₂ h1 h2)

/-! ### The `O(N) + 1` bounds -/

/-- **CP1** (l.986-991): a differential relation for `𝒫 = 𝓕 + h₀` gives
`trdeg_K K(J_N(𝓕̄)) ≤ trdeg_K K(J_N(𝒫̄)) + 1 ≤ C (N + 1) + 1` for every `N`. -/
theorem combQ2A_jets_bound_of_P (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) :
    SatisfiesADE₂ (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂) →
      ∃ C : ℕ, ∀ N : ℕ,
        Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
            (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
              (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) N)) ≤
          ((C * (N + 1) : ℕ) : Cardinal) + 1 := by
  intro hP
  obtain ⟨C, hC⟩ := (combQ2A_jets_growth D₁ D₂ h1 h2 _).1 ((combQA_PDE_iff D₁ D₂ h1 h2 _).mpr hP)
  exact ⟨C, fun N ↦ (combQA_trdeg_F_le_P D₁ D₂ h1 h2 N).trans (add_le_add_left (hC N) 1)⟩

/-- **CP2** (l.997-999): a differential relation for `𝒢 = e^𝓕` gives
`trdeg_K K(J_N(𝓕̄)) ≤ trdeg_K K(J_N(𝒢̄)) + 1 ≤ C (N + 1) + 1` for every `N`. -/
theorem combQ2A_jets_bound_of_G (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) :
    SatisfiesADE₂
        ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) →
      ∃ C : ℕ, ∀ N : ℕ,
        Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
            (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
              (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) N)) ≤
          ((C * (N + 1) : ℕ) : Cardinal) + 1 := by
  intro hG
  obtain ⟨C, hC⟩ := (combQ2A_jets_growth D₁ D₂ h1 h2 _).1 ((combQA_PDE_iff D₁ D₂ h1 h2 _).mpr hG)
  exact ⟨C, fun N ↦ (combQ2A_jets_trdeg_F_le_G D₁ D₂ h1 h2 N).trans (add_le_add_left (hC N) 1)⟩

/-- **CP2** (l.997-999): a differential relation for `𝒵` gives
`trdeg_K K(J_N(𝓕̄)) ≤ trdeg_K K(J_N(𝒵̄)) + 1 ≤ C (N + 1) + 1` for every `N`. -/
theorem combQ2A_jets_bound_of_Z (D₁ D₂ : Derivation ℤ combQA_JetField combQA_JetField)
    (h1 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₁ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.X 1 * MvPowerSeries.pderiv 1 G))
    (h2 : ∀ G : MvPowerSeries (Fin 2) ℂ, D₂ (algebraMap _ combQA_JetField G) =
      algebraMap _ combQA_JetField (MvPowerSeries.pderiv 0 G)) :
    SatisfiesADE₂ comb_anisoPartition →
      ∃ C : ℕ, ∀ N : ℕ,
        Algebra.trdeg combQA_ratSubfield (IntermediateField.adjoin combQA_ratSubfield
            (combA_jetSet D₁ D₂ (algebraMap _ combQA_JetField
              (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) N)) ≤
          ((C * (N + 1) : ℕ) : Cardinal) + 1 := by
  intro hZ
  obtain ⟨C, hC⟩ := (combQ2A_jets_growth D₁ D₂ h1 h2 _).1 ((combQA_PDE_iff D₁ D₂ h1 h2 _).mpr hZ)
  exact ⟨C, fun N ↦ (combQ2A_jets_trdeg_F_le_Z D₁ D₂ h1 h2 N).trans (add_le_add_left (hC N) 1)⟩

/-! ### The assembled contradictions -/

/-- **CP1** (l.986-992): `𝒫 = 𝓕 + h₀` satisfies no algebraic differential equation over
`ℂ(q, u)`, along the route of the tex: `𝓕` satisfies none (`equalTransverse_no_ADE`) and the
first derivatives of `h₀` are rational (`combQA_not_PDE_add`). -/
theorem combQ2A_jets_P_no_ADE :
    ¬ SatisfiesADE₂ (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse + elementaryPart₂) := by
  obtain ⟨D₁, D₂, h1, h2, -, -, -⟩ := combQA_jetField_derivations
  intro hP
  have hE := combQ2A_jets_elementary_mem D₁ D₂ h1 h2
  refine combQA_not_PDE_add
    (combQA_jet_aux_ofLeibniz D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁))
    (combQA_jet_aux_ofLeibniz D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂))
    (combQ2A_jets_comm D₁ D₂ h1 h2) (combQ2A_jets_stable_euler D₁ h1)
    (combQ2A_jets_stable_dq D₂ h2) _ _ hE.1 hE.2
    (combQ2A_jets_F_no_PDE D₁ D₂ h1 h2) ?_
  rw [← map_add]
  exact (combQA_PDE_iff D₁ D₂ h1 h2 _).mpr hP

/-- **CP2** (l.994-999): `𝒢 = e^𝓕` satisfies no algebraic differential equation over `ℂ(q, u)`,
along the route of the tex: `𝓕 = log 𝒢` satisfies none (`combQA_not_PDE_exp`). -/
theorem combQ2A_jets_G_no_ADE :
    ¬ SatisfiesADE₂
      ((PowerSeries.exp ℂ).subst (MvPowerSeries.map (algebraMap ℚ ℂ) equalTransverse)) := by
  obtain ⟨D₁, D₂, h1, h2, -, -, -⟩ := combQA_jetField_derivations
  intro hG
  exact combQA_not_PDE_exp
    (combQA_jet_aux_ofLeibniz D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁))
    (combQA_jet_aux_ofLeibniz D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂))
    (combQ2A_jets_comm D₁ D₂ h1 h2) (combQ2A_jets_stable_euler D₁ h1)
    (combQ2A_jets_stable_dq D₂ h2) combQ2A_jets_G_ne_zero
    (combQ2A_jets_log_G D₁ D₂ h1 h2).1 (combQ2A_jets_log_G D₁ D₂ h1 h2).2
    (combQ2A_jets_F_no_PDE D₁ D₂ h1 h2) ((combQA_PDE_iff D₁ D₂ h1 h2 _).mpr hG)

/-- **CP2** (l.996-999): the partition function per site `𝒵` satisfies no algebraic differential
equation over `ℂ(q, u)`, along the route of the tex: `𝓕 = log 𝒵 - h₀` satisfies none
(`combQA_not_PDE_exp_add`). -/
theorem combQ2A_jets_Z_no_ADE : ¬ SatisfiesADE₂ comb_anisoPartition := by
  obtain ⟨D₁, D₂, h1, h2, -, -, -⟩ := combQA_jetField_derivations
  intro hZ
  have hE := combQ2A_jets_elementary_mem D₁ D₂ h1 h2
  exact combQA_not_PDE_exp_add
    (combQA_jet_aux_ofLeibniz D₁ (map_add D₁) (combQA_jet_aux_leibniz D₁))
    (combQA_jet_aux_ofLeibniz D₂ (map_add D₂) (combQA_jet_aux_leibniz D₂))
    (combQ2A_jets_comm D₁ D₂ h1 h2) (combQ2A_jets_stable_euler D₁ h1)
    (combQ2A_jets_stable_dq D₂ h2) combQ2A_jets_Z_ne_zero hE.1 hE.2
    (combQ2A_jets_log_Z D₁ D₂ h1 h2).1 (combQ2A_jets_log_Z D₁ D₂ h1 h2).2
    (combQ2A_jets_F_no_PDE D₁ D₂ h1 h2) ((combQA_PDE_iff D₁ D₂ h1 h2 _).mpr hZ)

end Ising3D
