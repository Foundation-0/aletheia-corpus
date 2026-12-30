import AbcConjecture.NumberFields.Effective.IntegerVariables.Statement

open MeasureTheory
noncomputable section
namespace AbcNumberFields.E
open AbcFoundations AbcFoundations.Heights

theorem configurationMono_holds : ConfigurationMono := by
  intro σ _ Z z π π' h le
  exact ⟨h.1, h.2.trans le⟩

theorem configurationShear_of (hadd : ConfigurationAdd) : ConfigurationShear := by
  intro σ _ _ Z z π h α γ hne χ
  have key := hadd Z z π h α (fun v => χ * v γ)
    (fun x y hxy => by simp only [hxy γ (Set.mem_compl_singleton_iff.mpr hne.symm)])
    (|(χ : ℝ)| * Real.exp (z γ)) (fun v hv => by
      push_cast
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hv γ) (abs_nonneg _))
  have e1 : variableShear Z α γ 1 χ = Function.update Z α fun ω => Z α ω + (fun v : σ → ℤ => χ * v γ) fun β => Z β ω := by
    simp [variableShear]
  rw [e1, show π + 2 * |(χ : ℝ)| * Real.exp (z γ - z α) = π + 2 * (|(χ : ℝ)| * Real.exp (z γ)) / Real.exp (z α) by
    rw [Real.exp_sub]; ring]
  exact key

theorem mvComp_holds : MvComp := by
  intro σ g g' Z
  rfl

theorem varTop_of (h1 : ConfigurationRestrict) (h2 : ConfigurationSized) (h3 : ConfigurationRename) (h4 : ConfigurationOfOffProbability) (h5 : OffMap) (h6 : SizedTailProbability)
    (h7 : ConfigurationAdd) (h8 : FreshExists) (h9 : FreshConfiguration) (h10 : OffMv) (h11 : MatchOn) (h12 : MatchLaw)
    (h13 : SizedExistsMv) (h14 : ConfigurationResidues) (h15 : ExistsHat) (h16 : ExistsHatOn) (h17 : HatOff) (h18 : HatMv)
    (h19 : HatHom) (h20 : HatShear) (h21 : HatInverseShear) (h22 : HatHLe) (h23 : OffSymm) (h24 : OffTrans) (h25 : HatMono)
    (h26 : HatComp) (h27 : ConfigurationExistsRenaming) : VarTop :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, mvComp_holds, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22, h23, h24,
    h25, h26, configurationMono_holds, configurationShear_of h7, h27⟩

end AbcNumberFields.E
