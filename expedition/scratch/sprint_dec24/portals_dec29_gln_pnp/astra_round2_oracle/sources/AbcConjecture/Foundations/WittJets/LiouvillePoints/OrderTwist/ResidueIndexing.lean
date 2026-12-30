module

public import AbcConjecture.Foundations.Heights.PairSizes.BlockResidues

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AbcFoundations.Heights.OrderTwist
open JetTheory (nm coord)
open PairSizes

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem exists_model (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : NameSampleSpace → σ → ℤ, Loc F ∧ (UniformNameMeasure.map F = Measure.pi fun α => resLaw (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : NameSampleSpace, ω (nm (Q b α) (idx (b, α))) = ω' (nm (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let crt := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let idx' : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (unif_coords (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) idx').comp (JetTheory.balanced_equiv
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (crt α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), unif_map_val hE, fun b α ω ω' h => ?_⟩
  have hcrt : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = crt α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : NameSampleSpace, ((((crt α).symm fun b => coord (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      coord (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((crt α).apply_symm_apply fun b => coord (Q b α) (idx (b, α)) ω) b
    exact (hcrt _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coord, h]

theorem exists_chart {Z : σ → NameSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : GG, ∀ b α, ∀ h : GG,
      (∀ ω, (g⁻¹ * h * g : GG).1 ω (nm (Q b α) (idx (b, α))) = ω (nm (Q b α) (idx (b, α)))) →
      UniformNameMeasure.real {ω | ¬ Z α ω ≡ variableMap₂ h (Z α) ω [ZMOD Q b α]} ≤
        2 * tv (UniformNameMeasure.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => resLaw (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := exists_model hQ hc idx
  have lZ : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (JetTheory.Loc.pi l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := exists_smul_near_totalVariation lF lZ
  rw [hF, totalVariation_comm] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set bad : NameSampleSpace → Prop := fun ω => variableMap₂ g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with hbad
  have lbad : Loc bad := ((lF.variableMap₅ g).pair lZ).comp fun v => v.1 ≠ v.2
  have hgood : ∀ ω, ¬ bad ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ variableMap₂ h (Z α) ω [ZMOD Q b α]} ⊆ {ω | bad ω} ∪ {ω | variableMap₂ h bad ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hgood ω h₁).symm.trans ((hres b α _ _ ?_).trans (hgood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have hmove : UniformNameMeasure.real {ω | variableMap₂ h bad ω} = UniformNameMeasure.real {ω | bad ω} := JetTheory.prob_renameVar h lbad
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hmove, two_mul]
  exact add_le_add hg hg

theorem exists_indepGroups {R : Regime} {Z : σ → IntVariableSeq} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.UnifRes Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set GroupSeq, Regime.IndepGroups H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.Congr (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset Name := fun b i => Finset.univ.image fun α => nm (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    exists_chart (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (Regime.IsNegligible₂.const_mul hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

end AbcFoundations.Heights.OrderTwist
