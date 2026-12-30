module

public import AbcConjecture.Foundations.Heights.Variables.Shear

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AbcFoundations.Heights.PairSizes
open JetTheory (nm coord)

theorem unif_coords {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : Unif fun ω p => coord (q p) (idx p) ω := by
  have h₁ : ∀ p, Unif (coord (q p) (idx p)) := fun p =>
    (JetTheory.unif_pi_iff.1 (JetTheory.unif_coord (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine JetTheory.unif_pi_iff.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => nm (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : Name) (ω : NameSampleSpace) => ω n) UniformNameMeasure :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [pr, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg UniformNameMeasure ?_) h)
  ext ω
  simp [coord]

theorem unif_map_val {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : NameSampleSpace → ∀ α, ZMod (q α)} (h : Unif E) :
    UniformNameMeasure.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => resLaw (q α) := by
  have := fun α => resLaw_prob (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (loc_measurable l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, uniformOn_real_singleton (Set.finite_Ico _ _), hc]
  by_cases hin : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (hin α).1 (hin α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [hin]
  · obtain ⟨α, hα⟩ := not_forall.1 hin
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (blk : σ → ι) (c : κ → ι) {Q : κ → ℕ}

theorem exists_model (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : NameSampleSpace → σ → ℤ, Loc F ∧ (UniformNameMeasure.map F = Measure.pi fun α => resLaw (∏ b with c b = blk α, Q b : ℕ)) ∧
      ∀ b α, blk α = c b → ∀ ω ω' : NameSampleSpace, ω (nm (Q b) (idx (b, α))) = ω' (nm (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = blk α, Q b = ∏ b : {b // c b = blk α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = blk α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let crt := fun α => ZMod.prodEquivPi (fun b : {b // c b = blk α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let idx' : (Σ α, {b // c b = blk α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (unif_coords (fun p : Σ α, {b // c b = blk α} => Q p.2) (fun p => hQ _) idx').comp (JetTheory.balanced_equiv
    ((Equiv.piCurry fun α (b : {b // c b = blk α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (crt α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), unif_map_val hE, fun b α hb ω ω' h => ?_⟩
  have hcrt : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = crt α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = blk α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : NameSampleSpace, ((((crt α).symm fun b => coord (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      coord (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((crt α).apply_symm_apply fun b => coord (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (hcrt _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [coord, h]

theorem exists_chart {Z : σ → NameSampleSpace → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : GG, ∀ b α, blk α = c b → ∀ h : GG,
      (∀ ω, (g⁻¹ * h * g : GG).1 ω (nm (Q b) (idx (b, α))) = ω (nm (Q b) (idx (b, α)))) →
      UniformNameMeasure.real {ω | ¬ Z α ω ≡ variableMap₂ h (Z α) ω [ZMOD Q b]} ≤
        2 * tv (UniformNameMeasure.map fun ω α => Z α ω % (∏ b with c b = blk α, Q b : ℕ))
          (Measure.pi fun α => resLaw (∏ b with c b = blk α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := exists_model blk c hQ hc idx
  have lZ : Loc fun ω α => Z α ω % (∏ b with c b = blk α, Q b : ℕ) :=
    (JetTheory.Loc.pi l).comp fun x α => x α % (∏ b with c b = blk α, Q b : ℕ)
  obtain ⟨g, hg⟩ := exists_smul_near_totalVariation lF lZ
  rw [hF, totalVariation_comm] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set bad : NameSampleSpace → Prop := fun ω => variableMap₂ g F ω ≠ fun α => Z α ω % (∏ b with c b = blk α, Q b : ℕ) with hbad
  have lbad : Loc bad := ((lF.variableMap₅ g).pair lZ).comp fun v => v.1 ≠ v.2
  have hgood : ∀ ω, ¬ bad ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ variableMap₂ h (Z α) ω [ZMOD Q b]} ⊆ {ω | bad ω} ∪ {ω | variableMap₂ h bad ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((hgood ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (hgood _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have hmove : UniformNameMeasure.real {ω | variableMap₂ h bad ω} = UniformNameMeasure.real {ω | bad ω} := JetTheory.prob_renameVar h lbad
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [hmove, two_mul]
  exact add_le_add hg hg

end AbcFoundations.Heights.PairSizes
