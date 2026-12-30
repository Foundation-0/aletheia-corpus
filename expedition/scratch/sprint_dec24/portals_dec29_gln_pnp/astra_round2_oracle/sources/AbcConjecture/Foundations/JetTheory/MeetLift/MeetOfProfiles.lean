module

public import AbcConjecture.Foundations.JetTheory.MeetLift.Basic

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.MeetLift
open HCone Hadamard
variable {K : Type} [Field K] {W : LeveledPartitionPartyModel K} [W.IsDense] {Γ : Type} [Fintype Γ] [AddCommGroup Γ]

theorem exists_opp {a c : (NameSampleSpace → Γ) → W.M.F} (ha : IsNormalPoint a) (hc : IsNormalPoint c) (flat : ShiftLe c c)
    (compl : ∀ E, Unif E → a E ⊞₂ c E = FZ W E) {E E' : NameSampleSpace → Γ} (hE : Unif (pair E E')) :
    ∃ a', a E' ⊞₂ a' = 0 ∧ (∀ v, Fix E v → HCone.Par (a E') a' v) ∧
      (∀ x, Fix E' x → InInvariantPolarCone x → ip x (FZ W E') ≤ ip x (a E') + ip x (c E') → HCone.Par (a E') a' x) ∧
      ∀ b, Fix (fun ω => E ω + E' ω) b → InInvariantPolarCone b →
        ip b (FZ W fun ω => E ω + E' ω) ≤ ip b (c fun ω => E ω + E' ω) → HCone.Par (a E') a' b := by
  obtain ⟨Z, -, hZ⟩ := exists_indep Unit hE.1
  obtain ⟨B, hB, -⟩ := hE.exists_blk hZ.symm
  have u₁ := unif_fst hE
  have u₂ := unif_snd hE
  have ind := indep_of_unif hE
  have ind₁ := indep_of_unif (unif_add hE)
  have ind₂ := indep_of_unif (unif_add' hE)
  have u₃ := unif_snd (unif_add hE)
  have on₁ : ∀ v : W.M.F, Fix E v → B.LivesOnBlock v := fun v hv =>
    (hv.mono (Z' := pair E E') fun _ _ e => congrArg Prod.fst e).on hB.ge
  have on₂ : ∀ v : W.M.F, Fix E' v → B.LivesOnBlock v := fun v hv =>
    (hv.mono (Z' := pair E E') fun _ _ e => congrArg Prod.snd e).on hB.ge
  have on₃ : ∀ v : W.M.F, Fix (fun ω => E ω + E' ω) v → B.LivesOnBlock v := fun v hv =>
    (hv.mono (Z' := pair E E') fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e).on hB.ge
  have F₁ := fix_varFiltration (W := W) u₁.1
  have F₂ := fix_varFiltration (W := W) u₂.1
  have top : B.top W = FZ W E ⊞₂ FZ W E' := hB.top.trans (varFiltration_pair ind).1
  have sum : a E' ⊞₂ (FZ W E ⊞₂ c E') = B.top W := by
    rw [box_comm (a E'), ← (N_cancel_var ind (inInvariantPolarCone_variableFiltration u₁.1) F₁ (hc.eqv.fix u₂) (ha.eqv.fix u₂)).2,
      box_comm (c E'), compl E' u₂, top]
  obtain ⟨opp, -, -, keeps⟩ := cmp ⟨ha.inN _ u₂, on₂ _ (ha.eqv.fix u₂)⟩
    ⟨(N_box_var ind (inInvariantPolarCone_variableFiltration u₁.1) F₁ (hc.eqv.fix u₂)).2 (hc.inN _ u₂),
      (cone_on B).1.box _ (on₁ _ F₁) _ (on₂ _ (hc.eqv.fix u₂))⟩ sum
  have par : ∀ u, B.LivesOnBlock u → ip u (FZ W E ⊞₂ FZ W E') ≤ ip u (a E') + ip u (FZ W E ⊞₂ c E') →
      HCone.Par (a E') ((FZ W E ⊞₂ c E') ⊞₂ B.neg W) u := fun u hu h =>
    (opp.keeps_iff u).1 ((keeps u hu).2 (top ▸ h))
  refine ⟨_, opp, fun v hv => par v (on₁ v hv) ?_, fun x hx hN h => par x (on₂ x hx) ?_,
    fun b hb hN h => par b (on₃ b hb) ?_⟩
  · rw [box_comm (FZ W E), box_comm (FZ W E), coneInner_comm v, coneInner_comm v, coneInner_comm v,
      inner_box_eq_of_indep₂ ind.symm (inInvariantPolarCone_variableFiltration u₂.1) F₂ F₁ hv, inner_box_eq_of_indep₂ ind.symm (hc.inN _ u₂) (hc.eqv.fix u₂) F₁ hv,
      N_var ind.symm (ha.inN _ u₂) (ha.eqv.fix u₂) hv, zero_add]
  · rwa [coneInner_comm x (_ ⊞₂ _), coneInner_comm x (_ ⊞₂ _), inner_box_eq_of_indep₂ ind (inInvariantPolarCone_variableFiltration u₁.1) F₁ F₂ hx,
      inner_box_eq_of_indep₂ ind (inInvariantPolarCone_variableFiltration u₁.1) F₁ (hc.eqv.fix u₂) hx, coneInner_comm _ x, coneInner_comm _ x]
  · have regroup : FZ W E ⊞₂ c E' = ((c fun ω => E ω + E' ω) ⊞₂ c E') ⊞₂ a E := by
      rw [flat E E' hE, ← compl E u₁, box_comm (a E), box_comm _ (c E'), box_comm _ (c E'),
        (N_cancel_var ind.symm (hc.inN _ u₂) (hc.eqv.fix u₂) (hc.eqv.fix u₁) (ha.eqv.fix u₁)).2]
    have h₁ := coneInner_box_superadditive b ((c fun ω => E ω + E' ω) ⊞₂ c E') (a E)
    have h₂ := coneInner_box_superadditive b (c fun ω => E ω + E' ω) (c E')
    rw [N_var ind₁.symm hN hb (ha.eqv.fix u₁)] at h₁
    rw [N_var ind₂.symm hN hb (hc.eqv.fix u₂)] at h₂
    rw [← varFiltration_le_self E E' hE, box_comm, coneInner_comm, inner_box_eq_of_indep₂ ind₂ (inInvariantPolarCone_variableFiltration u₂.1) F₂ (fix_varFiltration u₃.1) hb, coneInner_comm, regroup,
      N_var ind₂.symm hN hb (ha.eqv.fix u₂)]
    linarith

theorem proj_box_eq_meet₂ {a c x b : (NameSampleSpace → Γ) → W.M.F} (ha : IsNormalPoint a) (hc : IsNormalPoint c) (hx : IsNormalPoint x) (hb : IsNormalPoint b)
    (hxb : IsNormalPoint fun E => x E ⊞₂ b E) (flat : ShiftLe c c) (flatx : ShiftLe x x) (le : ShiftLe x fun E => x E ⊞₂ b E)
    (neg : ∀ E, Unif E → x (fun ω => -E ω) = x E) (compl : ∀ E, Unif E → a E ⊞₂ c E = FZ W E)
    (add : ∀ E, Unif E → ip (x E) (FZ W E) ≤ ip (x E) (a E) + ip (x E) (c E))
    (disj : ∀ E, Unif E → ip (b E) (FZ W E) ≤ ip (b E) (c E)) (ϱ : ℝ≥0) {E E' : NameSampleSpace → Γ} (hE : Unif (pair E E')) :
    prZ E ((x E' ⊞₂ ϱ • a E') ⊞₂ ((x fun ω => E ω + E' ω) ⊞₂ b fun ω => E ω + E' ω)) = x E := by
  obtain ⟨a', opp, par₁, par₂, par₃⟩ := exists_opp ha hc flat compl hE
  have u₁ := unif_fst hE
  have u₂ := unif_snd hE
  have ind₁ := indep_of_unif (unif_add hE)
  have ind₂ := indep_of_unif (unif_add' hE)
  have u₃ := unif_snd (unif_add hE)
  set S : NameSampleSpace → Γ := fun ω => E ω + E' ω with hS
  have fixa := (cone_fix (X := W.M.F) E').1.smul ϱ _ (ha.eqv.fix u₂)
  have split : (x E' ⊞₂ ϱ • a E') ⊞₂ (x S ⊞₂ b S) = (x E' ⊞₂ (x S ⊞₂ b S)) ⊞₂ ϱ • a E' := by
    rw [box_comm, (N_cancel_var ind₂.symm (hxb.inN _ u₃) (hxb.eqv.fix u₃) (hx.eqv.fix u₂) fixa).2, box_comm _ (x E')]
  have kept : HCone.Par (a E') a' (x E' ⊞₂ (x S ⊞₂ b S)) := by
    rw [(N_cancel_var ind₂ (hx.inN _ u₂) (hx.eqv.fix u₂) (hx.eqv.fix u₃) (hb.eqv.fix u₃)).2, box_comm (x E'),
      flatx E E' hE]
    exact HCone.Par.box opp
      (HCone.Par.box opp (par₁ _ (hx.eqv.fix u₁)) (par₂ _ (hx.eqv.fix u₂) (hx.inN _ u₂) (add _ u₂)))
      (par₃ _ (hb.eqv.fix u₃) (hb.inN _ u₃) (disj _ u₃))
  have shift : x E' ⊞₂ (x S ⊞₂ b S) = x E ⊞₂ (x S ⊞₂ b S) := by
    have := le (fun ω => -E ω) S (unif_equiv (unif_add hE) ((Equiv.neg Γ).prodCongr (Equiv.refl Γ)))
    simpa only [hS, neg_add_cancel_left, neg E u₁] using this
  have cone := cone_fix (X := W.M.F) E
  rw [prZ, proj_congr cone.1 cone.2 (z' := x E) fun v hv => ?_]
  · exact proj_eq_self (cone.1.cconv cone.2) (hx.eqv.fix u₁)
  · rw [split, coneInner_comm, HCone.Par.inner_box_of_parallel (opp_smul opp ϱ) (kept.smul_left ϱ) ((par₁ v hv).smul_left ϱ), shift,
      coneInner_comm v, coneInner_comm v, N_var (indep_of_unif hE).symm ((ha.inN _ u₂).smul ϱ) fixa hv, add_zero, box_comm,
      inner_box_eq_of_indep₂ ind₁.symm (hxb.inN _ u₃) (hxb.eqv.fix u₃) (hx.eqv.fix u₁) hv]

end AbcFoundations.JetTheory.MeetLift
