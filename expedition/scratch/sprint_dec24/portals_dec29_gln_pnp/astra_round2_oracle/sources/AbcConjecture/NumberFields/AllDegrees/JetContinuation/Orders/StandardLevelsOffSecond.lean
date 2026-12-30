import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Orders.LeafOffIndexStatement

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA ResData Digits Core)

namespace StandardLevelsOffOf

variable {p : ℕ}

def boolName : Bool ↪ ℕ := ⟨Bool.toNat, fun a b h => by cases a <;> cases b <;> simp_all⟩

@[simp] theorem boolName_false : boolName false = 0 := rfl

@[simp] theorem boolName_true : boolName true = 1 := rfl

theorem sum_single {m : ℕ} (l : Bool) :
    (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • eA (boolName k) : AA p m) = eA (boolName l) := by
  cases l <;> simp

theorem update_eq_pairVars {m : ℕ} (ι : ℕ ↪ ℕ) (l : Bool) :
    Function.update (fun k : Bool => fm ι (eA (boolName k) : AA p m)) l
      (fm ι (∑ k : Bool, (if k = l then 1 else 0 : ZMod (p ^ (m + 1))) • eA (boolName k) : AA p m)) =
      pairVars (fm ι (eA 0 : AA p m)) (fm ι (eA 1 : AA p m)) 0 := by
  funext b ω
  cases l <;> cases b <;> simp [pairVars, Function.update]

theorem unif_pairVars [Fact p.Prime] {m : ℕ} (ι : ℕ ↪ ℕ) :
    Unif (fun ω b => pairVars (fm ι (eA 0 : AA p m)) (fm ι (eA 1 : AA p m)) 0 b ω) := by
  have h := (unif_frame (ι := ι) (1 : FinitaryGLZModPow p m) 2).comp
    (JetTheory.balanced_equiv (Equiv.arrowCongr finTwoEquiv (Equiv.refl (ZMod (p ^ (m + 1))))))
  convert h using 1
  funext ω b
  cases b <;> simp [pairVars, JetTheory.fr, Equiv.arrowCongr, finTwoEquiv]

variable [Fact p.Prime] {W : ResData p} [W.IsDense] {D : Digits W}

theorem zeta_line (S : Sys D) {γ : ℝ → ℝ≥0} (hγ : IsWindowProfile p γ) (lam : ℝ≥0) {m : ℕ} (ι : ℕ ↪ ℕ) {u : AA p m}
    (hu : IsUnimodularVector u) : S.zM γ lam ι (sp u) = S.G γ (m + 1) (m + 1) (fm ι u) := by
  rw [show sp u = ln u (m + 1) from (line_top u).symm, S.moduleZeta_eq_frameZeta_of_fg (fg_line _ _), S.frameZeta_lineModule hγ hu le_rfl]

end StandardLevelsOffOf

open StandardLevelsOffOf in
theorem standardLevelsOffOf : StandardLevelsOffOf := by
  intro tlm hz p _ _ W _ D S U lam m hU hI ok o ho ξ ξ' ι Za hξ hξ' hred hdep hunif
  classical
  have hne : ∀ a b, nam p a ι 1 ≠ nam p b ι 0 := fun a b e => by
    have := ι.injective (congrArg Prod.snd e)
    simp at this
  set X := fm ι (eA 1 : AA p m)
  have hZa : JetTheory.Unif Za := by
    have := (JetTheory.unif_pi_iff.1 hunif).1 false
    convert this using 1
    funext ω
    simp [pairVars]
  obtain ⟨I, hI1, hdepI⟩ := hdep
  obtain ⟨h, hren, hh⟩ := JetTheory.conj (Z := fm ι (eA 0 : AA p m)) (Z' := Za) (I := insert (nam p m ι 0) I)
    (dependsOn_fm_eA_of_nam_mem (Finset.mem_insert_self _ _)) (hdepI.mono (Finset.coe_subset.2 (Finset.subset_insert _ _)))
    (JetTheory.FiniteVariables.sameLaw_of_unif (unif_form_of_unimodular isUnimodularVector_eA) hZa)
  have hd1 : Disjoint ({nam p m ι 1} : Finset Name) (insert (nam p m ι 0) I) := by
    simp [hI1, hne]
  have hX : JetTheory.variableMap₂ h X = X :=
    JetTheory.Renaming.varMove_eq_of_disjoint hren hd1.symm (dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _))
  obtain ⟨N, hN, hup, hdn⟩ := hξ.1.2 ι boolName true (fun k => if k = true then 1 else 0) (by simp)
  rw [update_eq_pairVars] at hN
  have hM := tlm p W (m + 1) (S.comb (gam U) (m + 1)) ξ _ true N h (unif_pairVars ι)
    (fun a => (S.isZeta ok.pf ok.le).equi _ a h (unif_pairVars ι)) (fun w a hw => hξ.2.frameRuleEquivariant _ w a h (unif_pairVars ι) hw) hN
  have heq : (fun α => JetTheory.variableMap₂ h (pairVars (fm ι (eA 0 : AA p m)) X 0 α)) = pairVars Za X 0 := by
    funext b ω
    cases b
    · simpa [pairVars] using congrFun hh ω
    · simpa [pairVars] using congrFun hX ω
  rw [heq] at hM
  refine ⟨⟨Lvl.map (W.act_length h) N, hM, ?_, ?_⟩, ?_⟩
  · change h • N.up = _
    rw [hup, sum_single, boolName_true, zeta_line S ok.pf lam ι isUnimodularVector_eA,
      (S.isNormalPoint_exactJet ok.pf le_rfl).eqv h _ (unif_form_of_unimodular isUnimodularVector_eA)]
    exact congrArg _ hX
  · change h • N.dn = _
    rw [hdn]
    exact (hz p W D S U lam m ι 1 hU hI ok).2 h _ hren hd1
  have hredX : JetTheory.Unif fun ω => JetTheory.red p (o + 1) (X ω) := by
    have := (JetTheory.unif_pi_iff.1 (unif_red_pi hunif (k := fun _ => o + 1) fun _ => by omega)).1 true
    simpa [pairVars] using this
  obtain ⟨h', hren', hh'⟩ := JetTheory.conj (Z := fm ι (eA 1 : AA p o)) (Z' := fun ω => JetTheory.red p (o + 1) (X ω))
    (I := {nam p o ι 1, nam p m ι 1}) (dependsOn_fm_eA_of_nam_mem (by simp))
    (fun x y hxy => congrArg (JetTheory.red p (o + 1)) (dependsOn_fm_eA_of_nam_mem (I := {nam p o ι 1, nam p m ι 1}) (by simp) hxy))
    (JetTheory.FiniteVariables.sameLaw_of_unif (unif_form_of_unimodular isUnimodularVector_eA) hredX)
  have hd2 : Disjoint ({nam p o ι 0} : Finset Name) {nam p o ι 1, nam p m ι 1} := by
    simp [fun a b => (hne a b).symm]
  have hE0 : JetTheory.variableMap₂ h' (fm ι (eA 0 : AA p o)) = fm ι (eA 0 : AA p o) :=
    JetTheory.Renaming.varMove_eq_of_disjoint hren' hd2.symm (dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _))
  obtain ⟨N', hN', hup', hdn'⟩ := hξ'.1.2 ι boolName false (fun k => if k = false then 1 else 0) (by simp)
  rw [update_eq_pairVars] at hN'
  have hM' := tlm p W (o + 1) (S.comb (gam U) (o + 1)) ξ' _ false N' h' (unif_pairVars ι)
    (fun a => (S.isZeta ok.pf ok.le).equi _ a h' (unif_pairVars ι))
    (fun w a hw => hξ'.2.frameRuleEquivariant _ w a h' (unif_pairVars ι) hw) hN'
  have heq' : (fun α => JetTheory.variableMap₂ h' (pairVars (fm ι (eA 0 : AA p o)) (fm ι (eA 1 : AA p o)) 0 α)) =
      fun b ω => JetTheory.red p (o + 1) (pairVars Za X 0 b ω) := by
    funext b ω
    cases b
    · simpa [pairVars] using (congrFun hE0 ω).trans (congrFun hred ω).symm
    · simpa [pairVars] using congrFun hh' ω
  rw [heq'] at hM'
  refine ⟨Lvl.map (W.act_length h') N', hM', ?_, ?_⟩
  · change h' • N'.up = _
    rw [hup', sum_single, boolName_false, zeta_line S ok.pf lam ι isUnimodularVector_eA,
      (S.isNormalPoint_exactJet ok.pf le_rfl).eqv h' _ (unif_form_of_unimodular isUnimodularVector_eA), hE0]
  · change h' • N'.dn = _
    rw [hdn']
    exact (hz p W D S U lam o ι 0 hU hI ok).2 h' _ hren' hd2

end AbcNumberFields.DegreeFree.Continued
