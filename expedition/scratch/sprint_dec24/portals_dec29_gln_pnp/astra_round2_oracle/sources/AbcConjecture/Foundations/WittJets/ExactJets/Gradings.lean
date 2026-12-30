module
public import AbcConjecture.Foundations.WittJets.ExactJets.SmithNormalForm
public import AbcConjecture.Foundations.WittJets.ExactJets.GaussJointNormality

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime] {M : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {ζ : Sm p m → M.F} {A A' N N' : Sm p m}

namespace ExactModuleModularLaw
variable (h : ExactModuleModularLaw m κ ζ)
include h

theorem opp (hA : IsAdmissibleModule A) (hA' : IsAdmissibleModule A') (c : IsCompl A A') : Fil.Opp (ζ A) (ζ A') := by
  rw [Fil.Opp, h.mod A A' hA hA', c.sup_eq_top, c.inf_eq_bot, h.top, h.bot, box_zero]

theorem keeps (hA : A.FG) (hA' : Cof A') (c : IsCompl A A') (hN : IsAdmissibleModule N) (e : N = N ⊓ A ⊔ N ⊓ A') :
    Fil.Keeps (ζ A) (ζ A') (ζ N) := by
  refine ((h.opp (.inl hA) (.inr hA') c).keeps_iff _).2 ?_
  obtain ⟨e₁, e₂⟩ := relLength_of_isCompl c e
  rcases hN with hN | hN
  · rw [h.gram_fg_fg N A hN hA, h.gram_fg_cofinite N A' hN hA', e₁, add_neg_cancel]
  · rw [coneInner_comm, h.gram_fg_cofinite A N hA hN, h.gram_cc N A' hN hA', e₂, neg_add_cancel]

theorem keeps_of_le (hA : A.FG) (hA' : Cof A') (c : IsCompl A A') (hN : IsAdmissibleModule N) (e : N ≤ A ∨ N ≤ A') :
    Fil.Keeps (ζ A) (ζ A') (ζ N) := by
  refine h.keeps hA hA' c hN (le_antisymm ?_ (sup_le inf_le_left inf_le_left))
  exact e.elim (fun e => le_sup_of_le_left (le_inf le_rfl e)) fun e => le_sup_of_le_right (le_inf le_rfl e)

theorem keeps_of_ge (hA : A.FG) (hA' : Cof A') (c : IsCompl A A') (hN : IsAdmissibleModule N) (e : A ≤ N ∨ A' ≤ N) :
    Fil.Keeps (ζ A) (ζ A') (ζ N) := by
  refine h.keeps hA hA' c hN ?_
  rcases e with e | e
  · rw [inf_eq_right.2 e, inf_comm, ← sup_inf_assoc_of_le _ e, c.sup_eq_top, top_inf_eq]
  · rw [inf_eq_right.2 e, sup_comm, inf_comm, ← sup_inf_assoc_of_le _ e, c.symm.sup_eq_top, top_inf_eq]

theorem box_of_disjoint (hN : IsAdmissibleModule N) (hN' : IsAdmissibleModule N') (e : Disjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊔ N') := by
  rw [h.mod N N' hN hN', e.eq_bot, h.bot, box_zero]

theorem box_of_codisjoint (hN : IsAdmissibleModule N) (hN' : IsAdmissibleModule N') (e : Codisjoint N N') : ζ N ⊞₂ ζ N' = ζ (N ⊓ N') := by
  rw [h.mod N N' hN hN', e.eq_top, h.top, box_comm, box_zero]

theorem nrm_sq_fg (hN : N.FG) : nrm (ζ N) ^ 2 = κ * rlen N ⊥ := by
  rw [← coneInner_self, h.gram_fg_fg N N hN hN, inf_idem]

theorem comm_frame (g : FinitaryGLZModPow p m) : Fil.Comm (fun l => ζ (.span _ {JetTheory.fr g l})) fun l => ζ (hyp g l) where
  opp l := h.opp (.inl (Submodule.fg_span_singleton _)) (.inr (cof_hyp g l)) (isCompl_hyp g l)
  keeps l l' := by
    have k := fun {N} => h.keeps_of_le (N := N) (Submodule.fg_span_singleton _) (cof_hyp g l) (isCompl_hyp g l)
    have k' := fun {N} => h.keeps_of_ge (N := N) (Submodule.fg_span_singleton _) (cof_hyp g l) (isCompl_hyp g l)
    rcases eq_or_ne l l' with rfl | ne
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inl le_rfl), k (.inr (cof_hyp g l)) (.inr le_rfl)⟩
    · exact ⟨k (.inl (Submodule.fg_span_singleton _)) (.inr (Submodule.span_mono (by
          rintro _ rfl; exact ⟨l', ne.symm, rfl⟩))),
        k' (.inr (cof_hyp g l')) (.inl (Submodule.span_mono (by rintro _ rfl; exact ⟨l, ne, rfl⟩)))⟩
end ExactModuleModularLaw

namespace ExactModuleLaws
variable (h : ExactModuleLaws m κ ζ)
include h

theorem normal_zeta_of_isAdmissibleModule (hN : IsAdmissibleModule N) : Normal (ζ N) :=
  let ⟨g, hg⟩ := hN.exists_split
  h.normal g _ (.gen ⟨N, hg, rfl⟩)

theorem atom (hN : IsAdmissibleModule N) (h0 : ζ N ≠ 0) (a : ℝ) : (ζ N).law {a} = 0 := (h.normal_zeta_of_isAdmissibleModule hN).atom h0 a
end ExactModuleLaws

end AbcFoundations.WittJets
