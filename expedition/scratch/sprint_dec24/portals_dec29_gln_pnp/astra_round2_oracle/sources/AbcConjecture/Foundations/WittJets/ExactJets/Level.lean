module
public import AbcConjecture.Foundations.WittJets.ExactJets.ModularIdentity
public import AbcConjecture.Foundations.WittJets.ExactJets.Gradings
import AbcConjecture.Foundations.WittJets.ExactJets.Level.Frame
import AbcConjecture.Foundations.JetTheory.DigitChart.RayAndDigitCone

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W}

structure Ok (p : ℕ) [Fact p.Prime] (γ : ℝ → ℝ≥0) (lam : ℝ≥0) : Prop where
  pf : IsWindowProfile p γ
  le : ∀ μ, γ μ ≤ lam
  pos : 0 < profileInnerProduct p γ γ

namespace Sys
variable (S : Sys D) (γ : ℝ → ℝ≥0) (lam : ℝ≥0) (ι : ℕ ↪ ℕ)

def oppositeZetaLow (m d : ℕ) : W.M.F :=
  finsetBoxSum (Finset.range d) (fun l => S.co γ lam (m + 1) (fm ι (eA l : AA p m))) ⊞₂
    lam • negCoordinateFiltration W (nms (p ^ (m + 1)) ι d)

open Classical in
def zM (N : Sm p m) : W.M.F :=
  if N.FG then S.zF γ ι N else
    if h : ∃ d, ∀ l, d ≤ l → eA l ∈ N then S.zF γ ι (N ⊓ low p m h.choose) ⊞₂ S.oppositeZetaLow γ lam ι m h.choose else 0

variable {γ lam ι} {N C : Sm p m} {d : ℕ}
theorem moduleZeta_eq_frameZeta_of_fg (h : N.FG) : S.zM γ lam ι N = S.zF γ ι N := ite_eq_left h

variable [W.IsDense] (ok : Ok p γ lam)
include ok

open SubspacePoints LevelFrame

omit ok in
private theorem co_basic (hγ : IsWindowProfile p γ) (m d : ℕ) :
    InInvariantPolarCone (finsetBoxSum (Finset.range d) fun l => S.co γ lam (m + 1) (fm ι (eA l : AA p m))) ∧
      Fix (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d)) (finsetBoxSum (Finset.range d) fun l => S.co γ lam (m + 1) (fm ι (eA l : AA p m))) :=
  normal_and_fix_boxSum_range (fun l => co_mem S hγ (unif_form_basisVector l) lam) d

private theorem compatible_oppositeZetaLow (m d : ℕ) : Fil.Opp (S.zF γ ι (low p m d)) (S.oppositeZetaLow γ lam ι m d) ∧
    InInvariantPolarCone (S.oppositeZetaLow γ lam ι m d) ∧ LivesOn (nms (p ^ (m + 1)) ι d) (S.oppositeZetaLow γ lam ι m d) ∧
    ∀ u, LivesOn (nms (p ^ (m + 1)) ι d) u → lam * ip u (FZ W (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d))) ≤
      ip u (S.zF γ ι (low p m d)) +
        ip u (finsetBoxSum (Finset.range d) fun l => S.co γ lam (m + 1) (fm ι (eA l : AA p m))) →
      Fil.Keeps (S.zF γ ι (low p m d)) (S.oppositeZetaLow γ lam ι m d) u := by
  obtain ⟨cN, cF⟩ := S.co_basic (lam := lam) (ι := ι) ok.pf m d
  have := cmp_smul (B := .names (nms (p ^ (m + 1)) ι d)) ⟨cN, block_names_on_iff_livesOn₂.2 (cF.livesOn (dependsOn_coordinateRestriction₅ _))⟩
    (block_names_on_iff_livesOn₂.2 (livesOn_zetaFG S ok.pf le_rfl)) (low_box_co S ok.pf ok.le d)
  simpa only [oppositeZetaLow, block_names_neg_eq_negT₂, block_names_on_iff_livesOn₂, block_names_top_eq_FZ] using this

theorem opp_oppositeZetaLow (m d : ℕ) : Fil.Opp (S.zF γ ι (low p m d)) (S.oppositeZetaLow γ lam ι m d) ∧ InInvariantPolarCone (S.oppositeZetaLow γ lam ι m d) ∧
    LivesOn (nms (p ^ (m + 1)) ι d) (S.oppositeZetaLow γ lam ι m d) :=
  (S.compatible_oppositeZetaLow ok m d).imp_right fun h => h.imp_right And.left

theorem keeps_oppositeZetaLow (h : N ≤ low p m d) :
    Fil.Keeps (S.zF γ ι (low p m d)) (S.oppositeZetaLow γ lam ι m d) (S.zF γ ι N) := by
  refine (S.compatible_oppositeZetaLow ok m d).2.2.2 _ (livesOn_zetaFG S ok.pf h) ?_
  rw [coneInner_comm, S.inner_zetaFG_eq_profileLogIntegral_mul ok.pf h, S.inner_zF_zF_low_eq_pip_mul_length ok.pf ok.pf h, ← mul_assoc, ← pip_add_pip_smul_oneI_sub ok.pf ok.le, add_mul]
  exact add_le_add_right (le_inner_boxSum_complement S ok.pf h) _

private theorem stage_succ (h : eA d ∈ C) : S.zF γ ι (C ⊓ low p m (d + 1)) ⊞₂ S.oppositeZetaLow γ lam ι m (d + 1) =
    S.zF γ ι (C ⊓ low p m d) ⊞₂ S.oppositeZetaLow γ lam ι m d := by
  have duo := duo_jet_complement S ok.pf ok.le (unif_form_basisVector (ι := ι) (m := m) d)
  have f₁ := fix_zetaFG (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m d ≤ _)
  have f₂ := (S.co_basic (lam := lam) (ι := ι) ok.pf m d).2
  have on₁ := livesOn_zetaFG (ι := ι) S ok.pf (inf_le_right : C ⊓ low p m (d + 1) ≤ _)
  have on₂ := (S.co_basic (lam := lam) (ι := ι) ok.pf m (d + 1)).2.livesOn (dependsOn_coordinateRestriction₅ _)
  have flat : FlatOn (insert d (Finset.range d)) fun l => S.co γ lam (m + 1) (fm ι (eA l : AA p m)) :=
    flatOn_of_indep (Z := fun l => fm ι (eA l : AA p m)) (indep_form_basis _) fun l _ => co_mem S ok.pf (unif_form_basisVector l) lam
  have on₃ := (((cone_fix _).1.box _ f₁ _ f₂).livesOn (dependsOn_coordinateRestriction₅ _)).mono
    ((names_succ _ d).ge.trans' Finset.subset_union_left)
  have on₄ := ((cone_livesOn _).1.smul lam _ ((fix_varFiltration (W := W) ⟨_, dependsOn_coordinateRestriction₅ _⟩).livesOn (dependsOn_coordinateRestriction₅ _))).mono
    ((names_succ (ι := ι) (p ^ (m + 1)) d).ge.trans' Finset.subset_union_right)
  rw [oppositeZetaLow, oppositeZetaLow, assoc_smul_neg on₁ on₂, assoc_smul_neg (f₁.livesOn (dependsOn_coordinateRestriction₅ _)) (f₂.livesOn (dependsOn_coordinateRestriction₅ _)),
    inf_low_succ h, zF_span_eA_sup_of_le_low S ok.pf inf_le_right, Finset.range_add_one, flat.insert Finset.notMem_range_self,
    (N_prod_var (indep_fm_eA_TI_nms d) duo.inN duo.inN' duo.box duo.fix duo.fix' f₁ f₂).2.2,
    S.box_co ok.pf ok.le (unif_form_basisVector d), variableFiltration_form_basis, box_comm (lam • FZ W _), ← assoc_smul_neg on₃ on₄, ← smul_box,
    names_succ, ← negCoordinateFiltration_eq_box_union (disjoint_names_singleton _ d)]

private theorem stage_mono (h : ∀ l, d ≤ l → eA l ∈ C) {d' : ℕ} (hd : d ≤ d') :
    S.zF γ ι (C ⊓ low p m d') ⊞₂ S.oppositeZetaLow γ lam ι m d' = S.zF γ ι (C ⊓ low p m d) ⊞₂ S.oppositeZetaLow γ lam ι m d := by
  induction d', hd using Nat.le_induction with
  | base => rfl
  | succ d' hd ih => rw [S.stage_succ ok (h d' hd), ih]

theorem zM_eq_zF_inf_low_box_negV (h : ∀ l, d ≤ l → eA l ∈ C) :
    S.zM γ lam ι C = S.zF γ ι (C ⊓ low p m d) ⊞₂ S.oppositeZetaLow γ lam ι m d := by
  have ex : ∃ d, ∀ l, d ≤ l → eA l ∈ C := ⟨d, h⟩
  rw [zM, ite_eq_right (Cof.not_fg (eventually_atTop.2 ex)), dite_eq_left ex,
    ← S.stage_mono ok ex.choose_spec (le_max_left _ d), S.stage_mono ok h (le_max_right _ d)]

theorem zM_inN_and_exists_livesOn (h : IsAdmissibleModule N) :
    InInvariantPolarCone (S.zM γ lam ι N) ∧ ∃ d, LivesOn (nms (p ^ (m + 1)) ι d) (S.zM γ lam ι N) := by
  rcases h with h | h
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 h
    rw [S.moduleZeta_eq_frameZeta_of_fg h]
    exact ⟨(S.zF_inN_and_fix_and_norm_sq_of_fg ok.pf h).1, d, livesOn_zetaFG S ok.pf hd⟩
  · obtain ⟨d, hd⟩ := eventually_atTop.1 h
    obtain ⟨opp, inN, on⟩ := S.opp_oppositeZetaLow (ι := ι) ok m d
    rw [S.zM_eq_zF_inf_low_box_negV ok hd]
    refine ⟨?_, d, (cone_livesOn _).1.box _ (livesOn_zetaFG S ok.pf inf_le_right) _ on⟩
    simpa using (N'_shift opp ⟨(S.zF_inN_and_fix_and_norm_sq_of_fg ok.pf (fg_low d)).1, _, livesOn_zetaFG S ok.pf le_rfl⟩ ⟨inN, _, on⟩
      (S.zF_inN_and_fix_and_norm_sq_of_fg ok.pf (fg_of_le (fg_low d) inf_le_right)).1 (S.keeps_oppositeZetaLow ok inf_le_right) 1).2

private theorem neg_opp (m d : ℕ) : S.oppositeZetaLow γ lam ι m d ⊞₂ S.zF γ ι (low p m d) = 0 := (S.opp_oppositeZetaLow ok m d).1.symm

private theorem par_oppositeZetaLow (h : N ≤ low p m d) :
    HCone.Par (S.oppositeZetaLow γ lam ι m d) (S.zF γ ι (low p m d)) (S.zF γ ι N) :=
  ((S.opp_oppositeZetaLow ok m d).1.keeps_iff_par.1 (S.keeps_oppositeZetaLow ok h)).symm

private theorem inner_zF_negV_eq_neg_pip_mul_length (h : N ≤ low p m d) : ip (S.zF γ ι N) (S.oppositeZetaLow γ lam ι m d) = -(profileInnerProduct p γ γ * rlen N ⊥) := by
  rw [← S.inner_zF_zF_low_eq_pip_mul_length ok.pf ok.pf h]
  exact eq_neg_of_add_eq_zero_left (S.par_oppositeZetaLow ok h)

omit ok [W.IsDense] in
private theorem exists_stage_of_fg_of_cofinite (hN : N.FG) (hC : Cof C) : ∃ d, N ≤ low p m d ∧ ∀ l, d ≤ l → eA l ∈ C := by
  obtain ⟨d, hd⟩ := fg_iff_le_low.1 hN
  obtain ⟨d', hd'⟩ := eventually_atTop.1 hC
  exact ⟨max d d', hd.trans (low_mono (le_max_left _ _)), fun l hl => hd' l (le_of_max_le_right hl)⟩

omit ok [Fact p.Prime] [W.IsDense] in
private theorem stage_cc {C' : Sm p m} (hC : Cof C) (hC' : Cof C') :
    ∃ d, (∀ l, d ≤ l → eA l ∈ C) ∧ ∀ l, d ≤ l → eA l ∈ C' :=
  (eventually_atTop.1 (hC.and hC')).imp fun _ hd => ⟨fun l hl => (hd l hl).1, fun l hl => (hd l hl).2⟩

private theorem zeta_modular_of_fg_of_cofinite (hN : N.FG) (hC : Cof C) :
    S.zM γ lam ι N ⊞₂ S.zM γ lam ι C = S.zM γ lam ι (N ⊔ C) ⊞₂ S.zM γ lam ι (N ⊓ C) := by
  obtain ⟨d, hd, far⟩ := exists_stage_of_fg_of_cofinite hN hC
  have inf : N ⊓ (C ⊓ low p m d) = N ⊓ C := by rw [← inf_assoc, inf_eq_left.2 (inf_le_left.trans hd)]
  have sup : N ⊔ C ⊓ low p m d ≤ low p m d := sup_le hd inf_le_right
  rw [S.moduleZeta_eq_frameZeta_of_fg hN, S.moduleZeta_eq_frameZeta_of_fg (fg_of_le hN inf_le_left), S.zM_eq_zF_inf_low_box_negV ok far,
    S.zM_eq_zF_inf_low_box_negV ok fun l hl => Submodule.mem_sup_right (far l hl), sup_inf_assoc_of_le _ hd,
    ← HCone.Par.assoc (S.neg_opp ok m d) (S.par_oppositeZetaLow ok hd) (S.par_oppositeZetaLow ok inf_le_right),
    S.zF_box_eq_zF_sup_box_zF_inf ok.pf hN (fg_of_le (fg_low d) inf_le_right), inf, box_comm (S.zF γ ι (N ⊔ _)),
    HCone.Par.assoc (S.neg_opp ok m d) (S.par_oppositeZetaLow ok (inf_le_left.trans hd)) (S.par_oppositeZetaLow ok sup), box_comm]

private theorem mod_cc {C' : Sm p m} (hC : Cof C) (hC' : Cof C') :
    S.zM γ lam ι C ⊞₂ S.zM γ lam ι C' = S.zM γ lam ι (C ⊔ C') ⊞₂ S.zM γ lam ι (C ⊓ C') := by
  obtain ⟨d, far, far'⟩ := stage_cc hC hC'
  have opp := S.neg_opp (ι := ι) ok m d
  have two : ∀ {A A' : Sm p m}, A ≤ low p m d → A' ≤ low p m d →
      (S.zF γ ι A ⊞₂ S.oppositeZetaLow γ lam ι m d) ⊞₂ (S.zF γ ι A' ⊞₂ S.oppositeZetaLow γ lam ι m d) =
        (S.zF γ ι A ⊞₂ S.zF γ ι A') ⊞₂ (S.oppositeZetaLow γ lam ι m d ⊞₂ S.oppositeZetaLow γ lam ι m d) := fun hA hA' =>
    (CutMap.box_box_ends opp opp (S.par_oppositeZetaLow ok hA) (S.par_oppositeZetaLow ok hA') (S.par_oppositeZetaLow ok hA) (S.par_oppositeZetaLow ok hA')
      (par_self opp)).symm
  rw [S.zM_eq_zF_inf_low_box_negV ok far, S.zM_eq_zF_inf_low_box_negV ok far', S.zM_eq_zF_inf_low_box_negV ok fun l hl => Submodule.mem_sup_left (far l hl),
    S.zM_eq_zF_inf_low_box_negV ok fun l hl => Submodule.mem_inf.2 ⟨far l hl, far' l hl⟩, two inf_le_right inf_le_right,
    two inf_le_right inf_le_right, sup_inf_low far far', inf_inf_distrib_right,
    S.zF_box_eq_zF_sup_box_zF_inf ok.pf (fg_of_le (fg_low d) inf_le_right) (fg_of_le (fg_low d) inf_le_right)]

private theorem gram_fg_cofinite (hN : N.FG) (hC : Cof C) :
    ip (S.zM γ lam ι N) (S.zM γ lam ι C) = -(profileInnerProduct p γ γ * rlen N C) := by
  obtain ⟨d, hd, far⟩ := exists_stage_of_fg_of_cofinite hN hC
  rw [S.moduleZeta_eq_frameZeta_of_fg hN, S.zM_eq_zF_inf_low_box_negV ok far,
    HCone.Par.inner_box_of_parallel (S.neg_opp ok m d) (S.par_oppositeZetaLow ok inf_le_right) (S.par_oppositeZetaLow ok hd), S.inner_zF_negV_eq_neg_pip_mul_length ok hd,
    S.inner_zF_eq_pip_mul_length_inf ok.pf hN (fg_of_le (fg_low d) inf_le_right), relLength_eq_sub_length_inf_of_fg hN C, ← inf_assoc,
    inf_eq_left.2 (inf_le_left.trans hd)]
  ring

private theorem gram_cc {C' : Sm p m} (hC : Cof C) (hC' : Cof C') :
    ip (S.zM γ lam ι C) (S.zM γ lam ι C') = profileInnerProduct p γ γ * rlen ⊤ (C ⊔ C') := by
  obtain ⟨d, far, far'⟩ := stage_cc hC hC'
  have opp := S.neg_opp (ι := ι) ok m d
  have fg : ∀ A : Sm p m, (A ⊓ low p m d).FG := fun _ => fg_of_le (fg_low d) inf_le_right
  have par : ∀ A : Sm p m, HCone.Par (S.oppositeZetaLow γ lam ι m d) (S.zF γ ι (low p m d)) (S.zF γ ι (A ⊓ low p m d)) :=
    fun _ => S.par_oppositeZetaLow ok inf_le_right
  have self : ip (S.oppositeZetaLow γ lam ι m d) (S.oppositeZetaLow γ lam ι m d) = profileInnerProduct p γ γ * rlen (low p m d) ⊥ := by
    rw [eq_neg_of_add_eq_zero_left (par_self opp), coneInner_comm, S.inner_zF_negV_eq_neg_pip_mul_length ok le_rfl, neg_neg]
  rw [S.zM_eq_zF_inf_low_box_negV ok far, S.zM_eq_zF_inf_low_box_negV ok far', HCone.Par.inner_box_of_parallel opp (par C') ((par C).box opp (par_self opp)),
    coneInner_comm, coneInner_comm (_ ⊞₂ _), HCone.Par.inner_box_of_parallel opp (par C) (par C'), HCone.Par.inner_box_of_parallel opp (par C) (par_self opp),
    self, coneInner_comm (S.oppositeZetaLow γ lam ι m d), S.inner_zF_negV_eq_neg_pip_mul_length ok inf_le_right, S.inner_zF_negV_eq_neg_pip_mul_length ok inf_le_right,
    S.inner_zF_eq_pip_mul_length_inf ok.pf (fg C') (fg C), relLength_top_eq_sub_low fun l hl => Submodule.mem_sup_left (far l hl), sup_inf_low far far',
    inf_comm (C' ⊓ _), eq_sub_of_add_eq (length_sup_add_length_inf_of_fg (fg C) (fg C'))]
  ring

theorem zCore : ExactModuleModularLaw m (profileInnerProduct p γ γ) (S.zM γ lam ι) where
  mass := W.mass
  pos := ok.pos
  bot := (S.moduleZeta_eq_frameZeta_of_fg Submodule.fg_bot).trans (S.zF_bot_eq_zero ok.pf)
  top := by
    rw [S.zM_eq_zF_inf_low_box_negV ok (d := 0) fun _ _ => Submodule.mem_top, top_inf_eq]
    exact (S.opp_oppositeZetaLow ok m 0).1
  mod N N' hN hN' := by
    rcases hN with hN | hN <;> rcases hN' with hN' | hN'
    · rw [S.moduleZeta_eq_frameZeta_of_fg hN, S.moduleZeta_eq_frameZeta_of_fg hN', S.moduleZeta_eq_frameZeta_of_fg (hN.sup hN'), S.moduleZeta_eq_frameZeta_of_fg (fg_of_le hN inf_le_left), S.zF_box_eq_zF_sup_box_zF_inf ok.pf hN hN']
    · exact S.zeta_modular_of_fg_of_cofinite ok hN hN'
    · rw [box_comm, sup_comm, inf_comm, S.zeta_modular_of_fg_of_cofinite ok hN' hN]
    · exact S.mod_cc ok hN hN'
  gram_fg_fg N N' hN hN' := by rw [S.moduleZeta_eq_frameZeta_of_fg hN, S.moduleZeta_eq_frameZeta_of_fg hN', S.inner_zF_eq_pip_mul_length_inf ok.pf hN hN']
  gram_fg_cofinite N C hN hC := S.gram_fg_cofinite ok hN hC
  gram_cc C C' hC hC' := S.gram_cc ok hC hC'

end Sys
end AbcFoundations.WittJets
