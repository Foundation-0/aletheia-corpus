module
public import AbcConjecture.Foundations.WittJets.ExactJets.ModularIdentity
public import AbcConjecture.Foundations.JetTheory.SubspacePoints.Gradings
public import AbcConjecture.Foundations.JetTheory.CutMap.IndexSets
import AbcConjecture.Foundations.JetTheory.FrameCones.FrameLevels

@[expose] public section
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false
noncomputable section
namespace AbcFoundations.WittJets.LevelFrame
open HCone JetTheory SubspacePoints
variable {p m : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0} {ι : ℕ ↪ ℕ} {d : ℕ}
  {N C C' : Sm p m}

theorem low_eq_diag (d : ℕ) : low p m d = diag (1 : FinitaryGLZModPow p m) fun _ : Fin d => m + 1 := by
  ext a
  rw [mem_diag fun _ => le_rfl, low, Finsupp.mem_supported']
  simp only [Nat.sub_self, pow_zero, one_dvd, implies_true, true_and, Set.mem_Iio, not_lt]
  rfl

theorem low_mono {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' :=
  Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem disjoint_low_span_basis (d : ℕ) : Disjoint (low p m d) (.span _ {eA d}) :=
  (isCompl_low_far d).disjoint.mono_right (Submodule.span_mono (by rintro _ rfl; exact ⟨d, Set.self_mem_Ici, rfl⟩))

theorem inf_low_succ (h : eA d ∈ C) : C ⊓ low p m (d + 1) = .span _ {eA d} ⊔ C ⊓ low p m d := by
  have e : low p m (d + 1) = .span _ {eA d} ⊔ low p m d := by
    rw [low, low, show Set.Iio (d + 1) = {d} ∪ Set.Iio d by ext; simp, Finsupp.supported_union,
      Finsupp.supported_eq_span_single _ {d}, Set.image_singleton]
  rw [e, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h), inf_comm]

theorem sup_inf_low (h : ∀ l, d ≤ l → eA l ∈ C) (h' : ∀ l, d ≤ l → eA l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = (C ⊓ low p m d ⊔ C' ⊓ low p m d) ⊔ far 1 d := by
    rw [sup_sup_distrib_right, ← cof_eq h, ← cof_eq h']
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right), (isCompl_low_far d).symm.inf_eq_bot, sup_bot_eq]

theorem relLength_eq_sub_length_inf_of_fg (h : N.FG) (C : Sm p m) : rlen N C = rlen N ⊥ - rlen (N ⊓ C) ⊥ := by
  rw [relLength_add₂ bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h), relLength_inf₂, add_sub_cancel_right]

theorem relLength_top_eq_sub_low (h : ∀ l, d ≤ l → eA l ∈ C) : rlen ⊤ C = rlen (low p m d) ⊥ - rlen (C ⊓ low p m d) ⊥ := by
  have top : low p m d ⊔ C = ⊤ :=
    top_le_iff.1 ((isCompl_low_far d).sup_eq_top.ge.trans (sup_le_sup_left (le_sup_right.trans (cof_eq h).ge) _))
  rw [← top, relLength_sup₃, relLength_eq_sub_length_inf_of_fg (fg_low d), inf_comm]

theorem pip_add_pip_smul_oneI_sub (hγ : IsWindowProfile p γ) (le : ∀ μ, γ μ ≤ lam) :
    profileInnerProduct p γ γ + profileInnerProduct p γ (lam • oneI p - γ) = lam * profileLogIntegral p γ := by
  rw [← profileInner_add hγ.1 ((profile_oneI.smul lam).sub hγ.1.1).1 hγ.1, profileInnerProduct, profileLogIntegral, ← MeasureTheory.integral_const_mul]
  refine congrArg _ (funext fun μ => ?_)
  by_cases hμ : μ ∈ WindowInterval p
  · simp [oneI, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem unif_form_basisVector (l : ℕ) : Unif (fm ι (eA l : AA p m)) := unif_form_fr ι 1 l

theorem indep_form_basis (s : Finset ℕ) : IndepF fun l : s => fm ι (eA l : AA p m) :=
  (unif_pi_iff.1 (FrameCones.unif_frm_on ι (1 : FinitaryGLZModPow p m) s)).2

theorem fix_TI_nms_of_fix_fm_eA {l : ℕ} (h : l < d) {y : W.M.F} (hy : Fix (fm ι (eA l : AA p m)) y) :
    Fix (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d)) y :=
  hy.mono (funOf_coordinateRestriction₄ (form_dependsOn ι (Finsupp.support_single_subset.trans (by simpa using h))))

theorem names_succ (q d : ℕ) : nms q ι (d + 1) = nms q ι d ∪ nmS q ι {d} := by
  rw [nms, nms, ← Finset.image_union, Finset.range_add_one, Finset.insert_eq, Finset.union_comm]

theorem disjoint_names_singleton (q d : ℕ) : Disjoint (nms q ι d) (nmS q ι {d}) := disjoint_nameSet (by simp)

theorem indep_fm_eA_TI_nms (d : ℕ) : Indep (fm ι (eA d : AA p m)) (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d)) :=
  indep_of_disjoint (form_dependsOn_nameSet ι (s := {d}) Finsupp.support_single_subset) (dependsOn_coordinateRestriction₅ _)
    (disjoint_names_singleton _ d).symm

theorem variableFiltration_form_basis (d : ℕ) : FZ W (fm ι (eA d : AA p m)) = FZ W (CoordinateRestriction₂ (nmS (p ^ (m + 1)) ι {d})) := by
  rw [varFiltration_nameSet, SubspacePoints.finsetBoxSum_singleton, fm, form_single, ← (is_coord (two_le p m) _).top, block_names_top_eq_FZ]

variable [W.IsDense]

theorem assoc_smul_neg {I : Finset Name} {x y : W.M.F} (hx : LivesOn I x) (hy : LivesOn I y) (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • negCoordinateFiltration W I) = x ⊞₂ y ⊞₂ c • negCoordinateFiltration W I :=
  (HCone.Par.assoc (opp_smul (neg_opp I) c) ((par_neg hx).smul_left c) ((par_neg hy).smul_left c)).symm

theorem normal_and_fix_boxSum_range {x : ℕ → W.M.F} (hx : ∀ l, InInvariantPolarCone (x l) ∧ Fix (fm ι (eA l : AA p m)) (x l)) (d : ℕ) :
    InInvariantPolarCone (finsetBoxSum (Finset.range d) x) ∧ Fix (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d)) (finsetBoxSum (Finset.range d) x) :=
  ⟨(inner_box_finsetBoxSum_of_indep (Z := fun l => fm ι (eA l : AA p m)) (indep_form_basis _) fun l _ => polarSumPair_zero (hx l).1 (hx l).2).1,
    (cone_fix _).1.finsetBoxSum₂ fun l hl => fix_TI_nms_of_fix_fm_eA (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : Sys D) (hγ : IsWindowProfile p γ)
include hγ

theorem fix_zetaFG (h : N ≤ low p m d) : Fix (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d)) (S.zF γ ι N) :=
  (S.zF_inN_and_fix_and_norm_sq_of_fg hγ (fg_of_le (fg_low d) h)).2.1.mono (funOf_coordinateRestriction₄ (submoduleValues_dependsOn h))

theorem livesOn_zetaFG (h : N ≤ low p m d) : LivesOn (nms (p ^ (m + 1)) ι d) (S.zF γ ι N) :=
  (fix_zetaFG S hγ h).livesOn (dependsOn_coordinateRestriction₅ _)

theorem G_mem {n : ℕ} {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) : InInvariantPolarCone (S.G γ n n E) ∧ Fix E (S.G γ n n E) :=
  ⟨(S.isNormalPoint_exactJet hγ le_rfl).inN E hE, (S.isNormalPoint_exactJet hγ le_rfl).eqv.fix hE⟩

theorem co_mem {n : ℕ} {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) (lam : ℝ≥0) :
    InInvariantPolarCone (S.co γ lam n E) ∧ Fix E (S.co γ lam n E) :=
  ⟨(S.isNormalPoint_co hγ lam n).inN E hE, (S.isNormalPoint_co hγ lam n).eqv.fix hE⟩

theorem duo_jet_complement (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) :
    PolarSumPair E (S.G γ n n E) (S.co γ lam n E) :=
  ⟨(G_mem S hγ hE).1, (co_mem S hγ hE lam).1, S.box_co hγ le hE ▸ (inInvariantPolarCone_variableFiltration hE.1).smul lam, (G_mem S hγ hE).2,
    (co_mem S hγ hE lam).2⟩

theorem zF_low_eq_boxF_range (d : ℕ) : S.zF γ ι (low p m d) =
    finsetBoxSum (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (fm ι (eA l : AA p m)) := by
  have flat : FlatOn (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (fm ι (eA l : AA p m)) :=
    flatOn_of_indep (Z := fun l => fm ι (eA l : AA p m)) (indep_form_basis _) fun l _ => G_mem S hγ (unif_form_basisVector l)
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ] at flat ⊢
  rw [flat.map, low_eq_diag, S.zF_diag_eq_zD hγ fun _ => le_rfl]
  rfl

theorem zF_span_eA_sup_of_le_low (h : N ≤ low p m d) :
    S.zF γ ι (.span _ {eA d} ⊔ N) = S.G γ (m + 1) (m + 1) (fm ι (eA d : AA p m)) ⊞₂ S.zF γ ι N := by
  rw [← S.frameZeta_lineModule hγ (show IsUnimodularVector (eA d : AA p m) from isUnimodularVector_frameVector 1 d) le_rfl, line_top,
    S.zF_box_eq_zF_sup_box_zF_inf hγ (Submodule.fg_span_singleton _) (fg_of_le (fg_low d) h),
    ((disjoint_low_span_basis d).symm.mono_right h).eq_bot, S.zF_bot_eq_zero hγ, box_zero]

theorem low_box_co (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.zF γ ι (low p m d) ⊞₂ finsetBoxSum (Finset.range d) (fun l => S.co γ lam (m + 1) (fm ι (eA l : AA p m))) =
      lam • FZ W (CoordinateRestriction₂ (nms (p ^ (m + 1)) ι d)) := by
  rw [zF_low_eq_boxF_range S hγ, top_frame ι (in_one d : FinitaryGLRing.MemFiniteLevel (1 : FinitaryGLZModPow p m) d), smul_finsetBoxSum,
    (inner_box_finsetBoxSum_of_indep (Z := fun l => fm ι (eA l : AA p m)) (indep_form_basis _) fun l _ => duo_jet_complement S hγ le (unif_form_basisVector l)).2.2]
  exact SubspacePoints.finsetBoxSum_congr₂ fun l _ => S.box_co hγ le (unif_form_basisVector l)

theorem le_inner_boxSum_complement (h : N ≤ low p m d) : profileInnerProduct p γ (lam • oneI p - γ) * rlen N ⊥ ≤
    ip (S.zF γ ι N) (finsetBoxSum (Finset.range d) fun l => S.co γ lam (m + 1) (fm ι (eA l : AA p m))) := by
  have hγ' : IsWindowProfile p (lam • oneI p - γ) := (profile_oneI.smul lam).sub hγ.1.1
  have rest_mem : ∀ l, InInvariantPolarCone (lam • rest D (m + 1) (fm ι (eA l : AA p m))) ∧
      Fix (fm ι (eA l : AA p m)) (lam • rest D (m + 1) (fm ι (eA l : AA p m))) := fun l =>
    ⟨((Sys.isNormalPoint_rest (D := D) _).inN _ (unif_form_basisVector l)).smul lam,
      (cone_fix _).1.smul lam _ ((Sys.isNormalPoint_rest (D := D) _).eqv.fix (unif_form_basisVector l))⟩
  have co_eq : ∀ E, S.G (lam • oneI p - γ) (m + 1) (m + 1) E ⊞₂ lam • rest D (m + 1) E = S.co γ lam (m + 1) E :=
    fun E => by rw [S.G_self]; rfl
  have split := (inner_box_finsetBoxSum_of_indep (s := Finset.range d) (Z := fun l => fm ι (eA l : AA p m)) (indep_form_basis _) fun l _ =>
    ⟨(G_mem S hγ' (unif_form_basisVector l)).1, (rest_mem l).1, co_eq _ ▸ (co_mem S hγ (unif_form_basisVector l) lam).1,
      (G_mem S hγ' (unif_form_basisVector l)).2, (rest_mem l).2⟩).2.2
  simp only [co_eq] at split
  rw [← split, ← zF_low_eq_boxF_range S hγ', ← S.inner_zF_zF_low_eq_pip_mul_length hγ hγ' h]
  exact (le_add_of_nonneg_right
    (S.inner_zF_nonneg_of_inPlus hγ (fg_of_le (fg_low d) h) ⟨_, (normal_and_fix_boxSum_range rest_mem d).2⟩)).trans (coneInner_box_superadditive _ _ _)

end AbcFoundations.WittJets.LevelFrame
