module
public import AbcConjecture.Foundations.WittJets.ExactJets.Level
public import AbcConjecture.Foundations.WittJets.ExactJets.FrameLaws.NormalForm
public import AbcConjecture.Foundations.JetTheory.DigitChart.RayAndDigitCone
public import AbcConjecture.Foundations.JetTheory.FrameCones.ShiftExchange
public import AbcConjecture.Foundations.JetTheory.CutMap.IndexSets

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory
variable {p m : ℕ} [Fact p.Prime]

def upper (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) := ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem bijective_red_upper {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (red p j x, upper p n j x) := by
  have pow : p ^ n = p ^ j * p ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
  have val : ∀ x : ZMod (p ^ n), (upper p n j x).val = x.val / p ^ j := fun x =>
    ZMod.val_cast_of_lt (Nat.div_lt_of_lt_mul (pow ▸ x.val_lt))
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ?_, by simpa using pow⟩
  have low : x.val % p ^ j = y.val % p ^ j := by
    simpa only [red, ZMod.val_natCast] using congrArg (fun q => q.1.val) e
  have high : x.val / p ^ j = y.val / p ^ j := by
    simpa only [val] using congrArg (fun q => q.2.val) e
  refine ZMod.val_injective _ ?_
  rw [← Nat.div_add_mod x.val (p ^ j), low, high, Nat.div_add_mod]

variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : Sm p m}

abbrev nam (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : Name := nm (p ^ (m + 1)) (ι l)

def others (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset Name := (nms (p ^ (m + 1)) ι d).erase (nam p m ι l)

omit [Fact p.Prime] in
theorem disjoint_others : Disjoint {nam p m ι l} (others p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)

omit [Fact p.Prime] in
theorem name_mem_others {k : ℕ} (hk : k < d) (ne : k ≠ l) : nam p m ι k ∈ others p m ι l d :=
  Finset.mem_erase.2 ⟨fun e => ne (ι.injective (FrameCones.name_inj₂.1 e)), FrameCones.mem_initialNames.2 ⟨k, hk, rfl⟩⟩

omit [Fact p.Prime] in
theorem others_union (hl : l < d) : others p m ι l d ∪ {nam p m ι l} = nms (p ^ (m + 1)) ι d := by
  rw [Finset.union_comm, ← Finset.insert_eq]
  exact Finset.insert_erase (FrameCones.mem_initialNames.2 ⟨l, hl, rfl⟩)

omit [Fact p.Prime] in
theorem dependsOn_fm_eA_of_nam_mem {I : Finset Name} (h : nam p m ι l ∈ I) : DependsOn (fm ι (eA l : AA p m)) (I : Set Name) := by
  rw [fm, eA, form_single]
  exact FrameCones.coord_dependsOn h

omit [Fact p.Prime] in
theorem apply_eq_zero_of_mem_hyp {a : AA p m} (h : a ∈ hyp 1 l) : a l = 0 := by
  refine (Submodule.span_le (p := LinearMap.ker (Finsupp.lapply l))).2 ?_ h
  rintro _ ⟨k, hk, rfl⟩
  exact Finsupp.single_eq_of_ne' hk

omit [Fact p.Prime] in
theorem submoduleValues_dependsOn_others (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (submoduleValues ι N) (others p m ι l d : Set Name) := fun ω ω' e => funext fun a => by
  simp only [submoduleValues, fm, form]
  refine Finsupp.sum_congr fun k hk => congrArg (a.1 k * ·) (FrameCones.coord_dependsOn (name_mem_others ?_ ?_) e)
  · exact (Finsupp.mem_supported _ _).1 (h a.2) hk
  · rintro rfl
    exact Finsupp.mem_support_iff.1 hk (apply_eq_zero_of_mem_hyp (h' a.2))

theorem names_is_form_basis : (Blk.names {nam p m ι l}).GeneratesBlock (fm ι (eA l : AA p m)) := by
  rw [fm, eA, form_single]
  exact is_coord (Nat.one_lt_pow m.succ_ne_zero (Fact.out : p.Prime).one_lt) _

theorem isUnimodularVector_eA : IsUnimodularVector (eA l : AA p m) := isUnimodularVector_frameVector 1 l

theorem unif_form_basis : Unif (fm ι (eA l : AA p m)) := unif_form_of_unimodular isUnimodularVector_eA

variable {W : ResData p} {D : Digits W} [W.IsDense] (S : Sys D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0} (ok : Ok p γ lam)
namespace Sys
include ok

theorem exists_co {n j : ℕ} (hj : j ≤ n) {E : NameSampleSpace → ZMod (p ^ n)} (hE : Unif E) : ∃ y, InInvariantPolarCone y ∧ Fix E y ∧
    S.G γ n j E ⊞₂ y = lam • FZ W E ∧
    ∀ j' ≤ j, lam * ip (S.G γ n j' E) (FZ W E) ≤ ip (S.G γ n j' E) (S.G γ n j E) + ip (S.G γ n j' E) y := by
  have bij := bijective_red_upper (p := p) hj
  have two : Unif (pair (red p j ∘ E) (upper p n j ∘ E)) := FiniteVariables.unif_equiv hE (.ofBijective _ bij)
  obtain ⟨u₁, u₂, ind⟩ := unif_pair_iff.1 two
  have co := S.isNormalPoint_co ok.pf lam j
  have nF : InInvariantPolarCone (lam • FZ W (upper p n j ∘ E)) := (inInvariantPolarCone_variableFiltration u₂.1).smul lam
  have fF : Fix (upper p n j ∘ E) (lam • FZ W (upper p n j ∘ E)) := (cone_fix _).1.smul lam _ (fix_varFiltration u₂.1)
  have low : ∀ j' ≤ j, S.G γ n j' E = S.G γ j j' (red p j ∘ E) := fun j' h => by rw [← S.G_up h hj]
  have isNormalPoint₂ := fun j' (h : j' ≤ j) => S.isNormalPoint_exactJet ok.pf h
  refine ⟨S.co γ lam j (red p j ∘ E) ⊞₂ lam • FZ W (upper p n j ∘ E),
    (N_box_var ind (co.inN _ u₁) (co.eqv.fix u₁) fF).2 nF,
    (cone_fix E).1.box _ ((co.eqv.fix u₁).mono (FiniteVariables.funOf_comp E _)) _ (fF.mono (FiniteVariables.funOf_comp E _)), ?_,
    fun j' h => ?_⟩
  · rw [low j le_rfl, box_comm, box_comm (S.co _ _ _ _),
      ← (N_cancel_var ind.symm nF fF (co.eqv.fix u₁) ((isNormalPoint₂ j le_rfl).eqv.fix u₁)).2, box_comm (S.co _ _ _ _),
      S.box_co ok.pf ok.le u₁, ← smul_box, box_comm, ← (varFiltration_pair ind).1]
    exact congrArg _ (varFiltration_congr (FiniteVariables.funOf_comp E fun x => (red p j x, upper p n j x))
      fun _ _ e => bij.1 e)
  · have lower := coneInner_box_superadditive (S.G γ n j' E) (S.co γ lam j (red p j ∘ E)) (lam • FZ W (upper p n j ∘ E))
    have gram := S.gram γ γ n j' j E ok.pf ok.pf (h.trans hj) hj hE
    rw [min_eq_left h] at gram
    rw [coneInner_comm _ (FZ W E), S.G_mass ok.pf (h.trans hj) hE, gram]
    nth_rw 1 2 [low j' h] at lower
    rw [S.inner_jet_complement ok.pf ok.le h u₁, N_var ind ((isNormalPoint₂ j' h).inN _ u₁) ((isNormalPoint₂ j' h).eqv.fix u₁) fF] at lower
    linarith

theorem exists_opp_G (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    Fil.Opp (S.G γ (m + 1) j (fm ι (eA l : AA p m))) o ∧ InInvariantPolarCone o ∧ LivesOn {nam p m ι l} o ∧
      ∀ j' ≤ j, Fil.Keeps (S.G γ (m + 1) j (fm ι (eA l : AA p m))) o (S.G γ (m + 1) j' (fm ι (eA l : AA p m))) := by
  obtain ⟨y, hN, fix, sum, prod⟩ := S.exists_co ok hj (unif_form_basis (ι := ι) (l := l))
  have on := fun j' (h : j' ≤ j) =>
    ((S.isNormalPoint_exactJet ok.pf (h.trans hj)).eqv.fix (unif_form_basis (ι := ι) (l := l))).on names_is_form_basis.ge
  obtain ⟨opp, hN', on', keeps⟩ := cmp_smul ⟨hN, fix.on names_is_form_basis.ge⟩ (on j le_rfl) (by rw [sum, names_is_form_basis.top])
  refine ⟨_, opp, hN', by simpa [Blk.LivesOnBlock, Blk.names] using on', fun j' h => keeps _ (on j' h) ?_⟩
  rw [names_is_form_basis.top]
  exact prod j' h

theorem boxSum_complement_eq_erase (hl : l < d) :
    (finsetBoxSum (Finset.range d) fun k => S.co γ lam (m + 1) (fm ι (eA k : AA p m))) =
      S.co γ lam (m + 1) (fm ι (eA l : AA p m)) ⊞₂
        finsetBoxSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (fm ι (eA k : AA p m)) := by
  have co := S.isNormalPoint_co ok.pf lam (m + 1)
  obtain ⟨𝒦, flat, mem, -⟩ := N_flat (unif_pi_iff.1 (unif_frame (ι := ι) (1 : FinitaryGLZModPow p m) d)).2
    (x := fun k : Fin d => S.co γ lam (m + 1) (fm ι (eA k : AA p m))) fun k => ⟨co.inN _ unif_form_basis, co.eqv.fix unif_form_basis⟩
  have ins := Finset.insert_erase (Finset.mem_range.2 hl)
  nth_rw 1 [← ins]
  exact finsetBoxSum_insert flat (Finset.notMem_erase l _) fun k hk => mem ⟨k, Finset.mem_range.1 (ins ▸ hk)⟩

theorem livesOn_zeta_cofinite (hl : l < d) (far : ∀ k, d ≤ k → eA k ∈ N) (mem : eA l ∈ N) :
    LivesOn (others p m ι l d) (S.zM γ lam ι N) := by
  set N₀ := N ⊓ low p m d ⊓ hyp 1 l with hN₀
  set J := others p m ι l d
  set E := fm ι (eA l : AA p m)
  have fg₀ : N₀.FG := fg_of_le (fg_low d) (inf_le_left.trans inf_le_right)
  have line : ln (eA l) (m + 1) ≤ N ⊓ low p m d := by
    rw [line_top, Submodule.span_singleton_le_iff_mem]
    exact ⟨mem, Finsupp.single_mem_supported _ _ hl⟩
  have compl : IsCompl (ln (eA l : AA p m) (m + 1)) (hyp 1 l) := line_top (eA l : AA p m) ▸ isCompl_hyp 1 l
  have split : S.zF γ ι (N ⊓ low p m d) = S.G γ (m + 1) (m + 1) E ⊞₂ S.zF γ ι N₀ := by
    rw [← S.frameZeta_lineModule ok.pf isUnimodularVector_eA le_rfl, S.zF_box_eq_zF_sup_box_zF_inf ok.pf (fg_line _ _) fg₀,
      (compl.disjoint.mono_right inf_le_right).eq_bot, S.zF_bot_eq_zero ok.pf, box_zero, hN₀, inf_comm _ (hyp 1 l),
      ← sup_inf_assoc_of_le _ line, compl.sup_eq_top, top_inf_eq]
  have co := S.isNormalPoint_co ok.pf lam (m + 1)
  have top := S.isNormalPoint_exactJet ok.pf (le_refl (m + 1))
  have sum := S.box_co ok.pf ok.le (unif_form_basis (ι := ι) (l := l) (m := m))
  have fix₀ : Fix (CoordinateRestriction₂ J) (S.zF γ ι N₀) := (S.zF_inN_and_fix_and_norm_sq_of_fg ok.pf fg₀).2.1.mono
    (CutMap.funOf_of_dependsOn (submoduleValues_dependsOn_others (inf_le_left.trans inf_le_right) inf_le_right))
  set C := finsetBoxSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (fm ι (eA k : AA p m))
  have fixC : Fix (CoordinateRestriction₂ J) C := (cone_fix _).1.finsetBoxSum₂ fun k hk => (co.eqv.fix unif_form_basis).mono
    (CutMap.funOf_of_dependsOn (dependsOn_fm_eA_of_nam_mem
      (name_mem_others (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk))))
  have onE : DependsOn E ({nam p m ι l} : Finset Name) := dependsOn_fm_eA_of_nam_mem (Finset.mem_singleton_self _)
  have ind : Indep E (CoordinateRestriction₂ J) := indep_of_disjoint onE (FiniteVariables.dependsOn_coordinateRestriction₃ J) disjoint_others
  have o := ((opp_negCoordinateFiltration (W := W) (nms (p ^ (m + 1)) ι d)).smul lam).symm
  have kE : ∀ {y : W.M.F}, Fix E y → LivesOn (nms (p ^ (m + 1)) ι d) y := fun h =>
    (h.livesOn onE).mono (others_union hl ▸ Finset.subset_union_right)
  have kJ : ∀ {y : W.M.F}, Fix (CoordinateRestriction₂ J) y → LivesOn (nms (p ^ (m + 1)) ι d) y := fun h =>
    (h.livesOn (FiniteVariables.dependsOn_coordinateRestriction₃ J)).mono (Finset.erase_subset _ _)
  have kept := fun {y : W.M.F} (h : LivesOn (nms (p ^ (m + 1)) ι d) y) =>
    ((opp_negCoordinateFiltration _).smul_keeps h.keeps lam).symm
  have cone := (cone_livesOn (X := W.M.F) (nms (p ^ (m + 1)) ι d)).1
  have fixu := (cone_fix _).1.box _ fix₀ _ fixC
  have fixF : Fix E (lam • FZ W E) := (cone_fix _).1.smul lam _ (fix_varFiltration ⟨_, onE⟩)
  have drop : negCoordinateFiltration W J = FZ W E ⊞₂ negCoordinateFiltration W (nms (p ^ (m + 1)) ι d) := by
    rw [negCoordinateFiltration_eq_box_union disjoint_others.symm, others_union hl, ← names_is_form_basis.top]
    rfl
  rw [S.zM_eq_zF_inf_low_box_negV ok far, split, oppositeZetaLow, S.boxSum_complement_eq_erase ok hl,
    ← o.box_assoc (kept (cone.box _ (kE (top.eqv.fix unif_form_basis)) _ (kJ fix₀)))
      (kept (cone.box _ (kE (co.eqv.fix unif_form_basis)) _ (kJ fixC))),
    (N_prod_var ind (top.inN _ unif_form_basis) (co.inN _ unif_form_basis) (sum ▸ (inInvariantPolarCone_variableFiltration ⟨_, onE⟩).smul lam)
      (top.eqv.fix unif_form_basis) (co.eqv.fix unif_form_basis) fix₀ fixC).2.2, sum, box_comm (lam • FZ W E),
    o.box_assoc (kept (kJ fixu)) (kept (kE fixF)), ← smul_box, ← drop]
  exact (cone_livesOn J).1.box _ (fixu.livesOn (FiniteVariables.dependsOn_coordinateRestriction₃ J)) _
    ((cone_livesOn J).1.smul lam _ (CutMap.livesOn_negRestriction J))

theorem livesOn_of_livesOffFrameVector (h : LivesOffFrameVector 1 l N) : ∃ d, LivesOn (others p m ι l d) (S.zM γ lam ι N) := by
  rcases h with ⟨fg, le⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 fg
    exact ⟨d, S.moduleZeta_eq_frameZeta_of_fg fg ▸ (S.zF_inN_and_fix_and_norm_sq_of_fg ok.pf fg).2.1.livesOn (submoduleValues_dependsOn_others hd le)⟩
  · obtain ⟨d, far, hl⟩ := ((eventually_forall_ge_atTop.2 cof).and (eventually_gt_atTop l)).exists
    exact ⟨d, S.livesOn_zeta_cofinite ok hl far mem⟩

end Sys
end AbcFoundations.WittJets
