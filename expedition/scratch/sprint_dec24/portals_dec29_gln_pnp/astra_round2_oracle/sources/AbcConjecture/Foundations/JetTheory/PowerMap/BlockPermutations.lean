module

public import AbcConjecture.Foundations.JetTheory.Digits
public import AbcConjecture.Foundations.JetTheory.PowerMap.DiagonalAction
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.PowerMap
open HCone
variable {p : ℕ} [hp : Fact p.Prime] {i : ℕ} {u u' : ℕ ↪ ℕ}

abbrev all : ℕ ↪ ℕ := Function.Embedding.refl ℕ
def blockRenaming (g : FinitaryGL p) : Ren := rho p all g
theorem renameVar_ren_form (g : FinitaryGL p) (d : Vec p) : variableMap₂ (blockRenaming g) (form p all d) = form p all (g.1 d) :=
  rho_form all hp.out.two_le g d

theorem mem_span_of_inInitialSpan {d : Vec p} (h : InInitialSpan p i d) : d ∈ Submodule.span (ZMod p) (e p '' Set.Iio i) := by
  have : d ∈ Finsupp.supported (ZMod p) (ZMod p) (Set.Iio i) := fun l hl => Finset.mem_range.1 (h hl)
  rwa [Finsupp.supported_eq_span_single] at this
theorem inInitialSpan_map {g : FinitaryGL p} (hg : FinitaryGLRing.MemFiniteLevel (R := ZMod p) g i) {d : Vec p} (h : InInitialSpan p i d) : InInitialSpan p i (g.1 d) := by
  have : Submodule.span (ZMod p) (e p '' Set.Iio i) ≤
      (Finsupp.supported (ZMod p) (ZMod p) (Finset.range i)).comap g.1.toLinearMap :=
    Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact hg.2 l hl)
  exact this (mem_span_of_inInitialSpan h)

structure Carry (i : ℕ) (u u' : ℕ ↪ ℕ) where
  σ : Equiv.Perm ℕ
  fin : ∀ᶠ n in atTop, σ n = n
  eq : ∀ m < i, σ (u m) = u' m
theorem Carry.nonempty (i : ℕ) (u u' : ℕ ↪ ℕ) : Nonempty (Carry i u u') := by
  induction i with
  | zero => exact ⟨1, .of_forall fun _ => rfl, by simp⟩
  | succ i ih =>
    obtain ⟨c⟩ := ih
    refine ⟨Equiv.swap (c.σ (u i)) (u' i) * c.σ, (c.fin.and (swap_fin (c.σ (u i)) (u' i))).mono fun n hn => ?_,
      fun m hm => ?_⟩
    · rw [Equiv.Perm.mul_apply, hn.1, hn.2]
    · rcases (Nat.lt_succ_iff.1 hm).eq_or_lt with rfl | hm
      · exact Equiv.swap_apply_left _ _
      · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by simpa using hm.ne)
          (by rw [c.eq m hm]; simpa using hm.ne), c.eq m hm]
def Carry.gl (c : Carry i u u') (p : ℕ) [Fact p.Prime] : FinitaryGL p := finitaryPerm c.σ c.fin
theorem Carry.gl_e (c : Carry i u u') (n : ℕ) : (c.gl p).1 (e p n) = e p (c.σ n) := finitaryPerm_basis _ _ n
theorem Carry.gl_extendVec (c : Carry i u u') {d : Vec p} (h : InInitialSpan p i d) : (c.gl p).1 (upV u d) = upV u' d :=
  LinearMap.eqOn_span' (f := (c.gl p).1.toLinearMap ∘ₗ upV u) (g := upV u')
    (by rintro _ ⟨m, hm, rfl⟩; simp [c.gl_e, c.eq m hm]) (mem_span_of_inInitialSpan h)
theorem extendForm_basis_eq_zero {φ : Form p} (h : ∀ l, i ≤ l → φ (e p l) = 0) {n : ℕ} (hn : ∀ m < i, u m ≠ n) :
    upF u φ (e p n) = 0 := by
  by_cases h' : n ∈ Set.range u
  · obtain ⟨m, rfl⟩ := h'
    rw [← up_e, extendForm_extendVec, h m (not_lt.1 fun hm => hn m hm rfl)]
  · exact extendForm_basis_of_notMem φ h'
theorem Carry.coact_gl_extendForm (c : Carry i u u') {φ : Form p} (h : ∀ l, i ≤ l → φ (e p l) = 0) :
    coact (c.gl p) (upF u φ) = upF u' φ := vec_ext fun n => by
  obtain ⟨n, rfl⟩ := c.σ.surjective n
  have : coact (c.gl p) (upF u φ) (e p (c.σ n)) = upF u φ (e p n) := by simp [← c.gl_e]
  rw [this]
  by_cases hn : ∃ m < i, u m = n
  · obtain ⟨m, hm, rfl⟩ := hn
    rw [c.eq m hm, ← up_e, ← up_e, extendForm_extendVec, extendForm_extendVec]
  · rw [extendForm_basis_eq_zero h (by simpa using hn), extendForm_basis_eq_zero h fun m hm e => hn ⟨m, hm, ?_⟩]
    exact c.σ.injective ((c.eq m hm).trans e)

omit hp in
theorem name_injective : Function.Injective (nm p) := fun _ _ e => congrArg Prod.snd e
theorem fine_image (S : Finset ℕ) (ω ω' : NameSampleSpace) :
    fine (S.image (nm p)) ω ω' ↔ ∀ l ∈ S, coord p l ω = coord p l ω' := by
  rw [Supp.fine_iff, Finset.forall_mem_image]
  refine forall₂_congr fun l _ => ?_
  have : Setoid.ker (coord p l) = fine {nm p l} := is_coord hp.out.two_le l
  rw [← Setoid.ker_def, this, Supp.fine_iff]
  simp
theorem Carry.move_fine (c : Carry i u u') (S : Finset ℕ) :
    (fine (S.image (nm p))).move (blockRenaming (c.gl p)).1 = fine ((S.image c.σ).image (nm p)) := by
  have coord : ∀ l ω, coord p l ((blockRenaming (c.gl p)).1.symm ω) = coord p (c.σ l) ω := fun l ω => by
    have := congrFun (renameVar_ren_form (c.gl p) (e p l)) ω
    rwa [c.gl_e, e, e, form_single, form_single] at this
  ext ω ω'
  simp only [Supp.move_iff, fine_image, Finset.forall_mem_image, coord]
theorem Carry.move_off (c : Carry i u u') (S : Finset ℕ) :
    (off (S.image (nm p))).move (blockRenaming (c.gl p)).1 = off ((S.image c.σ).image (nm p)) := by
  obtain ⟨n, hn, hS⟩ := ((FinitaryGLRing.eventually_in (R := ZMod p) (c.gl p)).and
    (tendsto_finset_range.eventually_ge_atTop S)).exists
  have ren : Renaming (blockRenaming (c.gl p)).1 ((Finset.range n).image (nm p)) := rho_renaming all hp.out.two_le hn
  have keep : (Finset.range n).image c.σ = Finset.range n := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun l hl => ?_)
      (Finset.card_image_of_injective _ c.σ.injective).ge
    have := hn.2 l (Finset.mem_range.1 hl)
    rw [← e, c.gl_e] at this
    exact this (by simp [e])
  have split : ∀ S ⊆ Finset.range n, off (S.image (nm p)) =
      fine ((Finset.range n \ S).image (nm p)) ⊓ off ((Finset.range n).image (nm p)) := fun S hS => by
    rw [← off_sdiff, ← Finset.image_sdiff _ _ name_injective, Finset.sdiff_sdiff_eq_self hS]
  rw [split S hS, split _ ((Finset.image_subset_image hS).trans keep.le), Var.move_inf, ren.move_fine.2, c.move_fine,
    Finset.image_sdiff _ _ c.σ.injective, keep]
theorem Carry.move (c : Carry i u u') : (fine (nms p u i)).move (blockRenaming (c.gl p)).1 = fine (nms p u' i) ∧
    (off (nms p u i)).move (blockRenaming (c.gl p)).1 = off (nms p u' i) := by
  have img : ∀ u : ℕ ↪ ℕ, nms p u i = ((Finset.range i).image u).image (nm p) := fun u => by
    rw [Finset.image_image]; rfl
  have : ((Finset.range i).image u).image c.σ = (Finset.range i).image u' := by
    rw [Finset.image_image]
    exact Finset.image_congr fun m hm => c.eq m (Finset.mem_range.1 hm)
  rw [img, img, ← this]
  exact ⟨c.move_fine _, c.move_off _⟩
omit hp in
theorem disjoint_names₂ (h : Disjoint (Set.range u) (Set.range u')) : Disjoint (nms p u i) (nms p u' i) := by
  refine Finset.disjoint_left.2 fun n hn hn' => ?_
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
  exact Set.disjoint_left.1 h ⟨m, rfl⟩ ⟨m', name_injective e⟩

theorem unif_form (ι : ℕ ↪ ℕ) {d : Vec p} (hd : d ≠ 0) : Unif (form p ι d) :=
  (unif_forms_prime ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd)).comp
    (balanced_equiv (Equiv.funUnique Unit _))
theorem hypVar_dependsOn (ι : ℕ ↪ ℕ) (φ : Form p) : DependsOn (hypVar ι i φ) (nms p ι i : Set Name) :=
  fun _ _ h => funext fun d => form_dependsOn ι d.2.1 h

theorem filtration_sub_eq_box_negCoordinateFiltration {K : Type} [Field K] {W : LeveledPartitionPartyModel K} {Y : Var Name} {I : Finset Name} (h : Y.IsVariableOn I) :
    W.F (.FT Y I) = W.F (.F Y) ⊞₂ negCoordinateFiltration W I := by
  have on := LeveledPartitionParty.isOn_variablePartition h
  have lift : (LeveledPartitionParty.FT Y I).lift ((1 : ℝ≥0) : ℝ) I = .F Y := by
    funext t
    simp only [LeveledPartitionParty.lift, LeveledPartitionParty.read, LeveledPartitionParty.FT, LeveledPartitionParty.F, NNReal.coe_one, tsub_le_iff_right, neg_add_cancel, zero_add]
    split_ifs
    · rw [bot_sup_eq]
      refine le_bot_iff.1 fun a b e => funext fun n => ?_
      by_cases hn : n ∈ I
      exacts [Supp.fine_iff.1 e.1 n hn, Supp.off_iff.1 e.2 n hn]
    · refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
      have near : fine I a fun n => if n ∈ I then a n else b n := Supp.fine_iff.2 fun n hn => (ite_eq_left hn).symm
      exact (Y ⊓ off I ⊔ fine I).trans' (le_sup_right (a := Y ⊓ off I) near) (le_sup_left (b := fine I)
        ⟨Y.trans' (Y.symm' (h near)) e, Supp.off_iff.2 fun n hn => ite_eq_right hn⟩)
    · exact top_sup_eq _
  have keeps := W.top_keeps on (LeveledPartitionParty.isOn_zero (I := ∅)) (Finset.disjoint_empty_right I)
  rw [LeveledPartitionParty.add_zero', (W.opp_top I).keeps_iff] at keeps
  rw [← lift, W.lift 1 I _ on, one_smul, box_comm (W.F (.F _))]
  exact (Par.cancel (W.opp_top I) keeps).symm

variable {W : ResData p} (D : Digits W)
theorem F_one {d : Vec p} (hd : d ≠ 0) : (D.B all).F 1 d = FZ W (form p all d) :=
  (D.link all 1 d (IsBoundedBorelProfile.const 1) hd).trans (D.one _ (unif_form all hd))
theorem rename_smul_line (g : FinitaryGL p) {d : Vec p} (hd : d ≠ 0) : blockRenaming g • (D.B all).F 1 d = (D.B all).F 1 (g.1 d) := by
  rw [F_one D hd, F_one D (by simpa using hd), smul_varFiltration _ (unif_form all hd).1, renameVar_ren_form]
theorem rename_smul_hyperplane (g : FinitaryGL p) {φ : Form p} (hφ : FinForm p φ) :
    blockRenaming g • (D.B all).H 1 φ = (D.B all).H 1 (coact g φ) := by
  obtain ⟨n, ⟨hg, hg'⟩, h₁, h₂⟩ := (((FinitaryGLRing.eventually_in (R := ZMod p) g).and (FinitaryGLRing.eventually_in (R := ZMod p) g⁻¹)).and
    ((eventually_forall_ge_atTop.2 hφ.2).and (eventually_forall_ge_atTop.2 (hφ.coact g).2))).exists
  have ren : Renaming (blockRenaming g).1 (nms p all n) := rho_renaming all hp.out.two_le hg
  have neg : PowerMap.blockRenaming g • negCoordinateFiltration W (nms p all n) = negCoordinateFiltration W (nms p all n) :=
    (Blk.neg_congr (B := ⟨_, _⟩) (B' := .names _) ren.move_fine.2).trans (one_smul _ _)
  have val : ∀ ω d, variableMap₂ (PowerMap.blockRenaming g) (hypVar all n φ) ω d = form p all (g.1 d) ω := fun ω d =>
    congrFun (renameVar_ren_form g d) ω
  rw [D.oneH all φ n h₁ hφ.1, D.oneH all _ n h₂ (hφ.coact g).1, g_box, neg, smul_varFiltration _ ⟨_, hypVar_dependsOn all φ⟩]
  refine congrArg (· ⊞₂ _) (varFiltration_congr (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, inInitialSpan_map hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, inInitialSpan_map hg' d.2.1, d.2.2⟩
    rwa [val, val, LinearEquiv.apply_symm_apply] at this

structure OnBlocks (i : ℕ) (y : (ℕ ↪ ℕ) → W.M.F) : Prop where
  existsLeveledPartitionParty : ∃ x : LeveledPartitionParty Name, x.IsOn (nms p all i) ∧ W.F x = y all
  carry : ∀ u u' (c : Carry i u u'), blockRenaming (c.gl p) • y u = y u'
theorem OnBlocks.exists_partition_of_onBlocks {y : (ℕ ↪ ℕ) → W.M.F} (h : OnBlocks i y) (u : ℕ ↪ ℕ) :
    ∃ x : LeveledPartitionParty Name, x.IsOn (nms p u i) ∧ W.F x = y u := by
  obtain ⟨x, on, hx⟩ := h.existsLeveledPartitionParty
  obtain ⟨c⟩ := Carry.nonempty i all u
  exact ⟨_, on.move c.move.1 c.move.2, by rw [← g_F _ ⟨_, on⟩, hx, h.carry]⟩

theorem onBlocks_F {d : Vec p} (hd : d ≠ 0) : ∀ᶠ i in atTop, OnBlocks i fun u => (D.B all).F 1 (upV u d) := by
  filter_upwards [tendsto_finset_range.eventually_ge_atTop d.support] with i hi
  refine ⟨⟨_, LeveledPartitionParty.isOn_F (dependsOn_iff_on.1 (form_dependsOn all hi)), ?_⟩, fun u u' c => ?_⟩
  · rw [show upV all d = d from Finsupp.mapDomain_id, F_one D hd, FZ]
  · rw [rename_smul_line D _ (up_ne_zero hd), c.gl_extendVec hi]
theorem onBlocks_H {φ : Form p} (hφ : FinForm p φ) : ∀ᶠ i in atTop, OnBlocks i fun u => (D.B all).H 1 (upF u φ) := by
  filter_upwards [eventually_forall_ge_atTop.2 hφ.2] with i hi
  refine ⟨⟨_, LeveledPartitionParty.isOn_variablePartition (dependsOn_iff_on.1 (hypVar_dependsOn all φ)), ?_⟩, fun u u' c => ?_⟩
  · have : upF all φ = φ := vec_ext fun n => (congrArg _ (up_e all n).symm).trans (extendForm_extendVec all φ _)
    rw [this, D.oneH all φ i hi hφ.1, filtration_sub_eq_box_negCoordinateFiltration (dependsOn_iff_on.1 (hypVar_dependsOn all φ)), FZ]
  · rw [rename_smul_hyperplane D _ (hφ.upF u), c.coact_gl_extendForm hi]

end AbcFoundations.JetTheory.PowerMap
