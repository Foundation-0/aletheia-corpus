module

public import AbcConjecture.Foundations.JetTheory.FormMember.Fibers
import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.Support

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p}

def hypVar (ι : ℕ ↪ ℕ) (i : ℕ) (φ : Form p) : NameSampleSpace → ({d : Vec p // InInitialSpan p i d ∧ φ d = 0} → ZMod p) :=
  fun ω d => form p ι d.1 ω

namespace FormMemberDigits
theorem two_le : 2 ≤ p := (Fact.out : p.Prime).two_le

theorem box_neg_union [W.IsDense] {Γ : Type} {Z : NameSampleSpace → Γ} {I J : Finset Name} (hZ : DependsOn Z (I : Set Name))
    (hd : Disjoint I J) : FZ W (pair Z (CoordinateRestriction₂ J)) ⊞₂ negCoordinateFiltration W (I ∪ J) = FZ W Z ⊞₂ negCoordinateFiltration W I := by
  have hJ : DependsOn (CoordinateRestriction₂ J) (J : Set Name) := dependsOn_iff_on.2 le_rfl
  have opp := opp_negCoordinateFiltration (W := W) (I ∪ J)
  have par : ∀ {y : W.M.F}, LivesOn (I ∪ J) y → HCone.Par (negCoordinateFiltration W (I ∪ J)) (FZ W (CoordinateRestriction₂ (I ∪ J))) y := fun hy =>
    Par.symm ((opp.keeps_iff _).1 hy.keeps)
  rw [(varFiltration_pair (indep_of_disjoint hZ hJ hd)).1, negCoordinateFiltration_eq_box_union hd]
  exact Par.assoc ((box_comm _ _).trans opp)
    (par (((fix_varFiltration ⟨I, hZ⟩).livesOn hZ).mono Finset.subset_union_left))
    (par (((fix_varFiltration ⟨J, hJ⟩).livesOn hJ).mono Finset.subset_union_right))

theorem smul_negCoordinateFiltration {g : Ren} {I : Finset Name} (hg : Renaming g.1 I) : g • negCoordinateFiltration W I = negCoordinateFiltration W I :=
  (Blk.neg_congr (B := ⟨g, I⟩) (B' := Blk.names I) hg.move_fine.2).trans (one_smul _ _)

variable (ι : ℕ ↪ ℕ)
def names (p : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) : Finset Name := s.image fun l => nm p (ι l)
def forms (S : Set (Vec p)) : NameSampleSpace → (S → ZMod p) := fun ω d => form p ι d.1 ω
def hyp (s : Finset ℕ) (φ : Form p) : Set (Vec p) := {d | d.support ⊆ s ∧ φ d = 0}
def Within (s : Finset ℕ) (φ : Form p) : Prop := ∀ l ∉ s, φ (Finsupp.single l 1) = 0
def hypPt (W : ResData p) (ι : ℕ ↪ ℕ) (s : Finset ℕ) (φ : Form p) : W.M.F :=
  FZ W (forms ι (hyp s φ)) ⊞₂ negCoordinateFiltration W (names p ι s)

theorem within_range {i : ℕ} {φ : Form p} :
    Within (Finset.range i) φ ↔ ∀ l, i ≤ l → φ (Finsupp.single l 1) = 0 := by simp [Within]

omit [Fact p.Prime] in
theorem names_union_eq_union (s t : Finset ℕ) : names p ι (s ∪ t) = names p ι s ∪ names p ι t := Finset.image_union _ _
omit [Fact p.Prime] in
theorem disjoint_names_of_disjoint {s t : Finset ℕ} (h : Disjoint s t) : Disjoint (names p ι s) (names p ι t) :=
  (Finset.disjoint_image fun _ _ e => ι.injective (congrArg Prod.snd e)).2 h

theorem form_eq (d : Vec p) (ω : NameSampleSpace) :
    form p ι d ω = Finsupp.linearCombination (ZMod p) (fun l => coord p (ι l) ω) d := rfl
theorem coord_eq_iff {l : ℕ} {ω ω' : NameSampleSpace} : coord p l ω = coord p l ω' ↔ ω (nm p l) = ω' (nm p l) := by
  have h : Setoid.ker (coord p l) = fine {nm p l} := is_coord two_le l
  simpa [Supp.fine_iff] using Setoid.ext_iff.1 h ω ω'
theorem restrictNames_eq_iff_coord_eq {s : Finset ℕ} {ω ω' : NameSampleSpace} :
    CoordinateRestriction₂ (names p ι s) ω = CoordinateRestriction₂ (names p ι s) ω' ↔ ∀ l ∈ s, coord p (ι l) ω = coord p (ι l) ω' := by
  simp only [coord_eq_iff]
  exact Supp.fine_iff.trans Finset.forall_mem_image

variable {ι}
theorem form_eq_of_coord {d : Vec p} {ω ω' : NameSampleSpace} (h : ∀ l ∈ d.support, coord p (ι l) ω = coord p (ι l) ω') :
    form p ι d ω = form p ι d ω' := Finsupp.sum_congr fun l hl => by rw [h l hl]
theorem dependsOn_form {d : Vec p} {s : Finset ℕ} (h : d.support ⊆ s) :
    DependsOn (form p ι d) (names p ι s : Set Name) := fun _ _ e => form_eq_of_coord fun _ hl =>
  coord_eq_iff.2 (e _ (Finset.mem_image_of_mem _ (h hl)))
theorem loc_form (d : Vec p) : Loc (form p ι d) := ⟨_, dependsOn_form subset_rfl⟩
theorem dependsOn_hyp (s : Finset ℕ) (φ : Form p) : DependsOn (forms ι (hyp s φ)) (names p ι s : Set Name) :=
  fun _ _ e => funext fun d => dependsOn_form d.2.1 e
theorem form_eq_of_span {S : Set (Vec p)} {ω ω' : NameSampleSpace} (h : ∀ d ∈ S, form p ι d ω = form p ι d ω') {d : Vec p}
    (hd : d ∈ Submodule.span (ZMod p) S) : form p ι d ω = form p ι d ω' := by
  simp only [form_eq] at h ⊢
  exact LinearMap.eqOn_span h hd
theorem varFiltration_forms_line {S : Set (Vec p)} {d : Vec p} (hd : d ∈ S) (h : S ⊆ Submodule.span (ZMod p) {d}) :
    FZ W (forms ι S) = FZ W (form p ι d) :=
  varFiltration_congr (fun _ _ e => funext fun d' => form_eq_of_span (by simpa using e) (h d'.2))
    fun _ _ e => congrFun e ⟨d, hd⟩

theorem apply_eq_zero {φ : Form p} {d : Vec p} (h : ∀ l ∈ d.support, φ (Finsupp.single l 1) = 0) : φ d = 0 := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finset.sum_eq_zero fun l hl => ?_
  beta_reduce
  rw [← Finsupp.smul_single_one, φ.map_smul, h l hl, _root_.smul_zero]

theorem varFiltration_forms_hyperplane_union {s t : Finset ℕ} {φ : Form p} (h : ∀ l ∈ t, φ (Finsupp.single l 1) = 0) :
    FZ W (forms ι (hyp (s ∪ t) φ)) = FZ W (pair (forms ι (hyp s φ)) (CoordinateRestriction₂ (names p ι t))) := by
  refine varFiltration_congr (fun ω ω' e => funext fun d => ?_) fun ω ω' e => Prod.ext (funext fun d => ?_) ?_
  · obtain ⟨d, sub, ker⟩ := d
    have far : ∀ l ∈ (d.filter (· ∉ s)).support, l ∈ t := fun l hl => by
      rw [Finsupp.support_filter, Finset.mem_filter] at hl
      exact (Finset.mem_union.1 (sub hl.1)).resolve_left hl.2
    have sum := d.filter_add_filter_not (· ∈ s)
    have near : d.filter (· ∈ s) ∈ hyp s φ := by
      refine ⟨fun l hl => (Finset.mem_filter.1 hl).2, ?_⟩
      rwa [← sum, map_add, apply_eq_zero fun l hl => h l (far l hl), add_zero] at ker
    change form p ι d ω = form p ι d ω'
    rw [← sum, form_add]
    exact congrArg₂ (· + ·) (congrFun (congrArg Prod.fst e) ⟨_, near⟩)
      (form_eq_of_coord fun l hl => (restrictNames_eq_iff_coord_eq ι).1 (congrArg Prod.snd e) l (far l hl))
  · exact congrFun e ⟨d.1, d.2.1.trans Finset.subset_union_left, d.2.2⟩
  · refine (restrictNames_eq_iff_coord_eq ι).2 fun l hl => ?_
    rw [← form_single]
    exact congrFun e ⟨Finsupp.single l 1,
      Finsupp.support_single_subset.trans (by simp [hl]), h l hl⟩

theorem smul_hypPt (g : Ren) (s : Finset ℕ) (φ : Form p) :
    g • hypPt W ι s φ = FZ W (variableMap₂ g (forms ι (hyp s φ))) ⊞₂ g • negCoordinateFiltration W (names p ι s) := by
  rw [hypPt, g_box, smul_varFiltration g ⟨_, dependsOn_hyp s φ⟩]
theorem livesOn_form {d : Vec p} {s : Finset ℕ} (h : d.support ⊆ s) : LivesOn (names p ι s) (FZ W (form p ι d)) :=
  (fix_varFiltration (loc_form d)).livesOn (dependsOn_form h)
theorem livesOn_hyp (s : Finset ℕ) (φ : Form p) : LivesOn (names p ι s) (FZ W (forms ι (hyp s φ))) :=
  (fix_varFiltration ⟨_, dependsOn_hyp s φ⟩).livesOn (dependsOn_hyp s φ)
theorem livesOn_negCoordinateFiltration (I : Finset Name) : LivesOn I (negCoordinateFiltration W I) := livesOn_F_of_isOn (LeveledPartitionParty.isOn_variablePartition le_top)
theorem inInvariantPolarCone_negCoordinateFiltration (I : Finset Name) : InInvariantPolarCone (negCoordinateFiltration W I) := party_inN_F_of_plus ⟨I, LeveledPartitionParty.isOn_variablePartition le_top⟩
theorem livesOn_hypPt (s : Finset ℕ) (φ : Form p) : LivesOn (names p ι s) (hypPt W ι s φ) :=
  (cone_livesOn _).1.box _ (livesOn_hyp s φ) _ (livesOn_negCoordinateFiltration _)

variable [W.IsDense]
theorem inInvariantPolarCone_hyperplanePoint (s : Finset ℕ) (φ : Form p) : InInvariantPolarCone (hypPt W ι s φ) := by
  have top : DependsOn (CoordinateRestriction₂ (names p ι s)) (names p ι s : Set Name) := dependsOn_iff_on.2 le_rfl
  simpa [hypPt] using (N'_shift (opp_negCoordinateFiltration (names p ι s)) ⟨inInvariantPolarCone_variableFiltration ⟨_, top⟩, (fix_varFiltration ⟨_, top⟩).onFin ⟨_, top⟩⟩
    ⟨inInvariantPolarCone_negCoordinateFiltration _, _, livesOn_negCoordinateFiltration _⟩ (inInvariantPolarCone_variableFiltration ⟨_, dependsOn_hyp s φ⟩) (livesOn_hyp s φ).keeps 1).2
theorem hypPt_congr {s t : Finset ℕ} {φ : Form p} (hs : Within s φ) (ht : Within t φ) :
    hypPt W ι s φ = hypPt W ι t φ := by
  have grow : ∀ {s : Finset ℕ} (t : Finset ℕ), Within s φ → hypPt W ι (s ∪ t) φ = hypPt W ι s φ := fun {s} t hs => by
    rw [← Finset.union_sdiff_self_eq_union, hypPt, varFiltration_forms_hyperplane_union fun l hl => hs l (Finset.mem_sdiff.1 hl).2,
      names_union_eq_union, box_neg_union (dependsOn_hyp s φ) (disjoint_names_of_disjoint ι Finset.disjoint_sdiff), hypPt]
  rw [← grow t hs, ← grow s ht, Finset.union_comm]
end FormMemberDigits

end AbcFoundations.JetTheory
