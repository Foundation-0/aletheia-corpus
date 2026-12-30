module

public import AbcConjecture.Foundations.JetTheory.FormMember.LinearForms

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
namespace FormMemberDigits
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {ι : ℕ ↪ ℕ}

theorem Within.mono {s t : Finset ℕ} {φ : Form p} (h : Within s φ) (hst : s ⊆ t) : Within t φ :=
  fun l hl => h l fun hs => hl (hst hs)
theorem eventually_within {φ : Form p} (h : FinForm p φ) : ∀ᶠ n in atTop, Within (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => within_range.2
theorem Within.finForm {s : Finset ℕ} {φ : Form p} (h : Within s φ) (h₀ : φ ≠ 0) : FinForm p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
theorem within_eStar (l : ℕ) : Within {l} (eStar p l) := fun m hm => by
  simp [eStar, Finsupp.single_eq_of_ne' (by simpa using hm : m ≠ l)]

def hyperplaneFiltration (W : ResData p) (ι : ℕ ↪ ℕ) (φ : Form p) : W.M.F :=
  hypPt W ι (Finset.range (sInf {n | Within (Finset.range n) φ})) φ
theorem hyperplaneFiltration_eq [W.IsDense] {s : Finset ℕ} {φ : Form p} (h : Within s φ) : hyperplaneFiltration W ι φ = hypPt W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact hypPt_congr (Nat.sInf_mem (s := {n | Within (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
theorem hyperplaneFiltration_dualBasis [W.IsDense] (l : ℕ) : hyperplaneFiltration W ι (eStar p l) = negCoordinateFiltration W (names p ι {l}) := by
  rw [hyperplaneFiltration_eq (within_eStar l), hypPt, varFiltration_forms_line (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    varFiltration_congr (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, varFiltration_const, zero_box]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
theorem varFiltration_form_basis (l : ℕ) : FZ W (form p ι (e p l)) = FZ W (CoordinateRestriction₂ (names p ι {l})) := by
  rw [e, form_single]
  exact varFiltration_congr (fun _ _ h => (restrictNames_eq_iff_coord_eq ι).1 h l (by simp)) fun _ _ h => (restrictNames_eq_iff_coord_eq ι).2 (by simpa using h)

def chartRenaming (ι : ℕ ↪ ℕ) : FinitaryGL p →* Ren :=
  (rho p ι).comp (Subgroup.inclusion (show FinitaryGL p ≤ FinitaryGLRing (ZMod p) from fun _ h => h))
theorem variableMap_rename_form (g : FinitaryGL p) (d : Vec p) : variableMap₂ (chartRenaming ι g) (form p ι d) = form p ι (g.1 d) :=
  rho_form ι two_le ⟨g.1, g.2⟩ d
def act (W : ResData p) (ι : ℕ ↪ ℕ) : Act (FinitaryGL p) W.M where
  hom := (W.act.comap (chartRenaming ι)).hom
  one := (W.act.comap (chartRenaming ι)).one
  mul := (W.act.comap (chartRenaming ι)).mul
  lg g := W.act_length (chartRenaming ι g)
theorem act_fil (g : FinitaryGL p) (y : W.M.F) : (act W ι).fil g y = chartRenaming ι g • y := rfl

theorem inInitialSpan_apply {g : FinitaryGLRing (ZMod p)} {n : ℕ} (hg : FinitaryGLRing.MemFiniteLevel g n) {d : Vec p} (hd : InInitialSpan p n d) : InInitialSpan p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))

theorem smul_hyperplaneFiltration [W.IsDense] (g : FinitaryGL p) {φ : Form p} (hφ : FinForm p φ) :
    chartRenaming ι g • hyperplaneFiltration W ι φ = hyperplaneFiltration W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((eventually_within hφ).and
    ((FinitaryGLRing.eventually_in ⟨g.1, g.2⟩).and (FinitaryGLRing.eventually_in ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn' : Within (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := within_range.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (within_range.1 hn l hl)
  rw [hyperplaneFiltration_eq hn, hyperplaneFiltration_eq hn', smul_hypPt, hypPt,
    smul_negCoordinateFiltration (g := chartRenaming ι g) (I := names p ι (Finset.range n)) (rho_renaming ι two_le hg)]
  have val : ∀ ω d, variableMap₂ (chartRenaming ι g) (forms ι (hyp (Finset.range n) φ)) ω d = form p ι (g.1 d) ω :=
    fun ω d => congrFun (variableMap_rename_form g d.1) ω
  refine congrArg (· ⊞₂ _) (varFiltration_congr (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, inInitialSpan_apply hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, inInitialSpan_apply hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this

theorem hyperplaneFiltration_unit_smul {c : ZMod p} (hc : c ≠ 0) (φ : Form p) : hyperplaneFiltration W ι (c • φ) = hyperplaneFiltration W ι φ := by
  have within : ∀ s, Within s (c • φ) ↔ Within s φ := fun s => by simp [Within, hc]
  have ker : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [hyperplaneFiltration, within]
  rw [hypPt, ker, hypPt]

theorem unif_form {d : Vec p} (hd : d ≠ 0) : Unif (form p ι d) :=
  (unif_pi_iff.1 (unif_forms_prime ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
theorem unif_pair {d d' : Vec p} (h : LinearIndependent (ZMod p) ![d, d']) :
    Unif (pair (form p ι d) (form p ι d')) :=
  (unif_forms_prime ι _ h).comp (balanced_equiv (finTwoArrowEquiv _))
theorem indep_e : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
theorem varFiltration_unit_mul {c : ZMod p} (hc : c ≠ 0) (E : NameSampleSpace → ZMod p) : FZ W (fun ω => c * E ω) = FZ W E :=
  varFiltration_congr (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
theorem varFiltration_form_add_box {d d' : Vec p} (h : LinearIndependent (ZMod p) ![d, d']) :
    FZ W (form p ι (d + d')) ⊞₂ FZ W (form p ι d') = FZ W (form p ι d) ⊞₂ FZ W (form p ι d') := by
  rw [form_add]
  exact varFiltration_le_self _ _ (unif_pair h)

variable [W.IsDense]
theorem hyperplaneFiltration_plane {φ : Form p} (hφ : Within {0, 1} φ) {d : Vec p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 → ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    hyperplaneFiltration W ι φ = FZ W (form p ι d) ⊞₂ negCoordinateFiltration W (names p ι {0, 1}) := by
  rw [hyperplaneFiltration_eq hφ, hypPt, varFiltration_forms_line hd]
  rintro d' ⟨sub, ker⟩
  have plane : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
    ext l
    by_cases h₀ : l = 0
    · simp [e, h₀]
    by_cases h₁ : l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [plane] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)

theorem hyperplaneFiltration_flat : hyperplaneFiltration W ι (eStar p 0 + eStar p 1) ⊞₂ hyperplaneFiltration W ι (eStar p 1) =
    hyperplaneFiltration W ι (eStar p 0) ⊞₂ hyperplaneFiltration W ι (eStar p 1) := by
  have s₀ : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁ : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂ : (-e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀ : Within {0, 1} (eStar p 0) := (within_eStar 0).mono (by simp)
  have w₁ : Within {0, 1} (eStar p 1) := (within_eStar 1).mono (by simp)
  have w₂ : Within {0, 1} (eStar p 0 + eStar p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have opp := opp_negCoordinateFiltration (W := W) (names p ι {0, 1})
  have opp' := (box_comm _ _).trans opp
  have par : ∀ {d : Vec p}, d.support ⊆ {0, 1} → HCone.Par _ _ (FZ W (form p ι d)) := fun hd =>
    Par.symm ((opp.keeps_iff _).1 (livesOn_form hd).keeps)
  have twice : ∀ {d d' : Vec p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (FZ W (form p ι d) ⊞₂ negCoordinateFiltration W (names p ι {0, 1})) ⊞₂ (FZ W (form p ι d') ⊞₂ negCoordinateFiltration W (names p ι {0, 1})) =
      FZ W (form p ι d) ⊞₂ FZ W (form p ι d') ⊞₂ negCoordinateFiltration W (names p ι {0, 1}) ⊞₂ negCoordinateFiltration W (names p ι {0, 1}) :=
    fun hd hd' => by
      rw [← Par.assoc opp' (Par.box opp' (par hd) (par_self opp')) (par hd'), box_comm _ (FZ W _),
        ← Par.assoc opp' (par hd') (par hd), box_comm (FZ W _) (FZ W _)]
  have indep : LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [hyperplaneFiltration_plane w₂ ⟨s₂, by simp [e, eStar]⟩, hyperplaneFiltration_plane w₁ ⟨s₀, by simp [e, eStar]⟩,
    hyperplaneFiltration_plane w₀ ⟨s₁, by simp [e, eStar]⟩, twice s₂ s₀, twice s₁ s₀, varFiltration_form_add_box indep, ← neg_one_smul (ZMod p) (e p 1),
    form_smul, varFiltration_unit_mul (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, eStar] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, eStar] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a + b = 0 by simpa [e, eStar] using h)]
      module⟩

def member (W : ResData p) [W.IsDense] (ι : ℕ ↪ ℕ) : Member (act W ι) where
  F d := FZ W (form p ι d)
  H := hyperplaneFiltration W ι
  F_g g d _ := by rw [act_fil, smul_varFiltration _ (loc_form d), variableMap_rename_form]
  H_g g _ hφ := smul_hyperplaneFiltration g hφ
  F_smul c d hc := by rw [form_smul, varFiltration_unit_mul hc]
  H_smul _ φ hc := hyperplaneFiltration_unit_smul hc φ
  mean := (inInvariantPolarCone_variableFiltration (loc_form _)).mean
  opp := by
    rw [varFiltration_form_basis, hyperplaneFiltration_dualBasis]
    exact opp_negCoordinateFiltration _
  inner_F_F_eq_zero := (varFiltration_pair (unif_pair_iff.1 (unif_pair indep_e)).2.2).2
  inner_F_H_eq_zero := by
    rw [hyperplaneFiltration_dualBasis]
    exact inner_eq_zero_of_inN_of_livesOn (disjoint_names_of_disjoint ι (by simp)) (inInvariantPolarCone_variableFiltration (loc_form _))
      (livesOn_form Finsupp.support_single_subset) (livesOn_negCoordinateFiltration _)
  inner_H_H_eq_zero := by
    rw [hyperplaneFiltration_dualBasis, hyperplaneFiltration_dualBasis]
    exact inner_eq_zero_of_inN_of_livesOn (disjoint_names_of_disjoint ι (by simp)) (inInvariantPolarCone_negCoordinateFiltration _) (livesOn_negCoordinateFiltration _) (livesOn_negCoordinateFiltration _)
  flatF := varFiltration_form_add_box indep_e
  flatH := hyperplaneFiltration_flat
end FormMemberDigits

end AbcFoundations.JetTheory
