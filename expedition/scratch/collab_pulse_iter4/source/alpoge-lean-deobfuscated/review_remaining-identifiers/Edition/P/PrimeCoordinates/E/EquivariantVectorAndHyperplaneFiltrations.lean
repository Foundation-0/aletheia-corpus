/- Reading edition
Defines the finitaryGL p reindexing action act2 and hyperplaneElement on CoordDual
p. For dense W, proves equivariance, scaling invariance, zero mean, oppositeness,
vanishing pairings, and shear identities to build an EquivariantFiltrationPair.
-/

module

public import P.PrimeCoordinates.F.FiniteSupportHyperplaneElements

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
set_option linter.dupNamespace false
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
namespace VectorHyperplaneConstruction
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {ι : ℕ ↪ ℕ}

theorem SupportedIn.mono {s t : Finset ℕ} {φ : CoordDual p} (h : SupportedIn s φ) (hst : s ⊆ t) : SupportedIn t φ :=
  fun l hl => h l fun hs => hl (hst hs)
theorem eventually_supported_on_range {φ : CoordDual p} (h : IsAdmissibleForm p φ) : ∀ᶠ n in atTop, SupportedIn (Finset.range n) φ :=
  (eventually_forall_ge_atTop.2 h.2).mono fun _ => supported_range_iff.2
theorem SupportedIn.admissible_of_ne_zero {s : Finset ℕ} {φ : CoordDual p} (h : SupportedIn s φ) (h₀ : φ ≠ 0) : IsAdmissibleForm p φ :=
  ⟨h₀, Nat.cofinite_eq_atTop ▸ s.eventually_cofinite_notMem.mono h⟩
theorem coord_dual_supported_singleton (l : ℕ) : SupportedIn {l} (coordForm2 p l) := fun m hm => by
  simp [coordForm2, Finsupp.single_eq_of_ne' (by simpa using hm : m ≠ l)]

def hyperplaneElement (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) (φ : CoordDual p) : W.M.F :=
  hyperplaneElement2 W ι (Finset.range (sInf {n | SupportedIn (Finset.range n) φ})) φ
theorem hyperplaneElement_eq_of_support [W.IsDense] {s : Finset ℕ} {φ : CoordDual p} (h : SupportedIn s φ) : hyperplaneElement W ι φ = hyperplaneElement2 W ι s φ := by
  obtain ⟨n, hn⟩ := s.exists_nat_subset_range
  exact hyperplane_element_eq_of_support (Nat.sInf_mem (s := {n | SupportedIn (Finset.range n) φ}) ⟨n, h.mono hn⟩) h
theorem hyperplaneElement_coord_dual [W.IsDense] (l : ℕ) : hyperplaneElement W ι (coordForm2 p l) = indexElement W (copySupport p ι {l}) := by
  rw [hyperplaneElement_eq_of_support (coord_dual_supported_singleton l), hyperplaneElement2, partition_forms_eq_of_single_span (S := hyp {l} _) (d := 0) ⟨by simp, by simp⟩,
    partitionElement_eq_of_refines (Z' := fun _ => ()) (fun _ _ _ => rfl) fun _ _ _ => rfl, partitionElement_const, zero_box]
  rintro d ⟨sub, ker⟩
  rw [Finsupp.support_subset_singleton.1 sub, show d l = 0 from ker, Finsupp.single_zero]
  exact Submodule.zero_mem _
theorem basis_partition_eq_singleton (l : ℕ) : partitionValue W (coordLinearForm p ι (e p l)) = partitionValue W (restrictTo (copySupport p ι {l})) := by
  rw [e, linear_form_single_one]
  exact partitionElement_eq_of_refines (fun _ _ h => (copy_restriction_eq_iff ι).1 h l (by simp)) fun _ _ h => (copy_restriction_eq_iff ι).2 (by simpa using h)

def reindex2 (ι : ℕ ↪ ℕ) : finitaryGL p →* RenamingGroup :=
  (rho2 p ι).comp (Subgroup.inclusion (show finitaryGL p ≤ finitaryLinearGroup (ZMod p) from fun _ h => h))
theorem reindex_apply_linear_form (g : finitaryGL p) (d : CoordSpace p) : rename2 (reindex2 ι g) (coordLinearForm p ι d) = coordLinearForm p ι (g.1 d) :=
  rho_apply_linear_form ι two_le_prime ⟨g.1, g.2⟩ d
def act2 (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) : GroupAction2 (finitaryGL p) W.M where
  hom := (W.act.comap2 (reindex2 ι)).hom
  one := (W.act.comap2 (reindex2 ι)).one
  mul := (W.act.comap2 (reindex2 ι)).mul
  size2 g := W.hActDim (reindex2 ι g)
theorem act2_toFiltration3 (g : finitaryGL p) (y : W.M.F) : (act2 W ι).toFiltration3 g y = reindex2 ι g • y := rfl

theorem map_preserves_initial_support {g : finitaryLinearGroup (ZMod p)} {n : ℕ} (hg : finitaryLinearGroup.Support2 g n) {d : CoordSpace p} (hd : supportBelow p n d) : supportBelow p n (g.1 d) := by
  rw [← d.sum_single, map_finsuppSum]
  refine Finsupp.support_sum.trans (Finset.biUnion_subset.2 fun l hl => ?_)
  rw [← Finsupp.smul_single_one, g.1.map_smul]
  exact Finsupp.support_smul.trans (hg.2 l (Finset.mem_range.1 (hd hl)))

theorem reindex_smul_hyperplaneElement [W.IsDense] (g : finitaryGL p) {φ : CoordDual p} (hφ : IsAdmissibleForm p φ) :
    reindex2 ι g • hyperplaneElement W ι φ = hyperplaneElement W ι (φ ∘ₗ g.1.symm.toLinearMap) := by
  obtain ⟨n, hn, hg, hg'⟩ := ((eventually_supported_on_range hφ).and
    ((finitaryLinearGroup.eventually_supportedOn ⟨g.1, g.2⟩).and (finitaryLinearGroup.eventually_supportedOn ⟨g⁻¹.1, g⁻¹.2⟩))).exists
  have hn' : SupportedIn (Finset.range n) (φ ∘ₗ g.1.symm.toLinearMap) := supported_range_iff.2 fun l hl =>
    (congrArg φ (hg'.1 l hl)).trans (supported_range_iff.1 hn l hl)
  rw [hyperplaneElement_eq_of_support hn, hyperplaneElement_eq_of_support hn', smul_hyperplane_element, hyperplaneElement2,
    renaming_smul_index_element (g := reindex2 ι g) (I := copySupport p ι (Finset.range n)) (rho_renaming_of_supportedOn ι two_le_prime hg)]
  have val : ∀ ω d, rename2 (reindex2 ι g) (forms2 ι (hyp (Finset.range n) φ)) ω d = coordLinearForm p ι (g.1 d) ω :=
    fun ω d => congrFun (reindex_apply_linear_form g d.1) ω
  refine congrArg (· ⊞₂ _) (partitionElement_eq_of_refines (fun ω ω' h => funext fun d => ?_) fun ω ω' h => funext fun d => ?_)
  · rw [val, val]
    exact congrFun h ⟨g.1 d, map_preserves_initial_support hg d.2.1, by simpa using d.2.2⟩
  · have := congrFun h ⟨g.1.symm d, map_preserves_initial_support hg' d.2.1, d.2.2⟩
    rwa [val, val, g.1.apply_symm_apply] at this

theorem hyperplaneElement_smul {c : ZMod p} (hc : c ≠ 0) (φ : CoordDual p) : hyperplaneElement W ι (c • φ) = hyperplaneElement W ι φ := by
  have hSupportedSmul : ∀ s, SupportedIn s (c • φ) ↔ SupportedIn s φ := fun s => by simp [SupportedIn, hc]
  have ker : ∀ s, hyp s (c • φ) = hyp s φ := fun s => by simp [hyp, hc]
  simp only [hyperplaneElement, hSupportedSmul]
  rw [hyperplaneElement2, ker, hyperplaneElement2]

theorem nondegenerate_linear_form {d : CoordSpace p} (hd : d ≠ 0) : Uniform2 (coordLinearForm p ι d) :=
  (uniform_family_iff.1 (nondegenerate_of_linearIndependent ι (fun _ : Unit => d) (linearIndependent_unique_iff.2 hd))).1 ()
theorem nondegenerate_pair_linear_forms {d d' : CoordSpace p} (h : LinearIndependent (ZMod p) ![d, d']) :
    Uniform2 (pair2 (coordLinearForm p ι d) (coordLinearForm p ι d')) :=
  (nondegenerate_of_linearIndependent ι _ h).comp (uniform_fibers_equiv (finTwoArrowEquiv _))
theorem linearIndependent_first_two : LinearIndependent (ZMod p) ![e p 0, e p 1] :=
  LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 0) (DFunLike.congr_fun h 1)
theorem partitionElement_mul_nonzero {c : ZMod p} (hc : c ≠ 0) (E : SampleDomain → ZMod p) : partitionValue W (fun ω => c * E ω) = partitionValue W E :=
  partitionElement_eq_of_refines (fun _ _ h => congrArg (c * ·) h) fun _ _ h => mul_left_cancel₀ hc h
theorem partition_add_shear_invariant {d d' : CoordSpace p} (h : LinearIndependent (ZMod p) ![d, d']) :
    partitionValue W (coordLinearForm p ι (d + d')) ⊞₂ partitionValue W (coordLinearForm p ι d') = partitionValue W (coordLinearForm p ι d) ⊞₂ partitionValue W (coordLinearForm p ι d') := by
  rw [linear_form_add]
  exact partition_element_le_self _ _ (nondegenerate_pair_linear_forms h)

variable [W.IsDense]
theorem hyperplaneElement_of_kernel_span {φ : CoordDual p} (hφ : SupportedIn {0, 1} φ) {d : CoordSpace p} (hd : d ∈ hyp {0, 1} φ)
    (span : ∀ a b : ZMod p, φ (a • e p 0 + b • e p 1) = 0 → ∃ c : ZMod p, c • d = a • e p 0 + b • e p 1) :
    hyperplaneElement W ι φ = partitionValue W (coordLinearForm p ι d) ⊞₂ indexElement W (copySupport p ι {0, 1}) := by
  rw [hyperplaneElement_eq_of_support hφ, hyperplaneElement2, partition_forms_eq_of_single_span hd]
  rintro d' ⟨sub, ker⟩
  have hDecomp : d' = d' 0 • e p 0 + d' 1 • e p 1 := by
    ext l
    by_cases h₀ : l = 0
    · simp [e, h₀]
    by_cases h₁ : l = 1
    · simp [e, h₁]
    simpa [e, h₀, h₁, Finsupp.single_apply, Ne.symm h₀, Ne.symm h₁] using
      Finsupp.notMem_support_iff.1 fun h => by simpa [h₀, h₁] using sub h
  rw [hDecomp] at ker ⊢
  exact Submodule.mem_span_singleton.2 (span _ _ ker)

theorem hyperplane_add_shear_invariant : hyperplaneElement W ι (coordForm2 p 0 + coordForm2 p 1) ⊞₂ hyperplaneElement W ι (coordForm2 p 1) =
    hyperplaneElement W ι (coordForm2 p 0) ⊞₂ hyperplaneElement W ι (coordForm2 p 1) := by
  have s₀ : (e p 0).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₁ : (e p 1).support ⊆ {0, 1} := Finsupp.support_single_subset.trans (by simp)
  have s₂ : (-e p 1 + e p 0).support ⊆ {0, 1} :=
    Finsupp.support_add.trans (Finset.union_subset (by rwa [Finsupp.support_neg]) s₀)
  have w₀ : SupportedIn {0, 1} (coordForm2 p 0) := (coord_dual_supported_singleton 0).mono (by simp)
  have w₁ : SupportedIn {0, 1} (coordForm2 p 1) := (coord_dual_supported_singleton 1).mono (by simp)
  have w₂ : SupportedIn {0, 1} (coordForm2 p 0 + coordForm2 p 1) := fun l hl => by
    rw [LinearMap.add_apply, w₀ l hl, w₁ l hl, add_zero]
  have of_equiv2 := partition_index_opposite (W := W) (copySupport p ι {0, 1})
  have hTrans := (box_comm _ _).trans of_equiv2
  have par : ∀ {d : CoordSpace p}, d.support ⊆ {0, 1} → MetricCone.PairingSumZero _ _ (partitionValue W (coordLinearForm p ι d)) := fun hd =>
    PairingSumZero.symm ((of_equiv2.compatible_iff_inner_add_eq_zero _).1 (supported_partition_triple_form hd).cancelsOnSteps)
  have hPar : ∀ {d d' : CoordSpace p}, d.support ⊆ {0, 1} → d'.support ⊆ {0, 1} →
      (partitionValue W (coordLinearForm p ι d) ⊞₂ indexElement W (copySupport p ι {0, 1})) ⊞₂ (partitionValue W (coordLinearForm p ι d') ⊞₂ indexElement W (copySupport p ι {0, 1})) =
      partitionValue W (coordLinearForm p ι d) ⊞₂ partitionValue W (coordLinearForm p ι d') ⊞₂ indexElement W (copySupport p ι {0, 1}) ⊞₂ indexElement W (copySupport p ι {0, 1}) :=
    fun hd hd' => by
      rw [← PairingSumZero.box_assoc2 hTrans (PairingSumZero.box hTrans (par hd) (compatible_self_of_box_eq_zero hTrans)) (par hd'), box_comm _ (partitionValue W _),
        ← PairingSumZero.box_assoc2 hTrans (par hd') (par hd), box_comm (partitionValue W _) (partitionValue W _)]
  have indep : LinearIndependent (ZMod p) ![-e p 1, e p 0] := LinearIndependent.pair_iff.2 fun a b h => by
    simpa [e] using And.intro (DFunLike.congr_fun h 1) (DFunLike.congr_fun h 0)
  rw [hyperplaneElement_of_kernel_span w₂ ⟨s₂, by simp [e, coordForm2]⟩, hyperplaneElement_of_kernel_span w₁ ⟨s₀, by simp [e, coordForm2]⟩,
    hyperplaneElement_of_kernel_span w₀ ⟨s₁, by simp [e, coordForm2]⟩, hPar s₂ s₀, hPar s₁ s₀, partition_add_shear_invariant indep, ← neg_one_smul (ZMod p) (e p 1),
    linear_form_smul, partitionElement_mul_nonzero (by simp)]
  · exact fun a b h => ⟨b, by simp [show a = 0 by simpa [e, coordForm2] using h]⟩
  · exact fun a b h => ⟨a, by simp [show b = 0 by simpa [e, coordForm2] using h]⟩
  · exact fun a b h => ⟨a, by
      rw [eq_neg_of_add_eq_zero_right (show a + b = 0 by simpa [e, coordForm2] using h)]
      module⟩

def filtrationPair (W : ResidueClosureModel p) [W.IsDense] (ι : ℕ ↪ ℕ) : EquivariantFiltrationPair (act2 W ι) where
  F d := partitionValue W (coordLinearForm p ι d)
  H := hyperplaneElement W ι
  F_equivariant g d _ := by rw [act2_toFiltration3, smul_partitionElement _ (triple_form_loc d), reindex_apply_linear_form]
  G_equivariant g _ hφ := reindex_smul_hyperplaneElement g hφ
  F_smul_invariant c d hc := by rw [linear_form_smul, partitionElement_mul_nonzero hc]
  H_smul_invariant _ φ hc := hyperplaneElement_smul hc φ
  mean := (polar_partitionElement (triple_form_loc _)).firstMoment
  isOpposite_base := by
    rw [basis_partition_eq_singleton, hyperplaneElement_coord_dual]
    exact partition_index_opposite _
  inner_zero_left3 := (partitionElement_pair_of_indep (uniform_pair_iff.1 (nondegenerate_pair_linear_forms linearIndependent_first_two)).2.2).2
  inner_zero_middle := by
    rw [hyperplaneElement_coord_dual]
    exact gram_eq_zero_of_disjoint_support (disjoint_copy_support ι (by simp)) (polar_partitionElement (triple_form_loc _))
      (supported_partition_triple_form Finsupp.support_single_subset) (supported_index_element _)
  inner_zero_right3 := by
    rw [hyperplaneElement_coord_dual, hyperplaneElement_coord_dual]
    exact gram_eq_zero_of_disjoint_support (disjoint_copy_support ι (by simp)) (polar_index_element _) (supported_index_element _) (supported_index_element _)
  F_add_box_eq := partition_add_shear_invariant linearIndependent_first_two
  G_add_box_eq := hyperplane_add_shear_invariant
end VectorHyperplaneConstruction

end AuxiliaryTheory.PrimeCoordinates
