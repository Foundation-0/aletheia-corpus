/- Reading edition
Shows that splitting a residue modulo pⁿ into its low digits and its quotient by pʲ is
bijective, then builds the output sets that omit one indexed slot and proves that extended
representations are supported off that slot.
-/

module
public import P.CoordinateModels.E.ExtendedFiltrationForCofiniteBlocksPart2
public import P.CoordinateModels.T.TowerConeFlatnessAndEventualMembershipPart2
public import P.PrimeCoordinates.D.DigitFlatSubconeForUniformFamiliesPart2
public import P.PrimeCoordinates.P.PairShearRenamingAndReflectionPart2
public import P.PrimeCoordinates.I.IndexedPartitionElementLocality

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.CoordinateModels
open MetricCone PrimeCoordinates
variable {p m : ℕ} [Fact p.Prime]

def highDigits (p n j : ℕ) (x : ZMod (p ^ n)) : ZMod (p ^ (n - j)) :=
  ((x.val / p ^ j : ℕ) : ZMod (p ^ (n - j)))

theorem bijective_low_high_digits {n j : ℕ} (h : j ≤ n) :
    Function.Bijective fun x : ZMod (p ^ n) => (reduce2 p j x, highDigits p n j x) := by
  have lt : ∀ x : ZMod (p ^ n), x.val / p ^ j < p ^ (n - j) := fun x =>
    Nat.div_lt_of_lt_mul (by rw [← pow_add, Nat.add_sub_cancel' h]; exact x.val_lt)
  refine (Fintype.bijective_iff_injective_and_card _).2 ⟨fun x y e => ZMod.val_injective _ ?_, ?_⟩
  · have e₁ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.fst e)
    have e₂ := (ZMod.natCast_eq_natCast_iff' _ _ _).1 (congrArg Prod.snd e)
    rw [Nat.mod_eq_of_lt (lt x), Nat.mod_eq_of_lt (lt y)] at e₂
    rw [← Nat.div_add_mod x.val (p ^ j), ← Nat.div_add_mod y.val (p ^ j), e₁, e₂]
  · simp [← pow_add, Nat.add_sub_of_le h]
variable {ι : ℕ ↪ ℕ} {l d : ℕ} {N : Condition p m}

abbrev pairIndex (p m : ℕ) (ι : ℕ ↪ ℕ) (l : ℕ) : CoordSlot := digitIndex (p ^ (m + 1)) (ι l)

def outsideOutputs (p m : ℕ) (ι : ℕ ↪ ℕ) (l d : ℕ) : Finset CoordSlot :=
  (initialCoordSet (p ^ (m + 1)) ι d).erase (pairIndex p m ι l)

omit [Fact p.Prime] in
theorem disjoint_singleton_outsideOutputs : Disjoint {pairIndex p m ι l} (outsideOutputs p m ι l d) :=
  Finset.disjoint_singleton_left.2 (Finset.notMem_erase _ _)
omit [Fact p.Prime] in
theorem mem_outsideOutputs_of_ne {k : ℕ} (hk : k < d) (ne : k ≠ l) : pairIndex p m ι k ∈ outsideOutputs p m ι l d :=
  Finset.mem_erase.2
    ⟨fun e => ne (ι.injective (ShearSymmetry.digitIndex_injective_iff.1 e)), ShearSymmetry.mem_initialCoordSet_iff.2 ⟨k, hk, rfl⟩⟩
omit [Fact p.Prime] in
theorem outsideOutputs_union_singleton (hl : l < d) : outsideOutputs p m ι l d ∪ {pairIndex p m ι l} = initialCoordSet (p ^ (m + 1)) ι d := by
  rw [outsideOutputs, Finset.union_comm, ← Finset.insert_eq,
    Finset.insert_erase (ShearSymmetry.mem_initialCoordSet_iff.2 ⟨l, hl, rfl⟩)]
omit [Fact p.Prime] in
theorem basis_form_dependsOn_of_mem {I : Finset CoordSlot} (h : pairIndex p m ι l ∈ I) :
    DependsOn (coordForm ι (basisVector l : LevelVector p m)) (I : Set CoordSlot) := by
  simp only [coordForm, basisVector, linear_form_single_one]
  exact ShearSymmetry.coord_dependsOn_of_mem h
omit [Fact p.Prime] in
private theorem hyp_one_eq_supported_compl_singleton : hyp (1 : LinearGroup p m) l = Finsupp.supported _ _ {l}ᶜ :=
  (Finsupp.supported_eq_span_single _ _).symm
omit [Fact p.Prime] in
theorem apply_eq_zero_of_mem_hyp {a : LevelVector p m} (h : a ∈ hyp 1 l) : a l = 0 :=
  (Finsupp.mem_supported' _ _).1 (hyp_one_eq_supported_compl_singleton ▸ h) l (by simp)
omit [Fact p.Prime] in
theorem block_forms_depend_on_outsideOutputs (h : N ≤ low p m d) (h' : N ≤ hyp 1 l) :
    DependsOn (restrictedCoords ι N) (outsideOutputs p m ι l d : Set CoordSlot) :=
  fun ω ω' e => funext fun a => MixedLift.tripleForm_dependsOn_image ι subset_rfl fun n hn => by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    exact e _ (mem_outsideOutputs_of_ne ((Finsupp.mem_supported _ _).1 (h a.2) hk)
      fun e' => Finsupp.mem_support_iff.1 hk (e' ▸ apply_eq_zero_of_mem_hyp (h' a.2)))
theorem copySupport_singleton_is_basis_form : (SignedDigitExpansion.copySupport {pairIndex p m ι l}).Is (coordForm ι (basisVector l : LevelVector p m)) := by
  simp only [coordForm, basisVector, linear_form_single_one]
  exact singleton_copySupport_is_coord (NatPrimes.two_le_prime_pow_succ (p := p) (j := m)) _
theorem basisVector_is_basis_image : IsPrimitive2 (basisVector l : LevelVector p m) :=
  basis_isPrimitive 1 l
theorem nondegenerate_basis : Uniform2 (coordForm ι (basisVector l : LevelVector p m)) :=
  nondegenerate_of_primitive basisVector_is_basis_image
variable {W : ResidueClosureModel p} {D : WeightedSupportSystem W} [W.IsDense] (S : Scheme2 D) {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  (ok : withinBounds p γ lam)
namespace Scheme2
include ok

theorem exists_fixed_partition_complement {n j : ℕ} (hj : j ≤ n) {E : SampleDomain → ZMod (p ^ n)} (hE : Uniform2 E) :
    ∃ y, InFixedPolar y ∧ Invariant2 E y ∧
    S.G γ n j E ⊞₂ y = lam • partitionValue W E ∧
    ∀ j' ≤ j, lam * pairing2 (S.G γ n j' E) (partitionValue W E) ≤
      pairing2 (S.G γ n j' E) (S.G γ n j E) + pairing2 (S.G γ n j' E) y := by
  have hγ := ok.pf
  obtain ⟨h₁, h₂, ind⟩ := nondegenerate_pair_iff.1
    (show Uniform2 (pair2 (reduce2 p j ∘ E) fun ω => highDigits p n j (E ω)) from
      hE.comp (uniform_fibers_equiv (Equiv.ofBijective _ (bijective_low_high_digits hj))))
  have up : ∀ i ≤ j, S.G γ n i E = S.G γ j i (reduce2 p j ∘ E) := fun i hi =>
    (congrFun (S.generator_up hi hj) E).symm
  have fU := (stabilizer_fixed_closed_subcone (fun ω => highDigits p n j (E ω))).1.smul lam _ (partitionElement_fixedByStabilizer (W := W) h₂.1)
  have fN := (polar_partitionElement (W := W) h₂.1).smul lam
  have cN := (S.co_symmetric hγ lam j).outputNode _ h₁
  have hCoApplyEq := (S.co_symmetric hγ lam j).eqv.perm_apply_eq_of_fixes_torsion h₁
  refine ⟨_ ⊞₂ S.co γ lam j (reduce2 p j ∘ E), (invariantPart_and_polar_box_of_indep ind.symm fN fU hCoApplyEq).2 cN,
    (stabilizer_fixed_closed_subcone E).1.box _ (Invariant2.mono fU fun _ _ e => congrArg (highDigits p n j) e) _
      (hCoApplyEq.mono fun _ _ e => congrArg (reduce2 p j) e), ?_,
    fun j' hj' => ?_⟩
  · rw [up j le_rfl, box_comm,
      ← (dist_box_and_assoc_of_indep ind.symm fN fU hCoApplyEq ((S.up_symmetric hγ le_rfl).eqv.perm_apply_eq_of_fixes_torsion h₁)).2,
      box_comm (S.co _ _ _ _), S.generator_box_co_eq_smul_partition hγ ok.le h₁, box_comm, ← smul_box, ← (partitionElement_pair_of_indep ind).1]
    exact congrArg _ (partitionElement_eq_of_refines (fun _ _ e => by simp only [pair2, Function.comp, e])
      fun _ _ e => (bijective_low_high_digits hj).1 e)
  · have d := gram_eq_zero_of_indep ind ((S.up_symmetric hγ hj').outputNode _ h₁) ((S.up_symmetric hγ hj').eqv.perm_apply_eq_of_fixes_torsion h₁) fU
    have c := S.gram_generator_co hγ ok.le hj' h₁
    rw [← up j' hj'] at d c
    have b := inner_box_left_of_compatible (S.G γ n j' E) (lam • partitionValue W fun ω => highDigits p n j (E ω))
      (S.co γ lam j (reduce2 p j ∘ E))
    rw [inner_comm, S.gram_partition_generator hγ (hj'.trans hj) hE, S.gram γ γ n j' j E hγ hγ (hj'.trans hj) hj hE,
      min_eq_left hj']
    linarith
theorem exists_supported_basis_opposite (l : ℕ) {j : ℕ} (hj : j ≤ m + 1) : ∃ o,
    Filtration2.IsOpposite (S.G γ (m + 1) j (coordForm ι (basisVector l : LevelVector p m))) o ∧ InFixedPolar o ∧ SupportedOn {pairIndex p m ι l} o ∧
      ∀ j' ≤ j, Filtration2.CancelsOnSteps (S.G γ (m + 1) j (coordForm ι (basisVector l : LevelVector p m))) o
        (S.G γ (m + 1) j' (coordForm ι (basisVector l : LevelVector p m))) := by
  have hB := copySupport_singleton_is_basis_form (p := p) (m := m) (ι := ι) (l := l)
  have hE : Uniform2 (coordForm ι (basisVector l : LevelVector p m)) := nondegenerate_basis
  obtain ⟨y, hyCompl, hyFixed, sum, hySpec⟩ := S.exists_fixed_partition_complement ok hj hE
  have on : ∀ {x : W.M.F}, Invariant2 (coordForm ι (basisVector l : LevelVector p m)) x → (SignedDigitExpansion.copySupport {pairIndex p m ι l}).On2 x :=
    fun h => h.on hB.ge
  obtain ⟨of_equiv2, outputNode, hOpposite, hPairingCancel⟩ := opposite_of_add_eq_smul_top ⟨hyCompl, on hyFixed⟩ (on ((S.up_symmetric ok.pf hj).eqv.perm_apply_eq_of_fixes_torsion hE))
    (by rw [hB.top]; exact sum)
  exact ⟨_, of_equiv2, outputNode, MixedLift.copySupport_on_iff2.1 hOpposite, fun j' hj' =>
    hPairingCancel _ (on ((S.up_symmetric ok.pf (hj'.trans hj)).eqv.perm_apply_eq_of_fixes_torsion hE)) (by rw [hB.top]; exact hySpec j' hj')⟩
theorem sum_co_split_erase (hl : l < d) :
    (coneSum (Finset.range d) fun k => S.co γ lam (m + 1) (coordForm ι (basisVector k : LevelVector p m))) =
      S.co γ lam (m + 1) (coordForm ι (basisVector l : LevelVector p m)) ⊞₂
        coneSum ((Finset.range d).erase l) fun k => S.co γ lam (m + 1) (coordForm ι (basisVector k : LevelVector p m)) := by
  have ind : mutuallyIndep fun k : Finset.range d => coordForm ι (basisVector k : LevelVector p m) := by
    simpa [coordForm, basisVector, linear_form_single_one] using (nondegenerate_family_iff.1
      (nondegenerate_coord_family (NatPrimes.two_le_prime_pow_succ (p := p) (j := m))
        ((Function.Embedding.subtype (· ∈ Finset.range d)).trans ι))).2
  exact (MixedLift.hasCommonFlatCone_of_indep (Z := fun k => coordForm ι (basisVector k : LevelVector p m)) ind fun k _ =>
    ⟨(S.co_symmetric ok.pf lam _).outputNode _ nondegenerate_basis, (S.co_symmetric ok.pf lam _).eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis⟩).erase
      (Finset.mem_range.2 hl)
theorem supported_outside_of_tail_and_mem (hl : l < d) (eventually_low_gap_top : ∀ k, d ≤ k → basisVector k ∈ N) (mem : basisVector l ∈ N) :
    SupportedOn (outsideOutputs p m ι l d) (S.extendedRep γ lam ι N) := by
  have hd : pairIndex p m ι l ∈ initialCoordSet (p ^ (m + 1)) ι d := ShearSymmetry.mem_initialCoordSet_iff.2 ⟨l, hl, rfl⟩
  have hE : Uniform2 (coordForm ι (basisVector l : LevelVector p m)) := nondegenerate_basis
  have hAux := basis_form_dependsOn_of_mem hd
  have co := S.co_symmetric ok.pf lam (m + 1)
  have hEProp := S.generator_box_co_eq_smul_partition ok.pf ok.le hE
  have hA : linearCombo (basisVector l : LevelVector p m) (m + 1) = Finsupp.supported _ _ {l} := by
    rw [linearCombo, Nat.sub_self, pow_zero, one_smul, Finsupp.supported_eq_span_single, Set.image_singleton]
  have hle : linearCombo (basisVector l : LevelVector p m) (m + 1) ≤ N ⊓ low p m d :=
    (Submodule.span_singleton_le_iff_mem _ _).2 (Submodule.mem_inf.2
      ⟨N.smul_mem _ mem, (low p m d).smul_mem _ (Finsupp.single_mem_supported _ _ hl)⟩)
  have sup : linearCombo (basisVector l : LevelVector p m) (m + 1) ⊔ hyp 1 l ⊓ (N ⊓ low p m d) = N ⊓ low p m d := by
    rw [← sup_inf_assoc_of_le _ hle, hA, hyp_one_eq_supported_compl_singleton, ← Finsupp.supported_union, Set.union_compl_self,
      Finsupp.supported_univ, top_inf_eq]
  have inf : linearCombo (basisVector l : LevelVector p m) (m + 1) ⊓ (hyp 1 l ⊓ (N ⊓ low p m d)) = ⊥ := by
    rw [hA, hyp_one_eq_supported_compl_singleton, ← inf_assoc, ← Finsupp.supported_inter, Set.inter_compl_self,
      Finsupp.supported_empty, bot_inf_eq]
  have le' : hyp 1 l ⊓ (N ⊓ low p m d) ≤ low p m d := inf_le_right.trans inf_le_right
  have fg := fg_of_le (low_fg d) le'
  have hMono := (S.finiteBlockFiltration_properties (ι := ι) ok.pf fg).2.1.mono
    (MixedLift.pair_index_mutual_dependence (block_forms_depend_on_outsideOutputs le' inf_le_left))
  have hFixedBoxSum : Invariant2 (restrictTo (outsideOutputs p m ι l d)) (coneSum ((Finset.range d).erase l) _) :=
    (stabilizer_fixed_closed_subcone _).1.coneSum fun k hk => (co.eqv.perm_apply_eq_of_fixes_torsion nondegenerate_basis).mono (MixedLift.pair_index_mutual_dependence
      (basis_form_dependsOn_of_mem (mem_outsideOutputs_of_ne (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))
        (Finset.ne_of_mem_erase hk))))
  have hUpApplyEq := (S.up_symmetric ok.pf le_rfl).eqv.perm_apply_eq_of_fixes_torsion hE
  have coord_mem_monomialSpan_one := co.eqv.perm_apply_eq_of_fixes_torsion hE
  have of_equiv2 := smul_box_eq_zero ((box_comm _ _).trans (partition_index_opposite (W := W) (initialCoordSet (p ^ (m + 1)) ι d))) lam
  have par := fun {x : W.M.F} (h : SupportedOn (initialCoordSet (p ^ (m + 1)) ι d) x) =>
    (SupportedStabilizerProjections.orthogonal_of_on h).symm.smul_left2 lam
  have lc := hMono.supported_on_of_depends_on (MixedLift.restrict_dependsOn _)
  have hLiftProp := hFixedBoxSum.supported_on_of_depends_on (MixedLift.restrict_dependsOn _)
  have pc := par (lc.mono (Finset.erase_subset _ _))
  have pB := par (hLiftProp.mono (Finset.erase_subset _ _))
  have hF : partitionValue W (coordForm ι (basisVector l : LevelVector p m)) = partitionValue W (restrictTo {pairIndex p m ι l}) := copySupport_singleton_is_basis_form.top.symm
  rw [S.extendedRep_eq ok eventually_low_gap_top, ← sup, ← box_zero (S.finiteBlockFiltration γ ι (_ ⊔ _)), ← S.finiteBlockFiltration_bot (ι := ι) (m := m) ok.pf,
    ← inf,
    ← S.box_finiteBlock_eq_sup_inf (ι := ι) (N := linearCombo (basisVector l : LevelVector p m) (m + 1)) ok.pf (Submodule.fg_span_singleton _) fg,
    S.finiteBlockFiltration_linePoint ok.pf basisVector_is_basis_image le_rfl, tailPart, S.sum_co_split_erase ok hl,
    ← Orthogonal2.box_assoc2 of_equiv2 ((par (hUpApplyEq.supported_on_of_depends_on hAux)).box of_equiv2 pc)
      ((par (coord_mem_monomialSpan_one.supported_on_of_depends_on hAux)).box of_equiv2 pB),
    (indep_product_formulas (indep_of_disjoint_supports (basis_form_dependsOn_of_mem (Finset.mem_singleton_self _))
      (MixedLift.restrict_dependsOn _) disjoint_singleton_outsideOutputs) ((S.up_symmetric ok.pf le_rfl).outputNode _ hE)
      (co.outputNode _ hE) (by rw [hEProp]; exact (polar_partitionElement hE.1).smul lam)
      hUpApplyEq coord_mem_monomialSpan_one hMono hFixedBoxSum).2.2, hEProp, box_comm (lam • _),
    Orthogonal2.box_assoc2 of_equiv2 (pc.box of_equiv2 pB) ((par ((partitionElement_fixedByStabilizer (W := W) hE.1).supported_on_of_depends_on hAux)).smul lam),
    hF, ← smul_box, ← outsideOutputs_union_singleton hl, ← indexElement_eq_box_union disjoint_singleton_outsideOutputs.symm]
  exact (supported_on_closed_subcone _).1.box _ ((supported_on_closed_subcone _).1.box _ lc _ hLiftProp) _
    ((supported_on_closed_subcone _).1.smul _ _ (SupportedStabilizerProjections.supported_index_element _))
theorem exists_supported_outsideOutputs (h : compatibleAt 1 l N) : ∃ d, SupportedOn (outsideOutputs p m ι l d) (S.extendedRep γ lam ι N) := by
  rcases h with ⟨fg, hy⟩ | ⟨cof, mem⟩
  · obtain ⟨d, hd⟩ := fg_iff_le_low.1 fg
    refine ⟨d, ?_⟩
    rw [S.extendedRep_of_fg fg]
    exact (S.finiteBlockFiltration_properties ok.pf fg).2.1.supported_on_of_depends_on (block_forms_depend_on_outsideOutputs hd hy)
  · obtain ⟨d, hd⟩ := eventually_atTop.1 cof
    exact ⟨max d (l + 1), S.supported_outside_of_tail_and_mem ok (lt_max_of_lt_right l.lt_succ_self)
      (fun k hk => hd k (le_of_max_le_left hk)) mem⟩
end Scheme2
end AuxiliaryTheory.CoordinateModels
