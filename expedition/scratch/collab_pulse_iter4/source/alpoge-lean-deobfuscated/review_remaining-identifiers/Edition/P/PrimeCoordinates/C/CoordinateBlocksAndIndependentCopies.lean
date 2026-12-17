/- Reading edition
Constructs uniform variables on fresh coordinates, realizes conditional distributions on
disjoint supports and proves block representation and renaming results for independent
variables.
-/

module

public import P.PrimeCoordinates.R.RenamingGroupConjugationLemmas

import P.Auxiliary.A.AgreementSetoidsAndRenamings

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates

variable {Γ Δ Θ : Type}

namespace Locality

theorem copySupport_is_iff_ker_eq_agreeOn {J : Finset CoordSlot} {E : SampleDomain → Γ} :
    (SignedDigitExpansion.copySupport J).Is E ↔ Setoid.ker E = agreeOn J := Iff.rfl

theorem dependsOn_of_copySupport_is {J : Finset CoordSlot} {E : SampleDomain → Γ} (h : (SignedDigitExpansion.copySupport J).Is E) : DependsOn E
    (J : Set CoordSlot) := by
  intro x y hxy
  have hAgreeOnJ : (agreeOn J) x y := funext fun n : J => hxy n n.2
  rwa [← copySupport_is_iff_ker_eq_agreeOn.mp h] at hAgreeOnJ

theorem nondegenerate_of_copySupport_card [Fintype Γ] {J : Finset CoordSlot} {E : SampleDomain → Γ} (h : (SignedDigitExpansion.copySupport J).Is E)
    (card : Fintype.card (localConfig J) = Fintype.card Γ) : Uniform2 E := by
  let f : localConfig J → Γ := fun x => E (extend2 J x)
  have hf : Function.Injective f := fun x y hxy => by
    have hRestrictExtendEq : restrictTo J (extend2 J x) = restrictTo J (extend2 J y) := (copySupport_is_iff_ker_eq_agreeOn.mp h ▸ hxy : agreeOn J _ _)
    rwa [restrict_extend, restrict_extend] at hRestrictExtendEq
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, card⟩)
  have hEFactorsThroughRestrict : E = fun ω => e (restrictTo J ω) := funext fun ω => (apply_extend_restrict (dependsOn_of_copySupport_is h) ω).symm
  exact hEFactorsThroughRestrict ▸ nondegenerate_comp_equiv (coordinate_restriction_nondegenerate J) e

theorem card_singleton_coordinates {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : Fintype.card (localConfig {digitIndex q l}) = q := by
  simp; exact Nat.sub_add_cancel hq

theorem exists_disjoint_coordinates_card (I : Finset CoordSlot) {q : ℕ} (hq : 0 < q) :
    ∃ J : Finset CoordSlot, Disjoint I J ∧ Fintype.card (localConfig J) = q := by
  rcases Nat.lt_or_ge q 2 with h | h
  · exact ⟨∅, Finset.disjoint_empty_right I, by simp; omega⟩
  · exact ⟨{digitIndex q ((I.image Prod.snd).sup id + 1)}, Finset.disjoint_singleton_right.mpr fun hmem =>
      Nat.not_succ_le_self _ (Finset.le_sup (f := id) (Finset.mem_image_of_mem Prod.snd hmem)),
      card_singleton_coordinates h _⟩

end Locality

theorem exists_disjoint_uniform_copy (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset CoordSlot) :
    ∃ (E : SampleDomain → Γ) (J : Finset CoordSlot), Disjoint I J ∧ Uniform2 E ∧ (SignedDigitExpansion.copySupport J).Is E := by
  obtain ⟨J, hIJ, hcard⟩ := Locality.exists_disjoint_coordinates_card I (Fintype.card_pos (α := Γ))
  let e : Locality.localConfig J ≃ Γ := Fintype.equivOfCardEq hcard
  have his : (SignedDigitExpansion.copySupport J).Is fun ω => e (restrictTo J ω) :=
    Locality.copySupport_is_iff_ker_eq_agreeOn.mpr (by ext x y; exact e.injective.eq_iff)
  exact ⟨_, J, hIJ, Locality.nondegenerate_of_copySupport_card his hcard, his⟩

theorem exists_nondegenerate_indep (Γ : Type) [Fintype Γ] [Nonempty Γ] {Z : SampleDomain → Δ} (h : Loc Z) :
    ∃ E : SampleDomain → Γ, Uniform2 E ∧ Indep E Z := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨E, J, hIJ, hunif, his⟩ := exists_disjoint_uniform_copy Γ I
  exact ⟨E, hunif, indep_of_disjoint_supports (Locality.dependsOn_of_copySupport_is his) hI hIJ.symm⟩

namespace Locality

theorem subtype_prob_mul_prob {X : Type} [Fintype X]
    (p q : X → Prop) [Fintype {x // p x}] [Nonempty {x // p x}] :
    FiniteEntropy.prob (fun x : {x // p x} => q x) * FiniteEntropy.prob p = FiniteEntropy.prob fun x => q x ∧ p x := by
  classical
  have hpos := (Fintype.card_pos (α := { x // p x })).ne'
  unfold FiniteEntropy.prob
  rw [← Fintype.card_subtype, ← Fintype.card_subtype, ← Fintype.card_subtype,
    Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeInter p q).trans
      (Equiv.subtypeEquivRight fun _ => and_comm))]
  field_simp

private theorem prob_eq_restriction_of_depends_on {Z : SampleDomain → Δ} {I : Finset CoordSlot} (h : DependsOn Z (I : Set CoordSlot))
    (P : Δ → Prop) :
    prob (fun ω => P (Z ω)) = FiniteEntropy.prob fun x : localConfig I => P (Z (extend2 I x)) := by
  rw [prob_eq_local fun ω ω' hh => congrArg P (h hh)]; unfold finiteProb; congr 1

private theorem ker_restrict_subtype_iff {p : CoordSlot → Prop} {ω ω' : SampleDomain} :
    Setoid.ker (fun (ω : SampleDomain) (n : {n // p n}) => ω n) ω ω' ↔ ∀ n, p n → ω n = ω' n :=
  Setoid.ker_def.trans (funext_iff.trans ⟨fun h n hn => h ⟨n, hn⟩, fun h n => h n n.2⟩)

theorem exists_fresh_conditional_samples {Z' : SampleDomain → Δ} {E : SampleDomain → Θ} (h' : Loc Z') (hE : Loc E) (I : Finset CoordSlot) :
    ∃ (φ : Set.range E → SampleDomain → Δ) (J : Finset CoordSlot), Disjoint I J ∧
        (∀ e, DependsOn (φ e) (J : Set CoordSlot)) ∧
      ∀ e z, prob (fun ω => φ e ω = z) * prob (fun ω => E ω = e) = prob fun ω => Z' ω = z ∧ E ω = e := by
  classical
  have : Fintype (Set.range E) := (Loc.finite_range2 hE).fintype
  obtain ⟨K, hK⟩ := Loc.pair2 h' hE
  have hEDependsOnK : DependsOn E (K : Set CoordSlot) := fun _ _ h => congrArg Prod.snd (hK h)
  have _ : ∀ e : Set.range E, Nonempty {x : localConfig K // E (extend2 K x) = e} :=
    fun ⟨_, ω, he⟩ => ⟨⟨restrictTo K ω, (apply_extend_restrict hEDependsOnK ω).trans he⟩⟩
  obtain ⟨T, J, hIJ, hT, hTCopySupport⟩ := exists_disjoint_uniform_copy
    ((e : Set.range E) → {x : localConfig K // E (extend2 K x) = e}) I
  refine ⟨fun e ω => Z' (extend2 K (T ω e).1), J, hIJ, fun e ω ω' h => congrArg
    (fun t => Z' (extend2 K (t e).1)) (dependsOn_of_copySupport_is hTCopySupport h), fun e z => ?_⟩
  rw [prob_uniform_pred (((nondegenerate_family_iff (E := fun α ω => T ω α)).1 hT).1 e)
      (fun x => Z' (extend2 K x.1) = z),
    prob_eq_restriction_of_depends_on hEDependsOnK (· = e.1), prob_eq_restriction_of_depends_on (Z := pair2 Z' E) hK (fun c => c.1 = z ∧ c.2 = e.1)]
  convert subtype_prob_mul_prob (fun x => E (extend2 K x) = e.1) (fun x => Z' (extend2 K x) = z) using 2

end Locality

theorem condIndep.exists_renaming_of_fiberCount_eq {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ} {E : SampleDomain → Θ} (h : condIndep Z Z' E)
    (hE : determinedBy E Z)
    {I : Finset CoordSlot} (hI : DependsOn Z (I : Set CoordSlot)) : ∃ (g : RenamingGroup) (I₁ : Finset CoordSlot),
        Disjoint I I₁ ∧
      rename2 g Z = Z ∧ determinedBy (rename2 g Z') (pair2 E (restrictTo I₁)) := by
  obtain ⟨hDataZ, hZ', hEPrime, hPairLaw⟩ := h
  obtain ⟨φ, J, hIJ, hPhiCompat, hφ⟩ := Locality.exists_fresh_conditional_samples hZ' hEPrime I
  let Y : SampleDomain → Δ := fun ω => φ ⟨E ω, ω, rfl⟩ ω
  have hY : determinedBy Y (pair2 E (restrictTo J)) := fun ω ω' h => by
    have he : (⟨E ω, ω, rfl⟩ : Set.range E) = ⟨E ω', ω', rfl⟩ := Subtype.ext (congrArg Prod.fst h)
    exact (congrArg (φ · ω) he).trans (hPhiCompat _ fun n hn => congrFun (congrArg Prod.snd h) ⟨n, hn⟩)
  suffices hPairComparison : ApproxEqualJointLaws (pair2 Z Z') (pair2 Z Y) by
    obtain ⟨g, hg, hg'⟩ := Locality.conj_pair (Loc.pair2 hDataZ hZ')
      (Loc.pair2 hDataZ (Loc.of_determined (Loc.pair2 hEPrime (Locality.loc_restrict J)) hY)) hPairComparison
    exact ⟨g, J, hIJ, hg, hg' ▸ hY⟩
  rintro ⟨a, z⟩
  obtain ⟨point, rfl⟩ | ha := em (∃ ω, Z ω = a)
  swap
  · rw [Locality.prob_eq_zero fun ω h => ha ⟨ω, congrArg Prod.fst h⟩,
      Locality.prob_eq_zero fun ω h => ha ⟨ω, congrArg Prod.fst h⟩]
  set e : Set.range E := ⟨E point, point, rfl⟩
  have hYOnFiber : ∀ ω, Z ω = Z point → Y ω = φ e ω :=
    fun ω h => congrArg (φ · ω) (Subtype.ext (hE ω point h) : (⟨E ω, ω, rfl⟩ : Set.range E) = e)
  have hleft : (prob fun ω => pair2 Z Z' ω = (Z point, z)) =
      prob fun ω => Z ω = Z point ∧ Z' ω = z ∧ E ω = E point := Locality.prob_congr fun ω =>
    ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h, hE ω point (congrArg Prod.fst h)⟩,
      fun h => Prod.ext h.1 h.2.1⟩
  have hright : (prob fun ω => pair2 Z Y ω = (Z point, z)) =
      (prob fun ω => Z ω = Z point) * prob fun ω => φ e ω = z := by
    rw [← Locality.prob_and_of_disjoint (A := fun ω => Z ω = Z point)
      (fun ω ω' h => congrArg (· = Z point) (hI h)) (fun ω ω' h => congrArg (· = z) (hPhiCompat _ h)) hIJ]
    exact Locality.prob_congr fun ω => ⟨fun h => ⟨congrArg Prod.fst h,
      (hYOnFiber ω (congrArg Prod.fst h)).symm.trans (congrArg Prod.snd h)⟩,
        fun h => Prod.ext h.1 ((hYOnFiber ω h.1).trans h.2)⟩
  have hFiberProbEq : (prob fun ω => Z ω = Z point) = prob fun ω => Z ω = Z point ∧ E ω = E point :=
    Locality.prob_congr fun ω => ⟨fun h => ⟨h, hE ω point h⟩, And.left⟩
  rw [hleft, hright, hFiberProbEq]
  refine mul_right_cancel₀ (?_ : 0 < prob fun ω => E ω = E point).ne' ?_
  · exact Locality.prob_pos_of_mem (Loc.comp hEPrime (· = E point)) rfl
  rw [hPairLaw, ← hφ e z, mul_assoc]

namespace Locality

theorem is_move {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (h : B.Is Z) (g : RenamingGroup) : (B.move g).Is (rename2 g Z) :=
  (ker_rename g Z).trans (congrArg _ h)

theorem depends_on_block_move {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (h : B.refinesBlock Z) (g : RenamingGroup) : (B.move g).refinesBlock (rename2 g Z) :=
  ((ConfigPartition.move_le_move_iff g.1).2 h).trans_eq (ker_rename g Z).symm

theorem depends_off_block_move {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (h : B.isLocalOffBlock Z) (g : RenamingGroup) :
    (B.move g).isLocalOffBlock (rename2 g Z) :=
  ⟨Loc.rename2 h.1 g, ((ConfigPartition.move_le_move_iff g.1).2 h.2).trans_eq (ker_rename g Z).symm⟩

theorem move_inv_eq_copySupport (B : SignedDigitExpansion) : B.move B.g⁻¹ = SignedDigitExpansion.copySupport B.I :=
  congrArg (fun g => (⟨g, B.I⟩ : SignedDigitExpansion)) (inv_mul_cancel B.g)

theorem depends_off_of_disjoint {I J : Finset CoordSlot} (hd : Disjoint I J) {Z : SampleDomain → Γ}
    (h : DependsOn Z (J : Set CoordSlot)) :
    (SignedDigitExpansion.copySupport I).isLocalOffBlock Z :=
  ⟨⟨J, h⟩, fun {_ _} h' => Setoid.ker_def.2 (h fun n hn =>
    ker_restrict_subtype_iff.1 h' n (Finset.disjoint_right.1 hd hn))⟩

theorem agreeOff_eq_inf_of_disjoint {I J : Finset CoordSlot} (hd : Disjoint I J) : agreeOff I = agreeOn J ⊓ agreeOff (I ∪ J) := by
  ext ω ω'
  unfold agreeOff agreeOn
  rw [Setoid.inf_iff_and, ker_restrict_subtype_iff, ker_restrict_subtype_iff, ker_restrict_subtype_iff]
  refine ⟨fun h => ⟨fun n hn => h n (Finset.disjoint_right.1 hd hn),
    fun n hn => h n fun hI => hn (Finset.mem_union_left J hI)⟩, fun ⟨hIndexJ, hIJ'⟩ n hn => ?_⟩
  exact if hnLeJ : n ∈ J then hIndexJ n hnLeJ else hIJ' n (Finset.notMem_union.2 ⟨hn, hnLeJ⟩)

private theorem nonempty_codomain_of_point_map {Γ : Type} (Z : SampleDomain → Γ) : Nonempty Γ :=
  ⟨Z fun n => ⟨0, lt_of_lt_of_le two_pos (SizedIndex.two_le n)⟩⟩

private theorem move_agree_off_of_renaming {g : Equiv.Perm SampleDomain} {K : Finset CoordSlot} (hg : Renaming g K) :
    ConfigPartition.move g (agreeOff K) = agreeOff K := by
  have e ω : agreeOff K ω (g.symm ω) := by simpa using hg.1 (g.symm ω)
  exact Setoid.ext fun ω ω' => ⟨fun h => ((e ω).trans h).trans ((agreeOff K).symm' (e ω')),
    fun h => ((agreeOff K).symm' (e ω)).trans (h.trans (e ω'))⟩

private theorem copy_support_is_of_rename_inv {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (h : B.Is Z) : (SignedDigitExpansion.copySupport B.I).Is
    (rename2 B.g⁻¹ Z) := by
  simpa [move_inv_eq_copySupport] using is_move h B.g⁻¹

theorem exists_move_disjoint_copies [Fintype Γ] {I J : Finset CoordSlot} (hd : Disjoint I J) {X Y : SampleDomain → Γ}
    (hX : (SignedDigitExpansion.copySupport I).Is X) (hY : (SignedDigitExpansion.copySupport J).Is Y) (hNondegX : Uniform2 X) (hNondegY : Uniform2 Y) :
    ∃ g : RenamingGroup, rename2 g Y = X ∧ (agreeOff J).move g.1 = agreeOff I := by
  obtain ⟨dX, hYDependsOn⟩ := And.intro (dependsOn_of_copySupport_is hX) (dependsOn_of_copySupport_is hY)
  obtain ⟨g, hg, e⟩ := conj (pair_dependsOn_support hYDependsOn dX)
    ((pair_dependsOn_support dX hYDependsOn).mono (Finset.coe_subset.2 (Finset.union_comm I J).le))
    (same_law_pair_of_indep (indep_of_disjoint_supports hYDependsOn dX hd.symm) (indep_of_disjoint_supports dX hYDependsOn hd)
      (same_law_of_nondegenerate hNondegY hNondegX) (same_law_of_nondegenerate hNondegX hNondegY))
  have hRenameXEqY : rename2 g X = Y := funext fun ω => congrArg Prod.snd (congrFun e ω)
  refine ⟨g, funext fun ω => congrArg Prod.fst (congrFun e ω), ?_⟩
  rw [agreeOff_eq_inf_of_disjoint hd.symm, show ∀ A B : ConfigPartition CoordSlot, ConfigPartition.move (↑g) (A ⊓ B) =
    ConfigPartition.move ↑g A ⊓ ConfigPartition.move ↑g B from fun _ _ => Setoid.ext fun _ _ => Iff.rfl,
    ← copySupport_is_iff_ker_eq_agreeOn.1 hX, ← ker_rename, hRenameXEqY, copySupport_is_iff_ker_eq_agreeOn.1 hY, move_agree_off_of_renaming hg, Finset.union_comm J I,
    ← agreeOff_eq_inf_of_disjoint hd]

theorem exists_move_matching_blocks [Fintype Γ] {B B' : SignedDigitExpansion} {X Y : SampleDomain → Γ} (hX : B.Is X)
    (hY : B'.Is Y) (hNondegX : Uniform2 X)
    (hNondegY : Uniform2 Y) : ∃ g : RenamingGroup, rename2 g Y = X ∧ (B'.move g).offBlockPartition = B.offBlockPartition := by
  have := Locality.nonempty_codomain_of_point_map X
  obtain ⟨E, K, hK, hEUniform, hE⟩ := exists_disjoint_uniform_copy Γ (B.I ∪ B'.I)
  obtain ⟨g₁, e₁, c₁⟩ := exists_move_disjoint_copies (Finset.disjoint_union_left.1 hK).2.symm
    hE (copy_support_is_of_rename_inv hY) hEUniform (Uniform2.rename2 hNondegY B'.g⁻¹)
  obtain ⟨g₂, e₂, c₂⟩ := exists_move_disjoint_copies (Finset.disjoint_union_left.1 hK).1
    (copy_support_is_of_rename_inv hX) hE (Uniform2.rename2 hNondegX B.g⁻¹) hEUniform
  refine ⟨B.g * g₂ * g₁ * B'.g⁻¹, ?_, ?_⟩
  · simp only [rename_mul, e₁, e₂, rename_rename_inv]
  · change ConfigPartition.move (↑(B.g * g₂ * g₁ * B'.g⁻¹ * B'.g)) (agreeOff B'.I) = ConfigPartition.move (↑B.g) (agreeOff B.I)
    rw [inv_mul_cancel_right, ← c₂, ← c₁]; rfl

theorem agreeOn_union (I J : Finset CoordSlot) : agreeOn (I ∪ J) = agreeOn I ⊓ agreeOn J := by
  ext ω ω'
  unfold agreeOn
  simp only [Setoid.inf_iff_and, Setoid.ker_def, funext_iff, Subtype.forall, Finset.mem_union,
    or_imp, forall_and]

end Locality

theorem Indep.exists_representative_of_blocks {Z : SampleDomain → Γ} {Z' : SampleDomain → Δ}
    (h : Indep Z Z') : ∃ B : SignedDigitExpansion, B.refinesBlock Z ∧ B.isLocalOffBlock Z' := by
  obtain ⟨hDataZ, hZ', -⟩ := id h
  obtain ⟨g₁, I₁, -, h₁⟩ := Locality.exists_rename_depends_on_disjoint hDataZ ∅
  obtain ⟨g₂, I₂, hI, h₂⟩ := Locality.exists_rename_depends_on_disjoint hZ' I₁
  have hi := indep_of_disjoint_supports h₁ h₂ hI
  obtain ⟨g, e₁, e₂⟩ := Locality.conj_pair (Loc.pair2 hi.1 hi.2.1) (Loc.pair2 hDataZ hZ')
    (Locality.same_law_pair_of_indep hi h (Locality.same_law_of_action hDataZ g₁)
      (Locality.same_law_of_action hZ' g₂))
  have hRenamedZDependsOn : (SignedDigitExpansion.copySupport I₁).refinesBlock (PrimeCoordinates.rename2 g₁ Z) := fun _ _ hω => h₁ fun i hi =>
      congrFun hω ⟨i, hi⟩
  exact ⟨SignedDigitExpansion.move g (SignedDigitExpansion.copySupport I₁), e₁ ▸ Locality.depends_on_block_move hRenamedZDependsOn g,
    e₂ ▸ Locality.depends_off_block_move (Locality.depends_off_of_disjoint hI h₂) g⟩

theorem Uniform2.exists_representative_of_blocks [Fintype Γ] {E : SampleDomain → Γ} {Z : SampleDomain → Δ} (hE : Uniform2 E) (h : Indep E Z) :
    ∃ B : SignedDigitExpansion, B.Is E ∧ B.isLocalOffBlock Z := by
  obtain ⟨hLocal, ⟨I, hI⟩, -⟩ := id h
  have := Locality.nonempty_codomain_of_point_map E
  obtain ⟨E₀, J, hIJ, hCopyUniform, hIndexJ⟩ := exists_disjoint_uniform_copy Γ I
  have hCopyDependsOnJ := Locality.dependsOn_of_copySupport_is hIndexJ
  obtain ⟨g, e₁, e₂⟩ := Locality.conj_pair (Loc.pair2 ⟨J, hCopyDependsOnJ⟩ ⟨I, hI⟩) (Loc.pair2 hLocal ⟨I, hI⟩)
    (Locality.same_law_pair_of_indep (indep_of_disjoint_supports hCopyDependsOnJ hI hIJ.symm) h
      (Locality.same_law_of_nondegenerate hCopyUniform hE) fun _ => rfl)
  exact ⟨SignedDigitExpansion.move g (SignedDigitExpansion.copySupport J), e₁ ▸ Locality.is_move hIndexJ g,
    e₂ ▸ Locality.depends_off_block_move (Locality.depends_off_of_disjoint hIJ.symm hI) g⟩

theorem SignedDigitExpansion.exists_splitting_of_ker_le_range [Fintype Γ] [Fintype Δ] {B : SignedDigitExpansion} {E : SampleDomain → Γ} {E' : SampleDomain → Δ}
    (h : B.Is (pair2 E E'))
    (hu : Uniform2 (pair2 E E')) : ∃ B₁ B₂, B.Split2 B₁ B₂ ∧ B₁.Is E ∧ B₂.Is E' := by
  obtain ⟨_, _⟩ : Nonempty Γ ∧ Nonempty Δ :=
      ⟨Locality.nonempty_codomain_of_point_map E, Locality.nonempty_codomain_of_point_map E'⟩
  obtain ⟨E₁, J₁, -, u₁, h₁⟩ := exists_disjoint_uniform_copy Γ ∅
  obtain ⟨E₂, J₂, hIndexJ, hSecondCopyUniform, h₂⟩ := exists_disjoint_uniform_copy Δ J₁
  have h₁₂ : (SignedDigitExpansion.copySupport (J₁ ∪ J₂)).Is (pair2 E₁ E₂) := by
    rw [Locality.copySupport_is_iff_ker_eq_agreeOn, Locality.agreeOn_union,
      ← Locality.copySupport_is_iff_ker_eq_agreeOn.1 h₁, ← Locality.copySupport_is_iff_ker_eq_agreeOn.1 h₂]
    exact Setoid.ext fun _ _ => Prod.ext_iff
  have u₁₂ := nondegenerate_pair_iff.2 ⟨u₁, hSecondCopyUniform, indep_of_disjoint_supports
    (Locality.dependsOn_of_copySupport_is h₁) (Locality.dependsOn_of_copySupport_is h₂) hIndexJ⟩
  obtain ⟨g, e, c⟩ := Locality.exists_move_matching_blocks h h₁₂ hu u₁₂
  have e₁ : rename2 g E₁ = E := funext fun ω => congrArg Prod.fst (congrFun e ω)
  have e₂ : rename2 g E₂ = E' := funext fun ω => congrArg Prod.snd (congrFun e ω)
  exact ⟨_, _, ⟨g * 1, J₁, J₂, hIndexJ, rfl, rfl, rfl, rfl,
    h ▸ e ▸ Locality.is_move h₁₂ g, c.symm⟩,
    e₁ ▸ Locality.is_move h₁ g, e₂ ▸ Locality.is_move h₂ g⟩

theorem SignedDigitExpansion.Is.compare_of_coordinate_dependence {B : SignedDigitExpansion} {Z : SampleDomain → Γ} (h : B.Is Z) : Loc Z := by
  rw [← Locality.rename_rename_inv B.g Z]
  exact Loc.rename2 ⟨B.I, Locality.dependsOn_of_copySupport_is (Locality.copy_support_is_of_rename_inv h)⟩ B.g

private theorem size_digit_index {q : ℕ} (hq : 2 ≤ q) (k : ℕ) : SizedIndex.size (digitIndex q k) = q :=
  show q - 2 + 2 = q by omega

theorem singleton_copySupport_is_coord {q : ℕ} (hq : 2 ≤ q) (l : ℕ) : (SignedDigitExpansion.copySupport {digitIndex q l}).Is (coord2 q l) := by
  refine Locality.copySupport_is_iff_ker_eq_agreeOn.2 (Setoid.ext fun ω ω' => ?_)
  unfold agreeOn
  simp [coord2, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (size_digit_index hq _)), Fin.val_inj]

private theorem copy_support_is_coord_stack {q : ℕ} (hq : 2 ≤ q) {σ : Type} [Fintype σ] (i : σ ↪ ℕ) :
    (SignedDigitExpansion.copySupport (Finset.univ.image fun α => digitIndex q (i α))).Is fun ω α => coord2 q (i α) ω := by
  refine Locality.copySupport_is_iff_ker_eq_agreeOn.2 (Setoid.ext fun ω ω' => ?_)
  unfold agreeOn
  simp [coord2, Setoid.ker_def, funext_iff, ZMod.natCast_eq_natCast_iff',
    Nat.mod_eq_of_lt ((Fin.isLt _).trans_eq (size_digit_index hq _)), Fin.val_inj]

theorem nondegenerate_coord_family {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Uniform2 fun ω α => coord2 q (i α) ω := by
  refine Locality.nondegenerate_of_copySupport_card (copy_support_is_coord_stack hq i) ?_
  simp only [Fintype.card_pi, ZMod.card, Fintype.card_fin]
  rw [Finset.prod_coe_sort _ SizedIndex.size,
    Finset.prod_image (g := fun α => digitIndex q (i α)) fun _ _ _ _ h => i.injective (Prod.mk.inj h).2]
  simp [size_digit_index hq]

theorem SignedDigitExpansion.exists_rename_coords_of_expansion {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {σ : Type} [Fintype σ] [DecidableEq σ] {B : SignedDigitExpansion}
    {E : σ → SampleDomain → ZMod q} (hB : B.Is fun ω α => E α ω) (hE : Uniform2 fun ω α => E α ω) (i : σ ↪ ℕ) :
    ∃ g : RenamingGroup, (∀ α, rename2 g (coord2 q (i α)) = E α) ∧
      (SignedDigitExpansion.mk g (Finset.univ.image fun α => digitIndex q (i α))).offBlockPartition = B.offBlockPartition := by
  obtain ⟨g, hg, hcov⟩ := Locality.exists_move_matching_blocks hB (copy_support_is_coord_stack hq i) hE
      (nondegenerate_coord_family hq i)
  exact ⟨g, fun α => funext fun ω => congrFun (congrFun hg ω) α, by
      simpa [SignedDigitExpansion.move, SignedDigitExpansion.copySupport] using hcov⟩

end AuxiliaryTheory.PrimeCoordinates
