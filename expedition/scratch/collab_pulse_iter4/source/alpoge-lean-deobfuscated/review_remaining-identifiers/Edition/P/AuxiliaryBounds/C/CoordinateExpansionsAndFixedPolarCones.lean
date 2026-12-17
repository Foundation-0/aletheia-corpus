/- Reading edition
Studies coordinate expansions along an injective index embedding, proving nondegeneracy
and independence, that the fibre-stable set is a cone, and that signed coordinate sums are
additive, scalar-compatible and supported on initial coordinates.
-/

module

public import P.AuxiliaryBounds.P.PairShearSymmetryOnCoordinates

public import P.PrimeCoordinates.R.RepresentsWithOppositeAlgebra

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (Is offBlockPartition move neg2 on_top top)
export _root_.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion (decomposition_eq move_top_neg coord3)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SignedDigitExpansion
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
export _root_.AuxiliaryTheory.PrimeCoordinates.Locality (restrict_dependsOn dependsOn_rename)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Locality
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
export _root_.AuxiliaryTheory.PrimeCoordinates.Invariant2 (smul)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Invariant2
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
export _root_.AuxiliaryTheory.PrimeCoordinates.Indep (rename2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Indep
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsBoxCone
export _root_.AuxiliaryTheory.PrimeCoordinates.IsBoxCone (coneSum)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.IsBoxCone
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
export _root_.AuxiliaryTheory.PrimeCoordinates (RepresentsWithOpposite finsetBoxSum_congr supported_on_closed_subcone singleton_copySupport_is_coord cellSplit_of_disjointGenerated ker_rename)
export _root_.AuxiliaryTheory.PrimeCoordinates (indexElement_disjoint_union smul_nnreal_comm partitionElement_disjoint_union nondegenerate_family_iff)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.RepresentsWithOpposite
export _root_.AuxiliaryTheory.PrimeCoordinates.RepresentsWithOpposite (box coneSum level2 smul)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.RepresentsWithOpposite
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SupportedOn
export _root_.AuxiliaryTheory.PrimeCoordinates.SupportedOn (mono)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.SupportedOn
namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
export _root_.AuxiliaryTheory.PrimeCoordinates.Uniform2 (rename2)
end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.Uniform2
namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open Filter

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
open _root_.AuxiliaryTheory _root_.AuxiliaryTheory.PrimeCoordinates

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {ι : ℕ ↪ ℕ} {g : LinearGroup p j} {d : ℕ}
  {β β' : ℕ →₀ ℝ}

theorem two_le_of_prime (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (by omega) p)

abbrev survivorForm (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : SampleDomain → ZMod (p ^ (j + 1)) := tripleForm _ ι (basisImage g l)

private theorem survivorForm_eq_rename_coord (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) :
    survivorForm ι g l = rename2 (rho2 _ ι g) (coord2 _ (ι l)) :=
  (rename_rho_coord (two_le_of_prime p j) ι g l).symm

private theorem coord_eq_iff_digitIndex_eq (m : ℕ) (ω ω' : SampleDomain) :
    coord2 (p ^ (j + 1)) m ω = coord2 _ m ω' ↔ ω (digitIndex (p ^ (j + 1)) m) = ω' (digitIndex _ m) := by
  have lt : ∀ ω : SampleDomain, (ω (digitIndex (p ^ (j + 1)) m) : ℕ) < p ^ (j + 1) :=
    fun ω => (ω _).2.trans_eq (Nat.sub_add_cancel (two_le_of_prime p j))
  rw [coord2, coord2, ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (lt ω), Nat.mod_eq_of_lt (lt ω'),
    Fin.val_inj]

private theorem dependsOn_coord_family_digitIndex_image (q : ℕ) (ι : ℕ ↪ ℕ) (s : Finset ℕ) :
    DependsOn (fun ω (l : s) => coord2 q (ι l) ω) ↑(s.image fun l => digitIndex q (ι l)) := by
  intro x y h; funext l
  exact congrArg (fun n : ℕ => (n : ZMod q))
    (congrArg _ (h _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ l.2))))

theorem nondegenerate_survivorForm_family (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {σ : Type} [Fintype σ] [DecidableEq σ] (i : σ ↪ ℕ) :
    Uniform2 fun ω α => survivorForm ι g (i α) ω := by
  have : NeZero (p ^ (j + 1)) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have h := Uniform2.rename2 (nondegenerate_coord_family (two_le_of_prime p j) (i.trans ι)) (rho2 _ ι g)
  convert h using 1; funext ω α; exact congrFun (survivorForm_eq_rename_coord ι g (i α)) ω

theorem nondegenerate_survivorForm_finset (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (s : Finset ℕ) : Uniform2 fun ω (l : s) => survivorForm ι g l ω :=
  nondegenerate_survivorForm_family ι g (Function.Embedding.subtype _)

theorem nondegenerate_survivorForm (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : Uniform2 (survivorForm ι g l) :=
  (nondegenerate_family_iff.1 (nondegenerate_survivorForm_family ι g (Function.Embedding.punit l))).1 ()

theorem coordinateExpansion_is_survivorForm (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (l : ℕ) : (coordinateExpansion ι g l).Is (survivorForm ι g l) := by
  have h := singleton_copySupport_is_coord (two_le_of_prime p j) (ι l)
  unfold SignedDigitExpansion.Is at h ⊢; rw [survivorForm_eq_rename_coord, ker_rename, h]; rfl

theorem rename_rho_survivorForm (g' : LinearGroup p j) (l : ℕ) : rename2 (rho2 _ ι g') (survivorForm ι g l) = survivorForm ι (g' * g) l :=
  rho_apply_linear_form ι (two_le_of_prime p j) g' _

theorem indep_survivorForm_of_disjoint (ι : ℕ ↪ ℕ) (g : LinearGroup p j) {s t : Finset ℕ} (h : Disjoint s t) :
    Indep (fun ω (l : s) => survivorForm ι g l ω) fun ω (l : t) => survivorForm ι g l ω := by
  have key := Indep.rename2 (indep_of_disjoint_supports (dependsOn_coord_family_digitIndex_image (p ^ (j + 1)) ι s)
    (dependsOn_coord_family_digitIndex_image (p ^ (j + 1)) ι t)
    ((Finset.disjoint_image fun _ _ e => ι.injective (digitIndex_injective_iff.1 e)).2 h))
    (rho2 _ ι g)
  convert key using 1 <;> funext ω l <;> exact congrFun (survivorForm_eq_rename_coord ι g l) ω

theorem rho_smul_eq_self_of_supportedOn {I : Finset CoordSlot} {z : W.M.F} (h : SupportedOn I z)
    (hI : ∀ l, digitIndex (p ^ (j + 1)) (ι l) ∉ I) (g : LinearGroup p j) : rho2 _ ι g • z = z := by
  obtain ⟨n, hn⟩ := (finitaryLinearGroup.eventually_supportedOn g).exists
  refine h _ _ (rho_renaming_of_supportedOn ι (two_le_of_prime p j) hn) (Finset.disjoint_left.2 fun a ha hb => ?_)
  obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hb; exact hI l ha

theorem supported_on_initial_coords_of_on (hg : finitaryLinearGroup.Support2 g d) {l : ℕ} (hl : l < d) {z : W.M.F} (h : (coordinateExpansion ι g l).On2 z) :
    SupportedOn (initialCoordSet (p ^ (j + 1)) ι d) z := by
  have h1 := SupportedOn.mono (I := {digitIndex (p ^ (j + 1)) (ι l)}) (y := (rho2 _ ι g)⁻¹ • z) h
    (Finset.singleton_subset_iff.2 (mem_initial_coord_set_iff.2 ⟨l, hl, rfl⟩))
  simpa [smul_inv_smul] using SupportedOn.renaming h1 (rho_renaming_of_supportedOn ι (two_le_of_prime p j) hg)

def IsFiberStable (W : ResidueClosureModel p) (ι : ℕ ↪ ℕ) (g : LinearGroup p j) : Set W.M.F :=
  {z | ∀ l, MetricCone.Orthogonal2 ((coordinateExpansion ι g l).top W) ((coordinateExpansion ι g l).neg2 W) z}

theorem tangentRealization_fiberStable : IsBoxCone (IsFiberStable W ι g) := by
  have o l := SignedDigitExpansion.of_equiv2 (W := W) (coordinateExpansion ι g l)
  refine ⟨fun l => by simp [MetricCone.Orthogonal2, MetricCone.gram_zero_left4], fun c z hz l => ?_,
    fun x hx y hy l => ?_⟩
  · exact (o l).compatible_iff_params_ok.1 ((o l).compatible_smul ((o l).compatible_iff_params_ok.2 (hz l)) c)
  · exact (o l).compatible_iff_params_ok.1
      ((o l).compatible_box ((o l).compatible_iff_params_ok.2 (hx l)) ((o l).compatible_iff_params_ok.2 (hy l)))

private theorem smul_indexElement_of_renaming3 {a : RenamingGroup} {I : Finset CoordSlot} (h : Renaming a.1 I) :
    a • indexElement W I = indexElement W I :=
  (SignedDigitExpansion.neg_eq_of_agreeOff_eq (B := ⟨a, I⟩) (B' := SignedDigitExpansion.copySupport I) h.agreeOn_move.2).trans (one_smul _ _)

theorem renaming_fixes_partition_and_index2 {a : RenamingGroup} {I : Finset CoordSlot} (h : Renaming a.1 I) :
    a • partitionValue W (restrictTo I) = partitionValue W (restrictTo I) ∧ a • indexElement W I = indexElement W I := by
  refine ⟨?_, smul_indexElement_of_renaming3 h⟩
  rw [smul_partitionElement a ⟨I, Locality.restrict_dependsOn I⟩]
  refine partitionElement_eq_of_refines (fun _ _ e => (Locality.dependsOn_rename h (Locality.restrict_dependsOn I))
    fun n hn => congrFun e ⟨n, hn⟩) fun ω ω' hω => ?_
  have := h.2 ((↑a : Equiv.Perm SampleDomain).symm ω) ((↑a : Equiv.Perm SampleDomain).symm ω') hω
  simp only [Equiv.apply_symm_apply] at this; exact this

theorem smul_principalCongruenceSubgroup (a : RenamingGroup) (n n' : W.M.F) (b : ℝ) : a • level2 n n' b = level2 (a • n) (a • n') b := by
  unfold level2; rw [smul_box2, smul_nnreal_comm, smul_nnreal_comm]

theorem rho_smul_signedCoordinateSum (g' : LinearGroup p j) : rho2 _ ι g' • weightedBoxSum W ι g β = weightedBoxSum W ι (g' * g) β := by
  unfold weightedBoxSum; rw [smul_finset_box_sum]; refine finsetBoxSum_congr fun l _ => ?_
  have hB : coordinateExpansion ι (g' * g) l = SignedDigitExpansion.move (rho2 (p ^ (j + 1)) ι g') (coordinateExpansion ι g l) := by
    simp [coordinateExpansion, SignedDigitExpansion.move, map_mul]
  rw [hB, (SignedDigitExpansion.move_top_neg _ _).1, (SignedDigitExpansion.move_top_neg _ _).2, smul_principalCongruenceSubgroup]

theorem supportedOn_initialCoordSet_signedSum (hg : finitaryLinearGroup.Support2 g d) (hβ : β.support ⊆ Finset.range d) :
    SupportedOn (initialCoordSet (p ^ (j + 1)) ι d) (weightedBoxSum W ι g β) := by
  have hc := (supported_on_closed_subcone (X := W.M.F) (initialCoordSet (p ^ (j + 1)) ι d)).1
  unfold weightedBoxSum; refine IsBoxCone.coneSum hc fun l hl => ?_
  have hLLtD : l < d := Finset.mem_range.1 (hβ hl)
  obtain ⟨ht, hn⟩ := SignedDigitExpansion.on_top (W := W) (coordinateExpansion ι g l)
  exact hc.box _ (hc.smul _ _ (supported_on_initial_coords_of_on hg hLLtD ht)) _ (hc.smul _ _ (supported_on_initial_coords_of_on hg hLLtD hn))

theorem exists_renaming_evenSum_eq_oddSum (W : ResidueClosureModel p) (j d : ℕ) : ∃ τ : RenamingGroup, ∀ (g : LinearGroup p j) (β : ℕ →₀ ℝ),
    finitaryLinearGroup.Support2 g d → β.support ⊆ Finset.range d → τ • weightedBoxSum W evenEmbedding g β = weightedBoxSum W oddEmbedding g β := by
  obtain ⟨τ, hc, hm⟩ := exists_even_odd_intertwining_renaming (two_le_of_prime p j) d
  refine ⟨τ, fun g β hg hβ => ?_⟩
  unfold weightedBoxSum; rw [smul_finset_box_sum]; refine finsetBoxSum_congr fun l hl => ?_
  obtain ⟨h1, h2⟩ := hm l (Finset.mem_range.1 (hβ hl))
  have hB : SignedDigitExpansion.move τ (coordinateExpansion evenEmbedding g l) = ⟨rho2 _ oddEmbedding g * τ, {digitIndex (p ^ (j + 1)) (evenEmbedding l)}⟩ := by
    simp [coordinateExpansion, SignedDigitExpansion.move, hc g hg]
  have ht : (SignedDigitExpansion.move τ (coordinateExpansion evenEmbedding g l)).top W = (coordinateExpansion oddEmbedding g l).top W := by
    rw [hB]; unfold SignedDigitExpansion.top SignedDigitExpansion.coord3; simp [coordinateExpansion, Subgroup.coe_mul, ConfigPartition.move_mul, h1]
  have hn : (SignedDigitExpansion.move τ (coordinateExpansion evenEmbedding g l)).neg2 W = (coordinateExpansion oddEmbedding g l).neg2 W := by
    refine SignedDigitExpansion.neg_eq_of_agreeOff_eq ?_
    rw [hB]; unfold SignedDigitExpansion.offBlockPartition; simp [coordinateExpansion, Subgroup.coe_mul, ConfigPartition.move_mul, h2]
  rw [smul_principalCongruenceSubgroup, ← (SignedDigitExpansion.move_top_neg _ _).1, ← (SignedDigitExpansion.move_top_neg _ _).2, ht, hn]

variable [W.IsDense]

private theorem orthogonal_restrict_of_supportedOn {I : Finset CoordSlot} {x : W.M.F} (h : SupportedOn I x) :
    MetricCone.Orthogonal2 (partitionValue W (restrictTo I)) (indexElement W I) x :=
  (partition_index_opposite I).compatible_iff_params_ok.1 h.eval_pairing_cancels

private theorem orthogonal_restrict_of_supportedOn_disjoint {I J : Finset CoordSlot} {x : W.M.F} (h : SupportedOn J x) (hd : Disjoint I J) :
    MetricCone.Orthogonal2 (partitionValue W (restrictTo I)) (indexElement W I) x :=
  (partition_index_opposite I).compatible_iff_params_ok.1 fun t => cellSplit_of_disjointGenerated (h.agreeOff hd t)

omit [W.IsDense] in
private theorem orthogonal_smul_of_orthogonal_inv_smul (r : RenamingGroup) {a b z : W.M.F} (hp : MetricCone.Orthogonal2 a b (r⁻¹ • z)) :
    MetricCone.Orthogonal2 (r • a) (r • b) z := by
  unfold MetricCone.Orthogonal2 at hp ⊢; rw [← smul_inv_smul r z, inner_smul_smul2, inner_smul_smul2]; exact hp

theorem mem_fiberStable_of_supportedOn_rho_inv_smul {I : Finset CoordSlot} {z : W.M.F} (h : SupportedOn I ((rho2 _ ι g)⁻¹ • z))
    (hI : ∀ l, digitIndex (p ^ (j + 1)) (ι l) ∉ I ∨ I ⊆ {digitIndex (p ^ (j + 1)) (ι l)}) : z ∈ IsFiberStable W ι g := by
  intro l; rw [SignedDigitExpansion.decomposition_eq]; apply orthogonal_smul_of_orthogonal_inv_smul
  rcases hI l with hn | hsub
  · exact orthogonal_restrict_of_supportedOn_disjoint h (Finset.disjoint_singleton_left.2 hn)
  · exact orthogonal_restrict_of_supportedOn (SupportedOn.mono h hsub)

theorem mem_fiberStable_of_coordinateExpansion_on {m : ℕ} {z : W.M.F} (h : (coordinateExpansion ι g m).On2 z) : z ∈ IsFiberStable W ι g := by
  refine mem_fiberStable_of_supportedOn_rho_inv_smul (I := {digitIndex (p ^ (j + 1)) (ι m)}) h fun l => ?_
  by_cases hl : digitIndex (p ^ (j + 1)) (ι l) = digitIndex (p ^ (j + 1)) (ι m) <;> simp [hl]

theorem mem_fiberStable_of_fixedByStabilizer {m : ℕ} {z : W.M.F} (h : Invariant2 (survivorForm ι g m) z) : z ∈ IsFiberStable W ι g := by
  refine mem_fiberStable_of_coordinateExpansion_on (m := m) ?_
  have h' := Invariant2.smul h (rho2 _ ι g)⁻¹
  rw [survivorForm_eq_rename_coord, ← rename_mul, inv_mul_cancel] at h'
  exact h'.supported_on_of_depends_on (coord_depends_on_of_digit_index_mem (Finset.mem_singleton_self _))

theorem mem_fiberStable_of_supportedOn_avoiding {I : Finset CoordSlot} {z : W.M.F} (h : SupportedOn I z)
    (hI : ∀ l, digitIndex (p ^ (j + 1)) (ι l) ∉ I) (g : LinearGroup p j) : z ∈ IsFiberStable W ι g :=
  mem_fiberStable_of_supportedOn_rho_inv_smul (I := I) (by rwa [inv_smul_eq_iff.2 (rho_smul_eq_self_of_supportedOn h hI g).symm])
    fun l => Or.inl (hI l)

theorem representsWithOpposite_single_coordExpansion (l : ℕ) (b : ℝ) :
    RepresentsWithOpposite (IsFiberStable W ι g) (level2 ((coordinateExpansion ι g l).top W) ((coordinateExpansion ι g l).neg2 W) b)
      fun z => b * pairing2 z ((coordinateExpansion ι g l).top W) := by
  obtain ⟨h1, h2⟩ := SignedDigitExpansion.on_top (W := W) (coordinateExpansion ι g l)
  exact RepresentsWithOpposite.level2 tangentRealization_fiberStable (mem_fiberStable_of_coordinateExpansion_on h1) (mem_fiberStable_of_coordinateExpansion_on h2) (fun z hz => hz l) b

theorem representsWithOpposite_signedCoordinateSum (ι : ℕ ↪ ℕ) (g : LinearGroup p j) (β : ℕ →₀ ℝ) : RepresentsWithOpposite (IsFiberStable W ι g) (weightedBoxSum W ι g β)
    fun z => β.sum fun l b => b * pairing2 z ((coordinateExpansion ι g l).top W) :=
  (RepresentsWithOpposite.coneSum tangentRealization_fiberStable fun l _ => representsWithOpposite_single_coordExpansion l (β l)).congr fun _ _ => rfl

omit [W.IsDense] in
theorem signedCoordinateSum_zero : weightedBoxSum W ι g 0 = 0 := by simp [weightedBoxSum]

theorem signedCoordinateSum_add : weightedBoxSum W ι g (β + β') = weightedBoxSum W ι g β ⊞₂ weightedBoxSum W ι g β' :=
  (representsWithOpposite_signedCoordinateSum ι g _).unique2 (RepresentsWithOpposite.box tangentRealization_fiberStable (representsWithOpposite_signedCoordinateSum ι g β) (representsWithOpposite_signedCoordinateSum ι g β'))
    fun z _ => Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _

theorem signedCoordinateSum_nnreal_smul (c : ℝ≥0) : weightedBoxSum W ι g ((c : ℝ) • β) = c • weightedBoxSum W ι g β := by
  refine (representsWithOpposite_signedCoordinateSum ι g _).unique2 (RepresentsWithOpposite.smul tangentRealization_fiberStable (representsWithOpposite_signedCoordinateSum ι g β) c) fun z _ => ?_
  rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.mul_sum]
  simp only [mul_assoc]

theorem signedCoordinateSum_single (l : ℕ) (b : ℝ) :
    weightedBoxSum W ι g (Finsupp.single l b) = level2 ((coordinateExpansion ι g l).top W) ((coordinateExpansion ι g l).neg2 W) b :=
  (representsWithOpposite_signedCoordinateSum ι g _).unique2 (representsWithOpposite_single_coordExpansion l b) fun z _ => Finsupp.sum_single_index (zero_mul _)

theorem signedCoordinateSum_single_nnreal (l : ℕ) (c : ℝ≥0) :
    weightedBoxSum W ι g (Finsupp.single l c) = c • partitionValue W (survivorForm ι g l) := by
  have h0 : (-(c : ℝ)).toNNReal = 0 := Real.toNNReal_of_nonpos (neg_nonpos.2 c.2)
  rw [signedCoordinateSum_single, (coordinateExpansion_is_survivorForm ι g l).top]; simp [level2, h0, MetricCone.zero_smul2]

theorem signedCoordinateSum_sum_single_eq_rho_smul (s : Finset ℕ) :
    weightedBoxSum W ι g (∑ l ∈ s, Finsupp.single l 1) =
        rho2 _ ι g • partitionValue W (restrictTo (s.image fun l => digitIndex (p ^ (j + 1)) (ι l))) ∧
      weightedBoxSum W ι g (∑ l ∈ s, Finsupp.single l (-1)) =
        rho2 _ ι g • indexElement W (s.image fun l => digitIndex (p ^ (j + 1)) (ι l)) := by
  induction s using Finset.induction_on with
  | empty =>
    have h0 : partitionValue W (restrictTo (∅ : Finset CoordSlot)) = 0 := by
      rw [← partitionElement_const (W := W) ()]
      exact partitionElement_eq_of_refines (fun _ _ _ => Subsingleton.elim _ _) fun _ _ _ => rfl
    have h1 : indexElement W (∅ : Finset CoordSlot) = 0 := by
      have := partition_index_opposite (W := W) (∅ : Finset CoordSlot)
      rwa [Filtration2.IsOpposite, h0, zero_box] at this
    simp [h0, h1, action_zero, signedCoordinateSum_zero]
  | insert a s ha ih =>
    have hd : Disjoint {digitIndex (p ^ (j + 1)) (ι a)} (s.image fun l => digitIndex (p ^ (j + 1)) (ι l)) :=
      Finset.disjoint_singleton_left.2 fun h => by
        obtain ⟨l, hl, e⟩ := Finset.mem_image.1 h; exact ha (ι.injective (digitIndex_injective_iff.1 e) ▸ hl)
    rw [Finset.sum_insert ha, Finset.sum_insert ha, signedCoordinateSum_add, signedCoordinateSum_add, ih.1, ih.2,
      Finset.image_insert, Finset.insert_eq, partitionElement_disjoint_union hd, indexElement_disjoint_union hd, smul_box2, smul_box2,
      signedCoordinateSum_single, signedCoordinateSum_single]
    have hm : (-1 : ℝ).toNNReal = 0 := Real.toNNReal_of_nonpos (by norm_num)
    simp [level2, SignedDigitExpansion.decomposition_eq, SignedDigitExpansion.neg2, coordinateExpansion, hm, MetricCone.zero_smul2]

theorem signedCoordinateSum_range_ones_and_negOnes (hg : finitaryLinearGroup.Support2 g d) :
    weightedBoxSum W ι g (∑ l ∈ Finset.range d, Finsupp.single l 1) = partitionValue W (restrictTo (initialCoordSet (p ^ (j + 1)) ι d)) ∧
    weightedBoxSum W ι g (∑ l ∈ Finset.range d, Finsupp.single l (-1)) = indexElement W (initialCoordSet (p ^ (j + 1)) ι d) := by
  have hr := renaming_fixes_partition_and_index2 (W := W) (rho_renaming_of_supportedOn ι (two_le_of_prime p j) hg)
  exact ⟨(signedCoordinateSum_sum_single_eq_rho_smul _).1.trans hr.1, (signedCoordinateSum_sum_single_eq_rho_smul _).2.trans hr.2⟩

theorem signedCoordinateSum_sum_single_one (s : Finset ℕ) :
    weightedBoxSum W ι g (∑ l ∈ s, Finsupp.single l 1) = partitionValue W fun ω (l : s) => survivorForm ι g l ω := by
  rw [(signedCoordinateSum_sum_single_eq_rho_smul s).1, smul_partitionElement _ ⟨_, Locality.restrict_dependsOn _⟩]
  refine partitionElement_eq_of_refines (fun ω ω' e => funext fun n => ?_) fun ω ω' e => funext fun l => ?_
  · obtain ⟨n, hn⟩ := n; obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hn
    have := congrFun e ⟨l, hl⟩
    simp only [survivorForm_eq_rename_coord, rename2] at this ⊢
    exact (coord_eq_iff_digitIndex_eq _ _ _).1 this
  · have := congrFun e ⟨_, Finset.mem_image_of_mem (fun l => digitIndex (p ^ (j + 1)) (ι l)) l.2⟩
    simp only [survivorForm_eq_rename_coord, rename2] at this ⊢
    exact (coord_eq_iff_digitIndex_eq _ _ _).2 this

end AuxiliaryTheory.AuxiliaryBounds.AuxiliaryTheory.PrimeCoordinates.ShearSymmetry
