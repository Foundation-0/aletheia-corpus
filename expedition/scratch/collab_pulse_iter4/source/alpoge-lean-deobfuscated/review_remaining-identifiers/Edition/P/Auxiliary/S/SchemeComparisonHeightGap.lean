/- Reading edition
Defines the symmetric height gap for paired schemes and proves symmetry, invariance under
moves and disjoint additions, Gaussian hinge formulas, distance as twice its integral, and
additivity over disjoint copies.
-/

module

public import P.Auxiliary.F.FullLimitConstructionConditionsPart2
public import P.Auxiliary.G.GaussianHingeIntegralLemmas
import P.Auxiliary.Q.QuadrantLimitsAndGaussianDifferences

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace AuxiliaryTheory.Valuation3
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false

section AdmissiblePathPair
variable {N : Type} [SizedIndex N] {Q : PartitionPath N → Prop} {f : Functional N} {x x' : PartitionPath N}

theorem isStandard_pair (hx : Q x) (hx' : Q x') (ϑ : ℝ) : (PathScheme.pairOfPaths x x' ϑ).IsStandard Q :=
  ⟨fun b => by cases b; exacts [hx, hx'], fun _ => ⟨true, fun _ => rfl⟩⟩
theorem pair_swap_neg_shift (h : IsAdmissibleFunctional Q f) (hx : Q x) (hx' : Q x') (ϑ : ℝ) :
    f (PathScheme.pairOfPaths x x' ϑ) = ϑ + f (PathScheme.pairOfPaths x' x (-ϑ)) := by
  have r := h.raise (PathScheme.pairOfPaths x' x (-ϑ)) ϑ (isStandard_pair hx' hx _)
  rw [Fintype.card_unit, Nat.cast_one, one_mul] at r
  rw [add_comm, ← r]
  have v := isStandard_pair hx' hx (-ϑ)
  have v' := isStandard_pair hx hx' ϑ
  refine le_antisymm (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) ⟨v.1, v.2⟩ v'
    (mul_one 1) (mul_one 1) ?_ ?_) (h.mono _ _ 1 1 (.of fun i j => if i = !j then 1 else 0) v'
      ⟨v.1, v.2⟩ (mul_one 1) (mul_one 1) ?_ ?_)
  all_goals first
    | ext _ j; rw [Matrix.one_mul, Matrix.mul_apply]; cases j <;> simp [PathScheme.pairOfPaths, PathScheme.withShifts]
    | intro i j; cases i <;> cases j <;> simp [PathScheme.pairOfPaths, PathScheme.withShifts]
variable (f x x') in
def symmetricPathExcess (ϑ : ℝ) : ℝ := (f (PathScheme.pairOfPaths x x' ϑ) - ϑ) + (f (PathScheme.pairOfPaths x' x ϑ) - ϑ)

private theorem pair_map_eq (φ : PartitionPath N → PartitionPath N) (ϑ : ℝ) :
    (PathScheme.pairOfPaths x x' ϑ).mapPaths φ = PathScheme.pairOfPaths (φ x) (φ x') ϑ := by
  unfold PathScheme.mapPaths PathScheme.pairOfPaths
  congr 1
  funext b
  cases b <;> rfl

theorem tailDiff_comm : symmetricPathExcess f x x' = symmetricPathExcess f x' x :=
  funext fun _ => add_comm _ _
theorem tailDiff_move (h : IsAdmissibleFunctional Q f) (hx : Q x) (hx' : Q x') {g : Equiv.Perm (Config N)}
    (hg : IsLocalRenaming g) : symmetricPathExcess f (x.move g) (x'.move g) = symmetricPathExcess f x x' := by
  funext ϑ
  simp only [symmetricPathExcess, ← h.move _ g (isStandard_pair hx hx' ϑ) hg, ← h.move _ g (isStandard_pair hx' hx ϑ) hg,
    pair_map_eq]
theorem tail_diff_add (h : IsAdmissibleFunctional Q f) (hx : Q x) (hx' : Q x') {I I' : Finset N} (hI : x.AdaptedTo I)
    (hI' : x'.AdaptedTo I) {w : PartitionPath N} (hw : Q w) (hw' : w.AdaptedTo I') (hd : Disjoint I I') :
    symmetricPathExcess f (x.add w) (x'.add w) = symmetricPathExcess f x x' := by
  funext ϑ
  simp only [symmetricPathExcess, ← h.context _ I I' w (isStandard_pair hx hx' ϑ)
      (fun b => by cases b; exacts [hI, hI']) hw hw' hd,
    ← h.context _ I I' w (isStandard_pair hx' hx ϑ) (fun b => by cases b; exacts [hI', hI]) hw hw' hd,
    pair_map_eq]
variable [DecidableEq N]

theorem pairing_eq_of_comparable (R : Realization Q f) (h : IsAdmissibleFunctional Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') (ϑ : ℝ) :
    ImportedChain.shiftOverlap n n' ϑ = f (PathScheme.pairOfPaths x x' ϑ) - ϑ := by
  have p : R.T.scale2 (-ϑ) (R.U x') = (ShiftValuedLattice.shift ϑ n'.pt).1 := by
    rw [← hn', R.T.tensorPowEqShift, neg_neg]
    try rfl
  rw [← R.rel_U_level hx hx' h, ← hn, p, MeasuredLattice.rel_eq_ofReal,
    ENNReal.toReal_ofReal (ValuedLattice.rel_nonneg _ _)]
  rfl
theorem tailDiff_eq_add_shiftOverlap (R : Realization Q f) (h : IsAdmissibleFunctional Q f) (hx : Q x) (hx' : Q x') {n n' : R.T.X}
    (hn : n.pt.1 = R.U x) (hn' : n'.pt.1 = R.U x') :
    symmetricPathExcess f x x' = fun ϑ => ImportedChain.shiftOverlap n n' ϑ + ImportedChain.shiftOverlap n' n ϑ := by
  funext ϑ
  simp only [symmetricPathExcess, pairing_eq_of_comparable R h hx hx' hn hn', pairing_eq_of_comparable R h hx' hx hn' hn]
end AdmissiblePathPair

section AuxiliaryProperties
variable {L : Type*} [Lattice L] [ShiftValuedLattice L] (F G : ImportedChain L)
theorem shiftOverlap_nonneg (r : ℝ) : 0 ≤ ImportedChain.shiftOverlap F G r := ValuedLattice.rel_nonneg _ _
theorem shiftOverlap_antitone : Antitone (ImportedChain.shiftOverlap F G) :=
  fun _ _ hr => ValuedLattice.rel_anti_right _ (G.monotone_shift_pt hr)
theorem dist_sq_eq_integral_shiftOverlap2 :
    dist F G ^ 2 = 2 * ∫ r in Ioi (0 : ℝ), (ImportedChain.shiftOverlap F G r + ImportedChain.shiftOverlap G F r) := by
  rw [ImportedChain.dist_eq_sqrt_shiftOverlap, Real.sq_sqrt (mul_nonneg zero_le_two (setIntegral_nonneg measurableSet_Ioi
    fun r _ => add_nonneg (shiftOverlap_nonneg F G r) (shiftOverlap_nonneg G F r)))]
end AuxiliaryProperties

section Cube
variable {q : ℕ} {I : Finset CoordSlot} {x : Bool → PartitionPath CoordSlot}

variable (x) in
def ResidueVector (A : Finset (Fin q)) (s : Fin q → Bool) : PartitionPath CoordSlot :=
  PartitionPath.sum2 A fun i => (x (s i)).copyFiltration i

variable (I) in
def flattenFinEquiv (A : Finset (Fin q)) : Finset CoordSlot := A.biUnion fun i => I.image (CoordSlot.copyIndex i)

private theorem disjoint_copyIndex_images {i j : Fin q} (h : i ≠ j) :
    Disjoint (I.image (CoordSlot.copyIndex i)) (I.image (CoordSlot.copyIndex j)) := by
  simp only [Finset.disjoint_left, Finset.mem_image]
  rintro _ ⟨a, -, rfl⟩ ⟨b, -, e⟩
  exact h (Fin.ext (CoordSlot.copyIndex_inj e).1.symm)
theorem disjoint_copyIndex_image_copyUnion {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) :
    Disjoint (I.image (CoordSlot.copyIndex i)) (flattenFinEquiv I A) :=
  (Finset.disjoint_biUnion_right _ _ _).2 fun j hj => disjoint_copyIndex_images (j := j) fun e => h (e ▸ hj)
theorem copySum_insert (A : Finset (Fin q)) (i : Fin q) (s : Fin q → Bool) :
    ResidueVector x (insert i A) s = ((x (s i)).copyFiltration i).add (ResidueVector x A s) :=
  PartitionPath.sum_insert2 A i _
theorem copySum_update_of_notMem {A : Finset (Fin q)} {i : Fin q} (h : i ∉ A) (s : Fin q → Bool) (b : Bool) :
    ResidueVector x A (Function.update s i b) = ResidueVector x A s := by
  unfold ResidueVector PartitionPath.sum2
  funext t
  have e : ∀ j ∈ A, (x (Function.update s i b j)).copyFiltration j t = (x (s j)).copyFiltration j t :=
    fun j hj => by rw [Function.update_of_ne (a := j) (a' := i) fun e => h (e ▸ hj)]
  split_ifs
  exacts [Finset.sup_congr rfl e, Finset.inf_congr rfl e]
variable (hx : ∀ b, (x b).AdaptedTo I)
include hx

theorem copySum_adapted (A : Finset (Fin q)) (s : Fin q → Bool) : (ResidueVector x A s).AdaptedTo (flattenFinEquiv I A) :=
  PartitionPath.supported_sum_of_pairwise_disjoint A _ _ (fun i _ => (hx _).copyFiltration i) fun _ _ _ _ => disjoint_copyIndex_images
variable {f : Functional CoordSlot} (h : IsAdmissibleFunctional PartitionPath.IsFinitelyAdapted f)
include h

theorem tailDiff_copyFiltration (c : ℕ) (b : Bool) :
    symmetricPathExcess f ((x b).copyFiltration c) ((x !b).copyFiltration c) = symmetricPathExcess f (x true) (x false) := by
  obtain ⟨g, -, -, hg⟩ := exists_renaming_realizing_copy c I
  rw [hg _ (hx b), hg _ (hx !b), tailDiff_move h ⟨_, hx b⟩ ⟨_, hx !b⟩ g.2]
  cases b
  exacts [tailDiff_comm, rfl]
theorem tailDiff_copySum_flip (s : Fin q → Bool) (i : Fin q) :
    symmetricPathExcess f (ResidueVector x Finset.univ s) (ResidueVector x Finset.univ (Function.update s i !s i)) =
      symmetricPathExcess f (x true) (x false) := by
  have hi := Finset.notMem_erase i Finset.univ
  rw [← Finset.insert_erase (Finset.mem_univ i), copySum_insert, copySum_insert, Function.update_self,
    copySum_update_of_notMem hi, tail_diff_add h ⟨_, (hx _).copyFiltration i⟩ ⟨_, (hx _).copyFiltration i⟩ ((hx _).copyFiltration i)
      ((hx _).copyFiltration i) ⟨_, copySum_adapted hx _ s⟩ (copySum_adapted hx _ s) (disjoint_copyIndex_image_copyUnion hi)]
  exact tailDiff_copyFiltration hx h i (s i)
end Cube

section Zero
variable (Z : Full2) {x x' : PartitionPath CoordSlot}

theorem J_pair_eq_add_gaussianHinge (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) (ϑ : ℝ) :
    Z.J (PathScheme.pairOfPaths x x' ϑ) = ϑ + gaussianHinge (dist (Z.F x) (Z.F x')) ϑ := by
  obtain ⟨p, q, r, hc⟩ := Z.normal x x' hx hx'
  have law : Filtration2.jointMeasure (Z.F x) (Z.F x') = gaussianPair p q r :=
    Filtration2.measure_ext_Ici_prod_Ici fun a b => by rw [Filtration2.jointMeasure_Ici_prod_Ici, gaussianPair_quadrant, ← hc a b]; rfl
  have hd : dist (Z.F x) (Z.F x') ^ 2 = (p - q) ^ 2 + r ^ 2 := by
    rw [Filtration2.dist_sq_eq_integral_shiftOverlap, law, integral_sq_sub_gaussianPair]
  rw [Z.rep.tower_value_eq_hinge chainClosure_reachable Z.model hx hx' ϑ, law, integral_hinge_gaussianPair hd]
theorem tailDiff_J_eq_two_mul_gaussianHinge (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) :
    symmetricPathExcess Z.J x x' = fun ϑ => 2 * gaussianHinge (dist (Z.F x) (Z.F x')) ϑ := by
  funext ϑ
  rw [symmetricPathExcess, J_pair_eq_add_gaussianHinge Z hx hx', J_pair_eq_add_gaussianHinge Z hx' hx, dist_comm]
  ring
theorem dist_add_sq_of_disjoint {I I' : Finset CoordSlot} {y y' : PartitionPath CoordSlot} (hx : x.AdaptedTo I) (hx' : x'.AdaptedTo I)
    (hy : y.AdaptedTo I') (hy' : y'.AdaptedTo I') (hd : Disjoint I I') :
    dist (Z.F (x.add y)) (Z.F (x'.add y')) ^ 2 =
      dist (Z.F x) (Z.F x') ^ 2 + dist (Z.F y) (Z.F y') ^ 2 := by
  rw [Z.add I I' x y hx hy hd, Z.add I I' x' y' hx' hy' hd]
  exact FiniteRankModel.Indep.dist_sum_sq_eq_add (Z.prod.linear_independent_of_cover hd) (SubmoduleModel.closed_generated _) (SubmoduleModel.closed_generated _) Z.rep.mass
    (fun a => .gen ⟨x, a, ⟨I, hx⟩, hx, rfl⟩) (fun a => .gen ⟨y, a, ⟨I', hy⟩, hy, rfl⟩)
    (fun a => .gen ⟨x', a, ⟨I, hx'⟩, hx', rfl⟩) (fun a => .gen ⟨y', a, ⟨I', hy'⟩, hy', rfl⟩)
    ((Z.rep.state_comparison_of_same_subset chainClosure_reachable Z.model ⟨I, hx⟩).1.trans
      (Z.rep.state_comparison_of_same_subset chainClosure_reachable Z.model ⟨I, hx'⟩).1.symm)
theorem integrable_tailDiff_J_and_dist_sq (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) : IntegrableOn (symmetricPathExcess Z.J x x') (Ioi 0) ∧
    dist (Z.F x) (Z.F x') ^ 2 = 2 * ∫ ϑ in Ioi 0, symmetricPathExcess Z.J x x' ϑ :=
  Z.rep.dist_sq_eq_norm_sq_sub_inner chainClosure_reachable Z.model hx hx'
theorem dist_sq_copySum_complement {q : ℕ} {I : Finset CoordSlot} {x : Bool → PartitionPath CoordSlot} (hx : ∀ b, (x b).AdaptedTo I)
    (A : Finset (Fin q)) (s : Fin q → Bool) :
    dist (Z.F (ResidueVector x A s)) (Z.F (ResidueVector x A fun i => !s i)) ^ 2 =
      A.card * dist (Z.F (x true)) (Z.F (x false)) ^ 2 := by
  induction A using Finset.induction_on with
  | empty => simp [ResidueVector, PartitionPath.sum_empty2]
  | insert i A hi ih =>
    simp only [copySum_insert]
    rw [dist_add_sq_of_disjoint Z ((hx (s i)).copyFiltration i) ((hx !s i).copyFiltration i) (copySum_adapted hx A s)
      (copySum_adapted hx A _) (disjoint_copyIndex_image_copyUnion hi), ih,
      (integrable_tailDiff_J_and_dist_sq Z ⟨_, (hx (s i)).copyFiltration i⟩ ⟨_, (hx !s i).copyFiltration i⟩).2,
      tailDiff_copyFiltration hx Z.model.functional_axioms i (s i), ← (integrable_tailDiff_J_and_dist_sq Z ⟨_, hx true⟩ ⟨_, hx false⟩).2,
      Finset.card_insert_of_notMem hi]
    push_cast
    ring
end Zero

section Prime
variable (Z : Full2) {ℓ : ℕ} (hℓ : ℓ.Prime) {x x' : PartitionPath CoordSlot}
include hℓ

theorem log_mul_J_sub_delta_le_of_entropy {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s : PathScheme CoordSlot ρ κ}
    (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) {C : ℝ} (hC : ∀ sh w, IsTransport s.v sh w → transportEntropy s.v w ≤ C) :
    Real.log ℓ * (Z.J s - Z.Δ ℓ s) ≤ C := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨sh, w, -, hw, le⟩ := Z.model.primeDefects.star s hs {ℓ}
    (by simpa using hℓ) ε hε
  rw [Finset.sum_singleton] at le
  linarith [hC sh w hw]
theorem tailDiff_J_sub_two_le_delta (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) (ϑ : ℝ) :
    symmetricPathExcess Z.J x x' ϑ - 2 ≤ symmetricPathExcess (Z.Δ ℓ) x x' ϑ := by
  have c := fun (y y' : PartitionPath CoordSlot) (hy : y.IsFinitelyAdapted) (hy' : y'.IsFinitelyAdapted) =>
    log_mul_J_sub_delta_le_of_entropy Z hℓ (isStandard_pair hy hy' ϑ) (C := Real.log 2) fun sh w hw => by
      have row := hw.row ()
      simp only [Fintype.sum_bool] at row
      have hBinEntropyLeLogTwo := Real.binEntropy_le_log_two (p := w () true)
      rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← row, add_sub_cancel_left] at hBinEntropyLeLogTwo
      simpa [transportEntropy, PathScheme.pairOfPaths, Fintype.sum_bool, Finset.univ_unique] using hBinEntropyLeLogTwo
  have two : Real.log 2 ≤ Real.log ℓ := Real.log_le_log two_pos (by exact_mod_cast hℓ.two_le)
  have hLogEllPos : 0 < Real.log ℓ := (Real.log_pos one_lt_two).trans_le two
  have := c x x' hx hx'
  have := c x' x hx' hx
  simp only [symmetricPathExcess]
  nlinarith
variable (R : Realization PartitionPath.IsFinitelyAdapted (Z.Δ ℓ))
include R

theorem exists_delta_tailDiff_realization : ∃ n : {x : PartitionPath CoordSlot // x.IsFinitelyAdapted} → R.T.X, ∀ x x',
    IntegrableOn (symmetricPathExcess (Z.Δ ℓ) x.1 x'.1) (Ioi 0) ∧ Antitone (symmetricPathExcess (Z.Δ ℓ) x.1 x'.1) ∧
      (∀ ϑ, 0 ≤ symmetricPathExcess (Z.Δ ℓ) x.1 x'.1 ϑ) ∧
        dist (n x) (n x') ^ 2 = 2 * ∫ ϑ in Ioi 0, symmetricPathExcess (Z.Δ ℓ) x.1 x'.1 ϑ := by
  choose pt hCoeffBound15 using fun y : {x : PartitionPath CoordSlot // x.IsFinitelyAdapted} =>
    R.exists_point_of_nested_bound chainClosure_reachable Z.model (Z.model.nestedBound_at_prime hℓ) y.2
  refine ⟨pt, fun y y' => ?_⟩
  rw [tailDiff_eq_add_shiftOverlap R (Z.model.primeDefects.prime_functional_axioms ℓ hℓ) y.2 y'.2 (hCoeffBound15 y).1 (hCoeffBound15 y').1]
  exact ⟨(ImportedChain.integrableOn_pair _ _).add (ImportedChain.integrableOn_pair _ _),
    (shiftOverlap_antitone _ _).add (shiftOverlap_antitone _ _), fun _ => add_nonneg (shiftOverlap_nonneg _ _ _)
      (shiftOverlap_nonneg _ _ _), dist_sq_eq_integral_shiftOverlap2 _ _⟩
theorem integral_tailDiff_J_le_delta {I : Finset CoordSlot} {x : Bool → PartitionPath CoordSlot} (hx : ∀ b, (x b).AdaptedTo I) :
    ∫ ϑ in Ioi 0, symmetricPathExcess Z.J (x true) (x false) ϑ ≤
      ∫ ϑ in Ioi 0, symmetricPathExcess (Z.Δ ℓ) (x true) (x false) ϑ := by
  obtain ⟨periodPoints2, hWeightedSumBound3⟩ := exists_delta_tailDiff_realization Z hℓ R
  have plus : ∀ b, (x b).IsFinitelyAdapted := fun b => ⟨I, hx b⟩
  have cont : Continuous (symmetricPathExcess Z.J (x true) (x false)) := by
    rw [tailDiff_J_eq_two_mul_gaussianHinge Z (plus true) (plus false)]
    exact continuous_const.mul (continuous_gaussianHinge _)
  refine integral_Ioi_le_of_scaled_bounds (integrable_tailDiff_J_and_dist_sq Z (plus true) (plus false)).1 fun n hn ξ hξ => ?_
  have hNCastPos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have pc : ∀ s : Fin (n ^ 2) → Bool, (ResidueVector x Finset.univ s).IsFinitelyAdapted :=
    fun s => ⟨_, copySum_adapted hx _ s⟩
  have diag : ∀ s : Fin (n ^ 2) → Bool,
      2 * ((n : ℝ) ^ 2 * (∫ t in (0 : ℝ)..ξ, symmetricPathExcess Z.J (x true) (x false) t) - 2 * n * ξ) ≤
        dist (periodPoints2 ⟨_, pc s⟩) (periodPoints2 ⟨_, pc fun i => !s i⟩) ^ 2 := fun s => by
    obtain ⟨int, -, nn, hsq⟩ := hWeightedSumBound3 ⟨_, pc s⟩ ⟨_, pc fun i => !s i⟩
    have hComplementDistEq : dist (Z.F (ResidueVector x Finset.univ s)) (Z.F (ResidueVector x Finset.univ fun i => !s i)) =
        n * dist (Z.F (x true)) (Z.F (x false)) :=
      (sq_eq_sq₀ dist_nonneg (mul_nonneg hNCastPos.le dist_nonneg)).1 (by
        rw [dist_sq_copySum_complement Z hx, Finset.card_univ, Fintype.card_fin]; push_cast; ring)
    have low := scaled_integral_sub_le_integral_Ioi cont int nn hNCastPos hξ fun t => by
      have g := tailDiff_J_sub_two_le_delta Z hℓ (pc s) (pc fun i => !s i) (n * t)
      simp only [tailDiff_J_eq_two_mul_gaussianHinge Z (pc _) (pc _), hComplementDistEq, gaussianHinge_scale hNCastPos.le] at g
      simp only [tailDiff_J_eq_two_mul_gaussianHinge Z (plus true) (plus false)]
      linarith
    rw [hsq]
    linarith
  have key := (Finset.sum_le_sum fun s _ => diag s).trans
    ((CompleteCATZeroSpace.cube_diagonal_sum_le_edges _ fun s => periodPoints2 ⟨_, pc s⟩).trans_eq
      (Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by
        rw [(hWeightedSumBound3 ⟨_, pc s⟩ ⟨_, pc _⟩).2.2.2, tailDiff_copySum_flip hx (Z.model.primeDefects.prime_functional_axioms ℓ hℓ)]))
  simp at key
  nlinarith
theorem delta_pair_eq_J_of_nonneg (hx : x.IsFinitelyAdapted) (hx' : x'.IsFinitelyAdapted) {ϑ : ℝ} (hTheta13 : 0 ≤ ϑ) :
    Z.Δ ℓ (PathScheme.pairOfPaths x x' ϑ) = Z.J (PathScheme.pairOfPaths x x' ϑ) := by
  obtain ⟨I, hI⟩ := PartitionPath.exists_common_support (fun b : Bool => if b then x else x')
    fun b => by cases b; exacts [hx', hx]
  obtain ⟨periodPoints2, hWeightedSumBound3⟩ := exists_delta_tailDiff_realization Z hℓ R
  have le (t : ℝ) := And.intro (Z.model.primeDefects.le ℓ hℓ _ (isStandard_pair hx hx' t))
    (Z.model.primeDefects.le ℓ hℓ _ (isStandard_pair hx' hx t))
  have e := eq_of_le_of_integral_ge_on_Ioi (hWeightedSumBound3 ⟨x, hx⟩ ⟨x', hx'⟩).1 (integrable_tailDiff_J_and_dist_sq Z hx hx').1
    (fun t => add_le_add (sub_le_sub_right (le t).1 _) (sub_le_sub_right (le t).2 _))
    (integral_tailDiff_J_le_delta Z hℓ R hI) (hWeightedSumBound3 ⟨x, hx⟩ ⟨x', hx'⟩).2.1 (by
      rw [tailDiff_J_eq_two_mul_gaussianHinge Z hx hx']
      exact continuous_const.mul (continuous_gaussianHinge _)) hTheta13
  have := le ϑ
  simp only [symmetricPathExcess] at e
  linarith [this.1, this.2]
end Prime

end AuxiliaryTheory.Valuation3
