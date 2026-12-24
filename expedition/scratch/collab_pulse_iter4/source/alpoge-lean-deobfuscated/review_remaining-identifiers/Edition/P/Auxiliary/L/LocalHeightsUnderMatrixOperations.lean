/- Reading edition
Shows local heights at a prime vanish on the bottom subobject, add over block sums, and
are invariant under integer matrices with left inverses and permutations, then bounds
reduction defects for sums of grid-bounded filtrations.
-/

module
public import P.Auxiliary.H.HeightFunctionsOnClosedSystems
public import P.Auxiliary.G.GridBoundedFiltrations
public import P.Auxiliary.R.ReindexedSubmoduleSystemMembership
public import P.Analytic.P.PairedImportBundleE

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace

theorem intMatrixCast_mul_eq_one {ι κ : Type} [Fintype κ] [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ}
    (R : Type) [CommRing R] (h : s * t = 1) : intMatrixCast R s * intMatrixCast R t = 1 := by
  exact Matrix.map_mul.symm.trans
    ((congrArg (Matrix.map · (Int.castRingHom R)) h).trans (Matrix.map_one _ (map_zero _) (map_one _)))

theorem intMatrixCast_permMatrix {ι κ : Type} (R : Type) [CommRing R] (e : ι ≃ κ) : intMatrixCast R (equivMatrix ℤ e) = equivMatrix R e := by
  ext k i; by_cases h : e i = k <;> simp [intMatrixCast, equivMatrix, h]

theorem permMatrix_symm_mul {ι κ : Type} [Fintype κ] [DecidableEq ι] (e : ι ≃ κ) : equivMatrix ℤ e.symm * equivMatrix ℤ e = 1 := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (e j) (fun k _ hk => by simp [equivMatrix, Ne.symm hk]) (by simp)]
  by_cases hij : i = j <;> simp [equivMatrix, Matrix.one_apply, hij, eq_comm]

theorem SubmoduleModel.Sub.map_stack_ones_eq_sup {R : Type} [CommRing R] {M : SubmoduleModel.{0} R} {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    (SubmoduleModel.Sub.stack U).map (fun (_ : Unit) (_ : Unit × J) => (1 : R)) = Finset.univ.sup U := by
  classical
  show (SubmoduleModel.Sub.stack U).map (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) = _
  refine le_antisymm (SubmoduleModel.Sub.map_le_iff_le_comap2.2 fun v hVMem => ?_) (Finset.sup_le fun j _ w hw => ?_)
  · show act2 M.W _ v ∈ (Finset.univ.sup U).1
    rw [show act2 M.W (Matrix.of fun (_ : Unit) (_ : Unit × J) => (1 : R)) v = ∑ j, fun _ => v ((), j) by
      funext ⟨⟩; simp [arithmeticAction_apply, Fintype.sum_prod_type, Finset.sum_apply], SubmoduleModel.Sub.val_finset_sup]
    exact Submodule.sum_mem _ fun j _ =>
      Finset.le_sup (f := fun j => (U j).1) (Finset.mem_univ j) (SubmoduleModel.Sub.mem_pi2.1 hVMem j)
  · refine SubmoduleModel.Sub.mem_map2.2 ⟨fun p => if p.2 = j then w p.1 else 0, SubmoduleModel.Sub.mem_pi2.2 fun k => ?_, ?_⟩
    · obtain rfl | hk := eq_or_ne k j; exacts [by simpa using hw, by simp only [hk, ite_false]; exact zero_mem _]
    · funext ⟨⟩; simp [arithmeticAction_apply, Fintype.sum_prod_type]

namespace ArithmeticModel
variable {A : ArithmeticModel} {ι κ : Type} [Fintype ι] [Fintype κ] (ℓ : Nat.Primes)

theorem kernel_eq_bot_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι) :
    infKer t S = ⊥ := by
  refine eq_bot_iff.2 fun x hx => (Submodule.mem_bot ℚ).2 ?_
  simpa [← arithmeticAction_mul_apply, intMatrixCast_mul_eq_one ℚ h, arithmeticAction_one_apply] using
    congrArg (act2 A.M.W (intMatrixCast ℚ s)) ((Submodule.mem_bot ℚ).1 hx.2)

theorem localHeight_bot (n : A.X ℓ) : A.localHeight ℓ (⊥ : A.M.Sub ι) n = 0 := by
  rw [ArithmeticModel.localHeight, lift_bot]; exact (A.pl ℓ).T.heightAt_bot n.pt.2

theorem localHeight_top_of_volume_zero {n : A.X ℓ} (hn : (A.pl ℓ).volume3 n = 0) : A.localHeight ℓ (⊤ : A.M.Sub ι) n = 0 := by
  rw [localHeight, lift_top2, (A.pl ℓ).T.heightAt_origin_pow n.pt.2, show (A.pl ℓ).T.toMeasuredLattice.volume3 n.pt.1 = 0 from hn, mul_zero]

theorem localHeight_directSum (S : A.M.Sub ι) (S' : A.M.Sub κ) (n : A.X ℓ) :
    A.localHeight ℓ (blockSum2 S S') n = A.localHeight ℓ S n + A.localHeight ℓ S' n := by
  rw [localHeight, localHeight, localHeight, blockSum2, A.blockSum3]; exact Closed2.heightAt_blockSum (A.pure2 ℓ S).1 (A.pure2 ℓ S').1 n.pt.2

theorem localHeight_map_of_left_inverse [DecidableEq ι] {t : Matrix κ ι ℤ} {s : Matrix ι κ ℤ} (h : s * t = 1) (S : A.M.Sub ι)
    (n : A.X ℓ) : A.localHeight ℓ (mapIntMatrix t S) n = A.localHeight ℓ S n := by
  rw [localHeight, localHeight, lift_map_of_left_inverse ℓ h]; exact Closed2.heightAt_map_invertible h (A.pure2 ℓ S).1 n.pt.2

theorem localHeight_reindex (e : ι ≃ κ) (S : A.M.Sub ι) (n : A.X ℓ) : A.localHeight ℓ (perm_matrix e S) n = A.localHeight ℓ S n := by
  classical
  rw [perm_matrix, ← intMatrixCast_permMatrix]; exact localHeight_map_of_left_inverse ℓ (permMatrix_symm_mul e) S n

theorem localHeight_sigmaTensor (U : ι → A.M.Sub Unit) (n : A.X ℓ) : A.localHeight ℓ (LocalModels.productSub U) n = ∑ j, A.localHeight ℓ (U j) n := by
  revert U
  refine Fintype.induction_empty_option
    (P := fun ι _ => ∀ U : ι → A.M.Sub Unit, A.localHeight ℓ (LocalModels.productSub U) n = ∑ j, A.localHeight ℓ (U j) n) ?_ ?_ ?_ ι
  · intro α β _ e ih U
    let : Fintype α := Fintype.ofEquiv β e.symm
    rw [show LocalModels.productSub U = perm_matrix e (LocalModels.productSub (U ∘ e)) by rw [PointFamily.perm_matrix_sigmaTensor]; congr 1; funext b; simp, localHeight_reindex, ih]
    exact e.sum_comp (fun b => A.localHeight ℓ (U b) n)
  · intro U; rw [show U = fun _ => ⊥ from funext (·.elim), PointFamily.sigmaTensor_bot, localHeight_bot]; simp
  · intro α _ ih U
    rw [show LocalModels.productSub U = perm_matrix (Equiv.optionEquivSumPUnit α).symm (LocalModels.productSub (Sum.elim (U ∘ some) fun _ => U none))
      by rw [PointFamily.perm_matrix_sigmaTensor]; congr 1; funext o; cases o <;> rfl, localHeight_reindex, PointFamily.sigmaTensor_sum_elim, localHeight_directSum, ih,
      PointFamily.constPow_unit_eq, Fintype.sum_option, add_comm]
    rfl

theorem b_eq_integral_localHeight {y : A.M.F} (hy : (range y.step).Finite) {n : A.X ℓ} (hn : (A.pl ℓ).volume3 n = 0) :
    (A.pl ℓ).b y n = ∫ a, A.localHeight ℓ (y.step a) n := by
  rw [(A.pl ℓ).busemann_eq_integral y hy n hn]; simp only [ArithmeticModel.localHeight, A.embeddingEq]

theorem localTau_add_eq_rel_lift_sup [DecidableEq ι] (S S' : A.M.Sub ι) :
    A.localMapDefect ℓ (Matrix.fromCols (1 : Matrix ι ι ℤ) 1) (blockSum2 S S') =
      (A.pl ℓ).T.rel (A.placeImage ℓ (S ⊔ S')) (A.placeImage ℓ S ⊔ A.placeImage ℓ S') := by
  simp [localMapDefect, intMatrixCast, Matrix.fromCols_map, Matrix.map_one, SubmoduleModel.Sub.map_blockSum_fromCols, A.blockSum3]

theorem localHeight_sup_inf_lower (d : DegreeTheory A) {S S' : A.M.Sub ι} (hS : A.Generated S) (hS' : A.Generated S') (n : A.X ℓ) :
    A.localHeight ℓ S n + A.localHeight ℓ S' n - A.localJoinDefect ℓ S S' ≤ A.localHeight ℓ (S ⊔ S') n + A.localHeight ℓ (S ⊓ S') n := by
  classical
  simpa only [ArithmeticModel.localHeight, localJoinDefect, lift_inf2] using (A.pl ℓ).T.heightAt_submodular (A.pure2 ℓ S).1 (A.pure2 ℓ S').1
    (A.pure2 ℓ (S ⊔ S')).1 (sup_le ((A.placeImage ℓ).monotone le_sup_left) ((A.placeImage ℓ).monotone le_sup_right))
    (by rw [← localTau_add_eq_rel_lift_sup]; exact extendedLocalDefect_ne_top ℓ (d.summable _ _ (generated_direct_sum hS hS'))) n.pt.2

theorem rel_red_sup_le_rel_lift_sup (P : Nat.Primes) {J : Type} (s : Finset J) (S : J → A.M.Sub Unit) :
    (A.res P).M.rel (A.red P (s.sup S)) (s.sup fun j => A.red P (S j)) ≤
      (A.pl P).T.rel (A.placeImage P (s.sup S)) (s.sup fun j => A.placeImage P (S j)) := by
  have c : ∀ (K : Type) [CommRing K], intMatrixCast K (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) =
      fun _ _ => 1 := fun K _ => by ext; simp [intMatrixCast]
  have key := (A.red_shift_bounds P (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) (SubmoduleModel.Sub.stack fun j : s => S j)).2
  rw [c, c, red_stack, lift_stack, show (Matrix.of fun (_ : Unit) (_ : Unit × s) => (1 : ℤ)) = fun _ _ => 1 from rfl,
    SubmoduleModel.Sub.map_stack_ones_eq_sup, SubmoduleModel.Sub.map_stack_ones_eq_sup, SubmoduleModel.Sub.map_stack_ones_eq_sup, Finset.univ_eq_attach, Finset.sup_attach] at key
  convert key using 2 <;> exact le_antisymm
    (Finset.sup_le fun j hj => Finset.le_sup_of_le (Finset.mem_attach s ⟨j, hj⟩) le_rfl)
    (Finset.sup_le fun j _ => Finset.le_sup_of_le j.2 le_rfl)

theorem gridBounded_reduceFiltration (P : Nat.Primes) {y : A.M.F} {δ R : ℝ} (hy : GridBounded y δ R) : GridBounded (A.restrictValue P y) δ R :=
  ⟨fun a => by simp only [step_reduce, hy.1 a], by rw [step_reduce, hy.2.1, red_top],
    fun a ha => by rw [step_reduce, hy.2.2 a ha, red_bot]⟩

end ArithmeticModel

namespace DegreeTheory
open ArithmeticModel
variable {A : ArithmeticModel} (d : DegreeTheory A) {y z : A.M.F} {δ R : ℝ}
include d

theorem rel_reduce_box_step_le (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (P : Nat.Primes) (i : ℤ) :
    ValuedLattice.rel ((A.restrictValue P (y ⊞₂ z)).step (i * δ)) ((A.restrictValue P y ⊞₂ A.restrictValue P z).step (i * δ)) ≤
      ((A.pl P).T.rel (A.placeImage P ((y ⊞₂ z).step (i * δ)))
        ((Finset.Icc (-(⌊R / δ⌋₊ : ℤ)) ⌊R / δ⌋₊).sup fun j =>
          A.placeImage P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))).toReal := by
  have hfin := d.grid_convolution_rel_ne_top hδ compatibility_of_successive_data hFixedPair hy hz P i
  simp only [GridBounded.box_step_eq_iSup_int hδ (gridBounded_reduceFiltration P hy) (gridBounded_reduceFiltration P hz) i, step_reduce]
  refine (ValuedLattice.rel_anti_right _ (Finset.sup_mono_fun
    (f := fun j : ℤ => A.red P (y.step (j * δ) ⊓ z.step ((i - j : ℤ) * δ)))
    fun j _ => (A.red P).monotone.map_inf_le _ _)).trans ?_
  rw [GridBounded.box_step_eq_iSup_int hδ hy hz i] at hfin ⊢; rw [← FiniteRankModel.rel_toReal]
  exact ENNReal.toReal_mono hfin (rel_red_sup_le_rel_lift_sup P _ _)

theorem integral_abs_reduce_box_le (hδ : 0 < δ) (compatibility_of_successive_data : A.isFiniteBasic y) (hFixedPair : A.isFiniteBasic z) (hy : GridBounded y δ R) (hz : GridBounded z δ R)
    (P : Nat.Primes) :
    ∫ p, |p.1 - p.2| ∂Filtration2.jointMeasure (A.restrictValue P (y ⊞₂ z)) (A.restrictValue P y ⊞₂ A.restrictValue P z) ≤ 2 * A.mapVector P y z := by
  have hX := gridBounded_reduceFiltration P (GridBounded.box hδ (GridBounded.floor_radius hδ hy) (GridBounded.floor_radius hδ hz))
  have hY := GridBounded.box hδ (gridBounded_reduceFiltration P (GridBounded.floor_radius hδ hy)) (gridBounded_reduceFiltration P (GridBounded.floor_radius hδ hz))
  have hI := integral_eq_sum_ceil_grid (r := 2 * ⌊R / δ⌋₊)
    (f := fun a => ValuedLattice.rel ((A.restrictValue P (y ⊞₂ z)).step a) ((A.restrictValue P y ⊞₂ A.restrictValue P z).step a)) hδ
    (fun a => by simp only [← hX.1 a, ← hY.1 a])
    (fun a ha => by
      have h : a ≤ -(⌊R / δ⌋₊ * δ + ⌊R / δ⌋₊ * δ) := by push_cast at ha; linarith
      simp [top_unique (hX.2.1.symm.trans_le (Filtration2.anti _ h)), top_unique (hY.2.1.symm.trans_le (Filtration2.anti _ h)),
        ValuedLattice.rel])
    (fun a ha => by simp [hX.2.2 a (by push_cast at ha; linarith), ValuedLattice.rel])
  simp only [Nat.cast_mul, Nat.cast_ofNat] at hI
  rw [Filtration2.integral_abs_sub_of_degree_eq (by simp only [degree_reduce, Filtration2.degree_box]), hI, map_vector_eq_grid_sum P hδ hy hz]
  gcongr with i; exact rel_reduce_box_step_le d hδ compatibility_of_successive_data hFixedPair hy hz P i

end DegreeTheory
end AuxiliaryTheory
