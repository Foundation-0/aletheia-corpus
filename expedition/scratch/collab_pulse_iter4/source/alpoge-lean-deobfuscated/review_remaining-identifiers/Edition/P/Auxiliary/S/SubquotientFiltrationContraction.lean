/- Reading edition
Introduces contractive join-preserving maps between dimension theories, builds subquotient
theories with canonical order maps, and shows the induced subquotient filtrations are
distance-nonincreasing, homogeneous, and approximately additive for small quotients.
-/

module
public import P.Auxiliary.S.SupportFiltrationTransformationsPart2
import P.Auxiliary.G.GradedLiftIntervalOrderIso
import P.Auxiliary.C.CoordinateMatricesAndSubmoduleMapsPart2
import P.Auxiliary.F.FiltrationDistanceComparison

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M N : FiniteRankModel.{0} K}

structure ContractiveSupHom (M N : FiniteRankModel.{0} K) where
  app : ∀ (ι : Type) [Fintype ι], M.Sub ι →o N.Sub ι
  app_sup : ∀ {ι} [Fintype ι] (A B : M.Sub ι), app ι (A ⊔ B) = app ι A ⊔ app ι B
  mapComm : ∀ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (A : M.Sub ι), app κ (A.map t) = (app ι A).map t
  distBound2 : ∀ {ι} [Fintype ι] {A B : M.Sub ι}, B ≤ A → FiniteRankModel.size2 (app ι A) - FiniteRankModel.size2 (app ι B) ≤ FiniteRankModel.size2 A - FiniteRankModel.size2 B
  app_bot : ∀ ι [Fintype ι], app ι ⊥ = ⊥
theorem ContractiveSupHom.app_comap_le (π : ContractiveSupHom M N) {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι K) (B : M.Sub κ) :
    π.app ι (B.comap2 t) ≤ (π.app κ B).comap2 t :=
  SubmoduleModel.Sub.map_le_iff_le_comap2.1 ((π.mapComm t _).symm.trans_le ((π.app κ).mono (SubmoduleModel.Sub.map_comap_le2 t B)))
private theorem ContractiveSupHom.app_iSup (π : ContractiveSupHom M N) {ι J : Type} [Fintype ι] [Fintype J] (A : J → M.Sub ι) :
    π.app ι (⨆ j, A j) = ⨆ j, π.app ι (A j) := by
  classical
  rw [← Finset.sup_univ_eq_iSup, ← Finset.sup_univ_eq_iSup]
  refine Finset.induction_on Finset.univ (by rw [Finset.sup_empty, Finset.sup_empty, π.app_bot]) ?_
  intro j s _ ih
  rw [Finset.sup_insert, Finset.sup_insert, π.app_sup, ih]
private theorem ContractiveSupHom.app_product_le (π : ContractiveSupHom M N) {J : Type} [Fintype J] {A : J → M.Sub Unit} {A' : J → N.Sub Unit}
    (h : ∀ j, π.app Unit (A j) ≤ A' j) : π.app J (productSub A) ≤ productSub A' := by
  unfold productSub
  exact le_iInf fun j => ((π.app J).mono (iInf_le _ j)).trans
    ((π.app_comap_le _ _).trans (SubmoduleModel.Sub.comap_mono2 _ (h j)))
private theorem ContractiveSupHom.app_data_component_le (π : ContractiveSupHom M N) {k : ℕ} {D : Data2 M k} {D' : Data2 N k} (hg : D'.g = D.g)
    (hR : D'.R = D.R) (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) (e e' : ℕ) :
    π.app _ (D.shiftPreimageFamily e e') ≤ D'.shiftPreimageFamily e e' := by
  have hl : D'.productPolynomial_mul = D.productPolynomial_mul := by simp only [Data2.productPolynomial_mul, hg, hR]
  have hTotalRadiusEq : D'.degree2 = D.degree2 := by simp only [Data2.degree2, hR]
  unfold Data2.shiftPreimageFamily
  rw [hl, hTotalRadiusEq]
  refine (π.app_comap_le _ _).trans (SubmoduleModel.Sub.comap_mono2 _ ?_)
  unfold Data2.shiftSpan
  rw [π.app_iSup]
  refine iSup_mono fun i => ?_
  rw [π.mapComm]
  refine SubmoduleModel.Sub.map_mono2 _ ?_
  unfold Data2.sectionSubmodule
  refine le_iInf fun v => ((π.app _).mono (iInf_le _ v)).trans ?_
  rw [π.mapComm, hg, hR]
  exact SubmoduleModel.Sub.map_mono2 _ (π.app_product_le fun j => hz v _)
private theorem exists_data_with_R [Infinite K] {k : ℕ} (D : Data2 M k) {R : Fin k → ℕ} (hR : ∀ v, D.R v ≤ R v) :
    ∃ D' : Data2 M k, D'.g = D.g ∧ D'.z = D.z ∧ D'.R = R ∧ ∀ p, D'.supportFiltration.eval2 p = D.supportFiltration.eval2 p := by
  have hi : ∀ v, IsIntegerStep (D.z v) (R v) := fun v => ⟨(D.int v).1,
    top_unique ((D.int v).2.1.ge.trans ((D.z v).anti (by simp [hR v]))),
    eq_bot_iff.2 (((D.z v).anti (by simp [hR v])).trans (D.int v).2.2.le)⟩
  refine ⟨⟨D.g, D.det, D.pairwise_first_rows_independent, D.z, R, hi⟩, rfl, rfl, rfl, fun p => ?_⟩
  have e := support_genericFiber_reindex_translate D ⟨D.g, D.det, D.pairwise_first_rows_independent, D.z, R, hi⟩ (Function.Embedding.refl _) 0
    (fun v => ⟨1, (one_smul _ _).symm⟩) (fun v => Filtration2.ext (funext fun a => by simp))
    (fun w hw => (hw ⟨w, rfl⟩).elim) p 1 one_ne_zero
  rw [one_smul] at e
  rw [e]
  exact Filtration2.ext (funext fun a => by simp)
theorem ContractiveSupHom.app_eval_step_le [Infinite K] (π : ContractiveSupHom M N) {k : ℕ} (D : Data2 M k) (D' : Data2 N k) (hg : D'.g = D.g)
    (hz : ∀ v a, π.app Unit ((D.z v).step a) ≤ (D'.z v).step a) {p : K × K} (hp : p ≠ 0) (a : ℝ) :
    π.app Unit ((D.supportFiltration.eval2 p).step a) ≤ (D'.supportFiltration.eval2 p).step a := by
  obtain ⟨D₁, g₁, z₁, R₁, f₁⟩ := exists_data_with_R D (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_left _ _
  obtain ⟨D₂, g₂, z₂, R₂, f₂⟩ := exists_data_with_R D' (R := fun v => max (D.R v) (D'.R v)) fun v => le_max_right _ _
  have hi : D₂.stepIndex a = D₁.stepIndex a := by simp only [Data2.stepIndex, Data2.degree2, R₁, R₂]
  rw [← f₁, ← f₂, Data2.supportFiltration_eval_step, Data2.supportFiltration_eval_step, Data2.eval_generatedFamily_eq_diagonal _ _ hp, Data2.eval_generatedFamily_eq_diagonal _ _ hp, hi,
    π.mapComm]
  exact SubmoduleModel.Sub.map_mono2 _ (π.app_data_component_le (by rw [g₁, g₂, hg]) (R₂.trans R₁.symm)
    (by simp only [z₁, z₂]; exact hz) _ _)

private theorem const_product_eq_pow (ι : Type) [Fintype ι] (A : M.Sub Unit) : (productSub fun _ : ι => A) = A.pow ι :=
  SubmoduleModel.Sub.ext fun x => (mem_sigmaTensor_iff _ x).trans SubmoduleModel.Sub.mem_step_iff_fixed.symm

abbrev exists_lattice_matrix_factorization (A B : M.Sub Unit) (h : B ≤ A) : FiniteRankModel.{0} K := M.toStrictMeasuredSystem.exists_lattice_matrix_factorization A B h (FiniteRankModel.rel_ne_top _ _)
private theorem mem_lift_subquotient {A B : M.Sub Unit} (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι)
    (x : ι × Unit → M.W) : x ∈ SubmoduleModel.quotientLift A B (FiniteRankModel.intervalMap h ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ productSub fun _ => A) ⊔ productSub fun _ => B).1 := by
  rw [const_product_eq_pow, const_product_eq_pow]
  exact (congrArg (x ∈ ·.1) (SubobjectBounds.quotientEmbed_quotientOf_up h S)).to_iff.trans SubobjectBounds.mem_up_iff
theorem exists_subquotient_orderHom (A B : M.Sub Unit) (h : B ≤ A) : ∃ r : ∀ (ι : Type) [Fintype ι], M.Sub ι →o (exists_lattice_matrix_factorization A B h).Sub ι,
    ∀ ι [Fintype ι] (S : M.Sub ι) (x : ι × Unit → M.W), x ∈ SubmoduleModel.quotientLift A B (r ι S).1 ↔
      (fun i => x (i, ())) ∈ ((S ⊓ productSub fun _ => A) ⊔ productSub fun _ => B).1 :=
  ⟨fun ι _ => FiniteRankModel.intervalMap h ι, fun _ _ S x => mem_lift_subquotient h S x⟩
def upper_companion (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : M.Sub ι →o (exists_lattice_matrix_factorization A B h).Sub ι :=
  (exists_subquotient_orderHom A B h).choose ι
theorem upper_companion_eq (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] : upper_companion A B h ι = FiniteRankModel.intervalMap h ι :=
  OrderHom.ext _ _ <| funext fun S => StrictMeasuredSystem.lift_injective2 <| SubmoduleModel.Sub.ext fun x =>
    ((exists_subquotient_orderHom A B h).choose_spec ι S x).trans (mem_lift_subquotient h S x).symm
theorem val_subquotientMap (A B : M.Sub Unit) (h : B ≤ A) {ι : Type} [Fintype ι] (S : M.Sub ι) : FiniteRankModel.size2 (upper_companion A B h ι S) =
    FiniteRankModel.size2 (M := M) (S ⊓ productSub fun _ => A) - FiniteRankModel.size2 (M := M) (S ⊓ productSub fun _ => B) := by
  rw [upper_companion_eq]
  exact (FiniteRankModel.dimension_interval_map h S).trans (by rw [const_product_eq_pow, const_product_eq_pow])
theorem surjective_subquotientMap (A B : M.Sub Unit) (h : B ≤ A) (ι : Type) [Fintype ι] :
    Function.Surjective (upper_companion A B h ι) :=
  upper_companion_eq A B h ι ▸ FiniteRankModel.quotient_surjective h
theorem isFiltration_subquotient_steps (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : IsFiltration fun a => upper_companion A B h Unit (x.step a) := by
  rw [upper_companion_eq]
  exact (FiniteRankModel.intervalFiltration h x).isFiltration_step
def subquotientFiltration (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : (exists_lattice_matrix_factorization A B h).F := (isFiltration_subquotient_steps A B h x).toFiltration3
theorem subquotientFiltration_eq_canonical (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) : subquotientFiltration A B h x = FiniteRankModel.intervalFiltration h x :=
  Filtration2.ext (funext fun a => by rw [subquotientFiltration, IsFiltration.toFiltration_step, upper_companion_eq]; rfl)
theorem degree_subquotientFiltration (A B : M.Sub Unit) (h : B ≤ A) (x : M.F) :
    (subquotientFiltration A B h x).mean2 = pairing2 (Filtration2.indicator2 A) x - pairing2 (Filtration2.indicator2 B) x := by
  have : Fact (B ≤ A) := ⟨h⟩
  rw [subquotientFiltration_eq_canonical]
  exact (congrArg Filtration2.mean2 (SubobjectBounds.intervalFiltration_eq_map x)).trans
    ((Filtration2.degree_map2 _ _ _ _).trans (Filtration2.degree_restrict B A x))
private theorem dist_subquotient_eq_dist_interval (A B : M.Sub Unit) [h : Fact (B ≤ A)] (x y : M.F) :
    dist (subquotientFiltration A B h.out x) (subquotientFiltration A B h.out y) = dist (Filtration2.upper_companion B A x) (Filtration2.upper_companion B A y) := by
  rw [subquotientFiltration_eq_canonical, subquotientFiltration_eq_canonical]
  exact (congrArg₂ dist (SubobjectBounds.intervalFiltration_eq_map x) (SubobjectBounds.intervalFiltration_eq_map y)).trans
    (Filtration2.dist_map_of_preserves_inf _ _ _ (SubobjectBounds.intervalOrderIso h.out).map_inf _ _)
theorem dist_subquotient_le (A B : M.Sub Unit) (h : B ≤ A) (x y : M.F) :
    dist (subquotientFiltration A B h x) (subquotientFiltration A B h y) ≤ dist x y := by
  rw [subquotientFiltration_eq_canonical, subquotientFiltration_eq_canonical]
  exact ((FiniteRankModel.lipschitz_one_quotient h).dist_le_mul x y).trans_eq (by simp)
theorem exists_quotient_contractingHom (B : M.Sub Unit) :
    ∃ π : ContractiveSupHom M (exists_lattice_matrix_factorization ⊤ B le_top), ∀ ι [Fintype ι], π.app ι = upper_companion ⊤ B le_top ι := by
  have top : ∀ {ι : Type} [Fintype ι] (S : M.Sub ι), S ≤ SubmoduleModel.Sub.pow ι ⊤ := fun S => by
    rw [SubmoduleModel.Sub.pow_top]
    exact le_top
  refine ⟨⟨fun ι _ => upper_companion ⊤ B le_top ι, fun S T => ?_, fun t S => ?_, fun {ι} _ _ _ hST => ?_, fun ι _ => ?_⟩,
    fun _ _ => rfl⟩
  · simp only [upper_companion_eq]
    exact FiniteRankModel.quotient_sup_of_le _ (top T)
  · simp only [upper_companion_eq]
    exact FiniteRankModel.quotient_map_of_le _ t (top S)
  · simp only [val_subquotientMap, const_product_eq_pow, SubmoduleModel.Sub.pow_top, inf_top_eq]
    linarith [FiniteRankModel.dim_mono (inf_le_inf_right (SubmoduleModel.Sub.pow ι B) hST)]
  · simp only [upper_companion_eq]
    exact FiniteRankModel.interval_map_bot _ ι
theorem exists_inclusion_contractingHom (A : M.Sub Unit) : ∃ π : ContractiveSupHom (exists_lattice_matrix_factorization A ⊥ bot_le) M,
    ∀ ι [Fintype ι] (S : M.Sub ι), π.app ι (upper_companion A ⊥ bot_le ι S) = S ⊓ productSub fun _ => A := by
  have dimension_eq_lift_sub_lower : ∀ {ι : Type} [Fintype ι] (T : (exists_lattice_matrix_factorization A ⊥ bot_le).Sub ι),
      FiniteRankModel.size2 (SubobjectBounds.four_point_height_bound (h := bot_le) T) = FiniteRankModel.size2 T := fun T => by
    conv_rhs => rw [← SubobjectBounds.intervalMap_gradedLift T]
    refine Eq.symm ((FiniteRankModel.dimension_interval_map _ _).trans ?_)
    rw [SubmoduleModel.Sub.pow_bot, inf_bot_eq, FiniteRankModel.dim_bot, sub_zero, inf_eq_left.2 (SubobjectBounds.interval_lift_le_upper_pow T)]
  refine ⟨⟨fun ι _ => ⟨SubobjectBounds.four_point_height_bound (h := bot_le), fun _ _ => SubobjectBounds.graded_lift_le_iff.2⟩,
    fun S T => SubobjectBounds.above_sup S T, fun t S => ?_, fun _ => ?_, fun ι _ => ?_⟩, fun ι _ S => ?_⟩
  · exact (SubobjectBounds.interval_lift_map t S).trans (by rw [SubmoduleModel.Sub.pow_bot, sup_bot_eq]; rfl)
  · exact (congrArg₂ (· - ·) (dimension_eq_lift_sub_lower _) (dimension_eq_lift_sub_lower _)).le
  · have e := SubobjectBounds.interval_lift_interval_map (h := (bot_le : (⊥ : M.Sub Unit) ≤ A)) (⊥ : M.Sub ι)
    rwa [FiniteRankModel.interval_map_bot, bot_inf_eq, SubmoduleModel.Sub.pow_bot, sup_bot_eq] at e
  · rw [upper_companion_eq]
    exact (SubobjectBounds.interval_lift_interval_map _).trans (by rw [SubmoduleModel.Sub.pow_bot, sup_bot_eq, const_product_eq_pow])
theorem dist_le_dist_small_quotient_add (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteRankModel.size2 O ≤ δ →
    dist x y ≤ dist (subquotientFiltration ⊤ O le_top x) (subquotientFiltration ⊤ O le_top y) + ε := by
  obtain ⟨δ, hδ, h⟩ := FiltrationDistanceComparison.dist_le_projected_dist_add x y hε
  refine ⟨δ, hδ, fun O hO => ?_⟩
  have : Fact (O ≤ ⊤) := ⟨le_top⟩
  rw [dist_subquotient_eq_dist_interval]
  exact h O ((FiniteRankModel.val_eq_dim O).trans_le hO)
theorem subquotientFiltration_smul (A B : M.Sub Unit) (h : B ≤ A) (c : ℝ≥0) (x : M.F) : subquotientFiltration A B h (c • x) = c • subquotientFiltration A B h x :=
  Filtration2.ext <| funext fun a => by
    simp only [subquotientFiltration, IsFiltration.toFiltration_step, Filtration2.smul_eq_actOn, Filtration2.transformed_filtration_eq]
    split_ifs
    · simp only [Filtration2.step_const]
      split_ifs <;> simp only [upper_companion_eq] <;>
        first | exact FiniteRankModel.interval_map_top h Unit | exact FiniteRankModel.interval_map_bot h Unit
    · rfl
theorem small_quotient_sum_dist_le (x y : M.F) {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : M.Sub Unit, FiniteRankModel.size2 O ≤ δ →
    dist (subquotientFiltration ⊤ O le_top (x ⊞₂ y)) (subquotientFiltration ⊤ O le_top x ⊞₂ subquotientFiltration ⊤ O le_top y) ≤ ε := by
  have hd : 0 < 2 * dist x y + 1 := by positivity
  obtain ⟨δ, hδ, h⟩ := dist_le_dist_small_quotient_add x y (div_pos (pow_pos hε 2) hd)
  refine ⟨δ, hδ, fun O hO => (pow_le_pow_iff_left₀ dist_nonneg hε.le two_ne_zero).1 ?_⟩
  have hb := FiltrationDistanceComparison.dist_sq_map_box_le_dist_sq_loss (dist_subquotient_le ⊤ O le_top) (subquotientFiltration_smul ⊤ O le_top) x y
  have h1 := h O hO
  have h2 := dist_subquotient_le ⊤ O le_top x y
  have h4 := div_mul_cancel₀ (ε ^ 2) hd.ne'
  nlinarith [mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.2 h1 : _ ≤ ε ^ 2 / _)
    (add_nonneg dist_nonneg dist_nonneg : 0 ≤ dist x y + dist (subquotientFiltration ⊤ O le_top x) (subquotientFiltration ⊤ O le_top y)),
    div_pos (pow_pos hε 2) hd]

def uniformlyApproximableAlong {I : Type} (𝒰 : Ultrafilter I) {M : I → FiniteRankModel.{0} K} (x : ∀ i, (M i).F) : Prop :=
  ∀ ε > 0, ∃ A, ∀ᶠ i in (𝒰 : Filter I), dist (x i) ((x i).truncate2 A) ≤ ε
def isUltraproductFiltration {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteRankModel.{0} K} {N : FiniteRankModel.{0} K} (U : FiniteRankModel.UltraLimit 𝒰 M N)
    (x : ∀ i, (M i).F) (y : N.F) : Prop :=
  ∀ A : ℝ → (SubmoduleModel.stack fun i => (M i).toSubmoduleModel).Sub Unit,
    (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
    ∀ a, y.step a = ⨅ b ∈ Set.Iio a, U.hom.app Unit (A b)
end LocalModels
end AuxiliaryTheory
