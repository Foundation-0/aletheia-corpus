/- Reading edition
Perturbs a projective triple of filtrations by adding scaled centered line indicators in a
doubled space, then iterates with geometrically shrinking scales to build admissible
defect extensions with symmetric convolution laws.
-/

module
public import P.PrimeCoordinates.P.PrimeFieldEmbeddingAndCenteredLines
public import P.PrimeCoordinates.B.BoundedFiberMeasuresUnderConvolution
public import P.Auxiliary.D.DimensionPreservingHomTransfer

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators Measure
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.BinaryValuation
open MetricCone LocalModels SubmoduleModel FiniteRankModel
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K} (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
  [IsAlgClosed K]

def perturbTriple (L : OnePoint K → TriBits M) (c : ℝ≥0) (s : OnePoint K) : TriBits (doubledModel M) :=
  mapFiltration (doublingHom M) dim_doublingHom (L s) ⊞₂ c • shiftOverlap M s

omit [IsAlgClosed K] in
private theorem exists_ne_onePoint (s : OnePoint K) : ∃ s', s ≠ s' := by
  by_cases h : s = OnePoint.infty
  · exact ⟨((0 : K) : OnePoint K), by rw [h]; exact (OnePoint.coe_ne_infty _).symm⟩
  · exact ⟨_, h⟩

section One
variable (hM : M.mass2 = 1) {L : OnePoint K → TriBits M} {c : ℝ≥0} {s s' : OnePoint K}
include hM
omit [IsAlgClosed K]

theorem orthogonal_scaled_lines_map (h : s ≠ s') (c : ℝ≥0) (x : TriBits M) :
    Orthogonal2 (c • shiftOverlap M s) (c • shiftOverlap M s') (mapFiltration (doublingHom M) dim_doublingHom x) :=
  ((opposite_centered_lines hM h).compatible_iff_params_ok.1 (centered_lines_cancel_map hM s s' x)).smul_left2 c

theorem opposite_perturbTriple (h : s ≠ s') (o : Filtration2.IsOpposite (L s) (L s')) : Filtration2.IsOpposite (perturbTriple L c s) (perturbTriple L c s') :=
  (box_opposite_pairs_compatible ((opposite_centered_lines hM h).smul c) (isoTransfer_equiv _ _ o) (orthogonal_scaled_lines_map hM h c _) (orthogonal_scaled_lines_map hM h c _)).1

theorem cancelsOnSteps_perturbTriple (h : s ≠ s') (o : Filtration2.IsOpposite (L s) (L s')) {y : TriBits M} (k : Filtration2.CancelsOnSteps (L s) (L s') y) :
    Filtration2.CancelsOnSteps (perturbTriple L c s) (perturbTriple L c s') (mapFiltration (doublingHom M) dim_doublingHom y) := by
  refine (opposite_perturbTriple hM h o).compatible_iff_params_ok.2 ((box_opposite_pairs_compatible ((opposite_centered_lines hM h).smul c) (isoTransfer_equiv _ _ o)
    (orthogonal_scaled_lines_map hM h c _) (orthogonal_scaled_lines_map hM h c _)).2 _ (orthogonal_scaled_lines_map hM h c _) ?_)
  have e := o.compatible_iff_params_ok.1 k
  rwa [Orthogonal2, inner_isoTransfer, inner_isoTransfer]

theorem law_perturbTriple (hc : c ≠ 0) (s : OnePoint K) : (perturbTriple L c s).extendedGroupLaw = (L s).extendedGroupLaw ∗ symmetricTwoPointMeasure (c * (1 / 2)) := by
  have e : (shiftOverlap M s).extendedGroupLaw = symmetricTwoPointMeasure (1 / 2) := half_integer_mass_zero_and_step_eq (L := (doubledModel M).Sub Unit) (mass_doubled hM) (dim_lineFamily hM s)
  rw [perturbTriple, Filtration2.distribution_box, Filtration2.joint_measure_eq_prod_of_independent, isoTransfer_preserves_total, law_smul_of_symmetricLaw e hc]
  · rfl
  · intro a b
    exact dim_inf_eq_mul_of_indep (indep_map_centered_line_steps hM) ⟨_, rfl⟩ ⟨s, b / c, Filtration2.smul_step_of_ne_zero hc _ _⟩

theorem dist_map_perturbTriple (s : OnePoint K) : dist (mapFiltration (doublingHom M) dim_doublingHom (L s)) (perturbTriple L c s) = c * (1 / 2) := by
  rw [perturbTriple, dist_self_box, normOf_smul, shiftOverlap, norm_centeredIndicator (L := (doubledModel M).Sub Unit) (mass_doubled hM) (dim_lineFamily hM s)]
end One

omit [CharP K p] [IsAlgClosed K] in
theorem cancelsOnTriple_iff_embedded {L : OnePoint K → TriBits M} {y : TriBits M} : cancelsOnTriple L y ↔
    Filtration2.CancelsOnSteps (L (embed2 p (0 : ZMod p))) (L (embed2 p (1 : ZMod p))) y ∧
      Filtration2.CancelsOnSteps (L (embed2 p (0 : ZMod p))) (L (embed2 p .infty)) y ∧
        Filtration2.CancelsOnSteps (L (embed2 p (1 : ZMod p))) (L (embed2 p .infty)) y := by
  rw [projective_embedding_zero, primeFieldProjectiveEmbedding_one, projective_embedding_infty]
  rfl

omit [CharP K p] [IsAlgClosed K] in
theorem cancelsOnTriple_of_transfer {M' : FiniteRankModel.{0} K} {L : OnePoint K → TriBits M} {L' : OnePoint K → TriBits M'} {y : TriBits M} {y' : TriBits M'}
    (h : ∀ s s', s ≠ s' → Filtration2.CancelsOnSteps (L (embed2 p s)) (L (embed2 p s')) y → Filtration2.CancelsOnSteps (L' (embed2 p s)) (L' (embed2 p s')) y')
    (k : cancelsOnTriple L y) : cancelsOnTriple L' y' := by
  rw [cancelsOnTriple_iff_embedded p] at k ⊢
  have hZeroNeOne : ((0 : ZMod p) : OnePoint (ZMod p)) ≠ ((1 : ZMod p) : OnePoint (ZMod p)) := by simp
  exact ⟨h _ _ hZeroNeOne k.1, h _ _ (OnePoint.coe_ne_infty _) k.2.1, h _ _ (OnePoint.coe_ne_infty _) k.2.2⟩

theorem projective_triple_extension_inv_pow_step (hM : M.mass2 = 1) {L : OnePoint K → TriBits M} (hL : IsProjectiveTripleExtension p L) (i : ℕ) :
    IsProjectiveTripleExtension p (perturbTriple L ((p : ℝ≥0) ^ i)⁻¹) := by
  have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
    inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
  refine ⟨fun s s' h => opposite_perturbTriple hM ((embed2 p).injective.ne h) (hL.of_equiv2 s s' h), fun s => ?_⟩
  have hz : ∀ v ∈ threeBranchMatrices K, ∀ a, SubmoduleModel.Generated (Set.range ((doublingHom M).app Unit)) Unit
      ((mapFiltration (doublingHom M) dim_doublingHom (L v)).step a) := fun v _ a => .gen ⟨_, rfl⟩
  have hz' : ∀ v ∈ threeBranchMatrices K, ∀ a,
      SubmoduleModel.Generated {U | ∃ s a, U = (shiftOverlap M s).step a} Unit ((((p : ℝ≥0) ^ i)⁻¹ • shiftOverlap M v).step a) :=
    fun v _ a => .gen ⟨v, _, Filtration2.smul_step_of_ne_zero hc _ _⟩
  have e₁ : supportFiberLimit p (threeBranchMatrices K) L (embed2 p s) = L (embed2 p s) := hL.hPreservesExtremal2 s
  have e₂ : supportFiberLimit p (threeBranchMatrices K) (fun v => ((p : ℝ≥0) ^ i)⁻¹ • shiftOverlap M v) (embed2 p s) =
      ((p : ℝ≥0) ^ i)⁻¹ • shiftOverlap M (embed2 p s) :=
    (is_projective_triple_extension_smul_inv_pow p (is_projective_triple_extension_base p hM) i).hPreservesExtremal2 s
  have e := support_fiber_add_of_independent p (threeBranchMatrices K) _ _ (embed2 p s) (indep_map_centered_line_steps hM) hz hz'
  rw [supportFiberLimit_map, e₁, e₂] at e
  exact e

omit [IsAlgClosed K] in
theorem dim_preserving_comp {N P : FiniteRankModel.{0} K} {φ : M.toSubmoduleModel.Hom N.toSubmoduleModel} (hφ : ∀ A, size2 (M := N) (φ.app Unit A) = size2 A)
    {ψ : N.toSubmoduleModel.Hom P.toSubmoduleModel} (hψ : ∀ A, size2 (M := P) (ψ.app Unit A) = size2 A) (A : M.Sub Unit) :
    size2 (M := P) ((ψ.comp φ).app Unit A) = size2 A := (hψ _).trans (hφ A)

omit [IsAlgClosed K] in
theorem mapFiltration_comp {N P : FiniteRankModel.{0} K} (φ : M.toSubmoduleModel.Hom N.toSubmoduleModel) (hφ) (ψ : N.toSubmoduleModel.Hom P.toSubmoduleModel) (hψ) (x : TriBits M) :
    mapFiltration (ψ.comp φ) (dim_preserving_comp hφ hψ) x = mapFiltration ψ hψ (mapFiltration φ hφ x) := Filtration2.ext (funext fun _ => rfl)

structure admissibleDefect (L : OnePoint K → TriBits M) (r : ℝ) (ν : Measure ℝ) where
  N : FiniteRankModel.{0} K
  mass : N.mass2 = 1
  φ : M.toSubmoduleModel.Hom N.toSubmoduleModel
  hDim7 : ∀ A : M.Sub Unit, size2 (M := N) (φ.app Unit A) = size2 A
  T : OnePoint K → TriBits N
  isProjectiveTripleExtension_of_indicator : IsProjectiveTripleExtension p T
  eval_pairing_cancels : ∀ s s' y, s ≠ s' → Filtration2.CancelsOnSteps (L (embed2 p s)) (L (embed2 p s')) y →
    Filtration2.CancelsOnSteps (T (embed2 p s)) (T (embed2 p s')) (mapFiltration φ hDim7 y)
  dist_le : ∀ s, dist (T s) (mapFiltration φ hDim7 (L s)) ≤ r
  tail : ∀ s (A : ℝ≥0), ∃ y, Filtration2.SupportedIn y (A + r) ∧ dist (T s) y ≤ dist (L s) ((L s).truncate2 A)
  law : ∀ s, (T s).extendedGroupLaw = (L s).extendedGroupLaw ∗ ν

variable {p} {L : OnePoint K → TriBits M} {r r' : ℝ} {ν : Measure ℝ}

def admissibleDefect.topPath (hM : M.mass2 = 1) (hL : IsProjectiveTripleExtension p L) : admissibleDefect p L 0 (Measure.dirac 0) where
  N := M
  mass := hM
  φ := Hom.id2 _
  hDim7 _ := rfl
  T := L
  isProjectiveTripleExtension_of_indicator := hL
  eval_pairing_cancels _ _ _ _ k := k
  dist_le s := (dist_self (L s)).le
  tail s A := ⟨(L s).truncate2 A, (Filtration2.truncate_supportedIn _ _).mono (add_zero _).ge, le_rfl⟩
  law _ := (Measure.conv_dirac_zero _).symm

def admissibleDefect.convolveHalfInvPrimePow [SFinite ν] (S : admissibleDefect p L r ν) (i : ℕ) (h : r + (((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2) ≤ r') :
    admissibleDefect p L r' (ν ∗ symmetricTwoPointMeasure ((((p : ℝ≥0) ^ i)⁻¹ : ℝ≥0) * (1 / 2))) where
  N := doubledModel S.N
  mass := mass_doubled S.mass
  φ := (doublingHom S.N).comp S.φ
  hDim7 := dim_preserving_comp S.hDim7 dim_doublingHom
  T := perturbTriple S.T ((p : ℝ≥0) ^ i)⁻¹
  isProjectiveTripleExtension_of_indicator := projective_triple_extension_inv_pow_step p S.mass S.isProjectiveTripleExtension_of_indicator i
  eval_pairing_cancels s s' y ne k := by
    rw [mapFiltration_comp S.φ S.hDim7 (doublingHom S.N) dim_doublingHom]
    exact cancelsOnSteps_perturbTriple S.mass ((embed2 p).injective.ne ne) (S.isProjectiveTripleExtension_of_indicator.of_equiv2 s s' ne) (S.eval_pairing_cancels s s' y ne k)
  dist_le s := by
    rw [mapFiltration_comp S.φ S.hDim7 (doublingHom S.N) dim_doublingHom]
    refine (dist_triangle _ (mapFiltration (doublingHom S.N) dim_doublingHom (S.T s)) _).trans ?_
    rw [dist_comm, dist_map_perturbTriple S.mass, (isometry_isoTransfer _ _).dist_eq]
    linarith [S.dist_le s]
  tail s A := by
    obtain ⟨y, hy, hd⟩ := S.tail s A
    obtain ⟨s', hs⟩ := exists_ne_onePoint s
    refine ⟨mapFiltration (doublingHom S.N) dim_doublingHom y ⊞₂ ((p : ℝ≥0) ^ i)⁻¹ • shiftOverlap S.N s,
      (SupportedIn.box (SupportedIn.map2 _ _ _ hy) ((half_bound _).smul _)).mono (by linarith), ?_⟩
    rw [perturbTriple, Orthogonal2.dist_box_eq_of_compatible ((opposite_centered_lines S.mass hs).smul _) (orthogonal_scaled_lines_map S.mass hs _ _) (orthogonal_scaled_lines_map S.mass hs _ _),
      (isometry_isoTransfer _ _).dist_eq]
    exact hd
  law s := by
    have hc : ((p : ℝ≥0) ^ i)⁻¹ ≠ 0 :=
      inv_ne_zero (pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero))
    rw [law_perturbTriple S.mass hc, S.law, Measure.conv_assoc]

variable (p) in
def powerScale (i₀ n : ℕ) : ℝ := (((p : ℝ≥0) ^ (i₀ + n))⁻¹ : ℝ≥0)

theorem inversePowerScale_pos (i₀ n : ℕ) : 0 < powerScale p i₀ n :=
  NNReal.coe_pos.2 (inv_pos.2 (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _))

theorem twice_inversePowerScale_succ_le (i₀ n : ℕ) : 2 * powerScale p i₀ (n + 1) ≤ powerScale p i₀ n := by
  have hp : (2 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).two_le
  have hx : (0 : ℝ) < (p : ℝ) ^ (i₀ + n) := pow_pos (by linarith) _
  simp only [powerScale, NNReal.coe_inv, NNReal.coe_pow, NNReal.coe_natCast, ← add_assoc, pow_succ, NNReal.coe_mul]
  rw [mul_inv, ← mul_assoc, mul_comm 2, mul_assoc]
  exact mul_le_of_le_one_right (inv_nonneg.2 hx.le)
    (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; exact hp)

theorem exists_iterated_perturbation (hM : M.mass2 = 1) (hL : IsProjectiveTripleExtension p L) (i₀ n : ℕ) :
    Nonempty (admissibleDefect p L (powerScale p i₀ 0 - powerScale p i₀ n) (iteratedSymmetricLaw (powerScale p i₀) n)) := by
  induction n with
  | zero =>
    rw [sub_self]
    exact ⟨admissibleDefect.topPath hM hL⟩
  | succ n ih =>
    obtain ⟨S⟩ := ih
    have h := twice_inversePowerScale_succ_le (p := p) i₀ n
    exact ⟨S.convolveHalfInvPrimePow (i₀ + n) (by simp only [powerScale] at h ⊢; linarith)⟩
end AuxiliaryTheory.PrimeCoordinates.BinaryValuation
