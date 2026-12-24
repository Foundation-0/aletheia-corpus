/- Reading edition
Builds fields as V plus point contributions with supports compatible with a selector,
shows they lie in a flat orthogonal core, are additive and Lipschitz, and computes their
squared norm.
-/

module

public import P.PrimeCoordinates.T.TransportedProjectiveLinePairs

import P.PrimeCoordinates.G.GeometricCeilingPairScoreBounds

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace AuxiliaryTheory.PrimeCoordinates.ImportedGap

open MetricCone CompleteCATZeroSpace

variable {p : ℕ} [Fact p.Prime] {M : FiniteRankModel.{0} (PrimeFieldClosure p)} (B : TransportedFamily p M)

section NumericalBounds2

variable {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') {d : CoordSpace p} (hd : d ≠ 0)

omit [Fact p.Prime] in
theorem ae_mem_interval {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) : ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) :=
  (ae_iff (p := fun μ => μ ∈ Set.Ico 1 (p : ℝ))).2 h

include hγ

omit [Fact p.Prime] in
theorem integrable_coe_weight {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact Closure2.integrable_of_bounded_on_Ico h hγ.1.coe_nnreal_real C fun μ hμ => by
    rw [NNReal.abs_eq]; exact_mod_cast hC ⟨μ, hμ, rfl⟩

include hγ' in
theorem integrable_mul_comp {m : Measure ℝ} [IsFiniteMeasure m] (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => (γ μ * γ' μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  obtain ⟨C', hC'⟩ := hγ'.2
  exact Closure2.integrable_of_bounded_on_Ico h (hγ.1.coe_nnreal_real.mul hγ'.1.coe_nnreal_real) (C * C')
    fun μ hμ => by
      rw [abs_of_nonneg (by positivity)]; exact_mod_cast mul_le_mul' (hC ⟨μ, hμ, rfl⟩) (hC' ⟨μ, hμ, rfl⟩)

include hd

include hγ' in
theorem F_congr_ae (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = γ' μ) : B.F γ d = B.F γ' d :=
  TransportedFamily.F_congr_ae B hγ hγ' ((ae_mem_interval (TransportedFamily.measure_compl_support_eq_zero B)).mono fun μ hμ => h μ hμ) hd

theorem F_eq_zero_of_zero_on_interval (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), γ μ = 0) : B.F γ d = 0 := by
  rw [F_congr_ae B hγ (hγ.smul 0) hd fun μ hμ => by simp [h μ hμ], TransportedFamily.F_smul_weight B hγ 0 hd,
    MetricCone.zero_smul2]

include hγ' in
theorem dist_embed_le_sqrt_sum {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (B.F γ d) (B.F γ' d) ≤ ε * √(B.m.real Set.univ) := by
  have supp := TransportedFamily.measure_compl_support_eq_zero B
  have i₁ := integrable_mul_comp hγ hγ supp
  have i₂ := integrable_mul_comp hγ' hγ' supp
  have i₃ := integrable_mul_comp hγ hγ' supp
  have e : (fun μ => ((γ μ : ℝ) - γ' μ) ^ 2) =
      fun μ => (γ μ : ℝ) * γ μ + (γ' μ : ℝ) * γ' μ - 2 * ((γ μ : ℝ) * γ' μ) := by funext μ; ring
  have sq : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
    rw [dist_sq_eq_norm_sq_sub_inner, ← inner_self, ← inner_self, TransportedFamily.gram_F_F_same B hγ hγ hd, TransportedFamily.gram_F_F_same B hγ' hγ' hd,
      TransportedFamily.gram_F_F_same B hγ hγ' hd, e, integral_sub, integral_add i₁ i₂, integral_const_mul]
    exacts [i₁.add i₂, i₃.const_mul 2]
  have le : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m ≤ ∫ _, ε ^ 2 ∂B.m := by
    refine integral_mono_ae (e ▸ (i₁.add i₂).sub (i₃.const_mul 2)) (integrable_const _) ?_
    filter_upwards [ae_mem_interval supp] with μ hμ
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h μ hμ) 2
  rw [integral_const, smul_eq_mul] at le
  rw [← pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero, mul_pow,
    Real.sq_sqrt measureReal_nonneg]
  linarith

end NumericalBounds2

section Frame

variable {s t : OnePoint (ZMod p)} {γ γ' : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ')

theorem exists_flatSubcone_point_pair (h : s ≠ t) :
    ∃ 𝒦 : Set M.F, FlatSubcone 𝒦 ∧ ∀ γ, isAdmissibleWeight p γ → ratio_scalar_descends B γ s ∈ 𝒦 ∧ ratio_scalar_descends B γ t ∈ 𝒦 := by
  have hNonzeroSmulStable : ∀ {c : ZMod p} {φ : CoordDual p}, c ≠ 0 → IsAdmissibleForm p φ → IsAdmissibleForm p (c • φ) := fun hc hφ =>
    ⟨smul_ne_zero hc hφ.1, hφ.2.mono fun n hn => by simp [hn]⟩
  have n₁ := projectiveForm_vector_ne_zero h.symm
  have n₂ := projectiveForm_vector_ne_zero h
  obtain ⟨𝒦, flat, mem, -⟩ := TransportedFamily.exists_common_cancellation_set B ![projectiveVector s, projectiveVector t]
    ![(projectiveForm2 t (projectiveVector s))⁻¹ • projectiveForm2 t, (projectiveForm2 s (projectiveVector t))⁻¹ • projectiveForm2 s]
    (Fin.forall_fin_two.2 ⟨hNonzeroSmulStable (inv_ne_zero n₁) (AuxiliaryTheory.PrimeCoordinates.admissible_projectiveForm t),
      hNonzeroSmulStable (inv_ne_zero n₂) (AuxiliaryTheory.PrimeCoordinates.admissible_projectiveForm s)⟩)
    (by
      intro α β
      fin_cases α <;> fin_cases β <;>
        simp [projectiveForm_vector_eq_zero, inv_mul_cancel₀ n₁, inv_mul_cancel₀ n₂])
  exact ⟨𝒦, flat, fun γ hγ => ⟨(mem γ 0 hγ).1, (mem γ 1 hγ).1⟩⟩

def companionPoint (t : OnePoint (ZMod p)) : OnePoint (ZMod p) := t.elim (0 : ZMod p) fun _ => OnePoint.infty

theorem otherPoint_ne (t : OnePoint (ZMod p)) : companionPoint t ≠ t := by
  induction t using OnePoint.rec with
  | infty => exact OnePoint.coe_ne_infty 0
  | coe x => exact OnePoint.infty_ne_coe x

private theorem V_eq_companion_point_sum (B : TransportedFamily p M) {γ : ℝ → ℝ≥0} (hγ : isAdmissibleWeight p γ) :
    V B γ = ratio_scalar_descends B γ (companionPoint OnePoint.infty) ⊞₂ ratio_scalar_descends B γ OnePoint.infty ∧
      V' B γ = hyp B γ (companionPoint OnePoint.infty) ⊞₂ hyp B γ OnePoint.infty :=
  ImportedGap.plane_pair_eq_projective_sums B hγ (otherPoint_ne _)

private theorem ratio_scalar_descends_smul (B : TransportedFamily p M) {γ : ℝ → ℝ≥0}
    (hγ : isAdmissibleWeight p γ) (c : ℝ≥0) (t : OnePoint (ZMod p)) : ratio_scalar_descends B (c • γ) t = c • ratio_scalar_descends B γ t :=
  TransportedFamily.F_smul_weight B hγ c (projective_vector_ne_zero t)

private theorem ratio_scalar_descends_add2 (B : TransportedFamily p M) {γ γ' : ℝ → ℝ≥0}
    (hγ : isAdmissibleWeight p γ) (hγ' : isAdmissibleWeight p γ') (t : OnePoint (ZMod p)) :
    ratio_scalar_descends B (γ + γ') t = ratio_scalar_descends B γ t ⊞₂ ratio_scalar_descends B γ' t :=
  TransportedFamily.F_add_weight B hγ hγ' (projective_vector_ne_zero t)

private theorem integral_mul_comm_nnreal (m : Measure ℝ) (γ γ' : ℝ → ℝ≥0) :
    ∫ μ, (γ μ : ℝ) * γ' μ ∂m = ∫ μ, (γ' μ : ℝ) * γ μ ∂m :=
  integral_congr_ae (Filter.Eventually.of_forall fun _ => mul_comm _ _)

private theorem ratio_box_hyp_eq_zero_of_ne (B : TransportedFamily p M) {γ : ℝ → ℝ≥0}
    (hγ : isAdmissibleWeight p γ) {s t : OnePoint (ZMod p)} (h : s ≠ t) : ratio_scalar_descends B γ s ⊞₂ hyp B γ t = 0 :=
  TransportedFamily.of_equiv2 B hγ (admissible_projectiveForm t) (ImportedGap.projectiveForm_vector_ne_zero h.symm)

include hγ

theorem V_smul (c : ℝ≥0) : V B (c • γ) = c • V B γ := by
  rw [(V_eq_companion_point_sum B (hγ.smul c)).1, (V_eq_companion_point_sum B hγ).1,
    ratio_scalar_descends_smul B hγ, ratio_scalar_descends_smul B hγ, smul_box]

include hγ'

theorem box_point_pairs_add {β β'} (hβ : isAdmissibleWeight p β) (hβ' : isAdmissibleWeight p β') (h : s ≠ t) :
    ratio_scalar_descends B γ s ⊞₂ ratio_scalar_descends B γ' t ⊞₂ (ratio_scalar_descends B β s ⊞₂ ratio_scalar_descends B β' t) =
      ratio_scalar_descends B (γ + β) s ⊞₂ ratio_scalar_descends B (γ' + β') t := by
  obtain ⟨𝒦, flat, mem⟩ := exists_flatSubcone_point_pair B h
  rw [ratio_scalar_descends_add2 B hγ hβ, ratio_scalar_descends_add2 B hγ' hβ']
  exact flat.box_box_comm2 (mem γ hγ).1 (mem γ' hγ').2 (mem β hβ).1 (mem β' hβ').2

theorem V_add_weight : V B (γ + γ') = V B γ ⊞₂ V B γ' := by
  rw [(V_eq_companion_point_sum B (hγ.add hγ')).1, (V_eq_companion_point_sum B hγ).1,
    (V_eq_companion_point_sum B hγ').1, box_point_pairs_add B hγ hγ hγ' hγ' (otherPoint_ne _)]

theorem gram_point_V (t) : pairing2 (ratio_scalar_descends B γ t) (V B γ') = ∫ μ, (γ μ * γ' μ : ℝ) ∂B.m := by
  have h := (otherPoint_ne t).symm
  obtain ⟨𝒦, flat, mem⟩ := exists_flatSubcone_point_pair B h
  rw [(ImportedGap.plane_pair_eq_projective_sums B hγ' h).1, flat.add _ (mem γ' hγ').1 _ (mem γ' hγ').2 _ (mem γ hγ).1,
    ImportedGap.gram_point_point B hγ hγ' t t, ImportedGap.gram_point_point B hγ hγ' t (companionPoint t)]
  simp only [h, ↓reduceIte, add_zero]

theorem dist_V_le {ε : ℝ} (hε : 0 ≤ ε) (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) :
    dist (V B γ) (V B γ') ≤ 2 * (ε * √(B.m.real Set.univ)) := by
  rw [(V_eq_companion_point_sum B hγ).1, (V_eq_companion_point_sum B hγ').1, two_mul]
  exact (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans (add_le_add (dist_embed_le_sqrt_sum B hγ hγ' (projective_vector_ne_zero _) hε h)
    (dist_embed_le_sqrt_sum B hγ hγ' (projective_vector_ne_zero _) hε h))

end Frame

private theorem orthogonal_V_and_companion (B : TransportedFamily p M) {a a' : ℝ → ℝ≥0} (ha : isAdmissibleWeight p a)
    (ha' : isAdmissibleWeight p a') : Orthogonal2 (V B a') (V' B a') (V B a) ∧ Orthogonal2 (V B a') (V' B a') (V' B a) := by
  have par := fun s => ImportedGap.orthogonal_plane_pair B ha' ha s
  rw [(V_eq_companion_point_sum B ha).1, (V_eq_companion_point_sum B ha).2]
  exact ⟨Orthogonal2.box (ImportedGap.opposite_V B ha') (par _).2.1 (par _).2.1,
    Orthogonal2.box (ImportedGap.opposite_V B ha') (par _).2.2 (par _).2.2⟩

private theorem V_orthogonal_point_companion
    (B : TransportedFamily p M) {a b : ℝ → ℝ≥0} (ha : isAdmissibleWeight p a) (hb : isAdmissibleWeight p b) (t : OnePoint (ZMod p)) :
    Orthogonal2 (ratio_scalar_descends B b t) (hyp B b (companionPoint t)) (V B a) ∧ Orthogonal2 (ratio_scalar_descends B b t) (hyp B b (companionPoint t)) (V' B a) := by
  have h := (otherPoint_ne t).symm
  rw [(ImportedGap.plane_pair_eq_projective_sums B ha h).1, (ImportedGap.plane_pair_eq_projective_sums B ha h).2]
  refine ⟨Orthogonal2.box (ratio_box_hyp_eq_zero_of_ne B hb h) ?_ ?_, Orthogonal2.box (ratio_box_hyp_eq_zero_of_ne B hb h) ?_ ?_⟩ <;>
    show pairing2 _ _ + pairing2 _ _ = 0 <;>
    simp only [inner_comm (hyp B a _) (ratio_scalar_descends B b _), ImportedGap.gram_point_point B ha hb,
      ImportedGap.gram_point_hyp B ha hb, ImportedGap.gram_point_hyp B hb ha,
      ImportedGap.gram_hyp_hyp B ha hb, integral_mul_comm_nnreal B.m b a, h, h.symm, ↓reduceIte] <;> ring

private theorem points_orthogonal_of_selector (B : TransportedFamily p M) {σ : ℝ → OnePoint (ZMod p)} {b b' : ℝ → ℝ≥0}
    {t t' : OnePoint (ZMod p)} (hb : isAdmissibleWeight p b) (hSigmaOnSupport : ∀ μ, b μ ≠ 0 → σ μ = t) (hb' : isAdmissibleWeight p b')
    (htPrime : ∀ μ, b' μ ≠ 0 → σ μ = t') :
    Orthogonal2 (ratio_scalar_descends B b' t') (hyp B b' (companionPoint t')) (ratio_scalar_descends B b t) ∧
      Orthogonal2 (ratio_scalar_descends B b' t') (hyp B b' (companionPoint t')) (hyp B b (companionPoint t)) := by
  by_cases e : t = t'
  · subst e
    have h := (otherPoint_ne t).symm
    constructor <;> show pairing2 _ _ + pairing2 _ _ = 0 <;>
      simp only [inner_comm (hyp B b _) (ratio_scalar_descends B b' _), ImportedGap.gram_point_point B hb hb',
        ImportedGap.gram_point_hyp B hb hb', ImportedGap.gram_point_hyp B hb' hb,
        ImportedGap.gram_hyp_hyp B hb hb', integral_mul_comm_nnreal B.m b' b, h, ↓reduceIte] <;>
      ring
  · have d : ∀ μ, b μ * b' μ = 0 := fun μ => by
      by_contra hNonzero
      obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.1 hNonzero
      exact e ((hSigmaOnSupport μ h₁).symm.trans (htPrime μ h₂))
    have d' : ∀ μ, b' μ * b μ = 0 := fun μ => by rw [mul_comm]; exact d μ
    constructor
    · show pairing2 _ _ + pairing2 _ _ = 0
      rw [(ImportedGap.projective_grams_zero_of_disjoint B hb hb' d t t').1,
        (ImportedGap.projective_grams_zero_of_disjoint B hb hb' d t (companionPoint t')).2.1, add_zero]
    · show pairing2 _ _ + pairing2 _ _ = 0
      rw [inner_comm, (ImportedGap.projective_grams_zero_of_disjoint B hb' hb d' t' (companionPoint t)).2.1,
        (ImportedGap.projective_grams_zero_of_disjoint B hb hb' d (companionPoint t) (companionPoint t')).2.2, add_zero]
def projectivePairs (σ : ℝ → OnePoint (ZMod p)) : Set (M.F × M.F) :=
  {q | ∃ a, isAdmissibleWeight p a ∧ q = (V B a, V' B a)} ∪
    {q | ∃ b t, isAdmissibleWeight p b ∧ (∀ μ, b μ ≠ 0 → σ μ = t) ∧ q = (ratio_scalar_descends B b t, hyp B b (companionPoint t))}

theorem projectivePairs_compatible (σ : ℝ → OnePoint (ZMod p)) : ProjectionCompatibleFamily (projectivePairs B σ) where
  of_equiv2 := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
    · exact ImportedGap.opposite_V B ha
    · exact ratio_box_hyp_eq_zero_of_ne B hb (otherPoint_ne t).symm
  eval_pairing_cancels := by
    rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, hSigmaOnSupport, rfl⟩) <;> constructor <;>
      rintro _ (⟨a', ha', rfl⟩ | ⟨b', t', hb', htPrime, rfl⟩)
    exacts [(orthogonal_V_and_companion B ha ha').1, (V_orthogonal_point_companion B ha hb' t').1, (orthogonal_V_and_companion B ha ha').2,
      (V_orthogonal_point_companion B ha hb' t').2, (ImportedGap.orthogonal_plane_pair B ha' hb t).2.1,
      (points_orthogonal_of_selector B hb hSigmaOnSupport hb' htPrime).1, (ImportedGap.orthogonal_plane_pair B ha' hb (companionPoint t)).2.2,
      (points_orthogonal_of_selector B hb hSigmaOnSupport hb' htPrime).2]

theorem defectBound_of_cancelled {B : TransportedFamily p M} {y : M.F} (h : B.isCancelledAll y) (σ) :
    HasDefectBound (projectivePairs B σ) y := by
  rintro _ (⟨a, ha, rfl⟩ | ⟨b, t, hb, -, rfl⟩)
  · exact ImportedGap.SlotIndex.orthogonal_plane_pair ha (ImportedGap.nonneg_grams_of_cancelled ha h)
  · exact ImportedGap.SlotIndex.orthogonal_point_hyp hb (ImportedGap.nonneg_grams_of_cancelled hb h) (otherPoint_ne t)

def field (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) : M.F :=
  V B a ⊞₂ coneSum Finset.univ fun t => ratio_scalar_descends B (b t) t

def fieldEnergy (a : ℝ≥0) (b : OnePoint (ZMod p) → ℝ≥0) : ℝ :=
  2 * (a * a) + ∑ t, (2 * (b t * a) + b t * b t : ℝ)

structure AdmissibleScale (σ : ℝ → OnePoint (ZMod p)) (a : ℝ → ℝ≥0) (b : OnePoint (ZMod p) → ℝ → ℝ≥0) :
    Prop where
  base : isAdmissibleWeight p a
  fiberAdmissible : ∀ t, isAdmissibleWeight p (b t)
  supp : ∀ t μ, b t μ ≠ 0 → σ μ = t

private theorem gram_V_eq_zero_of_cancelled {B : TransportedFamily p M} {y : M.F}
    (hy : B.isCancelledAll y) {a : ℝ → ℝ≥0} (ha : isAdmissibleWeight p a) : pairing2 y (V B a) = 0 := by
  obtain ⟨hF, hH, -⟩ := TransportedFamily.isCancelledAll.weight3 hy ha
  have hV : 0 ≤ pairing2 y (V B a) := by
    rw [(V_eq_companion_point_sum B ha).1]
    exact gram_box_nonneg (hF _ (projective_vector_ne_zero _)).ge (hF _ (projective_vector_ne_zero _)).ge
  have hV' : 0 ≤ pairing2 y (V' B a) := by
    rw [(V_eq_companion_point_sum B ha).2]
    exact gram_box_nonneg (hH _ (admissible_projectiveForm _)).ge (hH _ (admissible_projectiveForm _)).ge
  linarith [inner_add_nonpos_of_box_eq_zero (ImportedGap.opposite_V B ha) y]

namespace AdmissibleScale

variable {σ : ℝ → OnePoint (ZMod p)} {a a' : ℝ → ℝ≥0} {b b' : OnePoint (ZMod p) → ℝ → ℝ≥0}
  (h : AdmissibleScale σ a b)
  {s t : OnePoint (ZMod p)}

include h

theorem vPair_mem : V B a ∈ orthogonalCore (projectivePairs B σ) :=
  (projectivePairs_compatible B σ).mem_hom_iff_intertwines (Or.inl ⟨a, h.base, rfl⟩)

theorem linear_combination_mem (t) : ratio_scalar_descends B (b t) t ∈ orthogonalCore (projectivePairs B σ) :=
  (projectivePairs_compatible B σ).mem_hom_iff_intertwines (Or.inr ⟨b t, t, h.fiberAdmissible t, h.supp t, rfl⟩)

theorem mem_hom_iff_intertwines : field B a b ∈ orthogonalCore (projectivePairs B σ) :=
  have flat := (projectivePairs_compatible B σ).flat_subcone_generated
  flat.box _ (vPair_mem B h) _ (flat.finsetBoxSum_mem fun t _ => linear_combination_mem B h t)

theorem field_add (h' : AdmissibleScale σ a' b') :
    field B (a + a') (b + b') = field B a b ⊞₂ field B a' b' := by
  have flat := (projectivePairs_compatible B σ).flat_subcone_generated
  have hL := linear_combination_mem B h
  have hL' := linear_combination_mem B h'
  show V B (a + a') ⊞₂ coneSum Finset.univ (fun t => ratio_scalar_descends B ((b + b') t) t) =
    (V B a ⊞₂ coneSum Finset.univ fun t => ratio_scalar_descends B (b t) t) ⊞₂
      (V B a' ⊞₂ coneSum Finset.univ fun t => ratio_scalar_descends B (b' t) t)
  rw [V_add_weight B h.base h'.base, finsetBoxSum_congr (u := fun t => ratio_scalar_descends B ((b + b') t) t)
    (v := fun t => ratio_scalar_descends B (b t) t ⊞₂ ratio_scalar_descends B (b' t) t) fun t _ => ratio_scalar_descends_add2 B (h.fiberAdmissible t) (h'.fiberAdmissible t) t,
    flat.finsetBoxSum_box (fun t _ => hL t) fun t _ => hL' t]
  exact flat.box_box_comm2 (vPair_mem B h) (vPair_mem B h')
    (flat.finsetBoxSum_mem fun t _ => hL t) (flat.finsetBoxSum_mem fun t _ => hL' t)

theorem gram_field_eq_zero_of_cancelled {y : M.F} (hy : B.isCancelledAll y) : pairing2 y (field B a b) = 0 := by
  have comm := projectivePairs_compatible B σ
  have flat := comm.flat_subcone_generated.of_subset2 (comm.orthogonal_slice_condition (defectBound_of_cancelled hy σ)) fun _ hx => hx.1
  have hV : V B a ∈ {x | x ∈ orthogonalCore (projectivePairs B σ) ∧ pairing2 y x = 0} :=
    ⟨vPair_mem B h, gram_V_eq_zero_of_cancelled hy h.base⟩
  have hL : ∀ t, ratio_scalar_descends B (b t) t ∈ {x | x ∈ orthogonalCore (projectivePairs B σ) ∧ pairing2 y x = 0} := fun t =>
    ⟨linear_combination_mem B h t, (TransportedFamily.isCancelledAll.weight3 hy (h.fiberAdmissible t)).1 _ (projective_vector_ne_zero t)⟩
  exact (flat.box _ hV _ (flat.finsetBoxSum_mem fun t _ => hL t)).2

open Classical in
theorem field_split_two_points (hst : s ≠ t) : field B a b = ratio_scalar_descends B (a + b s) s ⊞₂ ratio_scalar_descends B (a + b t) t ⊞₂
    coneSum ((Finset.univ.erase s).erase t) fun u => ratio_scalar_descends B (b u) u := by
  have flat := (projectivePairs_compatible B σ).flat_subcone_generated
  have hL := linear_combination_mem B h
  show V B a ⊞₂ coneSum Finset.univ (fun u => ratio_scalar_descends B (b u) u) = _
  rw [flat.finsetBoxSum_split_pair hst hL, ← flat.box_assoc2 (vPair_mem B h) (flat.box _ (hL s) _ (hL t))
    (flat.finsetBoxSum_mem fun u _ => hL u), (ImportedGap.plane_pair_eq_projective_sums B h.base hst).1,
    box_point_pairs_add B h.base h.base (h.fiberAdmissible s) (h.fiberAdmissible t) hst]

theorem field_eq_of_two_point_support (hst : s ≠ t) (h0 : ∀ u, u ≠ s → u ≠ t → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = ratio_scalar_descends B (a + b s) s ⊞₂ ratio_scalar_descends B (a + b t) t := by
  classical
  rw [field_split_two_points B h hst, finsetBoxSum_zero fun u hu => ?_, box_zero]
  obtain ⟨ht, hu⟩ := Finset.mem_erase.1 hu
  exact F_eq_zero_of_zero_on_interval B (h.fiberAdmissible u) (projective_vector_ne_zero u) (h0 u (Finset.mem_erase.1 hu).1 ht)

theorem field_eq_of_single_point_support (h0 : ∀ u, u ≠ s → ∀ μ ∈ Set.Ico 1 (p : ℝ), b u μ = 0) :
    field B a b = V B a ⊞₂ ratio_scalar_descends B (b s) s := by
  have flat := (projectivePairs_compatible B σ).flat_subcone_generated
  show V B a ⊞₂ coneSum Finset.univ (fun u => ratio_scalar_descends B (b u) u) = _
  rw [flat.finsetBoxSum_eq_single (u := fun u => ratio_scalar_descends B (b u) u) (Finset.mem_univ s) (linear_combination_mem B h s)
    fun u _ hu => F_eq_zero_of_zero_on_interval B (h.fiberAdmissible u) (projective_vector_ne_zero u) (h0 u hu)]

theorem dist_field_le {σ'} (h' : AdmissibleScale σ' a' b') {ε : ℝ} (hε : 0 ≤ ε)
    (ha : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(a μ : ℝ) - a' μ| ≤ ε)
    (hb : ∀ t, ∀ μ ∈ Set.Ico 1 (p : ℝ), |(b t μ : ℝ) - b' t μ| ≤ ε) :
    dist (field B a b) (field B a' b') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (ε * √(B.m.real Set.univ)) := by
  have hL : ∑ t, dist (ratio_scalar_descends B (b t) t) (ratio_scalar_descends B (b' t) t) ≤
      ∑ _t : OnePoint (ZMod p), ε * √(B.m.real Set.univ) :=
    Finset.sum_le_sum fun t _ => dist_embed_le_sqrt_sum B (h.fiberAdmissible t) (h'.fiberAdmissible t) (projective_vector_ne_zero t) hε (hb t)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hL
  refine (MetricCone.dist_box_eq_of_compatible _ _ _ _).trans ?_
  have := dist_V_le B h.base h'.base hε ha
  have := dist_finset_box_sum_le_sum_dist Finset.univ (fun t => ratio_scalar_descends B (b t) t) fun t => ratio_scalar_descends B (b' t) t
  nlinarith

theorem integrable_fieldEnergy {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0) :
    Integrable (fun μ => fieldEnergy (a μ) fun t => b t μ) m :=
  ((integrable_mul_comp h.base h.base hm).const_mul 2).add (integrable_finsetSum _ fun t _ =>
    ((integrable_mul_comp (h.fiberAdmissible t) h.base hm).const_mul 2).add (integrable_mul_comp (h.fiberAdmissible t) (h.fiberAdmissible t) hm))

theorem norm_field_sq_eq_integral : norm2 (field B a b) ^ 2 = ∫ μ, fieldEnergy (a μ) (fun t => b t μ) ∂B.m := by
  have flat := (projectivePairs_compatible B σ).flat_subcone_generated
  have hV := vPair_mem B h
  have hL := linear_combination_mem B h
  have hS := flat.finsetBoxSum_mem fun t (_ : t ∈ Finset.univ) => hL t
  have supp := TransportedFamily.measure_compl_support_eq_zero B
  have hBaseBaseIntegrable := integrable_mul_comp h.base h.base supp
  have hTransferBaseIntegrable := fun t => integrable_mul_comp (h.fiberAdmissible t) h.base supp
  have hTransferSelfIntegrable := fun t => integrable_mul_comp (h.fiberAdmissible t) (h.fiberAdmissible t) supp
  have norm_bound_of_integral : ∀ t, Integrable (fun μ => 2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ) B.m :=
    fun t =>
    ((hTransferBaseIntegrable t).const_mul 2).add (hTransferSelfIntegrable t)
  have hGramVV : pairing2 (V B a) (V B a) = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m := by
    have hn := otherPoint_ne (OnePoint.infty : OnePoint (ZMod p))
    obtain ⟨𝒦, fl, mem⟩ := exists_flatSubcone_point_pair B hn
    have hVBaMem : V B a ∈ 𝒦 := by
      rw [(V_eq_companion_point_sum B h.base).1]
      exact fl.box _ (mem a h.base).1 _ (mem a h.base).2
    nth_rw 2 [(V_eq_companion_point_sum B h.base).1]
    rw [fl.add _ (mem a h.base).1 _ (mem a h.base).2 _ hVBaMem, inner_comm, gram_point_V B h.base h.base,
      inner_comm, gram_point_V B h.base h.base]
    ring
  have hGramCrossSum : ∑ t, pairing2 (V B a) (ratio_scalar_descends B (b t) t) = ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m :=
    Finset.sum_congr rfl fun t _ => by rw [inner_comm, gram_point_V B (h.fiberAdmissible t) h.base]
  have hGramDoubleSum : ∑ t, ∑ u, pairing2 (ratio_scalar_descends B (b t) t) (ratio_scalar_descends B (b u) u) = ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [ImportedGap.gram_point_point B (h.fiberAdmissible t) (h.fiberAdmissible _)]
    rw [Finset.sum_eq_single t (fun u _ hu => by simp only [hu.symm, ↓reduceIte])
      fun h => absurd (Finset.mem_univ t) h]
    simp only [↓reduceIte]
  have rhs : ∫ μ, fieldEnergy (a μ) (fun t => b t μ) ∂B.m = 2 * ∫ μ, (a μ : ℝ) * a μ ∂B.m +
      (2 * ∑ t, ∫ μ, (b t μ : ℝ) * a μ ∂B.m + ∑ t, ∫ μ, (b t μ : ℝ) * b t μ ∂B.m) := by
    show ∫ μ, (2 * ((a μ : ℝ) * a μ) +
      ∑ t, (2 * ((b t μ : ℝ) * a μ) + (b t μ : ℝ) * b t μ)) ∂B.m = _
    rw [integral_add (hBaseBaseIntegrable.const_mul 2) (integrable_finsetSum _ fun t _ => norm_bound_of_integral t),
      integral_const_mul, integral_finsetSum _ fun t _ => norm_bound_of_integral t, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by
      rw [integral_add ((hTransferBaseIntegrable t).const_mul 2) (hTransferSelfIntegrable t), integral_const_mul]
  have hGramBoxSum :
      pairing2 (coneSum Finset.univ fun t => ratio_scalar_descends B (b t) t) (coneSum Finset.univ fun t => ratio_scalar_descends B (b t) t) =
      ∑ t, ∑ u, pairing2 (ratio_scalar_descends B (b t) t) (ratio_scalar_descends B (b u) u) := by
    rw [flat.sum_inner_le_inner_finset_box_sum hS fun t _ => hL t]
    exact Finset.sum_congr rfl fun t _ => by rw [inner_comm, flat.sum_inner_le_inner_finset_box_sum (hL t) fun u _ => hL u]
  show norm2 (V B a ⊞₂ coneSum Finset.univ fun t => ratio_scalar_descends B (b t) t) ^ 2 = _
  rw [← inner_self, flat.add _ hV _ hS _ (flat.box _ hV _ hS), inner_comm _ (V B a), inner_comm _ (coneSum _ _),
    flat.add _ hV _ hS _ hV, flat.add _ hV _ hS _ hS, inner_comm (coneSum _ _) (V B a),
    flat.sum_inner_le_inner_finset_box_sum hV fun t _ => hL t, hGramBoxSum, hGramVV, hGramCrossSum, hGramDoubleSum, rhs]
  ring

end AdmissibleScale

end AuxiliaryTheory.PrimeCoordinates.ImportedGap
