/- Reading edition
Defines measurable profiles bounded on [1,p), their sums, scalings, differences and p-adic
roundings, and realizations sending profiles to equivariant filtration pairs whose pairing
equals the L² inner product.
-/

module

public import P.PrimeCoordinates.P.ProjectiveStarNormAndExtremalityPart2
import P.PrimeCoordinates.F.FiltrationPairingAndLimitLaws
import P.Auxiliary.G.GeometricScaleExponentSelection

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace

def GaloisWeightFamily {p : ℕ} : Type := {γ : ℝ → ℝ≥0 // Measurable γ ∧ BddAbove (γ '' Set.Ico 1 p)}
namespace GaloisWeightFamily
variable {p : ℕ}
private theorem bdd_above_image_Ico_of_le {f : ℝ → ℝ≥0} (C : ℝ≥0) (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ ≤ C) :
    BddAbove (f '' Set.Ico 1 p) := ⟨C, by rintro _ ⟨μ, hμ, rfl⟩; exact h μ hμ⟩
private theorem bound (γ : GaloisWeightFamily (p := p)) : ∃ C, ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ C :=
  γ.2.2.imp fun _ hC μ hμ => hC ⟨μ, hμ, rfl⟩
theorem const_measurable_bounded (c : ℝ≥0) :
    Measurable (fun _ : ℝ => c) ∧ BddAbove ((fun _ : ℝ => c) '' Set.Ico 1 p) :=
  ⟨measurable_const, bdd_above_image_Ico_of_le c fun _ _ => le_rfl⟩
def const (c : ℝ≥0) : GaloisWeightFamily (p := p) := ⟨fun _ => c, const_measurable_bounded c⟩
theorem add_measurable_bounded (γ γ' : GaloisWeightFamily (p := p)) : Measurable (fun μ => γ.1 μ + γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ + γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  obtain ⟨C', hC'⟩ := bound γ'
  exact ⟨γ.2.1.add γ'.2.1, bdd_above_image_Ico_of_le (C + C') fun μ hμ => add_le_add (hC μ hμ) (hC' μ hμ)⟩
def add (γ γ' : GaloisWeightFamily (p := p)) : GaloisWeightFamily (p := p) := ⟨_, add_measurable_bounded γ γ'⟩
theorem smul_preserves_profile_bounds (c : ℝ≥0) (γ : GaloisWeightFamily (p := p)) : Measurable (fun μ => c * γ.1 μ) ∧
    BddAbove ((fun μ => c * γ.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.const_mul c, bdd_above_image_Ico_of_le (c * C) fun μ hμ =>
    mul_le_mul_of_nonneg_left (hC μ hμ) (by positivity)⟩
def smul (c : ℝ≥0) (γ : GaloisWeightFamily (p := p)) : GaloisWeightFamily (p := p) := ⟨_, smul_preserves_profile_bounds c γ⟩
theorem tsub_measurable_bounded (γ γ' : GaloisWeightFamily (p := p)) : Measurable (fun μ => γ.1 μ - γ'.1 μ) ∧
    BddAbove ((fun μ => γ.1 μ - γ'.1 μ) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  exact ⟨γ.2.1.sub γ'.2.1, bdd_above_image_Ico_of_le C fun μ hμ => tsub_le_self.trans (hC μ hμ)⟩
def weightTruncatedSub (γ γ' : GaloisWeightFamily (p := p)) : GaloisWeightFamily (p := p) := ⟨_, tsub_measurable_bounded γ γ'⟩
def geometricCeil (p : ℕ) (t μ : ℝ) : ℝ := if t = 0 then 0 else μ * (p : ℝ) ^ ⌈Real.logb p (t / μ)⌉
theorem geometric_ceil_measurable_bounded [Fact p.Prime] (γ : GaloisWeightFamily (p := p)) :
    Measurable (fun μ => (geometricCeil p (γ.1 μ) μ).toNNReal) ∧
    BddAbove ((fun μ => (geometricCeil p (γ.1 μ) μ).toNNReal) '' Set.Ico 1 p) := by
  obtain ⟨C, hC⟩ := bound γ
  have hγ := γ.2.1.coe_nnreal_real
  refine ⟨Measurable.real_toNNReal ?_, bdd_above_image_Ico_of_le (p * C) fun μ hμ => Real.toNNReal_le_iff_le_coe.2 ?_⟩
  · unfold geometricCeil Real.logb
    exact Measurable.ite (hγ (measurableSet_singleton 0)) measurable_const (by fun_prop)
  unfold geometricCeil
  split_ifs with h0
  · positivity
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have h := (AdmissibleWindow.mem_hom_iff_intertwines (μ := μ) hp ((NNReal.coe_nonneg _).lt_of_ne' h0) (by linarith [hμ.1])).2
  push_cast
  exact h.le.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hC μ hμ) (by positivity))
def roundedProfile [Fact p.Prime] (γ : GaloisWeightFamily (p := p)) : GaloisWeightFamily (p := p) := ⟨_, geometric_ceil_measurable_bounded γ⟩
def extendedProfile3 [Fact p.Prime] (γ : GaloisWeightFamily (p := p)) : GaloisWeightFamily (p := p) := γ.roundedProfile.weightTruncatedSub (γ.smul ((p + 1) / 2))
def roundingDeficit [Fact p.Prime] (γ : GaloisWeightFamily (p := p)) : GaloisWeightFamily (p := p) := (γ.smul ((p + 1) / 2)).weightTruncatedSub γ.roundedProfile
def roundingErrorIntegral (γ : GaloisWeightFamily (p := p)) (m : Measure ℝ) : ℝ :=
  ∫ μ, 2 * ((p + 1) * γ.1 μ / 2 - geometricCeil p (γ.1 μ) μ) ^ 2 ∂m
end GaloisWeightFamily
def IsRegularRoundingLevel (p : ℕ) (m : Measure ℝ) (l : ℝ≥0) : Prop := 0 < l ∧ m {μ | GaloisWeightFamily.geometricCeil p l μ = l} = 0
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p]
  [Algebra (ZMod p) K]
variable {M N : FiniteRankModel.{0} K} {a : GroupAction2 (finitaryGL p) M} {b : GroupAction2 (finitaryGL p) N}
structure ProfileRealization (X : EquivariantFiltrationPair a) where
  m : Measure ℝ
  fin : IsFiniteMeasure m
  supp : m (Set.Ico 1 (p : ℝ))ᶜ = 0
  weight3 : GaloisWeightFamily (p := p) → EquivariantFiltrationPair a
  add : ∀ γ γ' sumProfile2 : GaloisWeightFamily, (∀ μ, sumProfile2.1 μ = γ.1 μ + γ'.1 μ) → (weight3 γ).IsCompatibleSum (weight3 γ') (weight3 sumProfile2)
  smul : ∀ (c : ℝ≥0) (γ γ' : GaloisWeightFamily), (∀ μ, γ'.1 μ = c * γ.1 μ) → (weight3 γ').Eqv (c • weight3 γ)
  inner_eq_integral_mul : ∀ γ γ', (weight3 γ).pairing4 (weight3 γ') = ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂m
  one : (weight3 (.const 1)).Eqv X
  indicatorProfile : ∀ (I : Set ℝ) (γ : GaloisWeightFamily), (∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) →
    (weight3 γ).IsExtremal
namespace ProfileRealization
open EquivariantFiltrationPair FiltrationIntegration
variable {X : EquivariantFiltrationPair a} (B : ProfileRealization X)
theorem realizations_compatible (γ γ') : Compatible3 (B.weight3 γ) (B.weight3 γ') := (B.add γ γ' (.add γ γ') fun _ => rfl).1
theorem realize_const_eqv_smul (l : ℝ≥0) : (B.weight3 (.const l)).Eqv (l • X) :=
  eqv_trans (B.smul l (.const 1) (.const l) fun _ => (mul_one l).symm) (eqv_smul B.one l)
theorem ae_mem_interval : ∀ᵐ μ ∂B.m, μ ∈ Set.Ico (1 : ℝ) p := ae_iff.2 B.supp
theorem integral_congr_on_interval {f g : ℝ → ℝ} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, f μ = g μ) :
    ∫ μ, f μ ∂B.m = ∫ μ, g μ ∂B.m := integral_congr_ae (B.ae_mem_interval.mono h)
theorem profile_mem_lp_two (γ : GaloisWeightFamily (p := p)) : MemLp (fun μ => (γ.1 μ : ℝ)) 2 B.m := by
  have := B.fin
  obtain ⟨C, hC⟩ := γ.2.2
  refine .of_bound γ.2.1.coe_nnreal_real.aestronglyMeasurable C (B.ae_mem_interval.mono fun μ hμ => ?_)
  simpa using hC ⟨μ, hμ, rfl⟩
theorem integrable_mul_comp (γ γ' : GaloisWeightFamily (p := p)) :
    Integrable (fun μ => (γ.1 μ * γ'.1 μ : ℝ)) B.m :=
  (B.profile_mem_lp_two γ).integrable_mul (B.profile_mem_lp_two γ')
theorem integral_scaled_sub_sq_eq (s t : ℝ) (γ γ' : GaloisWeightFamily (p := p)) :
    ∫ μ, (s * γ.1 μ - t * γ'.1 μ : ℝ) ^ 2 ∂B.m =
    s ^ 2 * pairing4 (B.weight3 γ) (B.weight3 γ) + t ^ 2 * pairing4 (B.weight3 γ') (B.weight3 γ') -
      2 * s * t * pairing4 (B.weight3 γ) (B.weight3 γ') := by
  have i := fun γ γ' => (B.integrable_mul_comp γ γ').const_mul
  simp only [B.inner_eq_integral_mul, ← integral_const_mul]
  rw [← integral_add (i _ _ _) (i _ _ _), ← integral_sub _ (i _ _ _)]
  · congr 1 with μ
    ring
  exact (i _ _ _).add (i _ _ _)
theorem integral_sub_sq_eq (γ γ' : GaloisWeightFamily (p := p)) : ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m =
    pairing4 (B.weight3 γ) (B.weight3 γ) + pairing4 (B.weight3 γ') (B.weight3 γ') - 2 * pairing4 (B.weight3 γ) (B.weight3 γ') := by
  simpa using B.integral_scaled_sub_sq_eq 1 1 γ γ'
theorem dist_sq_eq_integral_shiftOverlap (γ γ') :
    dist ((B.weight3 γ).f 0) ((B.weight3 γ').f 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m ∧
    dist ((B.weight3 γ).h 0) ((B.weight3 γ').h 0) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  rw [dist_h_eq_dist_f_of_compatible (B.realizations_compatible γ γ'), and_self, dist_sq_eq_pairing_expansion, B.integral_sub_sq_eq]
theorem realize_eqv_of_ae_eq {γ γ' : GaloisWeightFamily} (h : γ.1 =ᵐ[B.m] γ'.1) : Eqv (B.weight3 γ) (B.weight3 γ') := by
  refine eqv_of_pairing_expansion_nonpos (B.realizations_compatible γ γ') (le_of_eq ?_)
  rw [← B.integral_sub_sq_eq]
  exact integral_eq_zero_of_ae (h.mono fun μ hμ => by simp [hμ])
theorem realize_add_on_interval {γ γ' sumProfile2 : GaloisWeightFamily} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, sumProfile2.1 μ = γ.1 μ + γ'.1 μ) :
    IsCompatibleSum (B.weight3 γ) (B.weight3 γ') (B.weight3 sumProfile2) :=
  sum_certificate_congr_eqv (B.add γ γ' (.add γ γ') fun _ => rfl) (eqv_refl _) (eqv_refl _)
    (B.realize_eqv_of_ae_eq (B.ae_mem_interval.mono fun μ hμ => (h μ hμ).symm))
theorem realize_smul_on_interval {c : ℝ≥0} {γ γ' : GaloisWeightFamily} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ'.1 μ = c * γ.1 μ) :
    Eqv (B.weight3 γ') (c • B.weight3 γ) :=
  eqv_trans (B.realize_eqv_of_ae_eq (γ' := γ.smul c) (B.ae_mem_interval.mono h)) (B.smul c γ _ fun _ => rfl)
theorem realize_le_of_le_on_interval {γ γ' : GaloisWeightFamily} (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ.1 μ ≤ γ'.1 μ) :
    Le (B.weight3 γ) (B.weight3 γ') :=
  ⟨B.weight3 (γ'.weightTruncatedSub γ), B.realize_add_on_interval fun μ hμ => (add_tsub_cancel_of_le (h μ hμ)).symm⟩
def level2 (γ γ' : GaloisWeightFamily (p := p)) (i : ℕ) : M.F := (B.weight3 γ).f i ⊞₂ (B.weight3 γ').h i
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
private theorem inner_f_h_eq_neg_pairing {A C : EquivariantFiltrationPair a} (h : Compatible3 A C) (i : ℕ) :
    pairing2 (A.f i) (C.h i) = -pairing4 A C := by rw [h.gram_F_H_of_ne_zero (admissible_coordForm i) (e_ne_zero2 i)]; simp
theorem profile_difference_opposite_swap (γ γ' i) : Filtration2.IsOpposite (B.level2 γ γ' i) (B.level2 γ' γ i) := by
  have c := B.realizations_compatible γ γ'
  have o := fun γ => (B.weight3 γ).filtration_compatible (admissible_coordForm i) (d := e p i) (by simp)
  rw [level2, level2, box_comm ((B.weight3 γ').f i)]
  have k := c.cancelsOnSteps_F (d := e p i) (admissible_coordForm i) (by simp) (e_ne_zero2 i) (.inr ⟨1, by simp⟩)
  have k' := c.cancelsOnSteps_H (d := e p i) (admissible_coordForm i) (by simp) (admissible_coordForm i) (.inr ⟨1, by simp⟩)
  exact (box_opposite_pairs_compatible (o γ').symm (o γ) ((o γ').symm.compatible_iff_params_ok.1 k.symm)
    ((o γ').symm.compatible_iff_params_ok.1 k'.symm)).1
theorem profile_difference_norm_sq_eq (γ γ' i) : norm2 (B.level2 γ γ' i) ^ 2 = ∫ μ, (γ.1 μ - γ'.1 μ : ℝ) ^ 2 ∂B.m := by
  have hf : norm2 ((B.weight3 γ).f i) = _ := (B.weight3 γ).norm_from_zero_filtration_eq (e_ne_zero2 i)
  have hh : norm2 ((B.weight3 γ').h i) = _ := (B.weight3 γ').norm_H_eq (admissible_coordForm i)
  rw [level2, normOf_box_sq, hf, hh, inner_f_h_eq_neg_pairing (B.realizations_compatible γ γ'), ← pairing_self, ← pairing_self, B.integral_sub_sq_eq]
  ring
variable [IsAlgClosed K] (hM : M.mass2 = 1)
private def map4 {b : GroupAction2 (finitaryGL p) N} (Φ : EquivariantFiltrationPair a → EquivariantFiltrationPair b)
    (eqv : ∀ {A C}, Eqv A C → Eqv (Φ A) (Φ C))
    (sum : ∀ {A C D}, IsCompatibleSum A C D → IsCompatibleSum (Φ A) (Φ C) (Φ D))
    (smul : ∀ (c : ℝ≥0) A, Φ (c • A) = c • Φ A)
    (hPairing7 : ∀ {A C}, Compatible3 A C → pairing4 (Φ A) (Φ C) = pairing4 A C)
    (hPreservesExtremal2 : ∀ {A}, A.IsExtremal → (Φ A).IsExtremal) : ProfileRealization (Φ X) where
  m := B.m
  fin := B.fin
  supp := B.supp
  weight3 γ := Φ (B.weight3 γ)
  add γ γ' sumProfile2 h := sum (B.add γ γ' sumProfile2 h)
  smul c γ γ' h := smul c _ ▸ eqv (B.smul c γ γ' h)
  inner_eq_integral_mul γ γ' := (hPairing7 (B.realizations_compatible γ γ')).trans (B.inner_eq_integral_mul γ γ')
  one := eqv B.one
  indicatorProfile I γ h := hPreservesExtremal2 (B.indicatorProfile I γ h)
include hM in
theorem exists_hom_of_kernel_preserving (i : EquivariantEmbedding a b) :
    ∃ B' : ProfileRealization (X.transfer3 i), B'.m = B.m ∧ ∀ γ, B'.weight3 γ = (B.weight3 γ).transfer3 i :=
  ⟨B.map4 (·.transfer3 i) (fun h => ⟨congrArg i.toFiltration3 h.1, congrArg i.toFiltration3 h.2⟩)
    (fun h => ⟨(transfer_compatible_iff i).2 h.1, (congrArg i.toFiltration3 h.2.1).trans (isoTransfer_add _ _ _ _),
      (congrArg i.toFiltration3 h.2.2).trans (isoTransfer_add _ _ _ _)⟩)
    (transfer_smul3 i) (fun _ => gram_mapFiltration i.hom (i.size2 Unit) _ _) (extremal_transfer_iff hM i).2,
    rfl, fun _ => rfl⟩
include hM in
theorem exists_dual_derivations :
    ∃ B' : ProfileRealization X.dualValuation, B'.m = B.m ∧ ∀ γ, B'.weight3 γ = (B.weight3 γ).dualValuation :=
  ⟨B.map4 (·.dualValuation) (fun h => ⟨by rw [dual_f, dual_f, h.2], by rw [dual_h, dual_h, h.1]⟩)
    (fun h => ⟨h.1.dualValuation, by rw [dual_f, dual_f, dual_f, h.2.2],
      by rw [dual_h, dual_h, dual_h, h.2.1]⟩)
    dual_smul (fun {A C} h => by
      show pairing2 (A.dualValuation.f 0) (C.dualValuation.f 0) = _
      rw [dual_f, dual_f]
      exact h.gram_H_H_same (admissible_coordForm 0))
    (IsExtremal.dualValuation hM), rfl, fun _ => rfl⟩
include hM in
theorem exists_subquotient_orderHom (ι) :
    ∃ B' : ProfileRealization (X.upper_companion ι), B'.m = B.m ∧ ∀ γ, B'.weight3 γ = (B.weight3 γ).upper_companion ι :=
  ⟨B.map4 (·.upper_companion ι)
    (fun h => ⟨by rw [reindex_f, reindex_f]; exact h.F (e_ne_zero2 (ι 0)),
      by rw [reindex_h, reindex_h]; exact h.H (admissible_coordForm (ι 0))⟩)
    (fun h => ⟨h.1.upper_companion ι, by rw [reindex_f, reindex_f, reindex_f]; exact h.F (e_ne_zero2 (ι 0)),
      by rw [reindex_h, reindex_h, reindex_h]; exact h.H (admissible_coordForm (ι 0))⟩)
    (fun c A => reindex_smul c A ι)
    (fun {A C} h => by
      show pairing2 ((A.upper_companion ι).f 0) ((C.upper_companion ι).f 0) = _
      rw [reindex_f, reindex_f]
      exact h.gram_F_F_same (e_ne_zero2 (ι 0)))
    (IsExtremal.upper_companion hM · ι), rfl, fun _ => rfl⟩
def map (i : EquivariantEmbedding a b) : ProfileRealization (X.transfer3 i) := (B.exists_hom_of_kernel_preserving hM i).choose
def dualValuation : ProfileRealization X.dualValuation := (B.exists_dual_derivations hM).choose
def upper_companion (ι : ℕ ↪ ℕ) : ProfileRealization (X.upper_companion ι) := (B.exists_subquotient_orderHom hM ι).choose
@[simp] theorem map_measure (i : EquivariantEmbedding a b) : (B.map hM i).m = B.m := (B.exists_hom_of_kernel_preserving hM i).choose_spec.1
@[simp] theorem map_realize (i : EquivariantEmbedding a b) (γ) : (B.map hM i).weight3 γ = (B.weight3 γ).transfer3 i :=
  (B.exists_hom_of_kernel_preserving hM i).choose_spec.2 γ
@[simp] theorem dual_measure : (B.dualValuation hM).m = B.m := (B.exists_dual_derivations hM).choose_spec.1
@[simp] theorem dual_realize (γ) : (B.dualValuation hM).weight3 γ = (B.weight3 γ).dualValuation :=
  (B.exists_dual_derivations hM).choose_spec.2 γ
@[simp] theorem reindex_measure (ι) : (B.upper_companion hM ι).m = B.m := (B.exists_subquotient_orderHom hM ι).choose_spec.1
@[simp] theorem reindex_realize (ι γ) : (B.upper_companion hM ι).weight3 γ = (B.weight3 γ).upper_companion ι :=
  (B.exists_subquotient_orderHom hM ι).choose_spec.2 γ
end ProfileRealization
end AuxiliaryTheory.PrimeCoordinates
