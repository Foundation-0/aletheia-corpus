/- Reading edition
Defines local shift points from Frobenius lifts at a prime, computes their height
differences, and combines divisibility of matrix entries with valuations to bound local
and summed global defects.
-/

module

public import P.Auxiliary.S.SymmetricPowerMatricesAndBranchSpaces
public import P.Auxiliary.I.IntegerStepCodimensionProfiles
import P.Auxiliary.S.SaturatedShiftStepIndex
import P.Auxiliary.J.JointMeasureTranslationAndIndicators
import P.Auxiliary.B.BlockDiagonalStackLemmas

@[expose] public section

open Filter Topology
open scoped BigOperators ENNReal NNReal
noncomputable section
namespace AuxiliaryTheory
namespace FourPointHeights
open ArithmeticModel SubmoduleModel.Sub Matrix Closed2

theorem heightAt_sub_volume_le {T : Closed2} {S n : T.toSubmoduleModel.Sub Unit} (hS : T.isIntegralSaturated S) (hn : n ∈ T.L Unit) :
    T.heightAt S n - T.toMeasuredLattice.volume3 n ≤ (T.rel T.o (n ⊔ S)).toReal := by
  refine le_of_tendsto ((tendsto_heightAt hS hn).sub_const _)
    ((eventually_ge_atTop 0).mono fun φ hφ => ?_)
  have hP : T.scale2 (-φ) S ⊓ T.o.pow Unit = S := by
    simpa only [shift_zero hS.1, shift_zero base_pow_mem_closed] using BaseLattice.shift_inf_shift_origin hS (neg_nonpos.2 hφ)
  obtain ⟨h1, e1⟩ := mem_and_eq_volume_diff hS hn φ
  obtain ⟨h2, e2⟩ := mem_and_eq_volume_diff hS BaseLattice.base_mem_unit φ
  rw [inf_comm, hP, BaseLattice.stepIndex_self, MeasuredLattice.height_origin] at e2
  have h3 := T.rel_sup_le T.o (n ⊔ S) (T.scale2 (-φ) S)
  rw [sup_assoc, sup_eq_right.2 (hP.symm.le.trans inf_le_left)] at h3
  have h4 := (MeasuredLattice.volume_sub_volume ⟨_, h2⟩ ⟨_, h1⟩).trans_le (sub_le_self _ ENNReal.toReal_nonneg)
  simp only [SubmoduleModel.Sub.pow_unit] at *
  have := ENNReal.toReal_mono (BaseLattice.rel_ne_top_trans (BaseLattice.rel_ne_top (T.closure3 _ BaseLattice.base_mem_unit) hn)
    ((T.rel_eq_zero_of_le le_sup_left).trans_ne ENNReal.zero_ne_top)) h3
  linarith
variable {A : ArithmeticModel} (ℓ : Nat.Primes) {y z : A.M.F} {R₀ R₁ e : ℕ} {u : ℤ}

def localShiftPoint (q : ℕ) (y : A.M.F) (R₀ j : ℕ) : (A.pl ℓ).T.toSubmoduleModel.Sub Unit :=
  (A.pl ℓ).T.scale2 (q * (R₀ - j)) ((A.pl ℓ).lubMap ((q : ℝ≥0) • y)).pt.1

theorem localShiftPoint_mem (q j : ℕ) : localShiftPoint ℓ q y R₀ j ∈ (A.pl ℓ).T.L Unit := by
  exact shift_mem_lattice _ ((A.pl ℓ).lubMap _).pt.2
theorem heightAt_localShiftPoint (q j : ℕ) (S : A.M.Sub Unit) :
    (A.pl ℓ).T.heightAt (A.placeImage ℓ S) (localShiftPoint ℓ q y R₀ j) - (A.pl ℓ).T.toMeasuredLattice.volume3 (localShiftPoint ℓ q y R₀ j) =
      A.localHeight ℓ S ((A.pl ℓ).nu2 ((q : ℝ≥0) • y)) + q * ((1 - FiniteRankModel.size2 S) * (R₀ - j - y.mean2)) := by
  have hN := ((A.pl ℓ).lubMap ((q : ℝ≥0) • y)).pt.2
  have h := fun t => heightAt_shift (A.pure2 ℓ S).1 hN (-t)
  have h0 := (A.pl ℓ).height_map2 ((q : ℝ≥0) • y)
  simp only [neg_neg, IndexSet.volume3, Filtration2.degree_smul] at h h0
  rw [localShiftPoint, localHeight, IndexSet.center_pt, h, h, volume_shift _ hN, h0, Filtration2.degree_smul, (A.pure2 ℓ S).2]
  push_cast [Fintype.card_unit]; ring
theorem scaled_step_le_localShiftPoint (hy : A.isFiniteBasic y) (hu : u ≠ 0) (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) {i j : ℕ} {w : ℤ}
    (hw : u ^ (i - j) ∣ w) :
    (A.placeImage ℓ (y.step (R₀ - i))).map (w • (1 : Matrix Unit Unit ℤ)) ≤
      localShiftPoint ℓ (padicValInt ℓ u) y R₀ j := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  set q := padicValInt ℓ u
  have hq' : q ≠ 0 := by simp [q, padicValInt.eq_zero_iff, hu, hℓ, ℓ.2.ne_one]
  have hq : (q : ℝ≥0) ≠ 0 := by exact_mod_cast hq'
  have hPadicDvd := ((padicValInt_dvd_iff_of_ne_one ℓ.2.ne_one (q * (i - j)) w).1
    ((pow_mul (ℓ : ℤ) q (i - j) ▸ pow_dvd_pow_of_dvd (padicValInt_dvd u) _).trans hw)).resolve_left
      hw0
  have hB := (A.pure2 ℓ (y.step (R₀ - i))).1.1
  have hN := (A.pl ℓ).T.closure3 _ ((A.pl ℓ).lubMap ((q : ℝ≥0) • y)).pt.2
  have h1 := ((A.pl ℓ).lubMapSpec _ (hy.1.subset (Set.range_subset_iff.2 fun a =>
    ⟨_, (Filtration2.smul_step_of_ne_zero hq y a).symm⟩))).1 ⟨q * (R₀ - i), rfl⟩
  dsimp only at h1
  rw [Filtration2.smul_step_of_ne_zero hq, NNReal.coe_natCast, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 hq'),
    ← A.embeddingEq] at h1
  rw [A.shiftOverlap ℓ _ hB w hw0]
  refine (shift_antitone (s := q * (R₀ - j) + -(q * (R₀ - i))) ?_ hB).trans ?_
  · have := (Nat.cast_le (α := ℝ)).2 hPadicDvd; push_cast at this
    nlinarith [(Nat.cast_nonneg q : (0 : ℝ) ≤ q),
      (by exact_mod_cast le_tsub_add : (i : ℝ) ≤ (i - j : ℕ) + j)]
  · rw [shift_add5 _ _ hB, localShiftPoint]; exact (shift_le_shift_iff _ ((A.pl ℓ).T.tensorPow_mem _ _ hB) hN).2 h1
theorem mem_frobeniusLift_component {ι : Type} [Fintype ι] {U : ι → A.M.Sub Unit} {x}
    (hx : x ∈ (A.placeImage ℓ (LocalModels.productSub U)).1) (j : ι) :
    (fun _ : Unit => x j) ∈ (A.placeImage ℓ (U j)).1 := by
  classical
  rw [lift_sigmaTensor] at hx
  exact (mem_comap_coordinateMatrix (f := fun _ => j)).1 (mem_finset_inf.1 hx j (Finset.mem_univ j))
theorem frobeniusLift_nodeIndex_eq_map {g : Matrix (Fin 2) (Fin 2) ℤ} (hg : g.det = 1) :
    A.placeImage ℓ (branchSpace (intMatrixCast ℚ g) y R₀ e) = (A.placeImage ℓ (stepProductSub y R₀ e)).map (LocalModels.symPowMatrix g e) := by
  have h : LocalModels.symPowMatrix (adjugate g) e * LocalModels.symPowMatrix g e = 1 := by
    rw [← LocalModels.symPowMatrix_mul, mul_adjugate, hg, one_smul, LocalModels.symPowMatrix_one]
  rw [branchSpace, show LocalModels.symPowMatrix (intMatrixCast ℚ g) e = intMatrixCast ℚ (LocalModels.symPowMatrix g e) from
    (LocalModels.map_symPowMatrix (Int.castRingHom ℚ) g e).symm]
  exact lift_map_of_left_inverse ℓ h _
variable (d : DegreeTheory A) {Γ : A.M.Sub (Fin e)} {g : Matrix (Fin 2) (Fin 2) ℤ}
  {r : Matrix (Fin (2 * R₁)) (Fin e) ℤ}
include d

theorem local_defect_lower_bound (hΓ : A.Generated Γ) (hy : A.isFiniteBasic y) (hz : A.isFiniteBasic z) (hR : LocalModels.IsIntegerStep z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ branchSpace (intMatrixCast ℚ g) y R₀ e)
    (top : mapIntMatrix (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (blockSum2 Γ (LocalModels.jetStepSpace z R₁)) = ⊤)
    (hu : u ≠ 0) (dvd : ∀ j i, u ^ (i.1 - j.1) ∣ (r * LocalModels.symPowMatrix g e) j i)
    (hℓ : ((ℓ : ℕ) : ℤ) ∣ u) :
    (A.pl ℓ).b z ((A.pl ℓ).nu2 ((padicValInt ℓ u : ℝ≥0) • y)) +
        padicValInt ℓ u * ∑ j, codimProfile z R₁ j * (R₀ - j - y.mean2) ≤
      A.localDefect ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (blockSum2 Γ (LocalModels.jetStepSpace z R₁)) := by
  set q := padicValInt ℓ u
  have h0 := ((A.pl ℓ).center_properties ((q : ℝ≥0) • y) 0).2.1
  have hX : (A.placeImage ℓ (blockSum2 Γ (LocalModels.jetStepSpace z R₁))).map (fromCols r 1) ≤
      (A.placeImage ℓ (stepProductSub y R₀ e)).map (r * LocalModels.symPowMatrix g e) ⊔ A.placeImage ℓ (LocalModels.jetStepSpace z R₁) := by
    rw [blockSum2, A.blockSum3, map_blockSum_fromCols, SubmoduleModel.Sub.map_one2, ← SubmoduleModel.Sub.map_map2, ← frobeniusLift_nodeIndex_eq_map ℓ hg]
    exact sup_le_sup_right (SubmoduleModel.Sub.map_mono2 _ ((A.placeImage ℓ).mono le)) _
  have hs := ((A.pl ℓ).T.sum_rel_le_rel_pow (A.pl ℓ).T.o
    (fun j : Fin (2 * R₁) => localShiftPoint ℓ q y R₀ j ⊔ A.placeImage ℓ (z.step (R₁ - j))) fun x hx j => by
      obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup2.1 (hX hx)
      obtain ⟨c, hc, rfl⟩ := mem_map2.1 ha
      exact mem_sup2.2 ⟨_, arithmeticAction_mem_of_terms j (mem_frobeniusLift_component ℓ hc) fun i => scaled_step_le_localShiftPoint ℓ hy hu hℓ (dvd j i), _,
        mem_frobeniusLift_component ℓ hb j, rfl⟩).trans_eq (by rw [← lift_top2 ℓ, ← top])
  have hf := extendedLocalDefect_ne_top ℓ (d.summable (fromCols r 1) (blockSum2 Γ (LocalModels.jetStepSpace z R₁))
    (generated_direct_sum hΓ (generated_sigma_tensor2 fun _ => hz.2 _)))
  refine le_trans (le_of_eq ?_) ((Finset.sum_le_sum fun j _ =>
    heightAt_sub_volume_le (A.pure2 ℓ _).1 (localShiftPoint_mem ℓ _ _)).trans ((ENNReal.toReal_sum
    (ENNReal.sum_ne_top.1 (ne_top_of_le_ne_top hf hs))).symm.trans_le (ENNReal.toReal_mono hf hs)))
  rw [IndexSet.busemann_eq_integral _ _ hz.1 _ h0, (grid_bounded_one_iff_integer_step.2 hR).integral_eq_sum one_pos
    (fun S => (A.pl ℓ).T.heightAt ((A.pl ℓ).placeImage S) ((A.pl ℓ).nu2 ((q : ℝ≥0) • y)).pt.1)
    (by rw [IndexSet.lift_bot, heightAt_bot ((A.pl ℓ).nu2 _).pt.2])
    (by rw [IndexSet.lift_top2, ← SubmoduleModel.Sub.pow_unit (A.pl ℓ).T.o, heightAt_origin_pow ((A.pl ℓ).nu2 _).pt.2]
        simpa [IndexSet.volume3] using h0) (r := R₁) (by simp), one_mul]
  simp only [mul_one]
  rw [sum_Ioc_eq_sum_fin R₁ fun a =>
      (A.pl ℓ).T.heightAt ((A.pl ℓ).placeImage (z.step a)) ((A.pl ℓ).nu2 ((q : ℝ≥0) • y)).pt.1,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  simp only [heightAt_localShiftPoint]
  simp only [codimProfile, localHeight, A.embeddingEq]
theorem global_defect_lower_bound (hΓ : A.Generated Γ) (hy : A.isFiniteBasic y) (hz : A.isFiniteBasic z) (hR : LocalModels.IsIntegerStep z R₁)
    (hg : g.det = 1)
    (le : Γ ≤ branchSpace (intMatrixCast ℚ g) y R₀ e)
    (top : mapIntMatrix (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
      (blockSum2 Γ (LocalModels.jetStepSpace z R₁)) = ⊤)
    {u : ℕ} (hu : u ≠ 0) (dvd : ∀ j i, (u : ℤ) ^ (i.1 - j.1) ∣ (r * LocalModels.symPowMatrix g e) j i) :
    A.valuationPairingSum u z y + Real.log u * ∑ j, codimProfile z R₁ j * (R₀ - j - y.mean2) ≤ ∑ ℓ ∈ primeDivisors u, Real.log ℓ *
      A.localDefect ℓ (fromCols r (1 : Matrix (Fin (2 * R₁)) (Fin (2 * R₁)) ℤ))
        (blockSum2 Γ (LocalModels.jetStepSpace z R₁)) := by
  rw [sum_local_defect_eq hu, ← sum_log_padicVal_eq_log hu, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ℓ hℓ => ?_
  rw [localValuationPairing, mul_assoc, ← mul_add]
  exact mul_le_mul_of_nonneg_left (local_defect_lower_bound ℓ d hΓ hy hz hR hg le top (by exact_mod_cast hu) dvd
    (Int.natCast_dvd_natCast.2 ((mem_primeDivisors hu).1 hℓ)))
    (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
end FourPointHeights
end AuxiliaryTheory
