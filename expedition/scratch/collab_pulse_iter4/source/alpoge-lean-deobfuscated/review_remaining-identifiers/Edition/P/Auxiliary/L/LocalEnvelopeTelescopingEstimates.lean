/- Reading edition
Proves compatibility of tensor powers with integer vector maps and a telescoping bound
summing relative sizes of shifted unit joins along an increasing chain, which feeds a
local envelope estimate for standard schemes.
-/

module

public import P.Auxiliary.L.LocalEnvelopeColumnChainEstimates
public import P.Auxiliary.L.LocalPrimeRealizationEquivariance

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
namespace IntegerMatrix2
open SubmoduleModel SubmoduleModel.Sub

section Closed
variable {T : Closed2} {ρ : Type} [Fintype ρ]

theorem mapVector_mem (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) : U.mapVector v ∈ T.C ρ :=
  T.mapMem _ U h
theorem base_pow_mem_closed : T.o ∈ T.C Unit := by
  simpa only [Closed2.pow_unit] using Closed2.base_pow_mem_closed (T := T) (ι := Unit)
theorem tensorPow_mapVector (t : ℝ) (v : ρ → ℤ) {U : T.Sub Unit} (h : U ∈ T.C Unit) :
    T.scale2 t (U.mapVector v) = (T.scale2 t U).mapVector v :=
  Closed2.shift_map t _ h
theorem rel_joinShiftedUnit_eq_shifted_rel {P P' V : T.Sub ρ} (hP : T.isIntegralSaturated P) (hP' : T.isIntegralSaturated P') (hV : V ∈ T.C ρ)
    (hVo : V ≤ T.o.pow ρ)
    {φ ϑ : ℝ} (hφ : 0 ≤ φ) (hTheta13 : 0 ≤ ϑ) : T.rel P' (T.joinShiftedUnit ϑ (P ⊔ V)) =
      T.rel (T.scale2 φ P') (P ⊔ (T.scale2 φ V ⊔ T.scale2 (φ + ϑ) (T.o.pow ρ))) := by
  have ho := Closed2.base_pow_mem_closed (T := T) (ι := ρ)
  have hSupMem := (T.C ρ).sup_mem hP.1 hV
  rw [Closed2.joinShiftedUnit, ← Closed2.rel_tensor_self φ hP'.1 ((T.C ρ).sup_mem hSupMem (T.tensorPow_mem ϑ _ ho)),
    Closed2.shift_sup φ hSupMem (T.tensorPow_mem ϑ _ ho), Closed2.shift_sup φ hP.1 hV, ← Closed2.shift_add5 φ ϑ ho,
    sup_assoc]
  refine T.rel_eq_of_inf_eq ?_
  rw [← hP.2.2 φ hφ, inf_comm P, inf_sup_assoc_of_le P (sup_le ((Closed2.shift_le_shift_iff φ hV ho).2 hVo)
    (Closed2.shift_antitone (by linarith) ho)), ← inf_assoc,
    inf_eq_left.2 ((Closed2.shift_le_shift_iff φ hP'.1 ho).2 hP'.2.1)]
def low {n : ℕ} (P : T.Sub ρ) (V : Fin n → T.Sub ρ) (ϑ : ℝ) : T.Sub ρ :=
  (P ⊔ Finset.univ.sup fun i : Fin n => T.scale2 (ϑ * ((i : ℕ) + 1)) (V i)) ⊔
    T.scale2 (ϑ * (n + 1)) (T.o.pow ρ)

theorem sum_rel_le_rel_low {n : ℕ} {P : ℕ → T.Sub ρ} {V : Fin n → T.Sub ρ} (hP : ∀ k, T.isIntegralSaturated (P k))
    (mono : ∀ i k, i ≤ k → k ≤ n → P i ≤ P k) (hV : ∀ i, V i ∈ T.C ρ)
    (hVLe3 : ∀ i : Fin n, V i ≤ P (i + 1))
    {ϑ : ℝ} (hTheta13 : 0 ≤ ϑ) {B : T.Sub ρ} (hB : ∀ k ≤ n, T.scale2 (ϑ * k) (P k) ≤ B) :
    ∑ i : Fin n, T.rel (P (i + 1)) (T.joinShiftedUnit ϑ (P i ⊔ V i)) ≤ T.rel B (low (P 0) V ϑ) := by
  have ho := Closed2.base_pow_mem_closed (T := T) (ι := ρ)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → T.Sub ρ, F = fun k =>
      low (P 0) V ϑ ⊔ (Finset.range k).sup fun j => T.scale2 (ϑ * ((j : ℝ) + 1)) (P (j + 1)) := ⟨_, rfl⟩
  have hFs : ∀ k, F (k + 1) = F k ⊔ T.scale2 (ϑ * ((k : ℝ) + 1)) (P (k + 1)) := fun k => by
    simp only [hF, Finset.range_add_one, Finset.sup_insert]
    ac_rfl
  have hmono : Monotone F := monotone_nat_of_le_succ fun k => by rw [hFs]; exact le_sup_left
  have h0 : F 0 = low (P 0) V ϑ := by simp [hF]
  have hlast : F n ≤ B ⊔ low (P 0) V ϑ := by
    rw [hF]
    exact sup_le le_sup_right (Finset.sup_le fun j hj =>
      le_sup_of_le_left (by exact_mod_cast hB (j + 1) (Finset.mem_range.1 hj)))
  have hRelLe : ∀ i : Fin n, T.rel (P (i + 1)) (T.joinShiftedUnit ϑ (P i ⊔ V i)) ≤ T.rel (F (i + 1)) (F i) := by
    intro i
    have hi : (i : ℕ) < n := i.2
    have hφ : 0 ≤ ϑ * (((i : ℕ) : ℝ) + 1) := mul_nonneg hTheta13 (by positivity)
    have hCastSuccLeN : (((i : ℕ) : ℝ) + 1) ≤ n := by exact_mod_cast hi
    rw [rel_joinShiftedUnit_eq_shifted_rel (hP i) (hP (i + 1)) (hV i) ((hVLe3 i).trans (hP _).2.1) hφ hTheta13, hFs,
      sup_comm (F _), T.rel_sup_left]
    refine T.rel_anti_right _ ?_
    rw [hF]
    simp only [low]
    refine sup_le (sup_le (sup_le ?_ (Finset.sup_le fun j _ => ?_)) ?_)
      (Finset.sup_le fun j hj => ?_)
    · exact le_sup_of_le_left (mono 0 i (Nat.zero_le _) hi.le)
    · rcases lt_trichotomy (j : ℕ) i with h | h | h
      · refine le_sup_of_le_left ((T.pow_le_pow_of_le _ (mul_nonneg hTheta13 (by positivity)) _ (hV j)).trans
          ((hVLe3 j).trans (mono _ _ (by omega) hi.le)))
      · obtain rfl : j = i := Fin.ext h
        exact le_sup_of_le_right le_sup_left
      · have hji : ((i : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast h
        refine le_sup_of_le_right (le_sup_of_le_right
          (((Closed2.shift_le_shift_iff _ (hV j) ho).2 ((hVLe3 j).trans (hP _).2.1)).trans
            (Closed2.shift_antitone ?_ ho)))
        nlinarith
    · exact le_sup_of_le_right (le_sup_of_le_right (Closed2.shift_antitone (by nlinarith) ho))
    · have hj' := Finset.mem_range.1 hj
      exact le_sup_of_le_left ((T.pow_le_pow_of_le _ (mul_nonneg hTheta13 (by positivity)) _ (hP _).1).trans
        (mono _ _ (by omega) hi.le))
  refine (Finset.sum_le_sum fun i _ => hRelLe i).trans ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => T.rel (F (i + 1)) (F i)) n, sum_rel_succ_eq_rel _ hmono n, h0,
    ← T.rel_sup_left B]
  exact T.rel_mono_left hlast _
theorem mapVector_frobeniusLift_le {M : FiniteRankModel.{0} ℚ} (b : PlaceEmbedding M T) (v : ρ → ℤ) (U : M.Sub Unit) :
    (b.placeImage U).mapVector v ≤ b.placeImage (U.mapVector fun j => (v j : ℚ)) :=
  b.map (Matrix.of fun j _ => v j) U
end Closed

variable {Z : Full2} {ℓ : ℕ} (hℓ : ℓ.Prime) (D : Z.Local2 ℓ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ]

theorem J_eq_integratedStepDimension {s : PathScheme CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) :
    Z.J s = integratedStepDimension s.v (fun i => Z.F (s.x i)) s.β :=
  ((integrated_column_dimension_eq_integral Z.F s).symm.trans (Z.rep.deg s hs)).symm
include hℓ in
theorem exists_tower_bound_with_rel_eq {s : PathScheme CoordSlot ρ κ} (hs : s.IsStandard PartitionPath.IsFinitelyAdapted) : ∃ B : D.R.T.Sub ρ,
    (∀ a, D.R.T.scale2 (-a) (D.placeEmbedding.placeImage (towerSpan s.v (fun i => Z.F (s.x i)) s.β a)) ≤ B) ∧
    D.R.T.rel B (columnImageSpan s.v fun i => D.R.T.scale2 (-s.β i) (D.R.U (s.x i))) =
      ENNReal.ofReal (Z.J s - Z.Δ ℓ s) := by
  obtain ⟨A, hA⟩ : ∃ A : ℝ → D.R.T.Sub ρ,
      A = fun a => D.placeEmbedding.placeImage (towerSpan s.v (fun i => Z.F (s.x i)) s.β a) := ⟨_, rfl⟩
  have pure : ∀ a, D.R.T.isIntegralSaturated (A a) := fun a => by rw [hA]; exact (D.placeEmbedding.pure _).1
  have anti : Antitone A := fun a a' h => by
    rw [hA]; exact D.placeEmbedding.placeImage.monotone (antitone_shifted_span _ _ _ h)
  have rk : ∀ b, D.R.T.growthRate (A b) - (if b < 0 then (Fintype.card ρ : ℝ) else 0) =
      normalizedStepDimension s.v (fun i => Z.F (s.x i)) s.β b := fun b => by
    rw [IntegerMatrix2.integrand_eq_dim_sub_rank, hA, (D.placeEmbedding.pure _).2]
  have int : Integrable fun b => D.R.T.growthRate (A b) - if b < 0 then (Fintype.card ρ : ℝ) else 0 := by
    simpa only [rk] using integrable_centered_column_dim Z.rep.mass hs.2 (fun i => Z.F (s.x i)) s.β
  obtain ⟨n, hn, sup, volume3⟩ := Closed2.exists_lub_volume_eq_integral pure anti int
  have hNMem : n ∈ D.R.T.C ρ := D.R.T.closure3 ρ hn
  refine ⟨n, fun a => by simpa only [hA] using sup.2.1 _ ⟨a, rfl⟩, ?_⟩
  have hU : ∀ i, D.R.U (s.x i) ∈ D.R.T.C Unit := fun i => D.R.mem _ (hs.1 i)
  have le : columnImageSpan s.v (fun i => D.R.T.scale2 (-s.β i) (D.R.U (s.x i))) ≤ n := by
    refine le_of_component_bounds fun i => ?_
    have hx := hs.1 i
    have csup := D.R.isClosedLUB_shifted_upper_rays chainClosure_reachable (Z.model.nestedBound_at_prime hℓ).additionLawsExistIff (Z.adapted_delta_condition_of_realization hℓ D.R) hx
    have mem : ∀ b, D.R.upperRay (s.x i) b ∈ D.R.T.C Unit := fun b => by
      rw [← D.place_step_eq _ b hx]
      exact (D.placeEmbedding.pure _).1.1
    have hn' := D.R.T.tensorPow_mem (s.β i) n hNMem
    have hLeTensorPow : (D.R.U (s.x i)).mapVector (fun j => s.v j i) ≤ D.R.T.scale2 (s.β i) n := by
      refine map_le_iff_le_comap2.2 ((csup.2.2 _ (D.R.T.inf_comap _ _ (hU i) _ hn')
        (Set.forall_mem_range.2 fun b => le_inf (csup.2.1 _ ⟨b, rfl⟩) (map_le_iff_le_comap2.1 ?_))).trans
          inf_le_right)
      change (D.R.T.scale2 (-b) (D.R.upperRay (s.x i) b)).mapVector (fun j => s.v j i) ≤ _
      have col : (D.R.upperRay (s.x i) b).mapVector (fun j => s.v j i) ≤ A (b + s.β i) := by
        rw [← D.place_step_eq _ b hx, hA]
        refine (mapVector_frobeniusLift_le D.placeEmbedding _ _).trans (D.placeEmbedding.placeImage.monotone ?_)
        simpa only [add_sub_cancel_right] using
          column_step_le_shifted_span s.v (fun i => Z.F (s.x i)) s.β (b + s.β i) i
      rw [← tensorPow_mapVector (-b) _ (mem b)]
      refine ((Closed2.shift_le_shift_iff _ (mapVector_mem _ (mem b)) (pure _).1).2 col).trans ?_
      rw [show -b = s.β i + -(b + s.β i) by ring, Closed2.shift_add5 _ _ (pure _).1]
      exact (Closed2.shift_le_shift_iff _ (D.R.T.tensorPow_mem _ _ (pure _).1) hNMem).2 (sup.2.1 _ ⟨_, rfl⟩)
    have hTensorPowLe := (Closed2.shift_le_shift_iff (-s.β i) (mapVector_mem _ (hU i)) hn').2 hLeTensorPow
    rw [← Closed2.shift_add5 _ _ hNMem, neg_add_cancel, Closed2.shift_zero hNMem] at hTensorPowLe
    exact (tensorPow_mapVector _ _ (hU i)).ge.trans hTensorPowLe
  have hFamilyMemL : columnImageSpan s.v (fun i => D.R.T.scale2 (-s.β i) (D.R.U (s.x i))) ∈ D.R.T.L ρ :=
    D.R.T.toMeasuredLattice.combine_mem (rightInvertible_of_basis_columns hs.2) fun i => Closed2.shift_mem_lattice _ (D.R.U_mem_lattice (hs.1 i))
  have hvol : D.R.T.toMeasuredLattice.volume3 n = Z.J s := by
    rw [volume3, J_eq_integratedStepDimension hs, integratedStepDimension]
    exact integral_congr_ae (Filter.Eventually.of_forall rk)
  have fin : D.R.T.rel n (columnImageSpan s.v fun i => D.R.T.scale2 (-s.β i) (D.R.U (s.x i))) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨(D.R.T.fin n hn).1, (D.R.T.fin _ hFamilyMemL).2⟩)
      (D.R.T.rel_triangle _ _ _)
  have e := Closed2.stepIndex_eq_volume_sub hn hFamilyMemL
  rw [Closed2.stepIndex, D.R.T.rel_eq_zero_of_le le, ENNReal.toReal_zero, sub_zero, hvol, D.R.value s hs] at e
  rw [← e, ENNReal.ofReal_toReal fin]
end IntegerMatrix2
end AuxiliaryTheory
