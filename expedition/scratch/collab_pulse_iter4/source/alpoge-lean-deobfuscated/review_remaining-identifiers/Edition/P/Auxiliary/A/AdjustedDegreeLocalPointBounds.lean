/- Reading edition
Approximates the height minus a local point pairing by adjusted degrees of finite local
data. This yields a lower bound for −D plus pairing in terms of norm, and a combined
inequality for coprime triples.
-/

module
public import P.Auxiliary.T.TripleNormLimitAndShearStep
import P.Auxiliary.P.PrimeSupportWeightedDistances
import P.Auxiliary.F.FourPointChartConstruction
import P.Auxiliary.C.CoordinateFiltrationsAndIntegerSteps

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace AuxiliaryTheory.GrowthScaleModels

open MetricCone
namespace FinitePlace2
variable {R : GrowthScale} (S : FinitePlace2 R)

private theorem local_radius_nonneg_of_pos (τ : S.exists_geometric_base_change.LocalPointData) (hm : 0 < τ.m) : 0 ≤ τ.𝔞 :=
  (mul_nonneg (GrowthScale.ExpBounded.tendsto_log_div (τ.ok ⟨0, hm⟩).2.1).2 dist_nonneg).trans (τ.hNeBot4 ⟨0, hm⟩)

private theorem local_point_bound_nonneg (τ : S.exists_geometric_base_change.LocalPointData) : 0 ≤ τ.bound := by
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  · simp [HeightModel.LocalPointData.bound, hm]
  · exact mul_nonneg (by positivity) (local_radius_nonneg_of_pos S τ hm)

private theorem exists_disjoint_local_representatives (τ : S.exists_geometric_base_change.LocalPointData) :
    ∃ (g : ProjectiveVarieties2) (I : Fin τ.m → ℕ → Finset CoordSlot) (n : Fin τ.m → S.LocalSequence),
      (∀ i, Pairwise fun k k' => Disjoint (I k i) (I k' i)) ∧ ∀ k, S.IsBoundedVolumeZeroFamily (τ.u k) (n k) ∧
        S.point2 (τ.u k) (n k) = τ.pt k ∧ ∀ i, ∀ ℓ ∈ supportFunction (τ.u k i), ∀ h ∈ diagonal_equalizer_stable (agreeOn (I k i)),
          (g i * h * (g i)⁻¹) • n k i ℓ = n k i ℓ := by
  obtain ⟨H, ⟨g, I, hI, hH⟩, fix⟩ := τ.fixed
  let Γ : Fin τ.m → ℕ → Subgroup finiteRenamingGroup := fun k i =>
    (diagonal_equalizer_stable (agreeOn (I k i))).map (MulAut.conj (g i)).toMonoidHom
  choose n rowSchedule hCoeffBound15 hn using fun k => S.exists_fixed_representative (τ.ok k) (Γ k) (τ.pt k) fun h hh => by
    refine fix k h ?_
    rw [hH k]
    intro i ω m hm
    obtain ⟨x, hx, e⟩ := Subgroup.mem_map.1 (hh i)
    have : (g i)⁻¹ * h i * g i = x := by
      rw [← e]
      simp [mul_assoc]
    rw [this]
    exact PartitionPathRenaming.agree_on_iff.1 (hx ω) m hm
  exact ⟨g, I, n, hI, fun k => ⟨rowSchedule k, hCoeffBound15 k,
    fun i ℓ hℓ h hh => hn k i ℓ hℓ _ (Subgroup.mem_map.2 ⟨h, hh, rfl⟩)⟩⟩

private theorem constantLift_bounded_of_le {a c : ℕ → ℕ} (hc : R.ExpBounded (constantLift c)) (h : ∀ i, a i ≤ c i) :
    R.ExpBounded (constantLift a) := by
  obtain ⟨C, hC⟩ := hc
  exact ⟨C, hC.mono fun i hi => le_trans (by simpa using h i) hi⟩

private theorem eventually_le_sqrt_of_le_mul_lam (e : ℝ) :
    ∀ᶠ i in (R.U : Filter ℕ), ∀ r : ℝ, r ≤ e * S.lam i → r ≤ R.J i ^ (1 / 2 : ℝ) := by
  filter_upwards [S.eventually_scale_bounds2, R.eventually_mul_rpow_le_mul_rpow (|e| + 1) (show (1 / 20 : ℝ) < 1 / 2 by norm_num) one_pos]
    with i hs hr r h
  have hIndexJ : 0 ≤ R.J i ^ (1 / 20 : ℝ) := Real.rpow_nonneg (by linarith [hs.2.1]) _
  have := mul_le_mul_of_nonneg_left hs.2.2 (abs_nonneg e)
  nlinarith [le_abs_self e, hs.1]

theorem exists_adjusted_degree_approximation (τ : S.exists_geometric_base_change.LocalPointData) : ∃ ν : ℕ → ArithmeticModel.LocalPointData S.A,
    (∀ i, ∀ ℓ ∈ (ν i).supp, ∃ k, (ℓ : ℕ) ∣ τ.u k i) ∧
    (∀ (x : S.X) y, S.DegreeCompatible y x.1 → Tendsto (fun i => S.d.adjustedD (ν i) (y i) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (S.ht y - τ.weightedBusemannSlopeSum x))) ∧
    ∀ (y : ℕ → S.A.M.F) (ρ : ℕ → ℕ) (c ε : ℝ), 0 < ε → (∀ᶠ i in (R.U : Filter ℕ), S.A.isFiniteBasic (y i) ∧
      LocalModels.IsIntegerStep (y i) (ρ i) ∧ (ρ i : ℝ) ≤ R.J i ^ (1 / 2 : ℝ) ∧ MetricCone.norm2 (y i).center2 ≤ c * S.lam i) →
      ∀ᶠ i in (R.U : Filter ℕ), -S.d.adjustedD (ν i) (y i) ≤ (τ.bound * c + ε) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
  classical
  obtain ⟨g, I, n, hI, hn⟩ := exists_disjoint_local_representatives S τ
  rcases Nat.eq_zero_or_pos τ.m with hm | hm
  ·
    have : IsEmpty (Fin τ.m) := hm ▸ inferInstance
    have e : ∀ y, S.d.adjustedD (ArithmeticModel.LocalPointData.triv S.A) y = S.d.D y := fun y => by
      simp [DegreeTheory.adjustedD, ArithmeticModel.LocalPointData.triv]
    have hLocalZero2 : ∀ x, τ.weightedBusemannSlopeSum x = 0 := fun x => by simp [HeightModel.LocalPointData.weightedBusemannSlopeSum]
    have hBoundZero : τ.bound = 0 := by simp [HeightModel.LocalPointData.bound, hm]
    refine ⟨fun _ => ArithmeticModel.LocalPointData.triv S.A, fun i ℓ hℓ => absurd hℓ (Finset.notMem_empty _),
      fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
    · simpa [e, hLocalZero2] using (IsAdmissibleExtension.tendsto_height_and_nonneg rep.1).1
    · filter_upwards [S.eventually_pos_lam_sq_mul_J, h] with i hs hi
      rw [e, hBoundZero, zero_mul, zero_add]
      nlinarith [S.d.D_nonneg hi.1]
  choose ν blockIndex4 hsupp hIndexEq21 hsum using fun i =>
    exists_local_data_of_coprime_blocks hm (fun k => τ.u k i) (fun k => n k i) fun k ℓ => (hn k).1.1 i ℓ
  have hCoprimeEventually : ∀ᶠ i in (R.U : Filter ℕ), Pairwise fun k k' => Nat.Coprime (τ.u k i) (τ.u k' i) := by
    have hEventually36 : ∀ k k' : Fin τ.m, ∀ᶠ i in (R.U : Filter ℕ), k ≠ k' →
        Nat.Coprime (τ.u k i) (τ.u k' i) := fun k k' => by
        by_cases e : k = k'
        · exact .of_forall fun _ h' => absurd e h'
        · exact (show ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (τ.u k' i) from τ.hDisjoint7 e).mono
            fun _ hi _ => hi
    filter_upwards [Filter.eventually_all.2 fun k => Filter.eventually_all.2 (hEventually36 k)]
      with i hi k k' e
    exact hi k k' e
  refine ⟨ν, fun i ℓ hℓ => ⟨blockIndex4 i ℓ, Nat.dvd_of_mem_primeFactors (mem_support_iff_mem_primeFactors.1 (hsupp i ℓ hℓ))⟩,
    fun x y rep => ?_, fun y ρ c ε hε h => ?_⟩
  ·
    have hEventually36 : ∀ k, Tendsto
        (fun i => (∑ ℓ ∈ supportFunction (τ.u k i), Real.log ℓ * (S.A.pl ℓ).b (y i) (n k i ℓ)) /
          ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
        (𝓝 ((Place2.fin (τ.u k)).depth R * S.exists_geometric_base_change.busemannSlope _ x (τ.pt k))) := fun k => by
      rw [← (hn k).2.1]
      exact S.tendsto_normalized_busemann_sum (τ.ok k) rep (hn k).1
    have lim := (IsAdmissibleExtension.tendsto_height_and_nonneg rep.1).1.sub (tendsto_finsetSum Finset.univ fun k _ => hEventually36 k)
    unfold HeightModel.LocalPointData.weightedBusemannSlopeSum
    refine lim.congr' (hCoprimeEventually.mono fun i hi => ?_)
    have split := hsum i hi (fun ℓ p => Real.log ℓ * (S.A.pl ℓ).b (y i) p)
    dsimp only
    unfold DegreeTheory.adjustedD
    rw [split, sub_div, Finset.sum_div]
  ·
    have hNeBot4 := local_radius_nonneg_of_pos S τ hm
    have hK : 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| := by positivity
    obtain ⟨η, hη, hEtaBound⟩ : ∃ η : ℝ, 0 < η ∧ η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c|) ≤ ε / 2 := by
      refine ⟨ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1), by positivity, ?_⟩
      have := div_mul_cancel₀ (ε / 2) (show 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1 ≠ 0 by linarith)
      nlinarith [show 0 < ε / 2 / (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * |c| + 1) by positivity]
    have sizes : ∀ᶠ i in (R.U : Filter ℕ), ∀ k,
        ∑ ℓ ∈ supportFunction (τ.u k i), dist (n k i ℓ) ImportedChain.o * Real.log ℓ ≤
          (τ.𝔞 + η) * (S.lam i * R.J i) :=
      Filter.eventually_all.2 fun k => S.weighted_dist_sum_le (τ.ok k) (hn k).1
        (by rw [(hn k).2.1]; exact lt_of_le_of_lt (τ.hNeBot4 k) (by linarith))
    filter_upwards [sizes, h, S.eventually_scale_bounds2, S.eventually_pos_lam_sq_mul_J,
      S.eventually_radius_log_le_height_scale (C := S.c₀ * (τ.m : ℝ) ^ (3 / 2 : ℝ)) (B := τ.m) (a := τ.𝔞 + η) (ε := ε / 2)
        (mul_nonneg S.hA.nonneg (by positivity)) (by positivity) (by linarith) (by linarith)]
      with i hAtomCount2 hi hScaled8 hs hErrBound12
    have fix : ∀ ℓ ∈ (ν i).supp, ∀ h ∈ diagonal_equalizer_stable (agreeOn (I (blockIndex4 i ℓ) i)),
        (g i * h * (g i)⁻¹) • (ν i).n ℓ = (ν i).n ℓ := fun ℓ hℓ h hh => by
      rw [hIndexEq21 i ℓ]
      exact (hn _).2.2 i ℓ (hsupp i ℓ hℓ) h hh
    have size : ∀ k, ∑ ℓ ∈ (ν i).supp with blockIndex4 i ℓ = k, dist ((ν i).n ℓ) ImportedChain.o * Real.log ℓ ≤
        (τ.𝔞 + η) * (S.lam i * R.J i) := fun k => by
      calc _ = ∑ ℓ ∈ (ν i).supp with blockIndex4 i ℓ = k, dist (n k i ℓ) ImportedChain.o * Real.log ℓ :=
            Finset.sum_congr rfl fun ℓ hℓ => by rw [hIndexEq21 i ℓ, (Finset.mem_filter.1 hℓ).2]
        _ ≤ ∑ ℓ ∈ supportFunction (τ.u k i), dist (n k i ℓ) ImportedChain.o * Real.log ℓ :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun ℓ hℓ => (Finset.mem_filter.1 hℓ).2 ▸ hsupp i ℓ (Finset.mem_filter.1 hℓ).1)
              fun ℓ _ _ => mul_nonneg dist_nonneg (Real.log_natCast_nonneg _)
        _ ≤ _ := hAtomCount2 k
    have law := S.hA.disjointBlock τ.m (fun k => I k i) (g i) (ν i) (blockIndex4 i)
      ((τ.𝔞 + η) * (S.lam i * R.J i)) (hI i) fix size (y i) (ρ i) hi.1 hi.2.1
    have err := hErrBound12 (ρ i) (Nat.cast_nonneg _) hi.2.2.1
    have hLamJNonneg : 0 ≤ (S.lam i : ℝ) * R.J i := mul_nonneg (Nat.cast_nonneg _) (by linarith [hScaled8.2.1])
    have t1 := mul_le_mul_of_nonneg_left hi.2.2.2
      (show 0 ≤ 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) by positivity)
    have t2 : η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) ≤ ε / 2 :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self c) (by positivity)) hη.le) hEtaBound
    have hMulLe := mul_le_mul_of_nonneg_right t2 hs.le
    have hRearrange : 5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * ((τ.𝔞 + η) * (S.lam i * R.J i)) * (c * S.lam i) =
        τ.bound * c * ((S.lam i : ℝ) ^ 2 * R.J i) +
          η * (5 * (τ.m : ℝ) ^ (3 / 4 : ℝ) * c) * ((S.lam i : ℝ) ^ 2 * R.J i) := by
      simp only [HeightModel.LocalPointData.bound]
      ring
    nlinarith

theorem hSignSq (τ : S.exists_geometric_base_change.LocalPointData) (x : S.X) : -S.D x + τ.weightedBusemannSlopeSum x ≤ τ.bound * norm2 x := by
  obtain ⟨ν, -, lim, le⟩ := S.exists_adjusted_degree_approximation τ
  have hb := local_point_bound_nonneg S τ
  have bdd : ∀ (A : ℝ≥0) (x : S.X), x ∈ S.boundedStepPoints A → -S.D x + τ.weightedBusemannSlopeSum x ≤ τ.bound * norm2 x := by
    intro A x hx
    obtain ⟨y, rep, ht, hRepEq⟩ := S.exists_integerStep_rep_ht_eq_D hx
    refine le_of_forall_pos_le_add fun η hη => ?_
    have hδ : 0 < η / (τ.bound + 1) := by positivity
    have hc : norm2 x < norm2 x + η / (τ.bound + 1) := lt_add_of_pos_right _ hδ
    have ev := le y (fun i => ⌈(A : ℝ) * S.lam i⌉₊) (norm2 x + η / (τ.bound + 1))
      (η / (τ.bound + 1)) hδ (by
      filter_upwards [S.eventually_le_sqrt_of_le_mul_lam (A + 1), S.eventually_le_mul_lambda_of_tendsto (DegreeCompatible.tendsto_scaled_norm rep).2.1 hc, S.eventually_scale_bounds2]
        with i hr hn hs
      refine ⟨rep.1.fin i, hRepEq i, hr _ ?_, hn⟩
      have := Nat.ceil_lt_add_one (show 0 ≤ (A : ℝ) * S.lam i by positivity)
      nlinarith [hs.1])
    have lim' := le_of_tendsto (lim x y rep).neg (by
      filter_upwards [ev, S.eventually_pos_lam_sq_mul_J] with i hi hs
      rw [← neg_div, div_le_iff₀ hs]
      exact hi)
    have e : τ.bound * (η / (τ.bound + 1)) + η / (τ.bound + 1) = η := by
      field_simp
    rw [ht] at lim'
    nlinarith
  have cont : Continuous τ.weightedBusemannSlopeSum := by
    unfold HeightModel.LocalPointData.weightedBusemannSlopeSum
    refine continuous_finsetSum _ fun a _ => continuous_const.mul ?_
    have L := S.additionLawsExistIff (τ.ok a)
    refine (LipschitzWith.of_dist_le' (K := dist (τ.pt a) ((S.stageFactor _).ν 0))
      fun x z => ?_).continuous
    have h1 := L.abs_pairing_sub_le_of_volume_zero x z (τ.pt a) ((S.stageFactor _).ν 0)
    have h2 := L.abs_pairing_sub_le_of_volume_zero z x (τ.pt a) ((S.stageFactor _).ν 0)
    rw [L.slopeAtBase, L.slopeAtBase] at h1 h2
    change dist ((S.stageFactor (Place2.fin (τ.u a))).busemannSlope x (τ.pt a))
      ((S.stageFactor (Place2.fin (τ.u a))).busemannSlope z (τ.pt a)) ≤ _
    rw [Real.dist_eq, abs_le]
    rw [dist_comm z x] at h2
    constructor <;> linarith
  have key : ∀ a : ℝ≥0, -S.D x + τ.weightedBusemannSlopeSum x ≤
      τ.bound * norm2 x + (τ.weightedBusemannSlopeSum x - τ.weightedBusemannSlopeSum (S.truncate2 a x)) := fun a => by
    have := bdd _ _ (show S.truncate2 a x ∈ S.boundedStepPoints (2 * a) from S.truncate_mem_boundedStepSet a x.1 x.2)
    nlinarith [S.D_truncate_le2 a x, mul_le_mul_of_nonneg_left (S.norm_truncate_le a x) hb]
  have hTendsto : Tendsto (fun a : ℝ≥0 => τ.bound * norm2 x + (τ.weightedBusemannSlopeSum x - τ.weightedBusemannSlopeSum (S.truncate2 a x))) atTop
      (𝓝 (τ.bound * norm2 x)) := by
    have := (tendsto_const_nhds (x := τ.bound * norm2 x)).add
      ((tendsto_const_nhds (x := τ.weightedBusemannSlopeSum x)).sub ((cont.tendsto x).comp (S.tendsto_truncate2 x)))
    rw [sub_self, add_zero] at this
    exact this
  exact ge_of_tendsto hTendsto (.of_forall key)

theorem span_le2 {a b c : ℕ → ℕ} (h : ∀ i, 0 < a i ∧ a i ≤ b i ∧ a i + b i = c i ∧ Nat.Coprime (a i) (b i))
    (hc : R.ExpBounded (constantLift c)) : ∀ (τ : S.exists_geometric_base_change.LocalPointData) (A₀ A₁ : ℝ≥0) (z₀ z₁ zLast y : S.X),
    (∀ k, ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (τ.u k i) (a i * b i * c i * (a i + c i))) →
    z₀ ∈ S.boundedStepPoints A₀ → z₁ ∈ S.boundedStepPoints A₀ → zLast ∈ S.boundedStepPoints A₀ → y ∈ S.boundedStepPoints A₁ →
    -S.D y + τ.weightedBusemannSlopeSum y + S.normalizedPairLimit a y z₀ + S.normalizedPairLimit b y z₁ + S.normalizedPairLimit c y zLast + S.logRatioPairing a c y z₀ ≤
      (Place2.fin c).depth R * (norm2 y * (S.tripleNormLimit z₀ z₁ zLast + norm2 y) + 9 * A₁ ^ 2) +
      ((S.D z₀ - τ.weightedBusemannSlopeSum z₀) + (S.D z₁ - τ.weightedBusemannSlopeSum z₁) + (S.D zLast - τ.weightedBusemannSlopeSum zLast)) + 2 * (3 * A₀ + A₁) * τ.bound := by
  intro τ A₀ A₁ z₀ z₁ zLast y hcop h₀ h₁ hi hy
  have hac : ∀ i, 0 < a i ∧ a i ≤ c i := fun i => ⟨(h i).1, (h i).2.2.1 ▸ Nat.le_add_right _ _⟩
  have ha : R.ExpBounded (constantLift a) := constantLift_bounded_of_le hc fun i => (hac i).2
  have hb : R.ExpBounded (constantLift b) := constantLift_bounded_of_le hc fun i => (h i).2.2.1 ▸ Nat.le_add_left _ _
  have hBound := local_point_bound_nonneg S τ
  obtain ⟨ν, hsupp, lim, le⟩ := S.exists_adjusted_degree_approximation τ
  obtain ⟨w₀, r₀, e₀, l₀⟩ := S.exists_integerStep_rep_ht_eq_D h₀
  obtain ⟨w₁, r₁, e₁, l₁⟩ := S.exists_integerStep_rep_ht_eq_D h₁
  obtain ⟨wi, hWiRep, hWiEval, li⟩ := S.exists_integerStep_rep_ht_eq_D hi
  obtain ⟨v, hvRep, ev, lv⟩ := S.exists_integerStep_rep_ht_eq_D hy
  set ρ₀ : ℕ → ℕ := fun i => max 1 ⌈(A₀ : ℝ) * S.lam i⌉₊
  set ρ₁ : ℕ → ℕ := fun i => max 1 ⌈(A₁ : ℝ) * S.lam i⌉₊
  choose h' hRelFinite extendedStep hNormSq4 bound using fun i =>
    exists_four_point_auxiliary S.hA.fourPointAbc (h i) (le_max_left 1 _) (le_max_left 1 _)
      (z₀ := w₀ i) (z₁ := w₁ i) (zLast := wi i) (y := v i) (ρ₀ := ρ₀ i) (ρ₁ := ρ₁ i)
      (fun k => by fin_cases k; exacts [r₀.1.fin i, r₁.1.fin i, hWiRep.1.fin i, hvRep.1.fin i])
      (fun k => by
        fin_cases k
        exacts [LocalModels.IsIntegerStep.mono (l₀ i) (le_max_right _ _),
          LocalModels.IsIntegerStep.mono (l₁ i) (le_max_right _ _),
          LocalModels.IsIntegerStep.mono (li i) (le_max_right _ _), LocalModels.IsIntegerStep.mono (lv i) (le_max_right _ _)]) (ν i)
  have off : ∀ᶠ i in (R.U : Filter ℕ), ∀ ℓ ∈ (ν i).supp,
      ¬ (ℓ : ℕ) ∣ a i * b i * c i * (a i + c i) := by
    filter_upwards [Filter.eventually_all.2 hcop] with i hi ℓ hℓ hd
    obtain ⟨k, hk⟩ := hsupp i ℓ hℓ
    exact ℓ.2.ne_one (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left hk (hi k)) hd)
  have hρ : ∀ᶠ i in (R.U : Filter ℕ), LocalModels.IsIntegerStep (v i) (ρ₁ i) ∧ LocalModels.IsIntegerStep (w₀ i) (ρ₀ i) ∧
      (ρ₁ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i ∧ (ρ₀ i : ℝ) ≤ (A₀ + A₁ + 1 : ℝ) * S.lam i := by
    filter_upwards [S.eventually_le_mul_lambda_of_tendsto (S.tendsto_normalized_rounded_radius A₁)
        (show (A₁ : ℝ) < A₀ + A₁ + 1 by linarith [A₀.coe_nonneg]),
      S.eventually_le_mul_lambda_of_tendsto (S.tendsto_normalized_rounded_radius A₀) (show (A₀ : ℝ) < A₀ + A₁ + 1 by linarith [A₁.coe_nonneg])]
      with i h1 h2
    exact ⟨LocalModels.IsIntegerStep.mono (lv i) (le_max_right _ _), LocalModels.IsIntegerStep.mono (l₀ i) (le_max_right _ _),
      h1, h2⟩
  have sF : Tendsto (fun i => (-S.d.adjustedD (ν i) (v i) + S.A.valuationPairingSum (a i) (v i) (w₀ i) +
      S.A.valuationPairingSum (b i) (v i) (w₁ i) + S.A.valuationPairingSum (c i) (v i) (wi i) +
      S.d.laurentVolumeCorrection (v i) (w₀ i) (ρ₁ i) (ρ₀ i) (c i / a i)) / ((S.lam i : ℝ) ^ 2 * R.J i))
      (R.U : Filter ℕ) (𝓝 (-(S.ht v - τ.weightedBusemannSlopeSum y) + S.normalizedPairLimit a y z₀ + S.normalizedPairLimit b y z₁ +
        S.normalizedPairLimit c y zLast + S.logRatioPairing a c y z₀)) :=
    (((((lim y v hvRep).neg.add (S.tendsto_finitePair_limit ha hvRep r₀)).add (S.tendsto_finitePair_limit hb hvRep r₁)).add
      (S.tendsto_finitePair_limit hc hvRep hWiRep)).add (S.tendsto_laurent_correction_limit hac hc hvRep r₀ hρ)).congr fun i => by ring
  have inner : Tendsto (fun i => MetricCone.norm2 (v i).center2 / S.lam i *
      (MetricCone.norm2 (S.degree_blockSum_ge (w₀ i) (w₁ i) (wi i)) / S.lam i + MetricCone.norm2 (v i) / S.lam i) +
      9 * ((ρ₁ i : ℝ) / S.lam i) ^ 2) (R.U : Filter ℕ)
      (𝓝 (norm2 y * (S.tripleNormLimit z₀ z₁ zLast + norm2 y) + 9 * (A₁ : ℝ) ^ 2)) :=
    ((DegreeCompatible.tendsto_scaled_norm hvRep).2.1.mul ((S.tendsto_tripleNormLimit r₀ r₁ hWiRep).add (DegreeCompatible.tendsto_scaled_norm hvRep).1)).add
      (((S.tendsto_normalized_rounded_radius A₁).pow 2).const_mul 9)
  have hLogTendsto : Tendsto (fun i => (Real.log (c i) * (MetricCone.norm2 (v i).center2 *
      (MetricCone.norm2 (S.degree_blockSum_ge (w₀ i) (w₁ i) (wi i)) + MetricCone.norm2 (v i)) + 9 * (ρ₁ i : ℝ) ^ 2) +
      (S.d.adjustedD (ν i) (w₀ i) + S.d.adjustedD (ν i) (w₁ i) + S.d.adjustedD (ν i) (wi i))) /
      ((S.lam i : ℝ) ^ 2 * R.J i)) (R.U : Filter ℕ)
      (𝓝 ((Place2.fin c).depth R * (norm2 y * (S.tripleNormLimit z₀ z₁ zLast + norm2 y) + 9 * (A₁ : ℝ) ^ 2) +
        ((S.ht w₀ - τ.weightedBusemannSlopeSum z₀) + (S.ht w₁ - τ.weightedBusemannSlopeSum z₁) + (S.ht wi - τ.weightedBusemannSlopeSum zLast)))) := by
    refine (((GrowthScale.ExpBounded.tendsto_log_div hc).1.mul inner).add
      (((lim z₀ w₀ r₀).add (lim z₁ w₁ r₁)).add (lim zLast wi hWiRep))).congr' ?_
    filter_upwards [S.eventually_scale_bounds2] with i hs
    have : (S.lam i : ℝ) ≠ 0 := by linarith [hs.1]
    have : R.J i ≠ 0 := by linarith [hs.2.1]
    field_simp
  refine le_of_forall_pos_le_add fun η hη => ?_
  set K := 3 * (A₀ : ℝ) + A₁
  have hK0 : 0 ≤ K := by positivity
  obtain ⟨δ, hδ, hBoundDelta⟩ : ∃ δ : ℝ, 0 < δ ∧ τ.bound * δ ≤ η / 4 := by
    refine ⟨η / 4 / (τ.bound + 1), by positivity, ?_⟩
    have := div_mul_cancel₀ (η / 4) (show τ.bound + 1 ≠ 0 by linarith)
    nlinarith [show 0 < η / 4 / (τ.bound + 1) by positivity]
  have range : ∀ᶠ i in (R.U : Filter ℕ), ((3 * ρ₀ i + ρ₁ i : ℕ) : ℝ) ≤ (K + δ) * S.lam i :=
    S.eventually_le_mul_lambda_of_tendsto ((((S.tendsto_normalized_rounded_radius A₀).const_mul 3).add (S.tendsto_normalized_rounded_radius A₁)).congr fun i => by
      simp only [ρ₀, ρ₁]
      push_cast
      ring) (by linarith)
  have hLe := le h' (fun i => 3 * ρ₀ i + ρ₁ i) (K + δ) (η / 4) (by positivity) (by
    filter_upwards [range, S.eventually_le_sqrt_of_le_mul_lam (K + δ)] with i hr hIndexJ
    exact ⟨hRelFinite i, extendedStep i, hIndexJ _ hr, (hNormSq4 i).trans hr⟩)
  have lim' := le_of_tendsto_of_tendsto sF
      ((hLogTendsto.add_const (τ.bound * (K + δ) + η / 4)).add_const (η / 4)) (by
    filter_upwards [off, hLe, S.eventually_cubic_log_le_height_scale (C := S.c₀) (e := K + δ) S.hA.nonneg
        (show 0 < η / 4 by positivity), range, S.eventually_pos_lam_sq_mul_J]
      with i ho he hE hr hs
    have key := bound i ho
    have err := hE _ (Nat.cast_nonneg _) hr
    rw [div_le_iff₀ hs, add_mul, add_mul, div_mul_cancel₀ _ hs.ne']
    refine le_trans key ?_
    unfold FinitePlace2.degree_blockSum_ge
    linarith)
  rw [ev, e₀, e₁, hWiEval] at lim'
  nlinarith [mul_nonneg hBound hK0]

end FinitePlace2

end AuxiliaryTheory.GrowthScaleModels
