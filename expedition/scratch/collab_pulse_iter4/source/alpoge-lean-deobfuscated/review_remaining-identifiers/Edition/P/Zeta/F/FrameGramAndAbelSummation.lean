/- Reading edition
Proves row operation and triangular invariance of frame combinations for height ordered
weights, Abel summation identities for double sums, and computes Gram pairings of
translated frame combinations as profile pairings.
-/

module

public import P.Zeta.S.ShellPointTriangularInvariance
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.Zeta.W.WittOrbitLineSpecifications
public import P.Zeta.S.ScaledConeTelescoping
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.P.PrincipalUnitDiagonalReduction
public import P.ZeroEstimates.S.StepProfileWeightsAndBlockInner

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.FrameGramIdentities2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.Rational2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n r : ℕ}

theorem is_frame_of_unit_det {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)} (hw : IsUnit w.det) : HasIndependentResidueRows w :=
  ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 hw

def IsHeightOrdered (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), γ ≤ α → ∀ k,
    AuxiliaryTheory.GrowthScaleModels.level2 (fun j => a (α, j)) k ≤ AuxiliaryTheory.GrowthScaleModels.level2 (fun j => a (γ, j)) k

variable {ζ : AuxiliaryTheory.GrowthScaleModels.PrimePowerCombination W n} {ξ : WittMatrixFiltrationFamily W n} {κ : ℝ} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ n)}

theorem row_op_det_and_frame_comb (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) (hDataZ : Uniform2 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : IsHeightOrdered a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → WittRing2 p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, γ < α) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have hIndexOrder : γ < α := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have hNonzero : α ≠ γ := ne_of_gt hIndexOrder
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne hNonzero.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ hNonzero, hd]
    · have h := hξ.shearMatrix Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) hNonzero hDataZ (is_frame_of_unit_det hw')
        (fun k => ha α γ hIndexOrder.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem frame_comb_lower_triangular_mul (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) (hDataZ : Uniform2 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : IsHeightOrdered a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)} (hT : ∀ i j, i < j → T i j = 0)
    (hDiagUnit2 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let e : Fin (r + 1) → Fin (r + 1) → WittRing2 p := fun i j => ↑(hDiagUnit2 i).unit⁻¹ * T i j
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p) := fun s =>
    Matrix.of fun i => if i ∈ s then C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ else C i
  have hVExpand : ∀ s i, i ∈ s → V s i = C i + ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
    fun s i h => by simp only [V]; exact if_pos h
  have hVOutside : ∀ s i, i ∉ s → V s i = C i := fun s i h => by simp only [V]; exact if_neg h
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_min s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l
        rw [hVOutside ∅ i (Finset.notMem_empty i)]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s hMemLt ih
      have hα : α ∉ s := fun h => lt_irrefl α (hMemLt α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (· < α), e α γ • (V s) γ) := by
        ext i : 1
        rcases eq_or_ne i α with rfl | hi
        · rw [Matrix.updateRow_self, hVExpand _ i (Finset.mem_insert_self i s), hVOutside s i hα]
          have hsum : ∑ γ ∈ Finset.univ.filter (· < i), e i γ • V s γ =
              ∑ γ ∈ Finset.univ.filter (· < i), e i γ • C γ :=
            Finset.sum_congr rfl fun γ hγ => by
              rw [hVOutside s γ fun h => lt_asymm (Finset.mem_filter.1 hγ).2 (hMemLt γ h)]
          rw [hsum]
        · rw [Matrix.updateRow_ne hi]
          by_cases hs : i ∈ s
          · rw [hVExpand _ i (Finset.mem_insert_of_mem hs), hVExpand s i hs]
          · rw [hVOutside _ i (by simp [hi, hs]), hVOutside s i hs]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := row_op_det_and_frame_comb hξ hDataZ ha (w := V s) (by rw [hd]; exact hC) α (e α) _
        fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have hTMulC : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l
    rw [Matrix.mul_apply, Matrix.of_apply, hVExpand _ i (Finset.mem_univ i), Pi.add_apply, Finset.sum_apply,
      mul_add, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· < i)]
    have hA : ∑ j ∈ Finset.univ.filter (fun j => ¬ j < i), T i j * C j l = T i i * C i l := by
      refine Finset.sum_eq_single_of_mem i (by simp) fun j hj hji => ?_
      have : i < j := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) (Ne.symm hji)
      rw [hT i j this, zero_mul]
    have hB : ∑ γ ∈ Finset.univ.filter (· < i), T i i * (e i γ • C γ) l =
        ∑ j ∈ Finset.univ.filter (· < i), T i j * C j l := by
      refine Finset.sum_congr rfl fun γ _ => ?_
      simp only [e, Pi.smul_apply, smul_eq_mul]
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
    rw [hA, hB, add_comm]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [hTMulC]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) hDataZ (is_frame_of_unit_det (by rw [hfd]; exact hC)) hDiagUnit2
    _ = ξ Z C a := hfin

theorem telescope_antitone_diff_sum {f : ℕ → ℝ≥0} (hf : Antitone f) (l : ℕ) : ∀ n : ℕ,
    ∑ j ∈ Finset.range n, (if l ≤ j then f j - f (j + 1) else 0) = f l - f (max l n)
  | 0 => by rw [Finset.sum_range_zero, max_eq_left (Nat.zero_le l), tsub_self]
  | n + 1 => by
    rw [Finset.sum_range_succ, telescope_antitone_diff_sum hf l n]
    by_cases h : l ≤ n
    · rw [if_pos h, max_eq_right h, max_eq_right (by omega : l ≤ n + 1)]
      exact tsub_add_tsub_cancel (hf h) (hf (Nat.le_succ n))
    · rw [if_neg h, max_eq_left (by omega : n ≤ l), max_eq_left (by omega : n + 1 ≤ l), tsub_self, add_zero]

theorem shift_increment_profile_eq {m : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone (m + 1) c) (i : Fin (r + 1)) (l : ℕ) :
    AuxiliaryTheory.GrowthScaleModels.level2 (fun j : Fin (m + 1) => shiftIncrement (m + 1) c (i, j)) l = c i l := by
  have h := telescope_antitone_diff_sum (hc.1 i) l (m + 1)
  rw [hc.2 i (max l (m + 1)) (le_max_right l (m + 1)), tsub_zero] at h
  exact (Fin.sum_univ_eq_sum_range (fun j => if l ≤ j then c i j - c i (j + 1) else 0) (m + 1)).trans h

theorem exists_pos_indicator_in_window {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) :
    ∃ μ ∈ admissibleWindow p, 0 < indicatorWeight U μ := by
  by_contra hNonzero
  push_neg at hNonzero
  have h0 : indicatorWeight U = 0 := by
    funext μ
    by_cases hμ : μ ∈ U
    · exact le_antisymm (hNonzero μ (hUI hμ)) (by positivity)
    · simp [indicatorWeight, hμ]
  have h := ok.pos
  rw [h0] at h
  simp [logInner] at h

theorem height_ordered_of_dominated {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone (m + 1) c) (hfc : isModuliDominated p (windowProfileFamily2 c U)) :
    IsHeightOrdered (shiftIncrement (m + 1) c) := by
  intro α γ hIndexOrder k
  rw [shift_increment_profile_eq hc, shift_increment_profile_eq hc]
  obtain ⟨μ, hμ, hpos⟩ := exists_pos_indicator_in_window hUI ok
  have h := dominated_table_antitone_index hfc hIndexOrder k μ hμ
  simp only [windowProfileFamily2, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

theorem sum_range_ite_sub_succ (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, sum_range_ite_sub_succ f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem min_add_one_eq_sum_ite {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (hFLe6 : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [min_add_one_eq_sum_ite (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [sum_range_ite_sub_succ f i n hi', sum_range_ite_sub_succ g i n hi', hFLe6, hgn, sub_zero, sub_zero]

theorem fin_double_sum_abel (n : ℕ) (f g : ℕ → ℝ) (hFLe6 : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g hFLe6 hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end ZetaTheory.ProjectiveLineShells.FrameGramIdentities2

namespace ZetaTheory.ProjectiveLineShells.AbelSummation
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.Rational2 ZetaTheory.ProjectiveLineShells.FrameGramIdentities2

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : WittMatrixFiltrationFamily W (m + 1)} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem gram_frame_comb_eq_pairing (hUI : U ⊆ admissibleWindow p) (hξ : IsLawfulSchemeCombination S U lam m ξ) (hc : IsTruncatedAntitone (m + 1) c)
    {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : IsTruncatedAntitone (m + 1) c') (hDataZ : Uniform2 fun ω α => Z α ω)
    {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)} (hw : HasIndependentResidueRows w) :
    pairing2 (ξ Z w (shiftIncrement (m + 1) c)) (ξ Z w (shiftIncrement (m + 1) c')) = tableGram p (m + 1) (windowProfileFamily2 c U) (windowProfileFamily2 c' U) := by
  rw [hξ.2.gram Z w _ _ hDataZ hw, Fintype.sum_prod_type]
  unfold tableGram
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (shiftIncrement (m + 1) c (α, j) : ℝ) *
      GrowthScaleModels.blockMinGram (Fin (r + 1)) (m + 1) (logInner p (indicatorWeight U) (indicatorWeight U)) (α, j) (β, k) * (shiftIncrement (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (shiftIncrement (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * logInner p (indicatorWeight U) (indicatorWeight U)) * (shiftIncrement (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [GrowthScaleModels.blockMinGram, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [GrowthScaleModels.blockMinGram, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), IsTruncatedAntitone (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (shiftIncrement (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * logInner p (indicatorWeight U) (indicatorWeight U)) * (shiftIncrement (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        logInner p (indicatorWeight U) (indicatorWeight U) := by
    intro j k
    simp only [shiftIncrement]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [fin_double_sum_abel (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [ZeroEstimates.Cone.blockMinGram, windowProfileFamily2, ZeroEstimates.Cone.Interp3.cutOut_smul, ZeroEstimates.Cone.Interp3.cutOut_rampIndicator hUI,
    ZeroEstimates.Cone.Interp3.logInner_smul_smul]
  rw [Finset.sum_mul]

theorem gram_translated_eq_reversed_pairing (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) (hξ : IsLawfulSchemeCombination S U lam m ξ)
    (hc : IsTruncatedAntitone (m + 1) c) (hfc : isModuliDominated p (windowProfileFamily2 c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsTruncatedAntitone (m + 1) y) (hfy : isModuliDominated p (windowProfileFamily2 y U))
    (hDataZ : Uniform2 fun ω α => Z α ω) {x : WittRing2 p} {v : ℤ} (hxv : IsUnit (x - (v : WittRing2 p))) :
    pairing2 (finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => Z α ω) v) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) =
      tableGramRev p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) := by
  classical
  obtain ⟨C, T₁, T₂, hC, h1, h2, hFirst, hTOneBound, hUpperBound, hTwoMLeT⟩ := pascalShiftMatrix_triangular_factor r x (v : WittRing2 p) hxv
  have hE : Uniform2 fun ω => binomialMatrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := nondegenerate_binomialMatrix_map hDataZ _
  have hBinomialEq : ∀ α ω, binomialMatrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α =
      ∑ β, (((pascalShiftMatrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) * Z β ω := by
    intro α ω
    simp only [binomialMatrix, Matrix.mulVec, dotProduct, pascalShiftMatrix]
    push_cast
    rfl
  have hL : (fun α ω => binomialMatrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) =
      fun α ω => ∑ β, (((pascalShiftMatrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) : ZMod (p ^ (m + 1))) *
        Z β ω := by
    funext α ω
    exact hBinomialEq α ω
  have hNondegShift : Uniform2 fun ω α => ∑ β, (((pascalShiftMatrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
      ZMod (p ^ (m + 1))) * Z β ω := by
    have e : (fun ω α => ∑ β, (((pascalShiftMatrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
        ZMod (p ^ (m + 1))) * Z β ω) = fun ω => binomialMatrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) := by
      funext ω α
      exact (hBinomialEq α ω).symm
    rw [e]
    exact hE
  have hM : (1 : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)) *
      (pascalShiftMatrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → WittRing2 p) = pascalShiftMatrix r (v : WittRing2 p) := by
    rw [Matrix.one_mul]
    ext i l
    simp only [Matrix.map_apply, pascalShiftMatrix]
    push_cast
    rfl
  have hXiEq : finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => Z α ω) v = ξ Z (pascalShiftMatrix r (v : WittRing2 p)) (shiftIncrement (m + 1) y) :=
    calc finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => Z α ω) v
        = S.primePowerCombination (indicatorWeight U) (m + 1) (fun α ω => binomialMatrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α)
            (shiftIncrement (m + 1) y) := cone_scaled_eq_lifting S hy hU hUI hE
      _ = ξ (fun α ω => binomialMatrix ((v : ℤ) : ZMod (p ^ (m + 1))) (fun β => Z β ω) α) 1 (shiftIncrement (m + 1) y) :=
          (hξ.2.base _ _ hE).symm
      _ = ξ (fun α ω => ∑ β, (((pascalShiftMatrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ) α β : ℤ) :
            ZMod (p ^ (m + 1))) * Z β ω) 1 (shiftIncrement (m + 1) y) := by rw [hL]
      _ = ξ Z (1 * (pascalShiftMatrix r v : Matrix (Fin (r + 1)) (Fin (r + 1)) ℤ).map (Int.cast : ℤ → WittRing2 p))
            (shiftIncrement (m + 1) y) :=
          hξ.2.pull Z _ 1 _ hDataZ hNondegShift (is_frame_of_unit_det (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (pascalShiftMatrix r (v : WittRing2 p)) (shiftIncrement (m + 1) y) := by rw [hM]
  have e2 : pascalShiftMatrix r x = T₂.submatrix Fin.rev Fin.rev * C.submatrix Fin.rev id := by
    refine Matrix.ext fun i l => ?_
    have h := congrFun (congrFun h2 (Fin.rev i)) l
    simp only [Matrix.submatrix_apply, id, Fin.rev_rev, Matrix.mul_apply] at h ⊢
    rw [h]
    exact Fintype.sum_equiv Fin.revPerm (fun k => T₂ (Fin.rev i) k * C k l)
      (fun j => T₂ (Fin.rev i) (Fin.rev j) * C (Fin.rev j) l) (fun k => by simp)
  have hC' : IsUnit (C.submatrix Fin.rev id).det := by
    have h := congrArg Matrix.det e2
    rw [det_binomial_matrix, Matrix.det_mul] at h
    exact isUnit_of_mul_isUnit_right (h ▸ isUnit_one)
  have hRevValid : IsTruncatedAntitone (m + 1) fun i => c (Fin.rev i) := ⟨fun i => hc.1 _, fun i j hj => hc.2 _ j hj⟩
  have hShiftRev : ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c) = ξ Z C (shiftIncrement (m + 1) fun i => c (Fin.rev i)) := by
    rw [e2, frame_comb_lower_triangular_mul (T := T₂.submatrix Fin.rev Fin.rev) (C := C.submatrix Fin.rev id) hξ.2 hDataZ (height_ordered_of_dominated hUI ok hc hfc) (fun i j hij => hUpperBound (Fin.rev_lt_rev.mpr hij))
      (fun i => hTwoMLeT _) hC']
    have hs := hξ.2.sub Z C Fin.revPerm.toEmbedding (shiftIncrement (m + 1) fun i => c (Fin.rev i)) hDataZ (is_frame_of_unit_det hC)
      (fun q hq => (hq ⟨Fin.rev q.1, by simp⟩).elim)
    have hw : (fun q : Fin (r + 1) × Fin (m + 1) =>
        shiftIncrement (m + 1) (fun i => c (Fin.rev i)) (Fin.revPerm.toEmbedding q.1, q.2)) = shiftIncrement (m + 1) c := by
      funext q
      simp [shiftIncrement]
    rw [hw] at hs
    exact hs.symm
  rw [hXiEq, h1, frame_comb_lower_triangular_mul (T := T₁) (C := C) hξ.2 hDataZ (height_ordered_of_dominated hUI ok hy hfy)
    (fun i j hij => hFirst (OrderDual.toDual_lt_toDual.mpr hij)) hTOneBound hC, hShiftRev,
    gram_frame_comb_eq_pairing S hUI hξ hy hRevValid hDataZ (is_frame_of_unit_det hC)]
  rfl

end ZetaTheory.ProjectiveLineShells.AbelSummation
