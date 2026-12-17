/- Reading edition
Shows that unimodular row operations and triangular factors leave the frame value
unchanged on row-monotone weights, and identifies the Gram pairing of shell points with
shifted values as a table Gram.
-/

module
public import P.Zeta.T.TranslatedFrameCombProperties
public import P.Zeta.T.TriangularChangeOfDigitCoordinates
public import P.Zeta.S.ScaledConeTelescoping
public import P.Zeta.P.PascalShiftMatrixAlgebra
public import P.Zeta.P.PrincipalUnitDiagonalReduction

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProjectiveLineShells.PascalShiftInvariance
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} {n r : ℕ}

def isRowMonotoneWeight (a : Fin (r + 1) × Fin n → ℝ≥0) : Prop :=
  ∀ α γ : Fin (r + 1), α ≤ γ → ∀ k,
    AuxiliaryTheory.GrowthScaleModels.level2 (fun j => a (α, j)) k ≤ AuxiliaryTheory.GrowthScaleModels.level2 (fun j => a (γ, j)) k

variable {ζ : AuxiliaryTheory.GrowthScaleModels.PrimePowerCombination W n} {ξ : WittMatrixFiltrationFamily W n} {κ : ℝ} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ n)}

theorem updateRow_add_later_rows_invariant (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) (hDataZ : Uniform2 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : isRowMonotoneWeight a) {w : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)} (hw : IsUnit w.det) (α : Fin (r + 1))
    (χ : Fin (r + 1) → WittRing2 p) (s : Finset (Fin (r + 1))) (hs : ∀ γ ∈ s, α < γ) :
    (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)).det = w.det ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert γ s hγ ih =>
    have hαγ : α < γ := hs γ (Finset.mem_insert_self γ s)
    obtain ⟨hd, hx⟩ := ih fun δ hδ => hs δ (Finset.mem_insert_of_mem hδ)
    have hNonzero : α ≠ γ := ne_of_lt hαγ
    have e : w.updateRow α (w α + ∑ δ ∈ insert γ s, χ δ • w δ) =
        (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).updateRow α
          ((w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) α +
            χ γ • (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) γ) := by
      ext i l : 1
      rcases eq_or_ne i α with rfl | hi
      · simp only [Matrix.updateRow_self, Matrix.updateRow_ne hNonzero.symm, Finset.sum_insert hγ, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul]
        ring
      · simp only [Matrix.updateRow_ne hi]
    have hw' : IsUnit (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)).det := by rw [hd]; exact hw
    refine ⟨?_, ?_⟩
    · rw [e, Matrix.det_updateRow_add_smul_self _ hNonzero, hd]
    · have h := hξ.shearMatrix Z (w.updateRow α (w α + ∑ δ ∈ s, χ δ • w δ)) a α γ 0 (χ γ) hNonzero hDataZ
        (ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 hw')
        (fun k => ha α γ hαγ.le k)
      rw [pow_zero, one_mul] at h
      rw [e, h, hx]

theorem frame_map_upper_triangular_mul (hξ : IsCompatibleWittMatrixExtension ζ ξ κ) (hDataZ : Uniform2 fun ω α => Z α ω) {a : Fin (r + 1) × Fin n → ℝ≥0}
    (ha : isRowMonotoneWeight a) {T C : Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p)} (hT : ∀ i j, j < i → T i j = 0)
    (hDiagUnit2 : ∀ i, IsUnit (T i i)) (hC : IsUnit C.det) : ξ Z (T * C) a = ξ Z C a := by
  classical
  let V : Finset (Fin (r + 1)) → Matrix (Fin (r + 1)) (Fin (r + 1)) (WittRing2 p) := fun s =>
    Matrix.of fun i l => if i ∈ s then
      C i l + ∑ γ ∈ Finset.univ.filter (i < ·), (↑(hDiagUnit2 i).unit⁻¹ * T i γ) * C γ l else C i l
  have key : ∀ s : Finset (Fin (r + 1)), (V s).det = C.det ∧ ξ Z (V s) a = ξ Z C a := by
    intro s
    refine Finset.induction_on_max s ?_ ?_
    · have h0 : V ∅ = C := by
        ext i l : 1
        simp [V]
      rw [h0]
      exact ⟨rfl, rfl⟩
    · intro α s hmax ih
      have hα : α ∉ s := fun h => lt_irrefl α (hmax α h)
      have e1 : V (insert α s) = (V s).updateRow α ((V s) α +
          ∑ γ ∈ Finset.univ.filter (α < ·), (↑(hDiagUnit2 α).unit⁻¹ * T α γ) • (V s) γ) := by
        ext i l : 1
        rcases eq_or_ne i α with rfl | hi
        · simp only [Matrix.updateRow_self, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, V,
            Matrix.of_apply, if_neg hα, if_pos (Finset.mem_insert_self i s)]
          congr 1
          apply Finset.sum_congr rfl
          intro γ hγ
          have hILtGamma : i < γ := (Finset.mem_filter.1 hγ).2
          have : γ ∉ s := fun h => lt_asymm hILtGamma (hmax γ h)
          rw [if_neg this]
        · simp only [Matrix.updateRow_ne hi, V, Matrix.of_apply, Finset.mem_insert, hi, false_or]
      obtain ⟨hd, hx⟩ := ih
      obtain ⟨hd', hx'⟩ := updateRow_add_later_rows_invariant hξ hDataZ ha (w := V s) (by rw [hd]; exact hC) α
        (fun γ => ↑(hDiagUnit2 α).unit⁻¹ * T α γ) _ fun γ hγ => (Finset.mem_filter.1 hγ).2
      exact ⟨by rw [e1, hd', hd], by rw [e1, hx', hx]⟩
  obtain ⟨hfd, hfin⟩ := key Finset.univ
  have hTMulC : T * C = Matrix.of fun i l => T i i * V Finset.univ i l := by
    ext i l : 1
    simp only [Matrix.mul_apply, Matrix.of_apply, V, Finset.mem_univ, if_true, mul_add, Finset.mul_sum]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (i < ·), add_comm]
    congr 1
    · rw [Finset.sum_eq_single_of_mem i (by simp)]
      intro j hj hji
      have : j < i := lt_of_le_of_ne (not_lt.1 (Finset.mem_filter.1 hj).2) hji
      rw [hT i j this, zero_mul]
    · refine Finset.sum_congr rfl fun γ _ => ?_
      rw [← mul_assoc, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  calc ξ Z (T * C) a = ξ Z (Matrix.of fun i l => T i i * V Finset.univ i l) a := by rw [hTMulC]
    _ = ξ Z (V Finset.univ) a := hξ.unit Z _ a (fun i => T i i) hDataZ
          (ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4 (by                       rw [hfd]; exact hC)) hDiagUnit2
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

theorem le_of_isRowIncreasing {a : ProfileFamily r} (hra : isRowIncreasing p a) {j m : Fin (r + 1)} (hjm : j ≤ m) (k : ℕ) :
    ∀ μ ∈ admissibleWindow p, a j k μ ≤ a m k μ := by
  obtain ⟨d, hd⟩ : ∃ d, (m : ℕ) = j + d := ⟨m - j, by have := Fin.le_def.1 hjm; omega⟩
  induction d generalizing m with
  | zero =>
    intro μ _
    have : m = j := Fin.ext (by omega)
    subst this
    exact le_rfl
  | succ d ih =>
    intro μ hμ
    have hm := m.isLt
    let i : Fin r := ⟨(m : ℕ) - 1, by omega⟩
    have h1 : i.succ = m := Fin.ext (by simp [i]; omega)
    have h2 : j ≤ i.castSucc := Fin.le_def.2 (by simp [i]; omega)
    calc a j k μ ≤ a i.castSucc k μ := ih h2 (by simp [i]; omega) μ hμ
      _ ≤ a i.succ k μ := hra i k μ hμ
      _ = a m k μ := by rw [h1]

theorem isRowMonotone_shiftIncrement {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam) {m : ℕ}
    {c : Fin (r + 1) → ℕ → ℝ≥0} (hc : IsTruncatedAntitone (m + 1) c) (hrc : isRowIncreasing p (windowProfileFamily2 c U)) :
    isRowMonotoneWeight (shiftIncrement (m + 1) c) := by
  intro α γ hαγ k
  rw [shift_increment_profile_eq hc, shift_increment_profile_eq hc]
  obtain ⟨μ, hμ, hpos⟩ := exists_pos_indicator_in_window hUI ok
  have h := le_of_isRowIncreasing hrc hαγ k μ hμ
  simp only [windowProfileFamily2, Pi.smul_apply, smul_eq_mul] at h
  exact le_of_mul_le_mul_right h hpos

end ZetaTheory.ProjectiveLineShells.PascalShiftInvariance

namespace ZetaTheory.ProjectiveLineShells.ShellGramIdentity
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.CoordinateModels MetricCone Matrix ZetaTheory.WittFrameConstruction ZetaTheory.ProjectiveLineShells ZetaTheory.ProjectiveLineShells.Rational2 ZetaTheory.ProjectiveLineShells.PascalShiftInvariance

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueClosureModel p} [W.IsDense] {D : WeightedSupportSystem W} (S : Scheme2 D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : WittMatrixFiltrationFamily W (m + 1)} {Z : Fin (r + 1) → SampleDomain → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem gram_shellPoint_pascalShift_eq (hU : IsOpen U) (hUI : U ⊆ admissibleWindow p) (ok : withinBounds p (indicatorWeight U) lam)
    (hξ : IsLawfulSchemeCombination S U lam m ξ) (hc : IsTruncatedAntitone (m + 1) c) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : IsTruncatedAntitone (m + 1) y)
    (hReduced8 : isRowIncreasing p (windowProfileFamily2 y U)) (hDataZ : Uniform2 fun ω α => Z α ω) {x : WittRing2 p} (hx : IsUnit x) (v : ℤ) :
    pairing2 (finiteShellPoint S (m + 1) (windowProfileFamily2 y U) (fun ω α => Z α ω) v) (ξ Z (pascalShiftMatrix r x) (shiftIncrement (m + 1) c)) =
      tableGram p (m + 1) (windowProfileFamily2 y U) (windowProfileFamily2 c U) := by
  classical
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
    ext i l : 1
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
          hξ.2.pull Z _ 1 _ hDataZ hNondegShift
            (ZetaTheory.WittFrameConstruction.WittCoordinates2.WittVectors.PrincipalDiagonalBaseOfTeichmullerShears.is_frame_of_is_unit_det4
              (by rw [Matrix.det_one]; exact isUnit_one))
      _ = ξ Z (pascalShiftMatrix r (v : WittRing2 p)) (shiftIncrement (m + 1) y) := by rw [hM]
  have hXiInvariant : ∀ s : WittRing2 p, ξ Z (pascalShiftMatrix r s) (shiftIncrement (m + 1) y) = ξ Z 1 (shiftIncrement (m + 1) y) := by
    intro s
    have h := frame_map_upper_triangular_mul hξ.2 hDataZ (isRowMonotone_shiftIncrement hUI ok hy hReduced8) (T := pascalShiftMatrix r s) (C := 1)
      (fun i j hij => (pascalShiftMatrix_upper_unitriangular r s).1 hij) (fun i => by rw [(pascalShiftMatrix_upper_unitriangular r s).2 i]; exact isUnit_one)
      (by rw [Matrix.det_one]; exact isUnit_one)
    rwa [Matrix.mul_one] at h
  rw [hXiEq, hXiInvariant, ← hXiInvariant x]
  exact gram_translated_frame_comb S hU hUI ok hξ hy hc hDataZ x

end ZetaTheory.ProjectiveLineShells.ShellGramIdentity
