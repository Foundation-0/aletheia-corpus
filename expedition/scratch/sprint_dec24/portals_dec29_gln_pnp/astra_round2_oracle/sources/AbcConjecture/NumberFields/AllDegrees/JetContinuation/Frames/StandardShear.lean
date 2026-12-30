import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.WittDigits
import AbcConjecture.Foundations.Heights.JetTiling.FormBases

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

namespace ShearBaseOf

variable {p : ℕ} {σ : Type} [DecidableEq σ]

section Matrices
variable [Fact p.Prime]

def elem (α γ : σ) (y : Witt p) : Matrix σ σ (Witt p) := 1 + Matrix.single α γ y

theorem elem_mul [Fintype σ] {α γ : σ} (hne : α ≠ γ) (x y : Witt p) : elem α γ x * elem α γ y = elem α γ (x + y) := by
  simp only [elem, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_of_ne _ _ _ _ hne.symm, add_zero,
    Matrix.single_add]
  abel

theorem isUnit_elem [Fintype σ] {α γ : σ} (hne : α ≠ γ) (y : Witt p) : IsUnit (elem α γ y) :=
  IsUnit.of_mul_eq_one (elem α γ (-y)) (by rw [elem_mul hne, add_neg_cancel, elem, Matrix.single_zero, add_zero])

theorem isFrame_of_isUnit [Fintype σ] {w : Matrix σ σ (Witt p)} (h : IsUnit w) : IsFrame w := by
  have h' := h.map (WittVector.constantCoeff (p := p) (R := JetTheory.Kb p)).mapMatrix
  have := Matrix.linearIndependent_rows_of_isUnit h'
  unfold IsFrame
  convert this using 1
  funext a l
  simp [Matrix.row, WittVector.constantCoeff_apply]

theorem updateRow_eq {α γ : σ} (hne : α ≠ γ) (y : Witt p) :
    (1 : Matrix σ σ (Witt p)).updateRow α (Pi.single α (1 : Witt p) + y • (Pi.single γ (1 : Witt p) : σ → Witt p)) =
      elem α γ y := by
  refine Matrix.ext fun r c => ?_
  by_cases hr : r = α
  · subst hr
    by_cases hc : c = r
    · subst hc; simp [elem, Matrix.updateRow_apply, hne.symm]
    · by_cases hc' : c = γ
      · subst hc'; simp [elem, Matrix.updateRow_apply, hc, Matrix.one_apply_ne hne]
      · simp [elem, Matrix.updateRow_apply, hc, hc', Ne.symm hc, Ne.symm hc']
  · simp [elem, Matrix.updateRow_apply, hr, Ne.symm hr]


def elemInt (α γ : σ) (c : ℤ) : Matrix σ σ ℤ := 1 + Matrix.single α γ c

theorem elemInt_map (α γ : σ) (c : ℤ) :
    (elemInt α γ c).map (Int.cast : ℤ → Witt p) = elem α γ (c : Witt p) := by
  refine Matrix.ext fun r c => ?_
  simp only [elemInt, elem, Matrix.map_apply, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply]
  split_ifs <;> simp

omit [Fact p.Prime] in
theorem shear_family [Fintype σ] {n : ℕ} (E : σ → NameSampleSpace → ZMod (p ^ n)) {α γ : σ} (hne : α ≠ γ) (c : ℕ) :
    (fun β ω => ∑ δ, ((elemInt α γ ((p : ℤ) ^ c)) β δ : ZMod (p ^ n)) * E δ ω) =
      Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ c * 1 * E γ ω) := by
  funext β ω
  by_cases hβ : β = α
  · subst hβ
    simp [elemInt, Matrix.add_apply, Matrix.one_apply, Matrix.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [elemInt, hβ, Ne.symm hβ, Matrix.add_apply, Matrix.one_apply]

theorem lev_antitone {n : ℕ} (b : Fin n → ℝ≥0) {l l' : ℕ} (h : l ≤ l') : lev b l' ≤ lev b l := by
  unfold lev
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs with h1 h2 <;> first | exact le_rfl | positivity | omega

def rowScale (γ : σ) (s : Witt p) (w : Matrix σ σ (Witt p)) : Matrix σ σ (Witt p) :=
  Matrix.of fun r c => (if r = γ then s else 1) * w r c

theorem isUnit_rowScale [Fintype σ] (γ : σ) {s : Witt p} (hs : IsUnit s) {w : Matrix σ σ (Witt p)} (hw : IsUnit w) :
    IsUnit (rowScale γ s w) := by
  have e : rowScale γ s w = Matrix.diagonal (fun r => if r = γ then s else 1) * w := by
    refine Matrix.ext fun r c => ?_
    simp [rowScale, Matrix.diagonal_mul]
  rw [e]
  refine IsUnit.mul ((Matrix.isUnit_diagonal).2 (Pi.isUnit_iff.2 fun r => ?_)) hw
  split_ifs
  · exact hs
  · exact isUnit_one

theorem scaleColumn_rowScale {α γ : σ} (hne : α ≠ γ) (t : (JetTheory.Kb p)ˣ) (z : Witt p) :
    scaleColumn γ t (rowScale γ (WittVector.teichmuller p ((t⁻¹ : (JetTheory.Kb p)ˣ) : JetTheory.Kb p)) (elem α γ z)) =
      elem α γ (z * WittVector.teichmuller p (t : JetTheory.Kb p)) := by
  have ht : WittVector.teichmuller p (t : JetTheory.Kb p) * WittVector.teichmuller p ((t⁻¹ : (JetTheory.Kb p)ˣ) : JetTheory.Kb p) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  simp only [Units.val_inv_eq_inv_val] at ht
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr
      simp only [scaleColumn, rowScale, elem, Matrix.of_apply, Matrix.add_apply, Matrix.single_apply, ite_true, hne,
        false_and, ite_false, add_zero, Matrix.one_apply_eq, mul_one, Units.val_inv_eq_inv_val]
      exact ht
    · by_cases hrα : r = α
      · subst hrα; simp [scaleColumn, rowScale, elem, Matrix.single_apply, hr, mul_comm]
      · simp [scaleColumn, rowScale, elem, Matrix.single_apply, hr, Ne.symm hrα, Matrix.one_apply_ne hr]
  · by_cases hr : r = γ
    · subst hr; simp [scaleColumn, rowScale, elem, Matrix.single_apply, hc, Ne.symm hc, Matrix.one_apply_ne (Ne.symm hc)]
    · simp [scaleColumn, rowScale, elem, Matrix.single_apply, hc, Ne.symm hc, hr]

theorem scaleColumn_one (γ : σ) (t : (JetTheory.Kb p)ˣ) :
    scaleColumn γ t (1 : Matrix σ σ (Witt p)) = rowScale γ (WittVector.teichmuller p (t : JetTheory.Kb p)) 1 := by
  refine Matrix.ext fun r c => ?_
  by_cases hc : c = γ
  · subst hc
    by_cases hr : r = c
    · subst hr; simp [scaleColumn, rowScale]
    · simp [scaleColumn, rowScale, hr, Matrix.one_apply_ne hr]
  · by_cases hr : r = c
    · subst hr; simp [scaleColumn, rowScale, hc]
    · simp [scaleColumn, rowScale, hc, Matrix.one_apply_ne hr]

end Matrices

section Rule
variable [Fact p.Prime] [Fintype σ]
variable [NeZero p] {W : JetTheory.ResData p} {n : ℕ} {ζ : Comb W n} {ξ : CombOver W n}

theorem rowScale_points (hU : UnitLaw ξ) (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0) (γ : σ) {s : Witt p}
    (hs : IsUnit s) {w : Matrix σ σ (Witt p)} (hE : Unif fun ω β => E β ω) (hw : IsUnit w) :
    ξ E (rowScale γ s w) a = ξ E w a :=
  hU E w a (fun r => if r = γ then s else 1) hE (isFrame_of_isUnit hw) fun r => by
    split_ifs
    · exact hs
    · exact isUnit_one

theorem elem_points (lim : NearLimit) (hξ : IsTorusRule ζ ξ) (hU : UnitLaw ξ) (a : σ × Fin n → ℝ≥0) {α γ : σ}
    (hne : α ≠ γ) (i : ℕ) (hlev : ∀ m, lev (fun j => a (α, j)) (m + i) ≤ lev (fun j => a (γ, j)) m) (k : ℕ) :
    ∀ j, n ≤ j + k → ∀ (E : σ → NameSampleSpace → ZMod (p ^ n)) (χ : Witt p), (Unif fun ω β => E β ω) →
      ξ E (elem α γ ((p : Witt p) ^ (i + j) * χ)) a = ζ E a := by
  induction k with
  | zero =>
    intro j hj E χ hE
    rw [hξ.congr E _ 1 a hE (isFrame_of_isUnit (isUnit_elem hne _)) ?_, hξ.base E a hE]
    intro r c
    have e : elem α γ ((p : Witt p) ^ (i + j) * χ) r c - (1 : Matrix σ σ (Witt p)) r c =
        Matrix.single α γ ((p : Witt p) ^ (i + j) * χ) r c := by
      simp [elem]
    rw [e, Matrix.single_apply]
    split_ifs
    · exact Dvd.dvd.mul_right (pow_dvd_pow _ (by omega)) _
    · exact dvd_zero _
  | succ k ih =>
    intro j hj E χ hE
    obtain ⟨t, χ', hχ'⟩ := wittDigits p 1 χ
    simp only [pow_one, Finset.range_one, Finset.sum_singleton, pow_zero, one_mul] at hχ'
    have hχ : χ = WittVector.teichmuller p (t 0) + p * χ' := by rw [← hχ']; ring1
    by_cases h0 : t 0 = 0
    · have e : (p : Witt p) ^ (i + j) * χ = (p : Witt p) ^ (i + (j + 1)) * χ' := by
        rw [hχ, h0, WittVector.teichmuller_zero]; ring1
      rw [e]
      exact ih (j + 1) (by omega) E χ' hE
    set u : (JetTheory.Kb p)ˣ := Units.mk0 (t 0) h0
    set s : Witt p := WittVector.teichmuller p ((u⁻¹ : (JetTheory.Kb p)ˣ) : JetTheory.Kb p)
    have hts : WittVector.teichmuller p (u : JetTheory.Kb p) * s = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hs : IsUnit s := IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hts)
    set z : Witt p := (p : Witt p) ^ (i + j) + (p : Witt p) ^ (i + (j + 1)) * (χ' * s)
    have hz : z * WittVector.teichmuller p (u : JetTheory.Kb p) = (p : Witt p) ^ (i + j) * χ := by
      rw [hχ]
      have hts' := hts
      simp only [u, Units.val_mk0] at hts'
      simp only [z, u, Units.val_mk0]
      linear_combination ((p : Witt p) ^ (i + (j + 1)) * χ') * hts'
    have hF := shear_family (p := p) E hne (i + j)
    have hE' : Unif fun ω β => ∑ δ, ((elemInt α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω := by
      have hF' : ∀ β ω, ∑ δ, ((elemInt α γ ((p : ℤ) ^ (i + j))) β δ : ZMod (p ^ n)) * E δ ω =
          Function.update E α (fun ω => E α ω + (p : ZMod (p ^ n)) ^ (i + j) * 1 * E γ ω) β ω := fun β ω =>
        congrFun (congrFun hF β) ω
      simp only [hF']
      convert JetTiling.unif_shear hE hne isUnit_one ((p : ZMod (p ^ n)) ^ (i + j) * 1) using 3
      simp [Function.update_apply]
    have hlev' : ∀ m, lev (fun l => a (α, l)) (m + (i + j)) ≤ lev (fun l => a (γ, l)) m := fun m =>
      (lev_antitone _ (by omega)).trans (hlev m)
    have hmid : ξ E (elem α γ z) a = ζ E a := by
      have e : elem α γ z = elem α γ ((p : Witt p) ^ (i + (j + 1)) * (χ' * s)) *
          (elemInt α γ ((p : ℤ) ^ (i + j))).map (Int.cast : ℤ → Witt p) := by
        have hz' : (p : Witt p) ^ (i + (j + 1)) * (χ' * s) + (((p : ℤ) ^ (i + j) : ℤ) : Witt p) = z := by
          simp only [z]; push_cast; ring
        rw [elemInt_map, elem_mul hne, hz']
      rw [e, ← hξ.pull E _ _ a hE hE' (isFrame_of_isUnit (isUnit_elem hne _)),
        ih (j + 1) (by omega) _ (χ' * s) hE', hF, hξ.shear E a α γ (i + j) 1 hne hE hlev']
    obtain ⟨N, -, hN⟩ := hξ.torus E γ hE
    have hA := hN (rowScale γ s (elem α γ z)) a u (isFrame_of_isUnit (isUnit_rowScale γ hs (isUnit_elem hne z)))
    beta_reduce at hA
    rw [scaleColumn_rowScale hne, hz, rowScale_points hU E a γ hs hE (isUnit_elem hne z), hmid] at hA
    have hB := hN (1 : Matrix σ σ (Witt p)) a u (isFrame_of_isUnit isUnit_one)
    beta_reduce at hB
    rw [scaleColumn_one, rowScale_points hU E a γ (IsUnit.of_mul_eq_one _ hts) hE isUnit_one,
      hξ.base E a hE] at hB
    exact (lim p W.M _).2.1 _ _ hA hB

end Rule

end ShearBaseOf

open ShearBaseOf in
theorem shearBaseOf : ShearBaseOf := by
  intro lim p _ _ W n ζ ξ κ _ _ _ hξ _ hU σ _ _ E a α γ i χ hne hE hlev
  rw [updateRow_eq hne]
  simpa using elem_points lim hξ hU a hne i hlev n 0 (by omega) E χ hE


end AbcNumberFields.DegreeFree.Continued.Frames
