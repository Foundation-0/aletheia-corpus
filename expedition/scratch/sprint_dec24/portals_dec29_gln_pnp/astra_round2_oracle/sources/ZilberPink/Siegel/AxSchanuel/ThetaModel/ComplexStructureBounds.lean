import Mathlib
import ZilberPink.Siegel.AxSchanuel.Statements.ThetaModel
set_option autoImplicit false

noncomputable section
namespace SiegelZilberPink.AxSchanuelOnArc
open Matrix Complex

private lemma abs_mul_apply_le {n : Type} [Fintype n] {A B : Matrix n n ℝ} {a b : ℝ}
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (i j : n) :
    |(A * B) i j| ≤ Fintype.card n * (a * b) := by
  rw [mul_apply]
  calc |∑ k, A i k * B k j| ≤ ∑ k, |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : n, a * b := Finset.sum_le_sum fun k _ => by
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ((abs_nonneg _).trans (hA i k))
    _ = Fintype.card n * (a * b) := by simp

private lemma abs_inv_apply_le_of_forall_dotProduct_le {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : IsUnit Y.det) {X : ℝ} (hX : 0 ≤ X)
    (h : ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ Y *ᵥ m)) (i j : Fin g) : |Y⁻¹ i j| ≤ X := by
  set w : Fin g → ℝ := fun k => Y⁻¹ k j with hw_def
  have hw : Y *ᵥ w = Pi.single j 1 := by
    ext k
    have hk := congrFun (congrFun (mul_nonsing_inv Y hY) k) j
    simp only [mul_apply, one_apply] at hk
    simp only [mulVec, dotProduct, hw_def, hk, Pi.single_apply]
  have h1 := h w
  rw [hw, dotProduct_single, mul_one] at h1
  have hsq : ∀ k, w k ^ 2 ≤ w ⬝ᵥ w := fun k => by
    have := Finset.single_le_sum (f := fun l => w l * w l) (fun l _ => mul_self_nonneg (w l))
      (Finset.mem_univ k)
    simpa [dotProduct, sq] using this
  have hj : w j ≤ X := by nlinarith [hsq j]
  have hi : w i ^ 2 ≤ X ^ 2 := by nlinarith [hsq i, hsq j]
  exact abs_le_of_sq_le_sq' hi hX |> fun h => abs_le.mpr h

private lemma abs_siegelComplexStructure_apply_le {g : ℕ} {τ : Pt g} (hτ : τ ∈ siegel g) {X : ℝ} (hX : 1 ≤ X)
    (hent : ∀ i j, ‖τ i j‖ ≤ X) (hform : ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ X * (m ⬝ᵥ τ.map im *ᵥ m))
    (a b : Fin g ⊕ Fin g) : |SiegelComplexStructure τ a b| ≤ ((g : ℝ) + 1) ^ 2 * X ^ 3 := by
  have hY : (τ.map im).PosDef := hτ.2
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hX0 : 0 ≤ X := by linarith
  have hYe : ∀ i j, |τ.map im i j| ≤ X := fun i j => (abs_im_le_norm _).trans (hent i j)
  have hRe : ∀ i j, |τ.map re i j| ≤ X := fun i j => (abs_re_le_norm _).trans (hent i j)
  have hYi : ∀ i j, |(τ.map im)⁻¹ i j| ≤ X :=
    abs_inv_apply_le_of_forall_dotProduct_le ((isUnit_iff_isUnit_det _).mp hY.isUnit) hX0 hform
  have hRYi := abs_mul_apply_le hRe hYi
  have hYiR := abs_mul_apply_le hYi hRe
  have hRYiR := abs_mul_apply_le hRYi hRe
  simp only [Fintype.card_fin] at hRYi hYiR hRYiR
  have hX23 : X * X ≤ X ^ 3 := by nlinarith
  have hX13 : X ≤ X ^ 3 := by nlinarith
  have e1 : (g : ℝ) * (X * X) ≤ g * X ^ 3 := mul_le_mul_of_nonneg_left hX23 hg
  have e2 : 0 ≤ (g : ℝ) * X ^ 3 := by positivity
  have e3 : 0 ≤ (g : ℝ) ^ 2 * X ^ 3 := by positivity
  have hK : ((g : ℝ) + 1) ^ 2 * X ^ 3 = g ^ 2 * X ^ 3 + 2 * (g * X ^ 3) + X ^ 3 := by ring
  have e4 : (g : ℝ) * (g * (X * X) * X) = g ^ 2 * X ^ 3 := by ring
  rw [hK]
  rcases a with i | i <;> rcases b with j | j
  · simp only [SiegelComplexStructure, fromBlocks_apply₁₁]
    linarith [hRYi i j]
  · simp only [SiegelComplexStructure, fromBlocks_apply₁₂, Matrix.neg_apply, abs_neg, Matrix.add_apply]
    linarith [abs_add_le (τ.map im i j) ((τ.map re * (τ.map im)⁻¹ * τ.map re) i j), hYe i j,
      hRYiR i j]
  · simp only [SiegelComplexStructure, fromBlocks_apply₂₁]
    linarith [hYi i j]
  · simp only [SiegelComplexStructure, fromBlocks_apply₂₂, Matrix.neg_apply, abs_neg]
    linarith [hYiR i j]

private lemma abs_apply_le_sum_abs {n : Type} [Fintype n] (A : Matrix n n ℝ) (i j : n) :
    |A i j| ≤ ∑ k, ∑ l, |A k l| :=
  (Finset.single_le_sum (f := fun l => |A i l|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, |A k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

private lemma exists_abs_AdR_apply_le {g : ℕ} (γ : Sp g) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ (K : Mat g ℝ) (B : ℝ), (∀ a b, |K a b| ≤ B) →
      ∀ a b, |AdR ℝ γ K a b| ≤ G * B := by
  refine ⟨(Fintype.card (Fin g ⊕ Fin g) : ℝ) ^ 2 *
      ((∑ k, ∑ l, |spR ℝ γ k l|) * ∑ k, ∑ l, |spR ℝ γ⁻¹ k l|), by positivity,
    fun K B hK a b => ?_⟩
  have h1 := abs_mul_apply_le (abs_apply_le_sum_abs (spR ℝ γ)) hK
  have h2 := abs_mul_apply_le h1 (abs_apply_le_sum_abs (spR ℝ γ⁻¹)) a b
  simp only [AdR]
  exact h2.trans_eq (by ring)

private lemma dotProduct_mulVec_le_of_abs_apply_le {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} {X : ℝ}
    (hA : ∀ i j, |A i j| ≤ X) (m : Fin g → ℝ) : m ⬝ᵥ A *ᵥ m ≤ g * X * (m ⬝ᵥ m) := by
  have key : ∀ i j, m i * (A i j * m j) ≤ X * (m i ^ 2 + m j ^ 2) / 2 := by
    intro i j
    have hX0 : 0 ≤ X := (abs_nonneg _).trans (hA i j)
    have h1 : |m i * (A i j * m j)| ≤ X * (|m i| * |m j|) := by
      rw [abs_mul, abs_mul]
      nlinarith [abs_nonneg (m i), abs_nonneg (m j), hA i j,
        mul_nonneg (abs_nonneg (m i)) (abs_nonneg (m j))]
    have h2 : |m i| * |m j| ≤ (m i ^ 2 + m j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|m i| - |m j|), sq_abs (m i), sq_abs (m j)]
    calc m i * (A i j * m j) ≤ |m i * (A i j * m j)| := le_abs_self _
      _ ≤ X * (|m i| * |m j|) := h1
      _ ≤ X * ((m i ^ 2 + m j ^ 2) / 2) := mul_le_mul_of_nonneg_left h2 hX0
      _ = X * (m i ^ 2 + m j ^ 2) / 2 := by ring
  calc m ⬝ᵥ A *ᵥ m = ∑ i, ∑ j, m i * (A i j * m j) := by
        simp [dotProduct, mulVec, Finset.mul_sum]
    _ ≤ ∑ i, ∑ j, X * (m i ^ 2 + m j ^ 2) / 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => key i j
    _ = g * X * (m ⬝ᵥ m) := by
        simp only [mul_add, add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum]
        simp only [dotProduct, sq]
        ring

private lemma norm_le_and_dotProduct_le_of_abs_siegelComplexStructure_le {g : ℕ} {τ : Pt g}
    (hτ : τ ∈ siegel g) {X : ℝ} (hX : 1 ≤ X) (hJ : ∀ a b, |SiegelComplexStructure τ a b| ≤ X) :
    (∀ i j, ‖τ i j‖ ≤ ((g : ℝ) + 1) * X ^ 2) ∧
      ∀ m : Fin g → ℝ, m ⬝ᵥ m ≤ ((g : ℝ) + 1) * X ^ 2 * (m ⬝ᵥ τ.map im *ᵥ m) := by
  obtain ⟨hsymm, hY⟩ := hτ
  set Y := τ.map im with hYdef
  set R := τ.map re with hRdef
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  have hg : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hdet : IsUnit Y.det := (isUnit_iff_isUnit_det Y).mp hY.isUnit
  have hAY : Y⁻¹ * Y = 1 := nonsing_inv_mul Y hdet
  have hA : (Y⁻¹).PosDef := hY.inv
  have hRs : Rᴴ = R := by
    rw [conjTranspose_eq_transpose_of_trivial]
    ext i j
    simp [hRdef, ← hsymm.apply i j]
  have h21 : ∀ i j, |Y⁻¹ i j| ≤ X := fun i j => by
    simpa [SiegelComplexStructure, hYdef, hRdef] using hJ (Sum.inr i) (Sum.inl j)
  have h12 : ∀ i j, |(Y + R * Y⁻¹ * R) i j| ≤ X := fun i j => by
    have h := hJ (Sum.inl i) (Sum.inr j)
    simp [SiegelComplexStructure] at h
    have e : (Y + R * Y⁻¹ * R) i j = -(-(R * Y⁻¹ * R) i j + -(τ i j).im) := by
      simp [Matrix.add_apply, hYdef]
    rw [e, abs_neg]
    exact h
  have h11 : ∀ i j, |(R * Y⁻¹) i j| ≤ X := fun i j => by
    simpa [SiegelComplexStructure, hYdef, hRdef] using hJ (Sum.inl i) (Sum.inl j)
  have hdiag : ∀ i, Y i i ≤ X := fun i => by
    have h0 : 0 ≤ (R * Y⁻¹ * R) i i := by
      have := (hA.posSemidef.conjTranspose_mul_mul_same R).diag_nonneg (i := i)
      rwa [hRs] at this
    have := h12 i i
    rw [Matrix.add_apply] at this
    linarith [le_abs_self (Y i i + (R * Y⁻¹ * R) i i)]
  have hYent : ∀ i j, |Y i j| ≤ X := fun i j => by
    have hcs := hY.star_dotProduct_mulVec_mul_le (Pi.single i 1) (Pi.single j 1)
    simp only [star_trivial, mulVec_single_one, single_dotProduct, one_mul, col_apply] at hcs
    have hi := hdiag i
    have hj := hdiag j
    have hi0 : 0 < Y i i := hY.diag_pos
    have hj0 : 0 < Y j j := hY.diag_pos
    rw [abs_le]
    constructor <;> nlinarith
  have hRentryBound : ∀ i j, |R i j| ≤ g * X ^ 2 := fun i j => by
    have hR : R = R * Y⁻¹ * Y := by rw [mul_assoc, hAY, mul_one]
    rw [hR]
    have := abs_mul_apply_le h11 hYent i j
    simpa [sq] using this
  refine ⟨fun i j => ?_, fun m => ?_⟩
  · calc ‖τ i j‖ ≤ |(τ i j).re| + |(τ i j).im| := norm_le_abs_re_add_abs_im _
      _ = |R i j| + |Y i j| := rfl
      _ ≤ g * X ^ 2 + X := add_le_add (hRentryBound i j) (hYent i j)
      _ ≤ ((g : ℝ) + 1) * X ^ 2 := by nlinarith
  · have hm := hA.star_dotProduct_mulVec_mul_le m (Y *ᵥ m)
    have e1 : Y⁻¹ *ᵥ (Y *ᵥ m) = m := by rw [mulVec_mulVec, hAY, one_mulVec]
    simp only [star_trivial, e1] at hm
    rw [dotProduct_comm (Y *ᵥ m) m] at hm
    have hq : 0 ≤ m ⬝ᵥ Y *ᵥ m := by
      simpa using hY.posSemidef.dotProduct_mulVec_nonneg m
    have hb := dotProduct_mulVec_le_of_abs_apply_le h21 m
    have hs : 0 ≤ m ⬝ᵥ m := by
      simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have hXX : X ≤ X ^ 2 := by nlinarith
    have hX2 : (g : ℝ) * X ≤ ((g : ℝ) + 1) * X ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hXX hg, sq_nonneg X]
    rcases hs.eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · have h3 : m ⬝ᵥ m * (m ⬝ᵥ m) ≤ m ⬝ᵥ m * (g * X * (m ⬝ᵥ Y *ᵥ m)) := by
        calc m ⬝ᵥ m * (m ⬝ᵥ m) ≤ m ⬝ᵥ Y⁻¹ *ᵥ m * (m ⬝ᵥ Y *ᵥ m) := hm
          _ ≤ g * X * (m ⬝ᵥ m) * (m ⬝ᵥ Y *ᵥ m) := mul_le_mul_of_nonneg_right hb hq
          _ = m ⬝ᵥ m * (g * X * (m ⬝ᵥ Y *ᵥ m)) := by ring
      have h4 := le_of_mul_le_mul_left h3 hpos
      nlinarith

private lemma size_coords_of_reduced (hJ2 : J2) {g : ℕ} {c : ℝ} (hc : 0 < c) {τ : Pt g}
    (hτ : Reduced c τ) : IsSiegelSizeBounded (upperTriangleCoords τ) ((1 / 2 + 1 / c + 1 / c ^ 2) * (1 + trIm τ)) := by
  obtain ⟨hs, hdiag, hoff, hquad, hre⟩ := hτ
  have hT : ∀ k, (τ k k).im ≤ trIm τ := fun k =>
    Finset.single_le_sum (f := fun i => (τ i i).im) (fun i _ => hc.le.trans (hdiag i))
      (Finset.mem_univ k)
  have hT0 : 0 ≤ trIm τ := Finset.sum_nonneg fun i _ => hc.le.trans (hdiag i)
  have ha : 0 ≤ 1 / c := by positivity
  have hb : 0 ≤ 1 / c ^ 2 := by positivity
  have hK : 1 / c ^ 2 ≤ (1 / 2 + 1 / c + 1 / c ^ 2) * (1 + trIm τ) := by nlinarith
  refine ⟨fun p => ?_, fun m => ?_⟩
  · show ‖τ p.1.1 p.1.2‖ ≤ _
    have h1 := norm_le_abs_re_add_abs_im (τ p.1.1 p.1.2)
    have h2 := hre p.1.1 p.1.2
    have h3 : |(τ p.1.1 p.1.2).im| ≤ trIm τ * (1 / c) := by
      rw [← div_eq_mul_one_div, le_div_iff₀ hc, mul_comm]
      exact (hoff _ _).trans (hT _)
    nlinarith
  · rw [(hJ2 g).1 τ hs]
    set q := m ⬝ᵥ τ.map im *ᵥ m
    have hmm : 0 ≤ m ⬝ᵥ m := Finset.sum_nonneg fun i _ => mul_self_nonneg (m i)
    have hs2 : c * (m ⬝ᵥ m) ≤ ∑ i, (τ i i).im * m i ^ 2 := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (sub_nonneg.2 (hdiag i)) (sq_nonneg (m i))]
    have hq : c ^ 2 * (m ⬝ᵥ m) ≤ q := by
      have := hquad m
      nlinarith
    have hq0 : 0 ≤ q := le_trans (by positivity) hq
    calc m ⬝ᵥ m = 1 / c ^ 2 * (c ^ 2 * (m ⬝ᵥ m)) := by field_simp
      _ ≤ 1 / c ^ 2 * q := by gcongr
      _ ≤ _ := mul_le_mul_of_nonneg_right hK hq0

private lemma norm_sym_apply_le {g : ℕ} {v : SymmetricCoordinateSpace g} {X : ℝ} (h : ∀ p, ‖v p‖ ≤ X) (i j : Fin g) :
    ‖sym v i j‖ ≤ X := by
  simp only [sym, of_apply]
  split_ifs <;> exact h _

theorem complexStructureBoundsImplication_holds : ComplexStructureBoundsImplication := by
  intro hJ2 hJ3 g
  refine ⟨fun γ => ?_, fun c hc => ⟨_, fun τ hτ => size_coords_of_reduced hJ2 hc hτ⟩⟩
  obtain ⟨G, hG, hAd⟩ := exists_abs_AdR_apply_le γ
  refine ⟨((g : ℝ) + 1) * ((G + 1) * ((g : ℝ) + 1) ^ 2) ^ 2, fun v hv X hX hSz => ?_⟩
  have hτ : sym v ∈ siegel g := hv
  have hJv : ∀ a b, |SiegelComplexStructureOfCoords v a b| ≤ ((g : ℝ) + 1) ^ 2 * X ^ 3 :=
    abs_siegelComplexStructure_apply_le hτ hX (norm_sym_apply_le hSz.1) hSz.2
  set X' := (G + 1) * ((g : ℝ) + 1) ^ 2 * X ^ 3 with hX'
  have hk : 1 ≤ ((g : ℝ) + 1) ^ 2 * X ^ 3 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]))
      (one_le_pow₀ hX)
  have hX'1 : 1 ≤ X' := by rw [hX', mul_assoc]; nlinarith
  obtain ⟨-, hw, -, -⟩ := (hJ2 g).2.2.2 γ v hv
  have hJw : ∀ a b, |SiegelComplexStructure (sym (actV γ v)) a b| ≤ X' := by
    intro a b
    have h := hAd (SiegelComplexStructureOfCoords v) _ hJv a b
    rw [← ((hJ3 g).2.2 γ).2 v hv] at h
    calc |SiegelComplexStructure (sym (actV γ v)) a b| ≤ G * (((g : ℝ) + 1) ^ 2 * X ^ 3) := h
      _ ≤ X' := by rw [hX', mul_assoc]; nlinarith
  obtain ⟨hent, hform⟩ := norm_le_and_dotProduct_le_of_abs_siegelComplexStructure_le hw hX'1 hJw
  refine ⟨fun p => ?_, fun m => (hform m).trans_eq (by rw [hX']; ring)⟩
  have hp : actV γ v p = sym (actV γ v) p.1.1 p.1.2 := by simp only [sym, of_apply, p.2, dite_true]
  rw [hp]
  exact (hent _ _).trans_eq (by rw [hX']; ring)

end SiegelZilberPink.AxSchanuelOnArc
