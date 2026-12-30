import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone
open AbcNumberFields.G (Blk BlockVariableName)

private theorem exists_rep_of_le_one (hR : RungCombinatorics) (hG : GramFacts) (hK' : CanonicalRepresentativesExist) (hRp : StandardRepLawsHold)
    (hB : BoxMoves) (hD : StandardRepGramForm) {A : Host} {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {K : Ctx A n} {dep : ι → ℕ} {τ : ι → ℝ≥0} (a : Anchor K dep τ) (hK : K.Std)
    (hS : Shape K dep τ) (s t : Blk dep → ℝ≥0) (hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1) :
    ∃ y : A.M.F, A.Fin' y ∧ K.IsSmallLabel y ∧ K.IsStandardRep a.F (K.rows (BlockVariableName dep)) (G.wt dep s t) y (K.er 60) 100 1 ∧
      A.D y ≤ K.hgt a.zF (G.wt dep s t) + K.er 60 * K.lam * K.J ∧ nrm y.ctr ≤ K.Q * K.lam ∧
      A.TwistedHeight a.q a.Λ y ≤ 2 * K.er 9 * K.lam * K.J := by
  have hN := hK.num
  have hRL := hR K dep τ hN hS
  have hw := (hG K dep τ hN hS).wt_nrm 1 s t hst
  have hsum : ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ (K.Q : ℝ) ^ 28 :=
    calc ∑ x, (G.wt (n := n) dep s t x : ℝ) ≤ 2 * K.Q := hw.2
      _ ≤ 100 * (K.Q : ℝ) ^ 1 := by rw [pow_one]; linarith [hN.Q_pos]
      _ ≤ (K.Q : ℝ) ^ 28 := hN.mul_pow_le (by norm_num)
  obtain ⟨y, hslim, hrp, hhgt⟩ := hK' K hK a.F a.zF (G.wt dep s t) a.conf
    (fun α => (a.size α).1) hRL.card.2.2 hsum
  have hfam : K.S.Fam a.F ((10 : ℕ) * K.π) :=
    ((hB K hN).2 a.F a.zF a.conf hRL.card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
  have hnrm := (hD K hN a.F (K.rows (BlockVariableName dep)) (G.wt dep s t) (G.wt dep s t) y y (K.er 60) (K.er 60)
    100 100 1 1 hfam hrp hrp (by norm_num) (by norm_num)
    (le_trans (by norm_num) (hN.nat_mul_pow_le (i := 0) (j := 59) (by norm_num)))).2.2.1
  have hgd := hw.1
  simp only [Nat.cast_one, one_smul, one_mul] at hgd
  have hrp' : K.IsStandardRep a.F (K.rows (BlockVariableName dep)) (((1 : ℕ) : ℝ≥0) • G.wt dep s t) y ((1 : ℕ) * K.er 50) 10
      (K.Q ^ 10) := by
    simp only [Nat.cast_one, one_smul, one_mul]
    exact (hRp K hN a.F (K.rows (BlockVariableName dep))).mono _ y _ _ _ _ _ _ hrp (hN.geomScale_antitone (by norm_num))
      (by norm_num) (hN.nat_one_le_pow 10)
  have hgain := a.gain 1 s t y one_pos hst hrp'
  simp only [Nat.cast_one, one_mul] at hgain
  have h60 : K.er 60 ≤ K.lam := (hN.geomScale_antitone (Nat.zero_le 60)).trans_eq Ctx.Nums.geomScale_zero
  have hlam : K.lam ≤ 1 / 10 * K.Q * K.lam := by nlinarith [hN.Q_ge', hN.lam_pos]
  have h609 : K.er 60 * K.lam * K.J ≤ K.er 9 * K.lam * K.J :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hN.geomScale_antitone (by norm_num)) hN.lam_pos.le) hN.J_pos.le
  refine ⟨y, hrp.1.1, hslim, hrp, hhgt, ?_, ?_⟩
  · have := (abs_le.1 hnrm).2
    linarith
  · unfold Host.TwistedHeight
    linarith

theorem valsExistOf : ValsExistOf := by
  intro hR hG hK' hRp hB hD hMild hT A n ι _ _ K dep τ a hK hS
  have hN := hK.num
  have hx : ∀ s t : Blk dep → ℝ≥0, ∃ y : A.M.F, A.Fin' y ∧ ((∀ β, s β ≤ 1 ∧ t β ≤ 1) →
      K.IsSmallLabel y ∧ K.IsStandardRep a.F (K.rows (BlockVariableName dep)) (G.wt dep s t) y (K.er 60) 100 1 ∧
      A.D y ≤ K.hgt a.zF (G.wt dep s t) + K.er 60 * K.lam * K.J ∧ nrm y.ctr ≤ K.Q * K.lam ∧
      A.TwistedHeight a.q a.Λ y ≤ 2 * K.er 9 * K.lam * K.J) := by
    intro s t
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨y, hf, h⟩ := exists_rep_of_le_one hR hG hK' hRp hB hD a hK hS s t hst
      exact ⟨y, hf, fun _ => h⟩
    · exact ⟨0, (hMild K hN).zero.1, fun h => absurd h hst⟩
  choose x hxf hxr using hx
  have hl : ∀ (s t : Blk dep → ℝ≥0) (b : ℝ), ∃ l : ℤ, b * K.sig ≤ l ∧
      (l : ℝ) ≤ b * K.sig + 2 * K.er 4 ∧
      ((∀ β, s β ≤ 1 ∧ t β ≤ 1) → -(K.er 4 * K.J) ≤ A.Phi a.q a.Λ ((x s t).step l)) := by
    intro s t b
    by_cases hst : ∀ β, s β ≤ 1 ∧ t β ≤ 1
    · obtain ⟨-, hrp, -, hn, hd⟩ := hxr s t hst
      obtain ⟨l, h1, h2, h3⟩ := hT a hN hS (G.wt dep s t) (x s t) (b * K.sig) hrp hn hd
      exact ⟨l, h1, h2, fun _ => h3⟩
    · refine ⟨⌈b * K.sig⌉, Int.le_ceil _, ?_, fun h => absurd h hst⟩
      have h1 := Int.ceil_lt_add_one (b * K.sig)
      have h2 := hN.one_le_geomScale (i := 4) (by norm_num)
      linarith
  choose lev hlev₁ hlev₂ hlev₃ using hl
  exact ⟨⟨x, lev, hxf, hxr, fun s t b => ⟨hlev₁ s t b, hlev₂ s t b⟩, hlev₃⟩⟩

end AbcNumberFields.DegreeFree.Layer.Bounded
