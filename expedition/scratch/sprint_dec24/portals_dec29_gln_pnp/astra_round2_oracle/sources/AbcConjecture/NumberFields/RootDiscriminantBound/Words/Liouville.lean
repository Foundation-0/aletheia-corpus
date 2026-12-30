import AbcConjecture.NumberFields.RootDiscriminantBound.StageHypotheses
import AbcConjecture.NumberFields.RootDiscriminantBound.UnitArithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Layer.Bounded
open AbcFoundations AbcFoundations.Heights HCone NumberField UniformInequality
open AbcNumberFields.E (IVar IsConfiguration₂ Off mvF)
open AbcNumberFields.E.Scale (app)
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

private theorem rel_mem_unit (A : Host) (S T : A.M.Sub Unit) :
    0 ≤ ValLat.rel S T ∧ ValLat.rel S T ≤ 1 := by
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  refine ⟨sub_nonneg.2 (ValLat.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (Fil.val_nonneg _)).trans ((Fil.val_le_mass _).trans_eq hm)

private theorem norm_center_indicator_le_one (A : Host) (T : A.M.Sub Unit) : nrm (Fil.ind T).ctr ≤ 1 := by
  have hm : AbcFoundations.mass (A.M.Sub Unit) = 1 := A.mass
  have h₁ := Fil.norm_centered_le hm (Fil.ind T)
  have h₂ : nrm (Fil.ind T) ^ 2 ≤ 1 :=
    (Fil.nrm_ind_sq T).trans_le ((Fil.val_le_mass T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (nrm_nonneg _)).1 h₂)

private theorem index_errors_le {A : Host} {n : ℕ} {K : Ctx A n} (hK : K.Nums) :
    4 + 2 * (K.er 3 * K.J) + 2 * (K.er 10 * K.J) + K.er 10 * K.J +
      K.J * (2 * K.er 60 + 1 + 2 * K.er 10) + 2 * K.er 4 * K.J ≤ K.er 2 * K.J := by
  have hJ := hK.one_le_J
  have h60 := hK.one_le_geomScale (i := 60) (by norm_num)
  have a₁ := hK.hundred_mul_geomScale_le (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.hundred_mul_geomScale_le (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.hundred_mul_geomScale_le (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.hundred_mul_geomScale_le (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.er 3 + 2 * K.er 4 + 5 * K.er 10 + 7 * K.er 60 ≤ K.er 2 := by
    linarith [hK.geomScale_pos 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJ)
  have hprod := mul_nonneg (sub_nonneg.2 h60) (zero_le_one.trans hJ)
  nlinarith

private theorem isAdmissibleNumerator_two_of_one {A : Host} {n : ℕ} {ι : Type} {K : Ctx A n} {q : Nat.Primes} {Mx : ι → ℕ}
    {z : ι → K.C → ℤ} (hz : IsAdmissibleNumerator K q Mx 1 z) : IsAdmissibleNumerator K q Mx 2 z := fun l I =>
  (hz l I).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem liouvilleOf : LiouvilleOf := by
  intro rungCombinatoricsOf₂ standardRepLaws₂ rowFacts stdRepFrame boxMoves rpDist indexBound wordShaped slabUpperBound corner
    A n ι _ _ K dep τ a hK hS V z ω γ x x' hz hslab hω hωτ hx hx' hsz hcorner hcut
  obtain ⟨p, hpvol, hpslab, hpmv⟩ := hslab
  have hJ0 : 0 ≤ K.J := hK.J_pos.le
  set ω' : Blk dep → ℝ≥0 := fun β => ω (G.Blk.l β)
  obtain ⟨y', hdist', hsub⟩ := corner a hK hS V ω' (fun β => hω _)
  have hszx : wordSize₂ x ≤ K.Q := le_trans (Nat.le_add_right _ _) hsz
  have hszx' : wordSize₂ x' ≤ K.Q := le_trans (Nat.le_add_left _ _) hsz
  have hWS := (wordShaped a hK hS V x hx hszx).1
  have hWK := (wordShaped a hK hS V x' hx' hszx').1
  have hrep := (V.rep 0 ω' (fun β => ⟨by simp, hω _⟩)).2.1
  have rpl := standardRepLaws₂ K hK a.F (K.rows (BlockVariableName dep))
  have hrp50 := rpl.mono _ _ _ (K.er 50) _ 10 _ (K.Q ^ 10) hrep (hK.geomScale_antitone (by norm_num))
    (by norm_num) (hK.nat_one_le_pow 10)
  have hray := hpslab _ hrp50
  have heL : ∀ T, A.Phi a.q a.Λ T + K.J * ip (Fil.ind T).ctr (V.x 0 ω').ctr - K.er 10 * K.J ≤
      A.Phi a.q p T := by
    intro T
    have hΛ := K.S.laws.twist.ind a.q a.Λ T 1 a.vol
    have hp := K.S.laws.twist.ind a.q p T 1 hpvol
    simp only [Host.TwistedHeight, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := hray.2 (Fil.ind T)
    have hn := mul_le_mul_of_nonneg_left (norm_center_indicator_le_one A T)
      (mul_nonneg (hK.geomScale_pos 10).le hJ0)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      A.Phi a.q p T ≤ K.J * ip (Fil.ind T).ctr (V.x 0 ω').ctr + K.er 3 * K.J := by
    rintro T (rfl | rfl)
    · exact slabUpperBound a hK hS V ω p (x ⊔ x') hω hpvol hpslab ⟨hx, hx'⟩ hsz
    · exact slabUpperBound a hK hS V ω p (x ⊓ x') hω hpvol hpslab ⟨hx, hx'⟩ hsz
  have heg := hpmv z hz hωτ
  have hgx : dist (a.mv z • V.x 0 ω') (V.x 0 ω') ≤ 2 * K.er 60 + 1 := by
    obtain ⟨hW0, -, -, hpull, -⟩ := (rowFacts K).2 dep z 0
    rw [zero_add, hW0] at hpull
    have hoff : Off (mvF (a.mv z) a.F) (app (frV K dep z) a.F) (((1 : ℕ) : ℝ) * K.π) := by
      rw [Nat.cast_one, one_mul]
      exact a.mv_off z (isAdmissibleNumerator_two_of_one hz)
    have h₁ := rpl.carry a.F (frV K dep z) (frW K dep z) (a.mv z) _ _ _ 99 1 1 a.conf.1 hoff
      hpull hrep
    have h₃ : K.IsStandardRep a.F (K.rows (BlockVariableName dep)) (G.wt dep 0 ω') (a.mv z • V.x 0 ω') (K.er 60) 99 1 := by
      have := stdRepFrame K hK a.F z 0 0 ω' 1 _ _ 99 1 (fun β => Or.inl (by simp))
        (by rwa [one_smul])
      rwa [one_smul, hW0] at this
    have hfam := ((boxMoves K hK).2 a.F a.zF a.conf
      (rungCombinatoricsOf₂ K dep τ hK hS).card.2.2).1 (fun α => (a.size α).2) 10 (by norm_num)
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have h100 := hK.nat_mul_pow_le (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at h100
      omega
    have hd := rpDist K hK a.F _ _ _ _ _ _ _ 99 100 1 1 hfam h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hlev := (V.win 0 ω' γ).2
  have hcut' : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 ω').step ((V.lev 0 ω' γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, ω', γ⟩ = (V.x 0 ω').step ((V.lev 0 ω' γ : ℤ) : ℝ) := by
      simp only [Anchor.Vals.val, a.mv_zero]
      exact A.act.one Unit _
    rw [← e]
    exact hcut
  have hIB := indexBound K.S.c₀ K.J ((V.lev 0 ω' γ : ℤ) : ℝ) (K.er 3 * K.J) (K.er 10 * K.J)
    (K.er 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 ω') y' (x.eval V.val) (x'.eval V.val)
    K.S.laws.twist hWS hWK hpvol hJ0 hcut' (hsub _ hcorner) heU heL heg
  obtain ⟨hr0, hr1⟩ := rel_mem_unit A (x.eval V.val) (x'.eval V.val)
  have hΨ0 : a.Ψ 0 (x'.eval V.val) = A.Phi a.q a.Λ (x'.eval V.val) := by
    simp [Anchor.Ψ, a.mv_zero]
  have hΨz : a.Ψ z (x.eval V.val) = A.Phi a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.lev 0 ω' γ : ℤ) : ℝ) * ValLat.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * ValLat.rel (x.eval V.val) (x'.eval V.val) + 2 * K.er 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJ0) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.geomScale_pos 4).le) hJ0) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hdist' (by norm_num : (0 : ℝ) ≤ 2))) hJ0
  have hE := index_errors_le hK
  rw [hΨ0, hΨz]
  linarith

end AbcNumberFields.DegreeFree.Layer.Bounded
