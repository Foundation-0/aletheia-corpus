import AbcConjecture.NumberFields.Effective.Scale.StatementPrerequisites
import AbcConjecture.NumberFields.Effective.Scale.Arithmetic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.Scale
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.E.Rep AbcNumberFields.E.Exact
open AbcNumberFields.G (Blk BlockVariableName)
open AbcFoundations.WittJets (LatticeWord)
open AbcFoundations.WittJets.AutomorphicFormDictionary (wordSize₂)

private theorem rel_mem_unit (A : Arith) (q : Nat.Primes) (S T : A.M.Sub Unit) :
    0 ≤ ValLat.rel S T ∧ ValLat.rel S T ≤ 1 := by
  have hm := (A.pl q).mass_one
  refine ⟨sub_nonneg.2 (ValLat.strict.monotone inf_le_left), ?_⟩
  exact (sub_le_self _ (Fil.val_nonneg _)).trans ((Fil.val_le_mass _).trans_eq hm)

private theorem norm_center_indicator_le_one₂ (A : Arith) (q : Nat.Primes) (T : A.M.Sub Unit) :
    nrm (Fil.ind T).ctr ≤ 1 := by
  have hm := (A.pl q).mass_one
  have h₁ := Fil.norm_centered_le hm (Fil.ind T)
  have h₂ : nrm (Fil.ind T) ^ 2 ≤ 1 := (Fil.nrm_ind_sq T).trans_le ((Fil.val_le_mass T).trans_eq hm)
  exact h₁.trans ((sq_le_one_iff₀ (nrm_nonneg _)).1 h₂)

private theorem index_errors_le {A : Arith} {d : Degree A} {n : ℕ} {K : Ctx d n} (hK : K.Nums) :
    4 + 2 * (K.er 3 * K.J) + 2 * (K.er 10 * K.J) + K.er 10 * K.J +
      K.J * (2 * K.er 60 + 1 + 2 * K.er 10) + 2 * K.er 4 * K.J ≤ K.er 2 * K.J := by
  have hJ := hK.one_le_J
  have h60 := hK.one_le_errorUnit (i := 60) (by norm_num)
  have a₁ := hK.hundred_mul_er_le_of_lt (i := 2) (j := 3) (by norm_num)
  have a₂ := hK.hundred_mul_er_le_of_lt (i := 3) (j := 4) (by norm_num)
  have a₃ := hK.hundred_mul_er_le_of_lt (i := 4) (j := 10) (by norm_num)
  have a₄ := hK.hundred_mul_er_le_of_lt (i := 10) (j := 60) (by norm_num)
  have hsum : 2 * K.er 3 + 2 * K.er 4 + 5 * K.er 10 + 7 * K.er 60 ≤ K.er 2 := by
    linarith [hK.errorUnit_pos₂ 60]
  have hJ' := mul_le_mul_of_nonneg_right hsum (zero_le_one.trans hJ)
  have hprod := mul_nonneg (sub_nonneg.2 h60) (zero_le_one.trans hJ)
  nlinarith

theorem liouvilleOf : LiouvilleOf := by
  intro kits rungCombinatoricsOf₂ standardRepLaws₂ stdRepFrame famOfMove rpDist indexBound wordShaped slabUpperBound corner
  intro A d n ι _ _ K dep τ a hK hS V
  intro z ω γ x x' hz hslab hω hωτ hx hx' hsz hcorner hcut
  obtain ⟨p, hpvol, hpslab, hpmv⟩ := hslab
  have hJ0 : 0 ≤ K.J := hK.J_pos.le
  obtain ⟨y', hdist', hsub⟩ := corner a hK hS V (fun β => ω (G.Blk.l β)) (fun β => hω _)
  have hszx : wordSize₂ x ≤ K.Q := le_trans (Nat.le_add_right _ _) hsz
  have hszx' : wordSize₂ x' ≤ K.Q := le_trans (Nat.le_add_left _ _) hsz
  have hWS := (wordShaped a hK hS V x hx hszx).1
  have hWK := (wordShaped a hK hS V x' hx' hszx').1
  have hrep := (V.rep 0 (fun β => ω (G.Blk.l β)) (fun β => ⟨by simp, hω _⟩)).2.1
  have rpl := standardRepLaws₂ K hK (BlockVariableName dep)
  have hrp50 := rpl.mono a.F _ _ _ (K.er 50) _ 10 _ (K.Q ^ 10) hrep (hK.er_anti_of_le (by norm_num : 50 ≤ 60))
    (by norm_num) (hK.nat_one_le_pow 10)
  have hray := hpslab _ hrp50
  have heL : ∀ T, Phi d a.q a.Λ T + K.J * ip (Fil.ind T).ctr (V.x 0 fun β => ω (G.Blk.l β)).ctr -
      K.er 10 * K.J ≤ Phi d a.q p T := by
    intro T
    have hΛ := (kits.exact.t3 A d a.q a.Λ a.vol).1 T 1
    have hp := (kits.exact.t3 A d a.q p hpvol).1 T 1
    simp only [TwistedHeight₂, one_smul, NNReal.coe_one, one_mul] at hΛ hp
    have hb := hray.2 (Fil.ind T)
    have hn := mul_le_mul_of_nonneg_left (norm_center_indicator_le_one₂ A a.q T)
      (mul_nonneg (hK.errorUnit_pos₂ 10).le hJ0)
    linarith
  have heU : ∀ T, T = x.eval V.val ⊔ x'.eval V.val ∨ T = x.eval V.val ⊓ x'.eval V.val →
      Phi d a.q p T ≤ K.J * ip (Fil.ind T).ctr (V.x 0 fun β => ω (G.Blk.l β)).ctr + K.er 3 * K.J := by
    rintro T (rfl | rfl)
    · exact slabUpperBound a hK hS V ω p (x ⊔ x') hω hpvol hpslab ⟨hx, hx'⟩ hsz
    · exact slabUpperBound a hK hS V ω p (x ⊓ x') hω hpvol hpslab ⟨hx, hx'⟩ hsz
  have heg := hpmv z hz hωτ
  have hgx : dist (a.mv z • V.x 0 fun β => ω (G.Blk.l β)) (V.x 0 fun β => ω (G.Blk.l β)) ≤
      2 * K.er 60 + 1 := by
    have h₁ := rpl.mv a.F _ _ _ _ _ (a.mv z) a.conf.1 hrep
    have h₂ := rpl.off _ (G.fr dep z a.F) _ _ _ 99 _ (a.mv_off z hz) h₁
    have h₃ : K.IsEffectiveStandardRep a.F (G.wt dep 0 fun β => ω (G.Blk.l β)) (a.mv z • V.x 0 fun β => ω (G.Blk.l β))
        (K.er 60) 99 1 := by
      have := (stdRepFrame K a.F z 0 (fun β => ω (G.Blk.l β)) 1 _ _ 99 1 fun β => Or.inl (by simp)).1
        (by rwa [one_smul])
      rwa [one_smul] at this
    have hfam := (famOfMove K hK a.F a.F a.zF 1 a.conf (fun α => (a.size α).2)
      (rungCombinatoricsOf₂ K dep τ hK hS).card.2.2).2.1
    have hc : 1 + 1 ≤ K.Q ^ 59 := by
      have h100 := hK.nat_mul_pow_le (i := 0) (j := 59) (by norm_num)
      rw [pow_zero, mul_one] at h100
      omega
    have hd := rpDist K hK a.F _ _ _ _ _ _ 99 100 1 1 hfam h₃ hrep (by norm_num) (by norm_num) hc
    rw [hd.2.2.2.2, sub_zero] at hd
    linarith [(abs_le.1 hd.1).2]
  have hlev := (V.win 0 (fun β => ω (G.Blk.l β)) γ).2
  have hcut' : (x.eval V.val ⊔ x'.eval V.val) ⊓
      (V.x 0 fun β => ω (G.Blk.l β)).step ((V.lev 0 (fun β => ω (G.Blk.l β)) γ : ℤ) : ℝ) ≤ x'.eval V.val := by
    have e : V.val ⟨0, 0, fun β => ω (G.Blk.l β), γ⟩ =
        (V.x 0 fun β => ω (G.Blk.l β)).step ((V.lev 0 (fun β => ω (G.Blk.l β)) γ : ℤ) : ℝ) := by
      simp only [Anchor.Vals.val, a.mv_zero]
      exact A.act.one Unit _
    rw [← e]
    exact hcut
  have hIB := indexBound d K.J ((V.lev 0 (fun β => ω (G.Blk.l β)) γ : ℤ) : ℝ) (K.er 3 * K.J)
    (K.er 10 * K.J) (K.er 10 * K.J) a.q a.Λ p (a.mv z) (V.x 0 fun β => ω (G.Blk.l β)) y'
    (x.eval V.val) (x'.eval V.val) hWS hWK hpvol hJ0 hcut' (hsub _ hcorner) heU heL heg
  obtain ⟨hr0, hr1⟩ := rel_mem_unit A a.q (x.eval V.val) (x'.eval V.val)
  have hΨ0 : a.Ψ 0 (x'.eval V.val) = Phi d a.q a.Λ (x'.eval V.val) := by
    simp [Anchor.Ψ, a.mv_zero]
  have hΨz : a.Ψ z (x.eval V.val) = Phi d a.q (a.mv z • a.Λ) (x.eval V.val) := rfl
  have hA : K.J * ((V.lev 0 (fun β => ω (G.Blk.l β)) γ : ℤ) : ℝ) * ValLat.rel (x.eval V.val) (x'.eval V.val) ≤
      γ * K.sig * K.J * ValLat.rel (x.eval V.val) (x'.eval V.val) + 2 * K.er 4 * K.J := by
    have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlev hJ0) hr0
    have h₂ := mul_le_of_le_one_right (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2)
      (hK.errorUnit_pos₂ 4).le) hJ0) hr1
    nlinarith
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hgx (mul_le_mul_of_nonneg_left hdist' (by norm_num : (0 : ℝ) ≤ 2))) hJ0
  have hE := index_errors_le hK
  rw [hΨ0, hΨz]
  linarith

end AbcNumberFields.E.Scale
