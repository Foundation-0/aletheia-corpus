import AbcConjecture.NumberFields.Elimination.Statement

open MvPolynomial Finsupp
noncomputable section
namespace AbcNumberFields.Elimination
open AbcFoundations.WittJets.WittPolynomials

private def positiveLevelEquiv (r m : ℕ) :
    ({v : Var (constDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (Var (constDepth r (m + 1)))) ≃ Fin r × Fin m where
  toFun v := (v.1.1.1, ⟨v.1.1.2 - 1, by
    have h₁ := v.1.2
    have h₂ : v.1.1.2 ≠ 0 := v.2
    simp only [constDepth] at h₁
    omega⟩)
  invFun x := ⟨⟨(x.1, x.2.1 + 1), by simp [constDepth]⟩, fun h => Nat.succ_ne_zero _ h⟩
  left_inv v := by
    obtain ⟨⟨⟨l, j⟩, hj⟩, hv⟩ := v
    have h₂ : j ≠ 0 := hv
    apply Subtype.ext
    apply Subtype.ext
    show (l, j - 1 + 1) = (l, j)
    rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero h₂)]
  right_inv x := by simp

private theorem ncard_compl_levelZero (r m : ℕ) :
    ({v : Var (constDepth r (m + 1)) | v.1.2 = 0}ᶜ : Set (Var (constDepth r (m + 1)))).ncard = r * m := by
  rw [← Nat.card_coe_set_eq, Nat.card_congr (positiveLevelEquiv r m), Nat.card_prod, Nat.card_fin, Nat.card_fin]

private theorem isBase_levelZero (r m : ℕ) : IsBase {v : Var (constDepth r (m + 1)) | v.1.2 = 0} := by
  intro v hv u _ hu
  simp only [Set.mem_ofPred_eq] at hv ⊢
  omega

private theorem isBase_diff {r m : ℕ} {S : Set (Var (constDepth r (m + 1)))} (hS : IsBase S) {y : Var (constDepth r (m + 1))}
    (hy : y.1.2 ≠ 0)
    (hmax : ∀ v ∈ S \ {v : Var (constDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2) : IsBase (S \ {y}) := by
  intro v hv u hu₁ hu₂
  refine ⟨hS v hv.1 u hu₁ hu₂, ?_⟩
  rintro rfl
  have hvy : v.1.2 ≤ u.1.2 := hmax v ⟨hv.1, by simp only [Set.mem_ofPred_eq]; omega⟩
  exact hv.2 (Subtype.ext (Prod.ext hu₁.symm (le_antisymm hvy hu₂)))

private theorem meets_levelZero (hdrop : DropCoordinate) (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [IsAlgClosed K]
    [CharP K p] (r m : ℕ) (Q : O K (constDepth r (m + 1))) (γ δ e : ℕ) (hγ : Q ∈ weightedDegreeLE p _ K 1 γ) (hδ : 0 < δ)
    (hδγ : δ ≤ γ) (he : γ + 1 ≤ e * δ) (hp : (r * m).factorial * e ^ (r * m) ≤ p) :
    ∀ (n : ℕ) (S : Set (Var (constDepth r (m + 1)))) (c : ℝ), IsBase S → {v | v.1.2 = 0} ⊆ S →
      (S \ {v | v.1.2 = 0}).ncard = n → Sᶜ.ncard + n = r * m → Meets (DerivativeIdeal₂ p c Q) S →
      Meets (DerivativeIdeal₂ p (c + 2 * δ * n) Q) {v | v.1.2 = 0} := by
  intro n
  induction n with
  | zero =>
    intro S c _ hsub hn _ hmeets
    have hS : S = {v | v.1.2 = 0} :=
      le_antisymm (Set.sdiff_eq_empty.mp ((Set.ncard_eq_zero).mp hn)) hsub
    simpa [hS] using hmeets
  | succ n ih =>
    intro S c hS hsub hn hc hmeets
    classical
    have hfin : (S \ {v | v.1.2 = 0}).Finite := Set.toFinite _
    have hne : (S \ {v | v.1.2 = 0}).Nonempty := (Set.ncard_pos hfin).mp (by omega)
    obtain ⟨y, hyT, hmax⟩ := Finset.exists_max_image hfin.toFinset (fun v => v.1.2) (hfin.toFinset_nonempty.mpr hne)
    rw [Set.Finite.mem_toFinset] at hyT
    have hy0 : y.1.2 ≠ 0 := hyT.2
    have hmax' : ∀ v ∈ S \ {v : Var (constDepth r (m + 1)) | v.1.2 = 0}, v.1.2 ≤ y.1.2 := fun v hv =>
      hmax v ((Set.Finite.mem_toFinset hfin).mpr hv)
    have he0 : 0 < e := by
      rcases Nat.eq_zero_or_pos e with h | h
      · simp [h] at he
      · exact h
    have hpk : Sᶜ.ncard.factorial * e ^ (Sᶜ.ncard + 1) ≤ p :=
      le_trans (Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right he0 (by omega))) hp
    have hstep := hdrop p K r m S y Q c γ δ e hS hy0 hγ hδ hδγ he hpk hmeets
    have hcardS := Set.ncard_add_ncard_compl S
    have hcardS' := Set.ncard_add_ncard_compl (S \ {y})
    have hdiff : (S \ {y}).ncard = S.ncard - 1 := Set.ncard_sdiff_singleton_of_mem hyT.1
    have hSpos : 0 < S.ncard := (Set.ncard_pos (Set.toFinite S)).mpr ⟨y, hyT.1⟩
    have hn' : ((S \ {y}) \ {v | v.1.2 = 0}).ncard = n := by
      rw [Set.sdiff_sdiff_comm, Set.ncard_sdiff_singleton_of_mem hyT, hn]
      rfl
    have h := ih (S \ {y}) (c + 2 * δ) (isBase_diff hS hy0 hmax')
      (fun v hv => ⟨hsub hv, by rintro rfl; exact hy0 hv⟩) hn' (by omega) hstep
    have hc' : c + 2 * (δ : ℝ) * ((n + 1 : ℕ) : ℝ) = c + 2 * δ + 2 * δ * n := by
      push_cast
      ring
    rw [hc']
    exact h

theorem zeroEstimateOf : ZeroEstimateOf := by
  intro hpow hdrop p _ K _ _ _ r m Q γ δ e hQ hγ hδ hδγ he hp
  have hstart : Meets (DerivativeIdeal₂ p 0 Q) (Set.univ : Set (Var (constDepth r (m + 1)))) :=
    ⟨Q, Ideal.subset_span ⟨0, by simp [deg], by rw [D_zero]; rfl⟩, hQ, by simp [MvPolynomial.supported_univ]⟩
  have hmeets := meets_levelZero hdrop p K r m Q γ δ e hγ hδ hδγ he hp (r * m) Set.univ 0 (fun _ _ _ _ _ => trivial)
    (Set.subset_univ _) (by rw [← Set.compl_eq_univ_sdiff, ncard_compl_levelZero]) (by simp) hstart
  obtain ⟨ρ, R, hρ, hR, hsupp, hmem, hdeg⟩ :=
    hpow p K r m {v | v.1.2 = 0} Q (0 + 2 * δ * (r * m : ℕ)) γ δ e (isBase_levelZero r m) hγ hδ hδγ he hmeets
  rw [ncard_compl_levelZero] at hdeg
  have hc : (0 : ℝ) + 2 * δ * ((r * m : ℕ) : ℝ) + δ = (2 * (r * m) + 1) * δ := by
    push_cast
    ring
  rw [hc] at hmem
  exact ⟨ρ, R, hρ, hR, hsupp, hmem, hdeg⟩

end AbcNumberFields.Elimination
