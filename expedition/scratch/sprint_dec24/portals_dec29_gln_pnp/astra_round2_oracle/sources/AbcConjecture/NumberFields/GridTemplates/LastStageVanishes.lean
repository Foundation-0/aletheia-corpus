import AbcConjecture.NumberFields.GridTemplates.Stages
import AbcConjecture.Foundations.WittJets.WittPolynomials.Filtrations
import AbcConjecture.Foundations.WittJets.WittPolynomials.HopfTaylorExpansion
import AbcConjecture.Foundations.WittJets.WittPolynomials.MonomialCount
import AbcConjecture.Foundations.WittJets.WittPolynomials.WittTaylor.Basic

open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.BlockC.Gridded
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial
open AbcFoundations.WittJets (LatticeWord relativeFinrank)

variable [Size]

section chain
variable {ι κ φ : Type} {n s k : ℕ}

theorem null_succ_eq (p : ℕ) [Fact p.Prime] (r : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → O (JetTheory.Kb p) fun _ : ι => n) (j : ℕ) :
    null p (JetTheory.Kb p) n k r τ γ U (j + 1) = null p (JetTheory.Kb p) n k r τ γ U j ⊔ newS p n k r τ γ U j :=
  rfl

theorem exists_newS_of_ev_ne (p : ℕ) [Fact p.Prime] (r : Pt p κ (O (JetTheory.Kb p) fun _ : ι => n)) (τ : ι → ℝ)
    (γ : ℕ → ℝ) (U : ℕ → φ → O (JetTheory.Kb p) fun _ : ι => n) (w : Pt p ι (JetTheory.Kb p)) :
    ∀ (j : ℕ) (F : O (JetTheory.Kb p) fun _ : ι => n), F ∈ null p (JetTheory.Kb p) n k r τ γ U j →
      ev (JetTheory.Kb p) (fun _ : ι => n) w F ≠ 0 →
      ∃ i < j, ∃ G ∈ newS p n k r τ γ U i, ev (JetTheory.Kb p) (fun _ : ι => n) w G ≠ 0
  | 0, F, hF, hne => by
    have h0 : F = 0 := (Submodule.mem_bot _).1 hF
    exact (hne (by rw [h0, map_zero])).elim
  | j + 1, F, hF, hne => by
    rw [null_succ_eq] at hF
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hF
    by_cases hb0 : ev (JetTheory.Kb p) (fun _ : ι => n) w b = 0
    · have ha0 : ev (JetTheory.Kb p) (fun _ : ι => n) w a ≠ 0 := by
        intro h; exact hne (by rw [map_add, h, hb0, add_zero])
      obtain ⟨i, hi, G, hG, hG0⟩ := exists_newS_of_ev_ne p r τ γ U w j a ha ha0
      exact ⟨i, Nat.lt_succ_of_lt hi, G, hG, hG0⟩
    · exact ⟨j, Nat.lt_succ_self j, b, hb, hb0⟩

theorem eval_emb_intPoint (p : ℕ) [Fact p.Prime] (y : TemplateTower ι κ φ s → ℤ) (z : ι → ℤ)
    (h : ∀ m, y (.inl m) ≡ z m [ZMOD (p : ℤ) ^ n]) (F : O (JetTheory.Kb p) fun _ : ι => n) :
    ev (JetTheory.Kb p) (templateDepth ι κ φ n s) (auxiliaryPoint p (JetTheory.Kb p) y) (emb (κ := κ) (φ := φ) (s := s) p n F) =
      ev (JetTheory.Kb p) (fun _ : ι => n) (auxiliaryPoint p (JetTheory.Kb p) z) F := by
  unfold emb ev
  rw [MvPolynomial.aeval_rename]
  congr 1
  congr 1
  funext v
  have ht := truncate_integerPoint_eq_of_modEq (p := p) (S := JetTheory.Kb p) (ι := Unit) (z := fun _ => y (.inl v.1.1))
    (z' := fun _ => z v.1.1) (l := ()) (n := n) (h v.1.1)
  exact WittTaylor.truncate_eq_iff.1 ht v.1.2 v.2

private theorem templateDepth_le₂ (hn : 0 < n) (l : TemplateTower ι κ φ s) : templateDepth ι κ φ n s l ≤ n := by
  rcases l with m | c | jf | jm | u
  all_goals first | exact le_rfl | exact hn

end chain

section constants
private theorem cC_nonneg (k s j : ℕ) : 0 ≤ cC k s j := by
  unfold cC qC eC
  split_ifs
  · exact le_rfl
  · positivity

theorem stageConstant_nonneg (k : ℕ) : 0 ≤ eC k := by
  unfold eC; positivity

theorem thC_le_muC {k s : ℕ} (hθ : 0 < thC k s) (j : ℕ) : thC k s ≤ muC k s j := by
  unfold muC
  have : (0 : ℝ) ≤ ((s - j : ℕ) : ℝ) := Nat.cast_nonneg _
  exact le_mul_of_one_le_left hθ.le (by linarith)

theorem thC_le_nuC (k s j : ℕ) : thC k s ≤ nuC k s j := by
  unfold nuC
  refine le_add_of_nonneg_right (mul_nonneg ?_ (Finset.sum_nonneg fun i _ => cC_nonneg k s i))
  unfold qC; positivity

theorem latticeBound_mono₂ {k s i j : ℕ} (hij : i ≤ j) : rB k s i ≤ rB k s j := by
  unfold rB
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (cC_nonneg k s 1) (stageConstant_nonneg k))
  refine pow_le_pow_right₀ ?_ (by omega)
  have : 0 ≤ (k : ℝ) ^ 2 / (3 * eC k) := div_nonneg (sq_nonneg _) (by have := stageConstant_nonneg k; positivity)
  linarith

private theorem blockSize_pos₂ (k : ℕ) : (0 : ℝ) < Size.sz k := by exact_mod_cast (show 0 < Size.sz k by have := Size.big k; omega)
end constants

section count
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem stageTowers_last₂ (hs : 0 < s) : StageTowers (ι := ι) (φ := φ) κ (⟨s - 1, by omega⟩ : Fin s) = Finset.univ := by
  ext l
  simp only [StageTowers, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  rcases l with m | c | jf | jm | u
  · trivial
  · trivial
  · trivial
  · exact Fin.le_iff_val_le_val.2 (by have := jm.1.isLt; simp only; omega)
  · trivial


theorem card_var_templateDepth_le₂ (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k)
    (hn : n ≤ k) (hs : s ≤ k) : Fintype.card (Var (templateDepth ι κ φ n s)) ≤ (4 * k ^ 2 + 2 * k + 1) * k := by
  have e : Var (templateDepth ι κ φ n s) ≃ Σ l, Fin (templateDepth ι κ φ n s l) :=
    { toFun := fun v => ⟨v.1.1, ⟨v.1.2, v.2⟩⟩
      invFun := fun x => ⟨(x.1, x.2.1), x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun l _ => Fintype.card_fin _)) ?_
  simp only [Fintype.sum_sum_type, templateDepth, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul, Fintype.card_unit, mul_one, Fintype.card_sum]
  have h1 := Nat.mul_le_mul hι hn
  have h2 := Nat.mul_le_mul hκ hn
  have h3 := Nat.mul_le_mul hs hφ
  have h4 := Nat.mul_le_mul (Nat.mul_le_mul hs hι) hn
  have h5 : k * k ≤ k * k * k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_right _ h
  nlinarith

theorem finrank_truncatedJetSpace_pos {ι : Type} [Fintype ι] [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {N : ℝ}
    (hN : 0 < N) : 0 < Module.finrank (JetTheory.Kb p) (TruncatedDistribution p dep (JetTheory.Kb p) N) := by
  rw [Subspace.dual_finrank_eq]
  have h1 : (1 : O (JetTheory.Kb p) dep) ∈ PolynomialsDegreeLT p dep (JetTheory.Kb p) N := by
    rw [mem_dLt]
    intro a ha
    rw [support_one, Finset.mem_singleton] at ha
    subst ha
    simpa [deg] using hN
  exact Module.finrank_pos_iff_exists_ne_zero.2 ⟨⟨1, h1⟩, fun h => one_ne_zero (congrArg Subtype.val h)⟩

theorem mem_dLe_of_dLt {ι : Type} [DecidableEq ι] (p : ℕ) [Fact p.Prime] (dep : ι → ℕ) {K : Type} [CommRing K]
    {θ N μ : ℝ} (T : Finset ι) (hN : 0 ≤ N) (hμ : θ ≤ μ) {R : O K dep} (hR : R ∈ weightedDegreeLT p dep K 1 (θ * N)) :
    R ∈ weightedDegreeLE p dep K (towerIndicator T) (μ * N) ∧ R ∈ weightedDegreeLE p dep K 1 (μ * N) := by
  have hθμ : θ * N ≤ μ * N := mul_le_mul_of_nonneg_right hμ hN
  constructor
  · rw [mem_dLe]
    intro a ha
    have h1 : deg p (towerIndicator T) a ≤ deg p 1 a :=
      deg_mono (fun l => by unfold towerIndicator; split_ifs <;> simp) a
    linarith [(mem_dLt.1 hR) a ha]
  · rw [mem_dLe]
    intro a ha
    linarith [(mem_dLt.1 hR) a ha]
end count

section endgame
variable {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k : ℕ}

theorem cong_true_pts (p : ℕ) [Fact p.Prime] (hn : 0 < n) (z : ι → ℤ) (ρ : κ → MvPolynomial ι ℤ)
    (u : ℕ → φ → MvPolynomial ι ℤ) (y' : TemplatePoint ι s (bT ι n s k) → TemplateTower ι κ φ s → ℤ)
    (hc : Cong p n y' (yv (s := s) (k := k) n z ρ u)) (i j : Fin s) (hij : i ≤ j) :
    ∀ l ∈ StageTowers κ i, y' (.inr (.inl i)) l ≡ y' (.inr (.inl j)) l [ZMOD (p : ℤ) ^ templateDepth ι κ φ n s l] := by
  intro l hl
  have key : yv (s := s) (k := k) n z ρ u (.inr (.inl i)) l = yv (s := s) (k := k) n z ρ u (.inr (.inl j)) l := by
    rcases l with m | c | jf | ⟨j', m⟩ | w
    · rfl
    · rfl
    · rfl
    · simp only [StageTowers, Finset.mem_filter, Finset.mem_univ, true_and] at hl
      simp [yv, hl, le_trans hl hij]
    · rfl
  have h := (hc (.inr (.inl i)) l).trans (key ▸ (hc (.inr (.inl j)) l).symm)
  exact Int.ModEq.of_dvd (pow_dvd_pow _ (templateDepth_le₂ hn l)) h

theorem gridLastStageVanishes_holds : GridLastStageVanishes := by
  intro h1 h1e h1f h2 h9 h10 ι κ φ _ _ _ n s k hι hκ hφ hn0 hnk hLg z ρ u g τ γ x p _ N y' dp dq hρ hu hp hN
    hN3 hcong hdp hgap hrules hfit F hF
  by_contra hne
  obtain ⟨i, hi, G, hG, hG0⟩ := exists_newS_of_ev_ne p _ τ γ _ _ s F hF hne
  have hs : 0 < s := by omega
  have hk : 1 ≤ k := by omega
  have hsk := hLg.le
  have hθ := hLg.pos
  have h11a := hLg.count
  have h11f : (4 * k ^ 2 + 2 * k + 1) * k ≤ Size.sz k := by
    have := Size.big k
    nlinarith [Nat.mul_le_mul hk (le_refl (k ^ 2)), Nat.mul_le_mul hk (le_refl k)]
  have hNpos : 0 < N := lt_of_lt_of_le (blockSize_pos₂ k) hN
  let i' : Fin s := ⟨i, hi⟩
  let L : Fin s := ⟨s - 1, by omega⟩
  have hiL : i' ≤ L := Fin.le_iff_val_le_val.2 (by simp only [i', L]; omega)
  have h9' := h9 ι κ φ n s k hι hκ hφ hn0 hnk hLg z ρ u g τ γ x p N y' hfit (fun c => (hρ c).1) hu hp hN hN3
    hcong i' (fun _ => G) (fun _ => hG)
  have hev : ev (JetTheory.Kb p) (templateDepth ι κ φ n s) (auxiliaryPoint p (JetTheory.Kb p) (y' (.inr (.inl L))))
      (∏ _a : Fin (mC k s (i' + 1) N), emb (κ := κ) (φ := φ) (s := s) p n G) ≠ 0 := by
    rw [map_prod]
    simp only [eval_emb_intPoint p (y' (.inr (.inl L))) z (fun m => hcong (.inr (.inl L)) (.inl m)) G]
    rw [Finset.prod_const]
    exact pow_ne_zero _ hG0
  have hE := h1e p (templateDepth ι κ φ n s) N y' (.inr (.inl L)) (thC k s) (Kw κ n x i')
    (∏ _a : Fin (mC k s (i' + 1) N), emb (κ := κ) (φ := φ) (s := s) p n G) hev hθ
    (fun R hR => h9' R
      (mem_dLe_of_dLt p _ (StageTowers (ι := ι) (φ := φ) κ i') hNpos.le (thC_le_muC hθ _) hR).1
      (mem_dLe_of_dLt p _ (StageTowers (ι := ι) (φ := φ) κ i') hNpos.le (thC_le_nuC k s _) hR).2)
  have hL : (LatticeWord.atom (Letter.t (.inr (.inl L)) Finset.univ (thC k s)) :
      LatticeWord (Letter (TemplateTower ι κ φ s) (TemplatePoint ι s (bT ι n s k)))) = TruePointWord κ n L := by
    simp only [TruePointWord, L, stageTowers_last₂ hs]
  rw [hL] at hE
  have hC10 := h10 h1 h1f h2 ι κ φ n s k hι hκ hφ hn0 hnk hLg z ρ u x p N y' dp dq hρ hu hp hN hN3 hcong
    hdp hgap hrules i'
  have hAw : WordSpace₂ p (templateDepth ι κ φ n s) N y' (TruePointWord κ n i') ≤ WordSpace₂ p (templateDepth ι κ φ n s) N y' (TruePointWord κ n L) := by
    have hsub : StageTowers (ι := ι) (φ := φ) κ i' ⊆ StageTowers (ι := ι) (φ := φ) κ L := by
      rw [show StageTowers (ι := ι) (φ := φ) κ L = Finset.univ from stageTowers_last₂ hs]; exact Finset.subset_univ _
    have hc1f := h1f p (templateDepth ι κ φ n s) (y' (.inr (.inl i'))) (y' (.inr (.inl L))) (StageTowers (ι := ι) (φ := φ) κ i') (StageTowers (ι := ι) (φ := φ) κ L)
      (thC k s * N) (cong_true_pts p hn0 z ρ u y' hcong i' L hiL) hsub
    exact fun Q hQ => hc1f hQ
  have hC1 := h1 p (templateDepth ι κ φ n s) N y' (TruePointWord κ n L) (TruePointWord κ n i') (Kw κ n x i')
  have hzero := hC1.2.2.2.2.1 hAw
  have htri := hC1.2.2.2.2.2.1
  have hcard := card_var_templateDepth_le₂ (ι := ι) (κ := κ) (φ := φ) hι hκ hφ hnk hsk
  have hb : (Fintype.card (Var (templateDepth ι κ φ n s)) : ℝ) ≤ N :=
    (Nat.cast_le.2 (hcard.trans h11f)).trans hN
  have hR := finrank_ratio (p := p) (dep := templateDepth ι κ φ n s) (K := JetTheory.Kb p) hθ hNpos hb
  have hD := finrank_truncatedJetSpace_pos p (templateDepth ι κ φ n s) hNpos
  have hlow : (thC k s / 2) ^ Fintype.card (Var (templateDepth ι κ φ n s)) ≤
      (Module.finrank (JetTheory.Kb p) (weightedDegreeLT p (templateDepth ι κ φ n s) (JetTheory.Kb p) 1 (thC k s * N)) : ℝ) /
        Module.finrank (JetTheory.Kb p) (TruncatedDistribution p (templateDepth ι κ φ n s) (JetTheory.Kb p) N) :=
    (le_div_iff₀ (by exact_mod_cast hD)).2 hR
  have hrB : rB k s (i' : ℕ) / (Size.sz k : ℝ) ≤ rB k s s / (Size.sz k : ℝ) :=
    div_le_div_of_nonneg_right (latticeBound_mono₂ (by simp only [i']; omega)) (blockSize_pos₂ k).le
  linarith
end endgame

end AbcNumberFields.BlockC.Gridded
