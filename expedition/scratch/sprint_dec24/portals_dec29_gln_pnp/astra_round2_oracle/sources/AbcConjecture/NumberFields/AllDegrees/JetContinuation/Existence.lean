import AbcConjecture.NumberFields.AllDegrees.ContinuedJets
import AbcConjecture.Foundations.WittJets.ExactJets.Lifts
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.WindowProperties

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.WittJets HCone JetTheory

private def tower {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} [W.IsDense] {D : Digits W} {n : ℕ} {η l : ℝ}
    (T : Window D n η l) (h : JetTheory.Par p η l) : Tower W n l η where
  G := T.G
  q := T.q
  f := T.f
  G_zero E _ := T.G_zero E
  GIsNormalPoint := T.GWindowIsNormalPoint
  G_flat j hj := T.G_le j j le_rfl hj
  G_neg j hj E hE := by simpa using T.G_unit j hj (-1) E hE
  G_mod j hj E E' _ _ := T.G_mod j hj E E'
  G_le := T.G_le_F
  G_nrm j hj E hE := ⟨(T.G_mass j hj E hE).2, WindowTowerLifts.subGaussian_jet T (by linarith [h.p7]) hj hE⟩
  mix_normalPoint j hj α hα := by
    simpa only [WindowTowerLifts.realMix_eq_mix_toNNReal _ _ hα.1] using (T.mix_normalPoint j hj _ (Real.toNNReal_le_one.2 hα.2)).1
  mix_le j hj α hα := by
    simpa only [WindowTowerLifts.realMix_eq_mix_toNNReal _ _ hα.1] using (T.mix_normalPoint j hj _ (Real.toNNReal_le_one.2 hα.2)).2.1
  mix_nrm _ hj _ hα _ hE := WindowTowerLifts.mix_nrm T hj h hα hE
  q_normalPoint := T.q_normalPoint
  q_le := T.q_le
  q_nrm := T.q_nrm
  f_normalPoint := T.f_normalPoint
  f_le := T.f_le_F
  f_nrm := T.f_nrm
  Phi_subG j hj E₁ E₂ hE := (T.subG j hj 1 le_rfl E₁ E₂ hE).2.2.2
  Phi_mod j hj _ _ _ _ hE hs := WindowTowerLifts.PShift.label_linearForm_congr (y := UniformVariablePoint.mul (WindowUpperEndNNReal η l) (T.G j)) (T.q_shift j hj) hE hs
  cut_nodes _ hj _ hr _ _ hE := WindowTowerLifts.cut_nodes T hj hE h.p7 hr
  meet_near j hj ρ hρ E hE := ⟨(T.meet_near_jet j hj ρ hρ).1.inN E hE, (T.meet_near_jet j hj ρ hρ).2 E hE⟩
  prZ_line j hj ϱ hϱ E E' hE := by
    have line : JetTheory.ln E E' p = fun ω => E ω + p * E' ω := funext fun ω => by rw [JetTheory.ln, Int.cast_natCast]
    exact line ▸ T.proj_shift_eq j hj _ ϱ (Real.toNNReal_le_iff_le_coe.2 hϱ) E E' hE
  nodes_mix _ hj _ _ s _ _ _ hk hc hα hα₁ hE := WindowTowerLifts.nodes_mix T hj hE hk hc h hα hα₁ s
  nodes_Phi _ hj _ _ s _ _ hk hc hE := WindowTowerLifts.nodes_Phi T hj hE hk hc s



section Windows
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

private def wins (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, win η l

private theorem isOpen_wins : IsOpen (wins η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem wins_subset (hI : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) : wins η Λ ⊆ WindowInterval p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem windowIntegral_pos (h : WindowJets.Wins p η Λ) (hne : Λ.Nonempty) : 0 < windowFirstMoment η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hne
  obtain ⟨-, η0, η4, l2, -⟩ := h.par l hl
  have lo_pos : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have lo_lt : lo η l < hi η l := by rw [lo, hi]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem windowProfile_bounded_and_pos (h : WindowJets.Wins p η Λ) (hne : Λ.Nonempty) (hI : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hi η l ≤ lam) : Ok p (gam (wins η Λ)) lam where
  pf := profile_gam isOpen_wins.measurableSet (wins_subset hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hlΛ, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hlΛ))
  pos := (gam_wins h hl).1 ▸ windowIntegral_pos h hne

omit [NeZero p] in
private theorem profileIntegrals_union_eq_sum (h : WindowJets.Wins p η Λ) {lam : ℝ} (hl : ∀ l ∈ Λ, hi η l ≤ lam) :
    profileInnerProduct p (gam (wins η Λ)) (gam (wins η Λ)) = windowFirstMoment η Λ ∧ profileLogIntegral p (gam (wins η Λ)) = kapX₁ η Λ :=
  ⟨(gam_wins h hl).1, (gam_wins h hl).2.1⟩

open Classical in
private theorem near_dense [W.IsDense] {D : Digits W} (S : Sys D) (h : WindowJets.Wins p η Λ)
    (L : ∀ l : Λ, Levels D η l) (𝒥 : Jets W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, Unif E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E)
    (hI : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) {lam : ℝ≥0} (ok : Ok p (gam (wins η Λ)) lam) (hl : ∀ l ∈ Λ, hi η l ≤ lam)
    {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0)
    (hE : Unif (fun ω α => E α ω)) :
    dist (S.comb (gam (wins η Λ)) n E a) (Heights.tile 𝒥 E a) ^ 2 ≤
      n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * wd η)) := by
  obtain ⟨-, -, near⟩ := gam_wins h hl
  have link : ∀ (l : Λ) (j : Fin n) E, Unif E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (WindowStep.unif_red j.2 hE)).symm
  have steps : IsWindowProfile p (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) := IsWindowProfile.sum fun l hl => (profile_oneA (hI l hl)).smul _
  rw [S.comb_tile hI 𝒥 link hE a]
  exact (S.dist_comb ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left near (by positivity))

end Windows

open Classical in
theorem existsContinuedOf : ExistsContinuedOf := by
  intro sc p _ _ W n η Λ hn h0 h4 hl hd hp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨c⟩ := exists_core (exists_ne_zero_one p) W
  obtain ⟨D⟩ := exists_digits (W := c.W')
  obtain ⟨S⟩ := exists_sys D hp
  have h : ∀ l ∈ Λ, JetTheory.Par p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, Levels D η l := fun l => (exists_levels (h l l.2)).some
  choose T hT using fun l : Λ => exists_window' (h l l.2) (L l) (m + 1)
  obtain ⟨𝒥, hK, e⟩ := exists_jets_dense h hd T hp ⟨h0, h4⟩
  obtain ⟨𝒥', hK', e'⟩ := c.exists_jets 𝒥 hK
  have hw : WindowJets.Wins p η Λ := ⟨h, hd⟩
  refine ⟨𝒥', ⟨hK', fun hne hI lam hlam => ?_⟩, fun l => ⟨⟨c.W', c.φ, c.lg Unit, c.g, c.F, tower (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.inc (e l j E hE))⟩⟩
  have ok := windowProfile_bounded_and_pos hw hne hI hlam
  obtain ⟨ξ, hξ⟩ := sc p W c D S (wins η Λ) lam m isOpen_wins (wins_subset hI) ok
  obtain ⟨kap, kap₁⟩ := profileIntegrals_union_eq_sum hw hlam
  have zeta := S.isZeta (n := m + 1) ok.pf ok.le
  rw [kap, kap₁] at zeta
  rw [kap] at hξ
  refine ⟨incComb c (S.comb (gam (wins η Λ)) (m + 1)), ξ, isZeta_inc c zeta, hξ, fun E a hE => ?_⟩
  have tile : Heights.tile 𝒥' E a = c.inc (Heights.tile 𝒥 E a) := e' _ _
  rw [tile]
  exact (congrArg (· ^ 2) (c.isometry_inc.dist_eq _ _)).trans_le
    (near_dense S hw L 𝒥 (fun l j E hE => by rw [e l j E hE, hT]) hI ok hlam E a hE)

end AbcNumberFields.DegreeFree
