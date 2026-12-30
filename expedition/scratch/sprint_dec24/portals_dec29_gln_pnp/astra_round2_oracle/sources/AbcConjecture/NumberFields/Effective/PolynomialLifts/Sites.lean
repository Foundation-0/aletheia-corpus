import AbcConjecture.Foundations.WittJets.ExactJets.Lifts
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.WindowProperties

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.LiftsP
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


variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}
def FromLevels {l : ℝ} (S : Site W n l η) : Prop :=
  ∃ (D : Digits S.W) (L : Levels D η l), ∀ j, S.T.G j = (L.G j).up n

private def wins (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, win η l

private theorem isOpen_wins : IsOpen (wins η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem wins_subset (hI : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) : wins η Λ ⊆ WindowInterval p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem kapX_pos (h : WindowJets.Wins p η Λ) (hne : Λ.Nonempty) : 0 < windowFirstMoment η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hne
  obtain ⟨-, η0, η4, l2, -⟩ := h.par l hl
  have lo_pos : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have lo_lt : lo η l < hi η l := by rw [lo, hi]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem ok_profile_union_windows (h : WindowJets.Wins p η Λ) (hne : Λ.Nonempty) (hI : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hi η l ≤ lam) : Ok p (gam (wins η Λ)) lam where
  pf := profile_gam isOpen_wins.measurableSet (wins_subset hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hlΛ, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hlΛ))
  pos := (gam_wins h hl).1 ▸ kapX_pos h hne

open Classical in
private theorem hasExact_dense [W.IsDense] {D : Digits W} (S : Sys D) (h : WindowJets.Wins p η Λ)
    (L : ∀ l : Λ, Levels D η l) (𝒥 : Jets W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, Unif E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    HasExact 𝒥 := by
  intro hne hI lam hl
  have ok := ok_profile_union_windows h hne hI hl
  obtain ⟨kap, kap₁, near⟩ := gam_wins h hl
  have zeta := S.isZeta (n := n) ok.pf ok.le
  have exact := S.exact isOpen_wins (wins_subset hI) ok n
  rw [wins, kap] at zeta exact
  rw [kap₁] at zeta
  refine ⟨_, zeta, exact, fun E a hE => ?_⟩
  have link : ∀ (l : Λ) (j : Fin n) E, Unif E → 𝒥.comb (fun _ : Unit => E)
      (fun q => if q.2 = (l, j) then 1 else 0) = S.G (windowIndicator η l) n (j + 1) E := fun l j E hE => by
    rw [e l j E hE]
    exact (S.link η l (h.par l l.2) (hI l l.2) (L l) _ _ (WindowStep.unif_red j.2 hE)).symm
  have steps : IsWindowProfile p (∑ l ∈ Λ, (lo η l).toNNReal • windowIndicator η l) := IsWindowProfile.sum fun l hl => (profile_oneA (hI l hl)).smul _
  rw [S.comb_tile hI 𝒥 link hE a]
  exact (S.dist_comb ok.pf steps hE a).trans (mul_le_mul_of_nonneg_left near (by positivity))

private theorem hasExact_inc (c : Core W) {𝒥 : Jets c.W' n η Λ} (h : HasExact 𝒥) {𝒥' : Jets W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a, 𝒥'.comb E a = c.inc (𝒥.comb E a)) :
    HasExact 𝒥' := by
  intro hne hI lam hl
  obtain ⟨ζ, zeta, exact, near⟩ := h hne hI lam hl
  refine ⟨incComb c ζ, isZeta_inc c zeta, exact.inc c, fun E a hE => ?_⟩
  have tile : Heights.tile 𝒥' E a = c.inc (Heights.tile 𝒥 E a) := e _ _
  rw [tile]
  exact (congrArg (· ^ 2) (c.isometry_inc.dist_eq _ _)).trans_le (near E a hE)

open Classical in
theorem exists_jets_fromLevels (W : ResData p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : Jets W n η Λ, (𝒥.CurveNorms ∧ HasExact 𝒥) ∧ ∀ l : Λ, ∃ S : Site W n l η, FromLevels S ∧ ∀ (j : Fin n) E, Unif E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = S.inc (S.T.G (j + 1) E) := by
  obtain ⟨c⟩ := exists_core (exists_ne_zero_one p) W
  obtain ⟨D⟩ := exists_digits (W := c.W')
  obtain ⟨S⟩ := exists_sys D hp
  have h : ∀ l ∈ Λ, JetTheory.Par p η l := fun l h => ⟨hp, h0, h4, (hl l h).1, (hl l h).2⟩
  have L : ∀ l : Λ, Levels D η l := fun l => (exists_levels (h l l.2)).some
  choose T hT using fun l : Λ => exists_window' (h l l.2) (L l) n
  obtain ⟨𝒥, hK, e⟩ := exists_jets_dense h hd T hp ⟨h0, h4⟩
  obtain ⟨𝒥', hK', e'⟩ := c.exists_jets 𝒥 hK
  have ex : HasExact 𝒥 := hasExact_dense S ⟨h, hd⟩ L 𝒥 fun l j E hE => by rw [e l j E hE, hT]
  exact ⟨𝒥', ⟨hK', hasExact_inc c ex e'⟩, fun l => ⟨⟨c.W', c.φ, c.lg Unit, c.g, c.F, tower (T l) (h l l.2)⟩,
    ⟨D, L l, hT l⟩, fun j E hE => (e' _ _).trans (congrArg c.inc (e l j E hE))⟩⟩

end AbcNumberFields.E.LiftsP
