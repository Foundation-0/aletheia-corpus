module
public import AbcConjecture.Foundations.WittJets.ExactJets.Exactness
public import AbcConjecture.Foundations.JetTheory.Lifts.RationalLiftsStatement
public import AbcConjecture.Foundations.JetTheory.Lifts.Tower
import AbcConjecture.Foundations.WittJets.ExactJets.Lifts.LevelFiltration
import AbcConjecture.Foundations.JetTheory.AlgebraicClosureModels
import AbcConjecture.Foundations.JetTheory.WindowStep.RaisingLevel
import AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers.WindowProperties
import AbcConjecture.Foundations.JetTheory.Lifts.Induction
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling
import all AbcConjecture.Foundations.JetTheory.Lifts.WindowTowers
import all AbcConjecture.Foundations.JetTheory.Lifts

@[expose] public section
open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets
open HCone JetTheory

def windowFirstMoment (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hi η l ^ 2 - lo η l ^ 2) / 2
def kapX₁ (η : ℝ) (Λ : Finset ℝ) : ℝ := ∑ l ∈ Λ, (hi η l - lo η l)

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResData p} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def HasExact (𝒥 : Jets W n η Λ) : Prop :=
  Λ.Nonempty → (∀ l ∈ Λ, win η l ⊆ WindowInterval p) → ∀ lam : ℝ≥0, (∀ l ∈ Λ, hi η l ≤ lam) → ∃ ζ : Heights.Comb W n,
    Heights.IsZeta ζ (windowFirstMoment η Λ) (kapX₁ η Λ) lam ∧ Exact ζ (windowFirstMoment η Λ) ∧
    ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) (a : σ × Fin n → ℝ≥0),
      Unif (fun ω α => E α ω) →
      dist (ζ E a) (Heights.tile 𝒥 E a) ^ 2 ≤ n * (∑ q, (a q : ℝ)) ^ 2 * ((η * lam) ^ 2 * (Λ.card * wd η))

set_option linter.unusedSectionVars false in
theorem exists_window' [W.IsDense] {D : Digits W} {l : ℝ} (h : JetTheory.Par p η l) (L : Levels D η l) (n : ℕ) :
    ∃ T : Window D n η l, ∀ j, T.G j = (L.G j).up n :=
  LevelWindow.exists_window h L n

private def wins (η : ℝ) (Λ : Finset ℝ) : Set ℝ := ⋃ l ∈ Λ, win η l

private theorem isOpen_wins : IsOpen (wins η Λ) := isOpen_biUnion fun _ _ => isOpen_Ioo

omit [Fact p.Prime] [NeZero p] in
private theorem wins_subset (hI : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) : wins η Λ ⊆ WindowInterval p := Set.iUnion₂_subset hI

omit [Fact p.Prime] [NeZero p] in
private theorem windowFirstMoment_pos (h : WindowJets.Wins p η Λ) (hne : Λ.Nonempty) : 0 < windowFirstMoment η Λ := by
  refine Finset.sum_pos (fun l hl => ?_) hne
  obtain ⟨-, η0, η4, l2, -⟩ := h.par l hl
  have lo_pos : 0 < lo η l := mul_pos (by linarith) (by linarith)
  have lo_lt : lo η l < hi η l := by rw [lo, hi]; nlinarith
  nlinarith

omit [NeZero p] in
private theorem admissible_profile_windows (h : WindowJets.Wins p η Λ) (hne : Λ.Nonempty) (hI : ∀ l ∈ Λ, win η l ⊆ WindowInterval p) {lam : ℝ≥0}
    (hl : ∀ l ∈ Λ, hi η l ≤ lam) : Ok p (gam (wins η Λ)) lam where
  pf := profile_gam isOpen_wins.measurableSet (wins_subset hI)
  le μ := by
    refine Set.indicator_apply_le' (fun hμ => ?_) fun _ => zero_le
    obtain ⟨l, hlΛ, hμ⟩ := Set.mem_iUnion₂.1 hμ
    exact Real.toNNReal_le_iff_le_coe.2 (hμ.2.le.trans (hl l hlΛ))
  pos := (gam_wins h hl).1 ▸ windowFirstMoment_pos h hne

open Classical in
private theorem hasExact_dense [W.IsDense] {D : Digits W} (S : Sys D) (h : WindowJets.Wins p η Λ)
    (L : ∀ l : Λ, Levels D η l) (𝒥 : Jets W n η Λ) (e : ∀ (l : Λ) (j : Fin n) E, Unif E →
      𝒥.comb (fun _ : Unit => E) (fun q => if q.2 = (l, j) then 1 else 0) = ((L l).G (j + 1)).up n E) :
    HasExact 𝒥 := by
  intro hne hI lam hl
  have ok := admissible_profile_windows h hne hI hl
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

private theorem HasExact.inc (c : Core W) {𝒥 : Jets c.W' n η Λ} (h : HasExact 𝒥) {𝒥' : Jets W n η Λ}
    (e : ∀ {σ : Type} [Fintype σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a, 𝒥'.comb E a = c.inc (𝒥.comb E a)) :
    HasExact 𝒥' := by
  intro hne hI lam hl
  obtain ⟨ζ, zeta, exact, near⟩ := h hne hI lam hl
  refine ⟨incComb c ζ, isZeta_inc c zeta, exact.inc c, fun E a hE => ?_⟩
  have tile : Heights.tile 𝒥' E a = c.inc (Heights.tile 𝒥 E a) := e _ _
  rw [tile]
  exact (congrArg (· ^ 2) (c.isometry_inc.dist_eq _ _)).trans_le (near E a hE)

open Classical in
theorem exists_jets_hasExact (W : ResData p) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) (h0 : 0 < η) (h4 : η < 1 / 4)
    (hl : ∀ l ∈ Λ, 2 ≤ l ∧ 2 * l ≤ p) (hd : ∀ l ∈ Λ, ∀ l' ∈ Λ, l < l' → hi η l ≤ lo η l') (hp : 7 ≤ p) :
    ∃ 𝒥 : Jets W n η Λ, (𝒥.CurveNorms ∧ HasExact 𝒥) ∧ ∀ l : Λ, ∃ S : Site W n l η, ∀ (j : Fin n) E, Unif E →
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
  exact ⟨𝒥', ⟨hK', ex.inc c e'⟩, fun l => ⟨⟨c.W', c.φ, c.lg Unit, c.g, c.F, tower (T l) (h l l.2)⟩,
    fun j E hE => (e' _ _).trans (congrArg c.inc (e l j E hE))⟩⟩
end Prime

theorem lifts_hasExact {A : Arith} (d : Degree A) {C} (h : d.HeightLaws C) :
    LiftsWith d fun p _ _ _ 𝒥 => HasExact (p := p) 𝒥 := by
  intro n C₀ C₁ h₀
  obtain ⟨c, hc⟩ := sizedLifts_unif (n := n) h h₀ C₁
  obtain ⟨b₀, hb⟩ := adm_link (hc.and ((ev_Del n (C₀ := C₀) (by omega)).and (ev_pos.and (ev_J 2 1))))
  refine ⟨b₀, fun b hb₀ => ⟨max (b * c) (10 * ((n + 4) * C₀ + 21)), ?_⟩⟩
  filter_upwards [hb b hb₀, eventually_ge_atTop (7 : ℝ), Real.tendsto_log_atTop.eventually_ge_atTop 3]
    with J H hJ ht Λ hΛ hd
  have hη : (0 : ℝ) < (Real.log J)⁻¹ ^ 2 := by positivity
  have hη' : (Real.log J)⁻¹ ^ 2 < 1 / 4 := by
    rw [inv_pow, inv_lt_comm₀ (by positivity) (by norm_num)]; nlinarith
  have hJC : J ≤ J ^ C₀ := le_self_pow₀ (by linarith) (by omega)
  have ex := fun (p : Nat.Primes) (h₁ : J ^ C₀ ≤ (p : ℕ)) (_ : ((p : ℕ) : ℝ) ≤ 2 * J ^ C₀) =>
    exists_jets_hasExact (p := p) (A.res p) n _ Λ hη hη' (fun l hl => by
      obtain ⟨-, -, ⟨k₁, k₂, -⟩, k₃⟩ := H l (hΛ l hl).1 (hΛ l hl).2
      exact ⟨k₁.trans k₂, by simp only [pow_one] at k₃; linarith⟩) hd
      (by exact_mod_cast (hJ.trans hJC).trans h₁)
  choose 𝒥 hKN S hS using ex
  refine ⟨𝒥, hKN, fun l j z L hz hz' hL => ?_⟩
  obtain ⟨hT, ⟨-, hD, -⟩, ⟨k₁, k₂, -⟩, -⟩ := H l (hΛ l l.2).1 (hΛ l l.2).2
  have hz₀ : 10 * Sc.Del ⟨J, l⟩ n C₀ ≤ z := by
    refine le_trans ?_ hz
    have : ((10 * ((n + 4) * C₀ + 21) : ℕ) : ℝ) ≤ (max (b * c) (10 * ((n + 4) * C₀ + 21)) : ℕ) := by
      exact_mod_cast le_max_right _ _
    have h2 := mul_le_mul_of_nonneg_right this (show 0 ≤ Real.log J by linarith)
    simp only [Sc.t] at hD
    push_cast at h2 ⊢
    linarith
  obtain ⟨y, hy, bad, hbad, hgood⟩ := hT j (fun p => S p.1 p.2.1 p.2.2 l) z hz₀ hz' L hL
  refine ⟨y, bad, hy.fin, hy.mean, hy.range.2 _ (by simp [Sc.t]), ?_, hy.ht.trans ?_, hbad, ?_⟩
  · exact top_le_iff.1 (hy.range.1 ▸ y.anti (by simp [Sc.t]))
  · have h1 : (l : ℝ) ^ c ≤ Real.log J ^ max (b * c) (10 * ((n + 4) * C₀ + 21)) :=
      (pow_le_pow_left₀ (by linarith [k₁.trans k₂]) (hΛ l l.2).2 c).trans
        (by rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (le_max_left _ _))
    simp only [Sc.slope, Sc.t, Sc.eta]
    push_cast
    nlinarith [h1]
  · intro p h₁ h₂ hp E I hE hI hI' hpr
    have hdep : DependsOn (fun ω => E ω ≠ rs _ L ω) (I : Set Name) := fun ω ω' hω => by
      simp only [rs, dependsOn_iff_on.2 hI hω, dependsOn_iff_on.2 hI' hω]
    have := hgood ⟨p, h₁, h₂⟩ hp E ⟨hE, (prob_eq_probOn hdep).trans_le hpr⟩
    rw [hS p h₁ h₂ l j E hE]
    have h5 : (0 : ℝ) ≤ (Real.log J)⁻¹ ^ 5 := by positivity
    exact this.trans (by simp only [Sc.er, Sc.t]; linarith)

end AbcFoundations.WittJets
