module

public import AbcConjecture.Foundations.JetTheory.Bands.Refinement.Subbundle
public import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.Refine
open HCone HarderNarasimhan
variable {K : Type} [Field K] [Infinite K] {M : FiniteLengthSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem dist_clip_eq_of_law_eq {L L' : Type*} [RkLat L] [RkLat L'] {x : Fil L} {y : Fil L'} (h : x.law = y.law) (A : ℝ≥0) :
    dist x (x.clip A) = dist y (y.clip A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, Fil.dist_clip_sq, Fil.dist_clip_sq, h]

theorem mapEnd_ofNodes (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ) (u : M.toPP.defEnd)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).mapEnd u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((ofNodes T z R).hn.step a).b q).mapEnd u ≤ ((ofNodes T z R).hn.step a).b q := by
  refine (mapEnd_hFam _ u fun v b => ?_).2.1 _ q
  simp only [ofNodes, intPart, Fil.round_step, Fil.step_clip_eq_ite]
  split_ifs
  · exact le_top
  · exact hu _ (T.equivFin.symm v).2 _
  · exact stable_iff_mapEnd.1 fun _ hx =>
      PP.Sub.mem_bot.2 (funext fun i => by rw [PP.Sub.mem_bot.1 hx]; exact map_zero _)
theorem mapEnd_levData (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (u : M.toPP.defEnd)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).mapEnd u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((levData (Lev.frob K p) T z f).hn.step a).b q).mapEnd u ≤ ((levData (Lev.frob K p) T z f).hn.step a).b q := by
  refine mapEnd_ofNodes _ _ _ u (fun v hv b => ?_) a q
  simp only [Finset.mem_image] at hv
  obtain ⟨w, hw, rfl⟩ := hv
  rw [Lev.up_root, Fil.smul_step ((Lev.frob K p).Q_pos f).ne']
  exact hu w hw _

theorem curve_refine (hM : M.mass = 1) {α α' : M.F} (h : Fil.Opp α α') (ϱ f : ℕ) (b : Curve M) {t : ℝ≥0} (ht : t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (e c : HarderNarasimhan.Cells M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toPP.defEnd, (∀ S, Fil.KeepsSub e.z e.z' S → S.mapEnd u ≤ S) →
        ∀ a q, ((b.step a).b q).mapEnd u ≤ (b.step a).b q) →
      Fil.Keeps e.z e.z' α → Fil.Keeps e.z e.z' α' → IsMix e c (fun m => cell₃ p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (CurveFiltration.curveFiltrationGradedFiber (t • b.toStrongCurve (Lev.frob K p) f) j' (0 : K) (cell₃ p h j' 0 ϱ))
          ((cell₃ p h j' 0 ϱ).degen.fil (CurveFiltration.curveFiltrationGradedFiber (t • b.toStrongCurve (Lev.frob K p) f) j (0 : K) c)) ≤ ε := by
  obtain ⟨A, hA⟩ := ((Fil.tendsto_dist_clip (t • b.toStrongCurve (Lev.frob K p) f)).eventually_le_const
    (show 0 < ε / 4 by positivity)).exists
  have hη : 0 < ε / (4 * (A + 1)) := by positivity
  have := b.fin.to_subtype
  have all := eventually_all.2 fun X : Set.range b.step =>
    subbundle_gradedFiber_refine (p := p) h ϱ f (X := X) (X.2.elim fun a ha => ha ▸ b.deg a) (pow_pos hη 2)
  filter_upwards [all] with j hj e c τ hτ hb h₁ h₂ hc
  have all' := eventually_all.2 fun X : Set.range b.step =>
    hj X e c τ hτ (fun u hu => X.2.elim fun a ha => ha ▸ hb u hu a) h₁ h₂ hc
  filter_upwards [all'] with j' hj'
  refine (dist_le_of_d1 hM (η := (ε / (4 * (A + 1))) ^ 2) (fun a => ?_) A).trans ?_
  · have step : (t • b.toStrongCurve (Lev.frob K p) f).step a = Cv.gen _ f (b.step (a / t)) (b.deg _) := Fil.smul_step ht _ a
    have := hj' ⟨_, a / t, rfl⟩
    rw [← step] at this
    exact this
  · rw [dist_clip_eq_of_law_eq (CurveFiltration.gradedFiber_law ..),
      dist_clip_eq_of_law_eq (x := FiniteLengthSystem.Degen.fil ..) ((Fil.law_mapVal ..).trans (CurveFiltration.gradedFiber_law ..)),
      Real.sqrt_sq hη.le]
    have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    simp only [NNReal.coe_natCast]
    linarith
end AbcFoundations.JetTheory.Refine
