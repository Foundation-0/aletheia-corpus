module

public import AbcConjecture.Foundations.HarderNarasimhan.TotalDegree.Nodes
public import AbcConjecture.Foundations.Preliminaries.Filtrations.ChoquetFinite

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard ValLat
namespace HarderNarasimhan
namespace TotalDegree
variable {K : Type} [Field K] [Infinite K] {Λ : Lev K} {M : FiniteLengthSystem.{0} K}
variable (N : Finset (OnePoint K)) (z : OnePoint K → M.F) {x y : Cv Λ M} {ε δ : ℝ}

def latticeCurveDegree (x : Cv Λ M) : ℝ := ∑ v ∈ N, Cv.con v (z v) x - x.dg.toReal

theorem con_bot (s : OnePoint K) (y : M.F) : Cv.con s y (⊥ : Cv Λ M) = 0 := by
  rw [← Cv.cst_bot, Cv.con_cst, Fil.ind_bot, coneInner_zero_left]
theorem con_top (s : OnePoint K) (y : M.F) : Cv.con s y (⊤ : Cv Λ M) = y.mean := by
  rw [← Cv.cst_top, Cv.con_cst, Fil.inner_ind_top₂]
theorem degree_bot₂ : Cv.dg (⊥ : Cv Λ M) = 0 := by rw [← Cv.cst_bot, Cv.degree_const₃]
theorem curveDegree_top : Cv.dg (⊤ : Cv Λ M) = 0 := by rw [← Cv.cst_top, Cv.degree_const₃]
theorem latticeCurveDegree_bot : latticeCurveDegree N z (⊥ : Cv Λ M) = 0 := by simp [latticeCurveDegree, con_bot, degree_bot₂]
theorem latticeCurveDegree_top : latticeCurveDegree N z (⊤ : Cv Λ M) = ∑ v ∈ N, (z v).mean := by simp [latticeCurveDegree, con_top, curveDegree_top]

theorem degree_gen_ne_top (f : ℕ) (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg) : (Cv.gen Λ f 𝔟 h).dg ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (Cv.degree_gen_le_div f 𝔟 h)

theorem curveDegree_sup_inf_ne_top (hx : x.dg ≠ ∞) (hy : y.dg ≠ ∞) : (x ⊔ y).dg ≠ ∞ ∧ (x ⊓ y).dg ≠ ∞ :=
  ENNReal.add_ne_top.1 (ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨hx, hy⟩) (Cv.degree_sup_add_degree_inf_le x y))

theorem levelDegree_le_latticeCurveDegree (f : ℕ) {𝔟 : Subbundle₂ M} (h : 𝔟.FinDeg) : degL Λ N z f 𝔟 ≤ latticeCurveDegree N z (Cv.gen Λ f 𝔟 h) := by
  simp only [degL, latticeCurveDegree, Cv.con_gen]
  exact sub_le_sub_left (ENNReal.toReal_le_of_le_ofReal (div_nonneg 𝔟.subbundle_degree_nonneg (Λ.Q f).coe_nonneg)
    (Cv.degree_gen_le_div f 𝔟 h)) _

theorem exists_con_near (hε : 0 < ε) :
    ∃ δ > 0, ∀ x y : Cv Λ M, d1 x y ≤ δ → ∑ v ∈ N, Cv.con v (z v) x ≤ ∑ v ∈ N, Cv.con v (z v) y + ε := by
  have hC : 0 ≤ ∑ v ∈ N, nrm (z v) := Finset.sum_nonneg fun v _ => nrm_nonneg _
  refine ⟨(ε / (∑ v ∈ N, nrm (z v) + 1)) ^ 2, by positivity, fun x y h => ?_⟩
  have h₁ : ∑ v ∈ N, (Cv.con v (z v) x - Cv.con v (z v) y) ≤ ∑ v ∈ N, nrm (z v) * √(d1 x y) :=
    Finset.sum_le_sum fun v _ => Cv.con_sub_le v (z v) x y
  have h₂ : √(d1 x y) ≤ ε / (∑ v ∈ N, nrm (z v) + 1) := Real.sqrt_le_iff.2 ⟨by positivity, h⟩
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at h₁
  rw [le_div_iff₀ (by positivity)] at h₂
  nlinarith [Real.sqrt_nonneg (d1 x y)]

theorem curveDegree_lowerSemicontinuous (y : Cv Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : Cv Λ M, x.dg ≠ ∞ → d1 x y ≤ δ → y.dg.toReal ≤ x.dg.toReal + ε := by
  by_contra! bad
  choose x fin near lt using fun n : ℕ => bad (1 / (n + 1)) Nat.one_div_pos_of_nat
  have le : y.dg ≤ ENNReal.ofReal (y.dg.toReal - ε) :=
    Cv.curveDegree_le_of_tendsto x y _ (squeeze_zero (fun _ => d1_nonneg _ _) near tendsto_one_div_add_atTop_nhds_zero_nat)
      fun n => (ENNReal.le_ofReal_iff_toReal_le (fin n) (by linarith [lt n, ENNReal.toReal_nonneg (a := (x n).dg)])).2
        (by linarith [lt n])
  have := ENNReal.toReal_le_of_le_ofReal (by linarith [lt 0, ENNReal.toReal_nonneg (a := (x 0).dg)]) le
  linarith

theorem latticeCurveDegree_upperSemicontinuous (y : Cv Λ M) (hε : 0 < ε) :
    ∃ δ > 0, ∀ x : Cv Λ M, x.dg ≠ ∞ → d1 x y ≤ δ → latticeCurveDegree N z x ≤ latticeCurveDegree N z y + ε := by
  obtain ⟨δ₁, h₁, con⟩ := exists_con_near (Λ := Λ) N z (half_pos hε)
  obtain ⟨δ₂, h₂, dg⟩ := curveDegree_lowerSemicontinuous y (half_pos hε)
  refine ⟨min δ₁ δ₂, lt_min h₁ h₂, fun x hx h => ?_⟩
  have := con x y (h.trans (min_le_left _ _))
  have := dg x hx (h.trans (min_le_right _ _))
  simp only [latticeCurveDegree]
  linarith

theorem eventually_near (hx : x.dg ≠ ∞) (hε : 0 < ε) : ∀ᶠ f in atTop, ∃ (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg),
    d1 (Cv.gen Λ f 𝔟 h) x ≤ ε ∧ 𝔟.dg / Λ.Q f ≤ x.dg.toReal + ε := by
  obtain ⟨f₀, -, 𝔟, near, hdg⟩ := x.exists_near hx hε 0
  refine eventually_atTop.2 ⟨f₀, Nat.le_induction
    ⟨𝔟, near.1, d1_comm x _ ▸ (Cv.d1_le_iff _ _ ε).2 near.2, hdg⟩ ?_⟩
  rintro f - ⟨𝔠, h, near, hdg⟩
  refine ⟨𝔠.pull Λ, (𝔠.pull_rank_degree Λ).2.1.2 h, by rwa [Cv.gen_pull], hdg.trans_eq' ?_⟩
  have hq : (Λ.q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Λ.q_pos.ne'
  rw [(𝔠.pull_rank_degree Λ).2.2, Q_succ, NNReal.coe_mul, NNReal.coe_natCast, mul_div_mul_left _ _ hq]

theorem eventually_exists_levelDegree_near (hx : x.dg ≠ ∞) (hε : 0 < ε) (hδ : 0 < δ) : ∀ᶠ f in atTop, ∃ (𝔟 : Subbundle₂ M) (h : 𝔟.FinDeg),
    d1 (Cv.gen Λ f 𝔟 h) x ≤ δ ∧ latticeCurveDegree N z x ≤ degL Λ N z f 𝔟 + ε := by
  obtain ⟨δ₁, h₁, con⟩ := exists_con_near (Λ := Λ) N z (half_pos hε)
  filter_upwards [eventually_near hx (lt_min (lt_min hδ h₁) (half_pos hε))] with f ⟨𝔟, h, near, hdg⟩
  refine ⟨𝔟, h, near.trans ((min_le_left _ _).trans (min_le_left _ _)), ?_⟩
  have := con x _ (d1_comm x _ ▸ near.trans ((min_le_left _ _).trans (min_le_right _ _)))
  simp only [Cv.con_gen] at this
  simp only [latticeCurveDegree, degL]
  linarith [min_le_right (min δ δ₁) (ε / 2)]

section Bounded
variable {z} {R : ℝ} (hz : ∀ v, (z v).Within R)
include hz

theorem latticeCurveDegree_supermodular_of_within (hx : x.dg ≠ ∞) (hy : y.dg ≠ ∞) :
    latticeCurveDegree N z x + latticeCurveDegree N z y ≤ latticeCurveDegree N z (x ⊔ y) + latticeCurveDegree N z (x ⊓ y) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨δ₁, h₁, sup⟩ := latticeCurveDegree_upperSemicontinuous N z (x ⊔ y) hε'
  obtain ⟨δ₂, h₂, inf⟩ := latticeCurveDegree_upperSemicontinuous N z (x ⊓ y) hε'
  have hδ := half_pos (lt_min h₁ h₂)
  obtain ⟨f, ⟨𝔟, h, near, low⟩, 𝔟', h', near', low'⟩ :=
    ((eventually_exists_levelDegree_near N z hx hε' hδ).and (eventually_exists_levelDegree_near N z hy hε' hδ)).exists
  have lip := d1_sup_sup_add_d1_inf_inf_le (Cv.gen Λ f 𝔟 h) x (Cv.gen Λ f 𝔟' h') y
  rw [← Cv.gen_join, ← Cv.gen_inf] at lip
  have := sup _ (degree_gen_ne_top f _ (h.join h'))
    (by linarith [min_le_left δ₁ δ₂, d1_nonneg (Cv.gen Λ f _ (h.inf h')) (x ⊓ y)])
  have := inf _ (degree_gen_ne_top f _ (h.inf h'))
    (by linarith [min_le_right δ₁ δ₂, d1_nonneg (Cv.gen Λ f _ (h.join h')) (x ⊔ y)])
  linarith [levelDegree_supermodular Λ (N := N) hz f h h', levelDegree_le_latticeCurveDegree (Λ := Λ) N z f (h.join h'),
    levelDegree_le_latticeCurveDegree (Λ := Λ) N z f (h.inf h')]

theorem latticeCurveDegree_le_degen_of_within {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (hx : x.dg ≠ ∞) :
    latticeCurveDegree N z x ≤ latticeCurveDegree N (fun v => d.fil (z v)) (Cv.degen d x) := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, usc⟩ := latticeCurveDegree_upperSemicontinuous N (fun v => d.fil (z v)) (Cv.degen d x) (half_pos hε)
  obtain ⟨f, 𝔟, h, near, low⟩ := (eventually_exists_levelDegree_near N z hx (half_pos hε) hδ).exists
  have lip := d1_map_le (Cv.degen (Λ := Λ) d).monotone (Cv.val_degen d) (Cv.gen Λ f 𝔟 h) x
  rw [Cv.degen_gen] at lip
  linarith [usc _ (degree_gen_ne_top f _ _) (lip.trans near), levelDegree_le_degen Λ (N := N) d hz f h,
    levelDegree_le_latticeCurveDegree (Λ := Λ) N (fun v => d.fil (z v)) f (𝔟.degen_spec d h).1]
end Bounded

theorem con_ind (s : OnePoint K) (y : M.F) (x : Cv Λ M) : CurveFiltration.con s y (Fil.ind x) = Cv.con s y x :=
  Fil.choquet_ind (con_bot s y) x

theorem continuous_con (s : OnePoint K) (x : Cv Λ M) : Continuous fun y : M.F => Cv.con s y x := by
  refine (LipschitzWith.of_le_add_mul' (nrm (Fil.ind x)) fun y y' => ?_).continuous
  have := CurveFiltration.con_lip (Fil.ind x) s y y'
  rw [con_ind, con_ind] at this
  linarith

theorem tendsto_totalDegree_clip (x : Cv Λ M) :
    Tendsto (fun A : ℝ≥0 => latticeCurveDegree N (fun v => (z v).clip A) x) atTop (𝓝 (latticeCurveDegree N z x)) :=
  (tendsto_finsetSum N fun v _ => ((continuous_con v x).tendsto _).comp (z v).tendsto_clip).sub_const _

theorem latticeCurveDegree_supermodular (hx : x.dg ≠ ∞) (hy : y.dg ≠ ∞) :
    latticeCurveDegree N z x + latticeCurveDegree N z y ≤ latticeCurveDegree N z (x ⊔ y) + latticeCurveDegree N z (x ⊓ y) :=
  le_of_tendsto_of_tendsto' ((tendsto_totalDegree_clip N z x).add (tendsto_totalDegree_clip N z y))
    ((tendsto_totalDegree_clip N z _).add (tendsto_totalDegree_clip N z _))
    fun A => latticeCurveDegree_supermodular_of_within N (fun v => (z v).within_clip_self A) hx hy

theorem latticeCurveDegree_le_degen {M' : FiniteLengthSystem.{0} K} (d : FiniteLengthSystem.Degen M M') (hx : x.dg ≠ ∞) :
    latticeCurveDegree N z x ≤ latticeCurveDegree N (fun v => d.fil (z v)) (Cv.degen d x) := by
  refine le_of_tendsto_of_tendsto' (tendsto_totalDegree_clip N z x) (tendsto_totalDegree_clip N _ _) fun A => ?_
  simpa only [FiniteLengthSystem.Degen.fil, Fil.mapVal_clip_comm] using
    latticeCurveDegree_le_degen_of_within N (fun v => (z v).within_clip_self A) d hx

end TotalDegree
end HarderNarasimhan
end AbcFoundations
