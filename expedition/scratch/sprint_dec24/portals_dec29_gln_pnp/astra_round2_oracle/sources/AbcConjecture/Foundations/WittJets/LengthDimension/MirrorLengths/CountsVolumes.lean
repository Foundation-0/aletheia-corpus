module

public import AbcConjecture.Foundations.WittJets.LengthDimension.MirrorLengths.LetterLengths

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.WittJets.AutomorphicFormDictionary.MirrorLengths
open FiniteLengthSystem PP

variable {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ} (S : BlockActionData dep)

def rv (τ : WittPolynomials.Var dep → ℝ) (c N' : ℝ) : ℝ := S.P.r * volume.real (Reg τ c N')
def cnt (τ : WittPolynomials.Var dep → ℝ) (c : ℝ) : ℝ := (pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) τ c S.P.N).ncard
def IsAdmissibleWeight₂ (τ : WittPolynomials.Var dep → ℝ) : Prop := (∀ β, 0 ≤ τ β ∧ τ β ≤ 1) ∧ ∃ β, 1 / 2 ≤ τ β

theorem card_mul_ε_le : 100 * (Fintype.card (WittPolynomials.Var dep) * S.P.ε) ≤ 1 := by linarith [S.ok.ε_le, S.ok.ε_pos]
theorem ε_le_one : S.P.ε ≤ 1 := by
  have : 0 ≤ Fintype.card (WittPolynomials.Var dep) * S.P.ε := mul_nonneg (Nat.cast_nonneg _) S.ok.ε_pos.le
  linarith [S.ok.ε_le, S.ok.ε_pos]
theorem regionVolume_nonneg (τ : WittPolynomials.Var dep → ℝ) (c N' : ℝ) : 0 ≤ rv S τ c N' := mul_nonneg S.ok.r_pos.le measureReal_nonneg
theorem regionVolume_mono (τ : WittPolynomials.Var dep → ℝ) {c c' N₁ N₂ : ℝ} (hc : c ≤ c') (hN : N₁ ≤ N₂) : rv S τ c N₁ ≤ rv S τ c' N₂ :=
  mul_le_mul_of_nonneg_left (vol_reg_mono hc hN) S.ok.r_pos.le
theorem r_mul_volume_simplex_le : S.P.r * volume.real (Spx (WittPolynomials.Var dep) S.P.N) ≤ 2 * S.X.l0 S.P := by
  have pos : 0 ≤ S.P.r * volume.real (Spx (WittPolynomials.Var dep) S.P.N) := regionVolume_nonneg S 0 0 _
  have near := (abs_le.1 S.l0_near).1
  nlinarith [card_mul_ε_le S]
theorem rv_le_two_mul_l0 (τ : WittPolynomials.Var dep → ℝ) (c : ℝ) : rv S τ c S.P.N ≤ 2 * S.X.l0 S.P := by
  refine le_trans (mul_le_mul_of_nonneg_left (measureReal_mono ?_ (vol_reg_ne_top _ _ _)) S.ok.r_pos.le) (r_mul_volume_simplex_le S)
  exact fun x hx => ⟨hx.1, hx.2.1, by simp⟩

theorem gl_near (τ : WittPolynomials.Var dep → ℝ) (c : ℝ) : |(gl (blockOrder₂ dep) S.κ).real (S.P.cylinderX₂ (Reg τ c S.P.N)) - rv S τ c S.P.N| ≤
    20 * Fintype.card (WittPolynomials.Var dep) * S.P.ε * S.X.l0 S.P := by
  have flat := S.ok.flatX _ (measurableSet_reg τ c S.P.N) fun x hx β =>
    ⟨(reg_subset τ c _ x hx β).1, by linarith [(reg_subset τ c _ x hx β).2, S.N_pos]⟩
  have pos : 0 ≤ 10 * Fintype.card (WittPolynomials.Var dep) * S.P.ε := by have := S.ok.ε_pos; positivity
  exact flat.trans ((mul_le_mul_of_nonneg_left (rv_le_two_mul_l0 S τ c) pos).trans_eq (by ring))

theorem exists_layer (dep : ι → ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : BlockActionData dep) (τ : WittPolynomials.Var dep → ℝ) (c : ℝ), IsAdmissibleWeight₂ τ →
    rv S τ (c + 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ) (S.P.N + 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ) ≤
      rv S τ c S.P.N + C * S.P.ε * S.X.l0 S.P := by
  obtain ⟨C, hC, lip⟩ := vol_lip (WittPolynomials.Var dep)
  refine ⟨8 * Fintype.card (WittPolynomials.Var dep) * C, by positivity, fun S τ c hτ => ?_⟩
  have hΔ : 0 ≤ S.P.Δ := by linarith [S.Δ_ge]
  have hε := S.ok.ε_pos
  have layer := (lip S.P.N (4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ) S.N_pos (by positivity)
    (by linarith [card_mul_Δ_le S, S.N_pos])).2 τ c hτ.1 hτ.2
  have ratio : 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ / S.P.N = 4 * Fintype.card (WittPolynomials.Var dep) * S.P.ε := by
    rw [S.ok.Δ_eq, div_eq_iff S.N_pos.ne']
    ring
  rw [ratio] at layer
  have scaled := mul_le_mul_of_nonneg_left layer S.ok.r_pos.le
  have bound := mul_le_mul_of_nonneg_left (r_mul_volume_simplex_le S)
    (show 0 ≤ C * (4 * Fintype.card (WittPolynomials.Var dep) * S.P.ε) by positivity)
  unfold rv
  linarith

variable {S} {t : WittPolynomials.Var dep → ℕ} {C₀ : ℝ}
theorem mass_near (h : S.Gen t C₀) : |S.BlockPowerProduct * lg (S.cell t) - S.P.r| ≤ |C₀| * S.P.ε * S.P.r :=
  h.mass.trans (by have := S.ok.ε_pos; have := S.ok.r_pos; gcongr; exact le_abs_self C₀)

theorem regionVolume_le_count_mul_length (h : S.Gen t C₀) {τ : WittPolynomials.Var dep → ℝ} (hτ : IsAdmissibleWeight₂ τ) (c : ℝ) :
    rv S τ c S.P.N ≤ cnt S τ c * lg (S.cell t) + 2 * |C₀| * S.P.ε * S.X.l0 S.P := by
  have count := mul_le_mul_of_nonneg_right (vol_le_count (w := fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2)
    (fun β => one_le_pow S _) (fun β => (hτ.1 β).1) c S.P.N) (RkLat.val_nonneg (S.cell t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mass_near h)).1
    (measureReal_nonneg (μ := volume) (s := Reg τ c S.P.N))
  have bound := mul_le_mul_of_nonneg_left (rv_le_two_mul_l0 S τ c) (mul_nonneg (abs_nonneg C₀) S.ok.ε_pos.le)
  unfold rv cnt BlockActionData.BlockPowerProduct at *
  rw [val_eq_length] at count
  linarith

theorem exists_cnt_le (dep : ι → ℕ) (C₀ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (S : BlockActionData dep) t, S.Gen t C₀ →
    ∀ (τ : WittPolynomials.Var dep → ℝ) (c c' : ℝ), IsAdmissibleWeight₂ τ → c + Fintype.card (WittPolynomials.Var dep) ≤ c' + 4 * Fintype.card (WittPolynomials.Var dep) * S.P.Δ →
      cnt S τ c * lg (S.cell t) ≤ rv S τ c' S.P.N + C * S.P.ε * S.X.l0 S.P := by
  obtain ⟨C, hC, layer⟩ := exists_layer dep
  refine ⟨C + |C₀| * (2 + C), by positivity, fun S t h τ c c' hτ hc => ?_⟩
  have hε := S.ok.ε_pos
  have hl := S.l0_pos
  have count := mul_le_mul_of_nonneg_right (count_le_vol (w := fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2)
    (fun β => one_le_pow S _) hτ.1 c S.P.N) (RkLat.val_nonneg (S.cell t))
  have mass := mul_le_mul_of_nonneg_right (abs_le.1 (mass_near h)).2 (measureReal_nonneg (μ := volume)
    (s := Reg τ (c + Fintype.card (WittPolynomials.Var dep)) (S.P.N + Fintype.card (WittPolynomials.Var dep))))
  have wide : (Fintype.card (WittPolynomials.Var dep) : ℝ) * 1 ≤ Fintype.card (WittPolynomials.Var dep) * (4 * S.P.Δ) :=
    mul_le_mul_of_nonneg_left (by linarith [S.Δ_ge]) (Nat.cast_nonneg _)
  have near := (regionVolume_mono S τ hc (N₁ := S.P.N + Fintype.card (WittPolynomials.Var dep)) (by linarith)).trans (layer S τ c' hτ)
  have small : C * S.P.ε * S.X.l0 S.P ≤ C * 1 * S.X.l0 S.P := by gcongr; exact ε_le_one S
  have bound : rv S τ (c + Fintype.card (WittPolynomials.Var dep)) (S.P.N + Fintype.card (WittPolynomials.Var dep)) ≤ (2 + C) * S.X.l0 S.P := by
    linarith [rv_le_two_mul_l0 S τ c']
  have scaled := mul_le_mul_of_nonneg_left bound (mul_nonneg (abs_nonneg C₀) hε.le)
  unfold rv cnt BlockActionData.BlockPowerProduct at *
  rw [val_eq_length] at count
  linarith

variable (S)
theorem mem_pts (ω : ι → ℝ) (c : ℝ) (a : WittPolynomials.Mon dep) :
    a ∈ pts (fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) (fun β => ω β.1.1) c S.P.N ↔
      WittPolynomials.generatorDegree₂ S.p 1 a < S.P.N ∧ WittPolynomials.generatorDegree₂ S.p ω a ≤ c := by
  have := p_pos S
  simp only [blockDegree_eq_sum₂, Pi.one_apply, one_mul]
  exact and_iff_right fun β => by positivity

theorem length_mt_eq_finrank_mul_cell (t : WittPolynomials.Var dep → ℕ) (b : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N)) :
    lg (S.mt t b) = Module.finrank (PrimeFieldClosure₂ S.p) b * lg (S.cell t) := by
  rw [BlockActionData.mt, length_tens_eq_finrank_mul, LinearEquiv.finrank_map_eq]

theorem tensorGeneratorCell_mono (t : WittPolynomials.Var dep → ℕ) {b b' : Submodule (PrimeFieldClosure₂ S.p) (WittPolynomials.TruncatedDistribution S.p dep (PrimeFieldClosure₂ S.p) S.P.N)} (h : b ≤ b') :
    S.mt t b ≤ S.mt t b' := tens_le.2 fun v hv => tens_le.1 le_rfl v (Submodule.map_mono h hv)

theorem mirrorT_mono (z : ι → ℤ) (T : Finset ι) {θ θ' : ℝ} (h : θ ≤ θ') : S.mirrorT z T θ ≤ S.mirrorT z T θ' := by
  rw [BlockActionData.mirrorT, BlockActionData.mirrorT, ← S.h.dist.fat _ S.N_le_p, ← S.h.dist.fat _ S.N_le_p]
  exact Submodule.map_mono (Submodule.map_mono
    (MvPolynomial.restrictSupport_mono _ fun a (ha : _ ≤ θ) => ha.trans h))

theorem finrank_mirrorT (z : ι → ℤ) (T : Finset ι) (θ : ℝ) :
    (Module.finrank (PrimeFieldClosure₂ S.p) (S.mirrorT z T θ) : ℝ) = cnt S (fun β => chi (above dep T) β) θ := by
  rw [BlockActionData.mirrorT, WittPolynomials.finrank_fatPoint_eq_ncard, cnt]
  simp only [chi_above]
  exact congrArg (fun s : Set (WittPolynomials.Mon dep) => (s.ncard : ℝ)) (Set.ext fun a => (mem_pts S _ θ a).symm)

theorem card_le_finrank_mirrorC (ω : ι → ℝ≥0) (γ : ℝ) : (Fintype.card (BoundedDegreeExponent S.p dep S.P.N) : ℝ) ≤
    Module.finrank (PrimeFieldClosure₂ S.p) (S.mirrorC ω γ) + cnt S (fun β => ω β.1.1) γ := by
  have fin := finite_pts (w := fun β : WittPolynomials.Var dep => (S.p : ℝ) ^ β.1.2) fun β => one_le_pow S _
  have total := mem_pts S 0 0
  rw [S.card_boundedDegreeExponent, BlockActionData.mirrorC, WittPolynomials.finrank_far, cnt, ← Nat.cast_add, Nat.cast_le]
  refine le_trans (Set.ncard_le_ncard (fun a ha => ?_) (.union ((fin 0 0 S.P.N).subset fun a ha => ?_) (fin _ _ _)))
    (Set.ncard_union_le _ _)
  · have lt := ((total a).1 ha).1
    exact (le_total γ _).imp (fun le => ⟨lt, le⟩) fun le => (mem_pts S (fun l => ω l) γ a).2 ⟨lt, le⟩
  · exact (total a).2 ⟨ha.1, by simp [blockDegree_eq_sum₂]⟩

theorem wt_chi {T : Finset ι} (h : (above dep T).Nonempty) : IsAdmissibleWeight₂ fun β => (chi (above dep T) β : ℝ) := by
  obtain ⟨β, hβ⟩ := h
  refine ⟨fun β => ?_, β, by norm_num [chi, hβ]⟩
  by_cases h : β ∈ above dep T <;> simp [chi, h]

end AbcFoundations.WittJets.AutomorphicFormDictionary.MirrorLengths
