import AbcConjecture.NumberFields.HeightInequalities.Points.NormalFields.Statements

noncomputable section
namespace AbcNumberFields.Extra.Points.NormalFieldsOf
open MvPolynomial NumberField Module AbcNumberFields.V AbcNumberFields.V.EffectiveHeightInequalities AbcNumberFields.V.Four
open AbcNumberFields.Relative (At height HasNormalFields)
open AbcVojtaHyperbolicity (ht)
open Fintype (card)
open AbcNumberFields.Extra.Towers.Normal.NormalFields (add_two_le le_of_step sheet_size_mono)

private theorem fieldError_nonneg (F : Type) [Field F] [NumberField F] : 0 ≤ AbcNumberFields.DegreeFree.fieldError F := by
  unfold AbcNumberFields.DegreeFree.fieldError AbcNumberFields.DegreeFree.logRootDisc
  have hd : (1 : ℝ) ≤ |((discr F : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hn : (1 : ℝ) ≤ (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  linarith [Real.log_nonneg hn, div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg (α := ℝ) (finrank ℚ F))]

private theorem ht_nonneg {F : Type} [Field F] [NumberField F] (u : F) : 0 ≤ ht u :=
  div_nonneg (Height.zero_le_logHeight₁ u) (Nat.cast_nonneg _)

private theorem hasRelation_mono {ι F : Type} [Field F] [NumberField F] {e e' : ℕ} {R R' : ℝ} {t : ι → F}
    (he : e ≤ e') (hR : R ≤ R') (h : HasRelation e R t) : HasRelation e' R' t := by
  obtain ⟨P, hP, hd, hc, hz⟩ := h
  exact ⟨P, hP, hd.trans he, fun α => (hc α).trans hR, hz⟩

private theorem one_le_height {F γ : Type} [Field F] [NumberField F] [Fintype γ] (c : γ → F) : 1 ≤ height c := by
  unfold AbcNumberFields.Relative.height
  linarith [Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) => ht_nonneg (c k)]

theorem parts : Parts := by
  intro hFD hSE hSW hLB _ hT hSS hTW a G G' hstep hSheet hGW hWS hVS F _ _ σ _ _ r 𝓛 c₀ g x V A ha hρ hsize hAt
  choose ρ hρ using hρ
  have ha' : card σ + r ≤ a := by
    have h1 : card σ + r + 1 ≤ (card σ + r + 1) ^ (card σ + 1) := Nat.le_self_pow (Nat.succ_ne_zero _) _
    omega
  have hH1 : 1 ≤ height c₀ := one_le_height c₀
  have he₀ : 0 ≤ AbcNumberFields.DegreeFree.fieldError F := fieldError_nonneg F
  have hgg : G g ≤ G' g := le_of_step hstep g
  have hs : 𝓛.s ≤ card σ := by simpa using Fintype.card_le_of_embedding 𝓛.e
  have hGg0 : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  rcases hSheet F σ r 𝓛 c₀ g x V A ρ ha' hρ hsize hAt with hrel | ⟨γ, _, 𝒮, c, ϑ, hSz, hc, hval, hreg, hcoord,
    hq, hAsl, hlast⟩
  · refine Or.inr (Or.inl (hasRelation_mono hgg ?_ hrel))
    exact (hLB a G G' hstep g (card σ) r 𝓛.s (height c₀) _ 0 hs ha hH1 he₀ le_rfl
      (mul_nonneg hGg0 (mul_nonneg hGg0 (by linarith)))).2.2
  set t : Fin 𝓛.s → F := fun i => x (.inl (𝓛.e i))
  have h1 : G g ≤ G (G g) := by have := add_two_le hstep.1 (G g); omega
  obtain ⟨ι, κ, _, _, Y, hι, hYb, hY⟩ := hWS γ σ 𝓛.s r (G (G g)) (G (G g)) 𝒮 ρ hs ha le_rfl
    (sheet_size_mono 𝒮 ρ h1 hSz)
  rcases hSE hT a G G' hstep hGW hVS F γ σ ι κ 𝓛.s r g 𝓛.e 𝒮 ρ c ϑ x Y ha' hSz hval hreg hcoord hι hYb
      (fun S _ _ c z q t₀ ϑ₀ hw => (hY S c).1 z q t₀ ϑ₀ hw) with hexc | hsol
  · exact Or.inl hexc
  obtain ⟨E, _, _, _, yE, z, q, t₀, ϑ₀, hw, hdeg, hcard, hhtE, hzy, hqy⟩ :=
    hSW hSS F γ σ ι κ 𝓛.s r (G (G g)) (G (G (G g))) 𝒮 ρ c Y hι hYb (fun S _ _ c y hy => (hY S c).2 y hy) hsol
  set S : ℝ := ∑ j, ht (c j)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => ht_nonneg (c j)
  have hSle : S ≤ G g * (G g * height c₀) := by
    calc S ≤ ∑ _j : γ, (G g * height c₀) := Finset.sum_le_sum fun j _ => hc j
      _ = card γ * (G g * height c₀) := by simp
      _ ≤ G g * (G g * height c₀) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hSz.1) (mul_nonneg hGg0 (by linarith))
  obtain ⟨hΛ₀Λ, hrelΛ, hcΛ⟩ := hLB a G G' hstep g (card σ) r 𝓛.s (height c₀) _ S hs ha hH1 he₀ hS0 hSle
  have heS : 1 ≤ Chevalley.eliminantSize (G (G (G g))) (G (G (G g))) := by
    unfold Chevalley.eliminantSize
    exact Nat.one_le_pow _ _ (by omega)
  have hh : (1 : ℝ) ≤ (Chevalley.eliminantSize (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 * (1 + S) := by
    have : (1 : ℝ) ≤ (Chevalley.eliminantSize (G (G (G g))) (G (G (G g))) : ℝ) ^ 3 :=
      one_le_pow₀ (by exact_mod_cast heS)
    nlinarith
  obtain ⟨z', hz'ht, hspan0, hdirs⟩ := hTW F γ σ E 𝓛.s r (G (G g)) (traceSize G g (card σ) r 𝓛.s) 𝒮 ρ c _ yE
    z q t₀ ϑ₀ hw (hdeg.trans (by unfold traceSize; omega)) (hcard.trans (by unfold traceSize; omega))
    (by unfold traceSize; omega) hh hhtE hzy hqy
  have hΛ₀ : 0 ≤ traceHeight G g (card σ) r 𝓛.s S (AbcNumberFields.DegreeFree.fieldError F) := by
    unfold traceHeight
    exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg (by positivity) (by linarith)) he₀)
  rcases hlast E z' t₀ ϑ₀ (traceHeight G g (card σ) r 𝓛.s S (AbcNumberFields.DegreeFree.fieldError F)) hz'ht hw.2.1
      hspan0 with hrel | hspan
  · exact Or.inr (Or.inl (hasRelation_mono hgg hrelΛ hrel))
  refine Or.inr (Or.inr ?_)
  exact hFD a G G' hstep F γ σ r g 𝓛 c₀ x V A ha hAt ρ hρ 𝒮 c t ϑ _ _ rfl hSz hΛ₀ hΛ₀Λ
    (fun k => (hc k).trans hcΛ) hreg hcoord hq hAsl z' hz'ht hspan (hdirs t ϑ hreg)

end AbcNumberFields.Extra.Points.NormalFieldsOf
