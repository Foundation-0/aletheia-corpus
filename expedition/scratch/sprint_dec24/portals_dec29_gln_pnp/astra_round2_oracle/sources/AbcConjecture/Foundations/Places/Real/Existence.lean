module

public import AbcConjecture.Foundations.Places.Heights
import AbcConjecture.Foundations.Places.Real.Superadditivity

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Degree
variable {A : Arith} (d : Degree A)

theorem tendsto_scale {𝒰 : Filter ℕ} {u lam : ℕ → ℕ} (hlam : Tendsto lam 𝒰 atTop)
    (hu : ∃ c : ℝ, ∀ᶠ J in 𝒰, (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Tendsto (fun J => lam J * Real.log (u J)) 𝒰 atTop := by
  obtain ⟨c, hc⟩ := hu
  have h₁ : Tendsto (fun J => (lam J : ℝ) * (1 / (|c| + 1))) 𝒰 atTop :=
    (tendsto_natCast_atTop_atTop.comp hlam).atTop_mul_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ h₁
  filter_upwards [hc, hlam.eventually_ge_atTop 1] with J hJ h1
  have h1' : (1 : ℝ) ≤ lam J := by exact_mod_cast h1
  have hl : 0 ≤ Real.log (u J) := Real.log_natCast_nonneg _
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [div_le_iff₀ (by positivity)]
  nlinarith [le_abs_self c]

theorem nonempty_realPlace (𝒰 : Ultrafilter ℕ) (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) (u lam : ℕ → ℕ)
    (hlam : Tendsto lam 𝒰 atTop) (hu : ∃ c : ℝ, ∀ᶠ J in (𝒰 : Filter ℕ), (lam J : ℝ) ^ 2 ≤ c * Real.log (u J)) :
    Nonempty (d.RealPlace 𝒰 u lam) := by
  let σ : RScale := ⟨𝒰, h𝒰, fun J => lam J * Real.log (u J), tendsto_scale hlam hu⟩
  have hl : RealTag.Fits σ lam := ⟨hlam, hu.imp fun c hc => hc.mono fun J hJ => by
    have := mul_le_mul_of_nonneg_left hJ (Nat.cast_nonneg (α := ℝ) (lam J))
    change (lam J : ℝ) ^ 3 ≤ c * (lam J * Real.log (u J))
    nlinarith⟩
  have e : ∀ J, (lam J : ℝ) ^ 2 * Real.log (u J) = lam J * σ.u J := fun J => by simp only [σ]; ring
  obtain ⟨R⟩ := (RealTag.sys d σ).exists_real
  obtain ⟨𝔏, _, ⟨𝔘⟩⟩ := RkLat.exists_ultra σ.𝒰 (fun _ => A.M.Sub Unit) 1 (RealTag.mass_le A)
  obtain ⟨a, ha⟩ := RealTag.exists_act R
  obtain ⟨mv, hmv⟩ := a.exists_isom
  have equi : ∀ c y (g : ℕ → GG Name), A.IsNarrowFiltrationSeq lam c y → ∀ n,
      (RealTag.place R 𝔘).nu (RealTag.cls 𝔘 lam fun J => A.toLeveledPartitionPartyModel.mv (g J) (y J)) =
        a.mvX g ((RealTag.place R 𝔘).nu (RealTag.cls 𝔘 lam y)) ∧
      (RealTag.place R 𝔘).b (RealTag.cls 𝔘 lam fun J => A.toLeveledPartitionPartyModel.mv (g J) (y J)) (a.mvX g n) =
        (RealTag.place R 𝔘).b (RealTag.cls 𝔘 lam y) n := fun c y g hy n => by
    obtain ⟨γ₀, γ, h₀, h₁, -, h₂⟩ := RealTag.exists_mvFil R 𝔘 a ha g
    have : (RealTag.cls 𝔘 lam fun J => A.toLeveledPartitionPartyModel.mv (g J) (y J)) = γ (RealTag.cls 𝔘 lam y) :=
      Fil.ext (funext fun β => by rw [h₁, RealTag.cls_mv_step 𝔘 hl hy g h₀])
    rw [this]
    exact h₂ _ n
  refine ⟨{ 𝔏 := 𝔏, v := RealTag.place R 𝔘, cls := RealTag.cls 𝔘 lam, mv := mv
            mv_mem := fun g n hn => (hmv g n).symm ▸ RealTag.move_mem_closure_points R a ha g hn
            vol_mv := fun g n => (hmv g n).symm ▸ a.vol g n.pt.2
            mv_o := fun g => (hmv g _).trans (a.mvX_o g)
            innerClass := fun c y z => RealTag.tendsto_inner_cls 𝔘 hl
            mean_cls := fun c y => RealTag.mean_cls 𝔘 hl
            cls_box := fun c y z => RealTag.cls_box 𝔘 hl
            dist_smul_cls := fun c y z ξ hy hz => RealTag.dist_smul_cls 𝔘 hl hy hz ξ
            nu_mv := fun c y g hy => (equi c y g hy Chain.o).1.trans (hmv g _).symm
            b_mv := fun c y g n hy => (hmv g n).symm ▸ (equi c y g hy n).2
            bInf_lim := fun c y z r' r x ξ h hx => ?_
            col_lim := fun c y z κ hy hz h => RealTag.col_inf R 𝔘 hl hy hz (by simpa only [e] using h) }⟩
  simp only [e]
  refine RealTag.tendsto_bInf R 𝔘 hl h (hx.congr' ?_)
  filter_upwards [hlam.eventually_ge_atTop 1] with J h1
  have : (lam J : ℝ) ≠ 0 := by positivity
  simp only [σ]
  rw [mul_div_mul_left _ _ this]

end Degree
end AbcFoundations
