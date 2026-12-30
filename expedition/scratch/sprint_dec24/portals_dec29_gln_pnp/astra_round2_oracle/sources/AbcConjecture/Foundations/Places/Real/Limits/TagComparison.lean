module

public import AbcConjecture.Foundations.Places.Real.Place
public import AbcConjecture.Foundations.Places.Real.Limits.RiemannSums
public import AbcConjecture.Foundations.Places.Real.Place.Purity
public import AbcConjecture.Foundations.Places.Real.Place.SumsAndMeets

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

namespace RScale
variable {σ : RScale} {m m' : ℕ → ℕ}
def Cubic (σ : RScale) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem one_le_u (σ : RScale) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.tend.eventually_ge_atTop 1

theorem Cubic.mono (h : σ.Cubic m) (le : ∀ J, m' J ≤ m J) : σ.Cubic m' :=
  h.imp fun _ hc => hc.mono fun J hJ => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans hJ

theorem Cubic.add (h : σ.Cubic m) (h' : σ.Cubic m') : σ.Cubic fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith

theorem Cubic.const_mul (h : σ.Cubic m) (k : ℕ) : σ.Cubic fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hJ => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJ (by positivity)

theorem cubic_one (σ : RScale) : σ.Cubic fun _ => 1 := ⟨1, σ.one_le_u.mono fun J hJ => by simpa using hJ⟩

theorem Cubic.tendsto_div (h : σ.Cubic m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * mg (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (RealTag.tendsto_mul_margin_div h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.one_le_u] with J hJ hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr

theorem Cubic.tendsto_margin_div (h : σ.Cubic m) : Tendsto (fun J => mg (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendsto_div (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (margin_nonneg₂ _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, mg]
  · exact le_mul_of_one_le_left (margin_nonneg₂ _) (Nat.one_le_cast.2 e)

end RScale

namespace RealTag
open Arith
variable {A : Arith} {σ : RScale} {l : RealTag A σ} {S : ℕ → A.M.Sub Unit}

theorem sh_sub_le_iff {hS : ∀ J, A.Word (S J)} {ϑ : ℝ} :
    sh ϑ (sub S hS) ≤ l ↔ Below σ S (fun J => Npow (σ.u J) ϑ • 1) l.S l.t :=
  le_iff_below.trans (below_perm_left (S' := S) (t' := fun J => Npow (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)

variable {d : Degree A} (R : (sys d σ).Real)
theorem tendsto_ratVolume_fromCols_div (h : l.IsBoundedBelowTag) (hS : ∀ J, A.Word (S J)) (φ : ℝ) :
    Tendsto (fun J => d.ratVolume (subDirectSum (l.S J) (S J)) (Matrix.fromCols (l.t J) (Npow (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toNormSys.vol (R.U l ⊔ R.C.pw (-φ) (R.U (sub S hS))))) := by
  have lim := ((h.mono (le_plus_left l (sh φ (sub S hS)))).U R).2.2
  rw [U_plus, show R.U (sh φ (sub S hS)) = _ from R.U_sh φ _] at lim
  refine lim.congr fun J => ?_
  rw [plus, ratVolume_of]
  congr 1
  refine ratVolume_eq_of_reindex d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (word_osum_of_word (l.word J) (hS J))
    (fun x => and_congr Iff.rfl mem_perm) ?_
  rintro k (i | i) <;> rfl

end RealTag
end AbcFoundations
