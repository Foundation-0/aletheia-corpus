module

public import AbcConjecture.Foundations.Places.Real.Place.Coordinates
public import AbcConjecture.Foundations.Places.Real.Place.ConvexClosure

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard

theorem Npow_neg_le_one (u : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) : Npow u (-φ) ≤ 1 := by
  unfold Npow
  split_ifs with h
  · simp [le_antisymm (neg_nonneg.1 h) hφ]
  · exact inv_le_one_of_one_le₀ (by exact_mod_cast Int.one_le_ceil_iff.2 (Real.exp_pos _))

theorem RScale.tendsto_div (σ : RScale) (c : ℝ) : Tendsto (fun J => c / σ.u J) σ.𝒰 (𝓝 0) :=
  σ.tend.const_div_atTop c

theorem RScale.tendsto_of_abs_sub_le (σ : RScale) {f g : ℕ → ℝ} {a c : ℝ}
    (hg : Tendsto (fun J => g J / σ.u J) σ.𝒰 (𝓝 a)) (h : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J - g J| ≤ c) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 a) := by
  refine hg.congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ (σ.tendsto_div c))
  filter_upwards [h, σ.eventually_pos] with J hJ pos
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos pos, abs_sub_comm]
  gcongr

theorem RScale.tendsto_log_Npow (σ : RScale) (ϑ : ℝ) :
    Tendsto (fun J => Real.log (Npow (σ.u J) ϑ) / σ.u J) σ.𝒰 (𝓝 ϑ) := by
  refine σ.tendsto_of_abs_sub_le (g := fun J => ϑ * σ.u J) (tendsto_const_nhds.congr' ?_)
    (σ.eventually_pos.mono fun J hJ => abs_log_Npow hJ.le ϑ)
  filter_upwards [σ.eventually_pos] with J hJ using (mul_div_cancel_right₀ _ hJ.ne').symm

namespace RealTag
open Arith
variable {A : Arith} {σ : RScale}

theorem abs_ratVolume_window_le (d : Degree A) {S : A.M.Sub Unit} (hS : A.Word S) {n : ℚ} (h₀ : 0 < n) (h₁ : n ≤ 1) :
    |d.ratVolume (subDirectSum S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) -
      (1 - FiniteLengthSystem.lg S) * Real.log n| ≤ 3 * mg 3 := by
  have unit : IsUnit n := h₀.ne'.isUnit
  have vol : ∀ {U : A.M.Sub Unit}, A.Word U → d.ratVolume U (n • (1 : Matrix Unit Unit ℚ)) = FiniteLengthSystem.lg U * Real.log n :=
    fun hU => by rw [d.ratVolume_smul hU _ h₀.ne', d.ratVolume_one hU, PP.Sub.map_one, zero_add, ← Rat.cast_abs, abs_of_pos h₀]
  have swap : d.ratVolume (subDirectSum S (⊤ : A.M.Sub Unit)) (Matrix.fromCols 1 (n • (1 : Matrix Unit Unit ℚ))) =
      d.ratVolume (subDirectSum (⊤ : A.M.Sub Unit) S) (Matrix.fromCols (n • (1 : Matrix Unit Unit ℚ)) ((1 : ℚ) • 1)) :=
    ratVolume_eq_of_reindex d (Equiv.sumComm _ _) (word_osum_of_word word_top hS) (fun _ => and_comm) (by rintro _ (_ | _) <;> simp)
  have key := d.bFin_approx_vol (t := n • (1 : Matrix Unit Unit ℚ)) word_top
    (by rw [PP.Sub.map_smul_of_isUnit unit, PP.Sub.map_one]) hS one_pos
    (fun _ _ => by
      simpa [abs_of_pos (show (0 : ℝ) < n by exact_mod_cast h₀)] using (show (n : ℝ) ≤ 1 by exact_mod_cast h₁))
  rw [Degree.bFin, top_inf_eq, PP.Sub.comap_smul_of_isUnit unit, PP.Sub.comap_one, vol hS, vol word_top,
    ← swap] at key
  have mass : FiniteLengthSystem.lg (⊤ : A.M.Sub Unit) = 1 := A.mass
  refine (congrArg abs ?_).trans_le key
  simp only [mass, Rat.cast_one, Real.log_one]
  ring

theorem sub_le_sub {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Word (S J)) (h' : ∀ J, A.Word (S' J))
    (le : ∀ J, S J ≤ S' J) : (sub S h : RealTag A σ) ≤ sub S' h' :=
  of_le_of_iff.2 ⟨fun _ => sel ℚ id, small_selection _, .of_forall fun J x hx => by
    rw [act_sel_apply_eq_comp]
    exact ⟨le J hx, rfl⟩⟩

theorem sub_le_o {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Word (S J)) : (sub S h : RealTag A σ) ≤ o :=
  sub_le_sub h _ fun _ => le_top

theorem tendsto_length_ultralimit (S : ℕ → A.M.Sub Unit) :
    Tendsto (fun J => FiniteLengthSystem.lg (S J)) σ.𝒰 (𝓝 (ulim σ.𝒰 fun J => FiniteLengthSystem.lg (S J))) :=
  tendsto_ultralimit_of_bounded σ.𝒰 (C := 1) (.of_forall fun J => by
    rw [abs_of_nonneg (FiniteLengthSystem.length_nonneg₃ _), ← A.mass]
    exact FiniteLengthSystem.length_mono₂ le_top)

variable {d : Degree A} (R : (sys d σ).Real)

theorem U_sub_le_o {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Word (S J)) : R.U (sub S h) ≤ R.C.o.pow Unit := by
  rw [Closed.pow_unit, ← R.U_o]
  exact R.mono (sub_le_o h)

theorem ell_sub {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Word (S J)) {φ : ℝ} (hφ : 0 ≤ φ) :
    R.C.ell (R.U (sub S h)) φ = φ * ulim σ.𝒰 fun J => FiniteLengthSystem.lg (S J) := by
  have lim := σ.tendsto_of_abs_sub_le (a := (1 - ulim σ.𝒰 fun J => FiniteLengthSystem.lg (S J)) * -φ) ?_
    (.of_forall fun J => abs_ratVolume_window_le d (h J) (Npow_pos (σ.u J) (-φ)) (Npow_neg_le_one _ hφ))
  · have vol := tendsto_nhds_unique (tendsto_vol_window_of R φ (w := h) (r := unit_rank σ) (n := unit_norm σ)) lim
    have oL := R.C.o_mem Unit
    rw [Closed.ell, ← PreLen.rel_sup_left, Closed.toReal_rel_eq_vol_sub (R.C.window_mem φ _ (R.mem _))
      (Closed.uniformizerPow_mem_L φ oL) le_sup_right, Closed.vol_uniformizerPow φ oL, NormSys.vol_o]
    refine (congrArg (· - _) vol).trans ?_
    simp only [Fintype.card_unit, Nat.cast_one]
    ring
  · simpa only [mul_div_assoc] using (tendsto_const_nhds.sub (tendsto_length_ultralimit S)).mul (σ.tendsto_log_Npow (-φ))

theorem rk_sub {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Word (S J)) :
    R.C.rk (R.U (sub S h)) = ulim σ.𝒰 fun J => FiniteLengthSystem.lg (S J) :=
  (ell_sub R h zero_le_one).trans (one_mul _)

theorem pure_U_sub {S : ℕ → A.M.Sub Unit} (h : ∀ J, A.Word (S J)) : R.C.Pure (R.U (sub S h)) :=
  (Closed.pure_iff_ell (R.mem _) (U_sub_le_o R h)).2 fun φ hφ => by rw [ell_sub R h hφ, rk_sub]

theorem U_sub_eq_inf {S S' : ℕ → A.M.Sub Unit} (h : ∀ J, A.Word (S J)) (h' : ∀ J, A.Word (S' J))
    (e : Tendsto (fun J => ValLat.rel (S J) (S' J)) σ.𝒰 (𝓝 0)) :
    R.U (sub (fun J => S J ⊓ S' J) fun J => word_inf (h J) (h' J)) = R.U (sub S h) := by
  refine (pure_U_sub R _).eq_of_le (pure_U_sub R h) (R.mono (sub_le_sub _ _ fun _ => inf_le_left)) ?_
  rw [rk_sub, rk_sub]
  exact (sub_eq_zero.1 (tendsto_nhds_unique ((tendsto_length_ultralimit S).sub (tendsto_length_ultralimit fun J => S J ⊓ S' J)) e)).le

end RealTag
end AbcFoundations
