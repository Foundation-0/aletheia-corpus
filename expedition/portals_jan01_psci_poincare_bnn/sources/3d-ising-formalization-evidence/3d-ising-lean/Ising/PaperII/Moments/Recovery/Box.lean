import Ising.PaperII.Moments.Heights.Box
import Ising.Shared.Lattice.Currents.SourceRecursion
import Ising.PaperII.Moments.Recovery.ZeroFree
import Ising.PaperII.Moments.Recovery.Cauchy

/-!
# Stage ExAF: the bound `|q_m(y)| ≤ 34^m` on the unit circle

Appendix "Moment polynomials, height bounds and the global product" of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, paragraph *Height*
(tex 3918-3922, inventory entry J101) and tex 3939 (J105): the field polynomial has no zeros in
`|t| ≤ 1/34` for `|y| = 1`; "its normalized inverse power sums therefore obey `|q_m(y)| ≤ 34^m`
after stabilization", and `|ρ(y, ζ)| ≤ 1/11` for `|y| = 1`, `|ζ| ≤ 1/34`.

The paper works on tori. As in stage ExAE (box route), the finite volumes used here are finite
regions `Λ ⊂ ℤ³` with free boundary, in the variable `w` with `w² = y` (one factor `w` per cut
bond): the polynomial `Q_Λ(w, ζ) = Σ_{S ⊆ Λ} w^{cut_Λ(S)} ζ^{|S|}` is the lattice gas of the
multigraph of the bonds of `Λ` in cut form, of maximum degree six, so the zero-free estimate
`exAF_cut_zero_free` applies for `|w| = 1`:

* `exAF_boxPoly Λ w`: the complex polynomial `Q_Λ(w, ·)`; it is the image of the formal series
  `exAE_boxQ Λ` (`exAF_boxQ_mapC`);
* `exAF_boxPoly_ne_zero`, `exAF_boxPoly_density`: no zeros in `|ζ| ≤ 1/34`, and
  `|ζ ∂_ζ Q_Λ| ≤ (|Λ|/11) |Q_Λ|` there, i.e. `|ρ_Λ| ≤ 1/11`;
* `exAF_boxq_norm_le`: Cauchy's estimate on the circle `|ζ| = 1/34` for the holomorphic function
  `ρ_Λ = (ζ/N) ∂_ζ log Q_Λ` gives `|q_{Λ,m}(w)| ≤ 34^m/11` for `|w| = 1`;
* `exAF_q_norm_le`, `exAF_q_bound`: in the limit over cubes (polynomials of degree at most `6m`
  converging pointwise on the positive reals), `|q_m(y)| ≤ 34^m/11 ≤ 34^m` for `|y| = 1`.

The sharper constant `34^m/11` (Cauchy's estimate with the bound `1/11` for the density, instead
of the location of the zeros alone) is what the sharper height bound of tex 3939 uses.
-/

set_option autoImplicit false

open Filter Topology

namespace Ising3D

noncomputable section

/-- The evaluation `w ↦ w₀` of `ℚ[w]` at a complex number, as a ring homomorphism. -/
def exAF_boxEvC (w : ℂ) : Polynomial ℚ →+* ℂ :=
  (Polynomial.aeval w : Polynomial ℚ →ₐ[ℚ] ℂ).toRingHom

/-- `exAF_boxEvC w p = p(w)`. -/
theorem exAF_boxEvC_apply (w : ℂ) (p : Polynomial ℚ) :
    exAF_boxEvC w p = Polynomial.aeval w p := rfl

/-- The free-boundary lattice-gas polynomial of a finite region at a complex value of `w`:
`Q_Λ(w, ζ) = Σ_{S ⊆ Λ} w^{cut_Λ(S)} ζ^{|S|}`, a complex polynomial in `ζ`. -/
def exAF_boxPoly (Λ : Finset Site) (w : ℂ) : Polynomial ℂ :=
  ∑ S ∈ Λ.powerset, Polynomial.C (w ^ cutCount Λ S) * Polynomial.X ^ S.card

/-- At a complex value of `w` the formal series `exAE_boxQ Λ` is the polynomial
`exAF_boxPoly Λ w`. -/
theorem exAF_boxQ_mapC (Λ : Finset Site) (w : ℂ) :
    (exAE_boxQ Λ).map (exAF_boxEvC w) = ((exAF_boxPoly Λ w : Polynomial ℂ) : PowerSeries ℂ) := by
  ext k
  rw [PowerSeries.coeff_map, exAE_boxQ_coeff, map_sum, Polynomial.coeff_coe, exAF_boxPoly,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  split_ifs with h
  · rw [exAF_boxEvC_apply, map_pow, Polynomial.aeval_X]
  · exact map_zero _

/-- The cut count of the library is the cut count of the multigraph of the bonds of `Λ`. -/
theorem exAF_cutCount_eq (Λ S : Finset Site) :
    cutCount Λ S = exAF_zf_cut (bonds Λ) Prod.fst (fun b ↦ b.1 + unitVec b.2) S := rfl

/-- The value `Q_Λ(w, ζ) = Σ_{S ⊆ Λ} w^{cut_Λ(S)} ∏_{x ∈ S} ζ`. -/
theorem exAF_boxPoly_eval (Λ : Finset Site) (w ζ : ℂ) :
    (exAF_boxPoly Λ w).eval ζ = ∑ S ∈ Λ.powerset,
      w ^ exAF_zf_cut (bonds Λ) Prod.fst (fun b ↦ b.1 + unitVec b.2) S * ∏ _x ∈ S, ζ := by
  rw [exAF_boxPoly, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Finset.prod_const, exAF_cutCount_eq]

/-- The value `ζ ∂_ζ Q_Λ(w, ζ) = Σ_{S ⊆ Λ} |S| w^{cut_Λ(S)} ∏_{x ∈ S} ζ`. -/
theorem exAF_boxPoly_deriv_eval (Λ : Finset Site) (w ζ : ℂ) :
    ζ * (Polynomial.derivative (exAF_boxPoly Λ w)).eval ζ = ∑ S ∈ Λ.powerset, (S.card : ℂ) *
      (w ^ exAF_zf_cut (bonds Λ) Prod.fst (fun b ↦ b.1 + unitVec b.2) S * ∏ _x ∈ S, ζ) := by
  rw [exAF_boxPoly, Polynomial.derivative_sum, Polynomial.eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [Polynomial.derivative_C_mul_X_pow, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, Finset.prod_const, exAF_cutCount_eq]
  rcases Nat.eq_zero_or_pos S.card with h0 | hpos
  · rw [h0]
    simp
  · obtain ⟨j, hj⟩ : ∃ j, S.card = j + 1 := ⟨S.card - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel]
    push_cast
    ring

/-- Every site meets at most six bonds of a finite region. -/
theorem exAF_bonds_deg (Λ : Finset Site) (v : Site) :
    ((bonds Λ).filter fun e ↦ e.1 = v ∨ e.1 + unitVec e.2 = v).card ≤ 6 :=
  bondDegree_le_six (bonds Λ) v

/-- **No zeros in `|ζ| ≤ 1/34`** (tex 3922, for finite regions with free boundary): for
`|w| = 1` and `|ζ| ≤ 1/34`, `Q_Λ(w, ζ) ≠ 0`. -/
theorem exAF_boxPoly_ne_zero (Λ : Finset Site) (w ζ : ℂ) (hw : ‖w‖ = 1) (hζ : ‖ζ‖ ≤ 1 / 34) :
    (exAF_boxPoly Λ w).eval ζ ≠ 0 := by
  rw [exAF_boxPoly_eval]
  exact (exAF_cut_zero_free (bonds Λ) Prod.fst (fun b ↦ b.1 + unitVec b.2) (exAF_bonds_deg Λ)
    w hw Λ (fun _ ↦ ζ) fun _ ↦ hζ).1

/-- **The density bound** (tex 3939, for finite regions with free boundary): for `|w| = 1` and
`|ζ| ≤ 1/34`, `|ζ ∂_ζ Q_Λ(w, ζ)| ≤ (|Λ|/11) |Q_Λ(w, ζ)|`, i.e. `|ρ_Λ(w, ζ)| ≤ 1/11`. -/
theorem exAF_boxPoly_density (Λ : Finset Site) (w ζ : ℂ) (hw : ‖w‖ = 1) (hζ : ‖ζ‖ ≤ 1 / 34) :
    ‖ζ * (Polynomial.derivative (exAF_boxPoly Λ w)).eval ζ‖ ≤
      (Λ.card : ℝ) / 11 * ‖(exAF_boxPoly Λ w).eval ζ‖ := by
  rw [exAF_boxPoly_eval, exAF_boxPoly_deriv_eval]
  exact (exAF_cut_zero_free (bonds Λ) Prod.fst (fun b ↦ b.1 + unitVec b.2) (exAF_bonds_deg Λ)
    w hw Λ (fun _ ↦ ζ) fun _ ↦ hζ).2

/-- **Cauchy's estimate at finite volume.** For a nonempty finite region `Λ` and `|w| = 1`, the
finite-volume power sums satisfy `|q_{Λ,m}(w)| ≤ 34^m/11`: they are, up to sign, the Taylor
coefficients of `ρ_Λ = (ζ/N) ∂_ζ log Q_Λ`, which is holomorphic and bounded by `1/11` on the
disc `|ζ| ≤ 1/34`. -/
theorem exAF_boxq_norm_le (Λ : Finset Site) (hΛ : Λ.Nonempty) (w : ℂ) (hw : ‖w‖ = 1) (m : ℕ) :
    ‖Polynomial.aeval w (exAE_boxq Λ m)‖ ≤ 34 ^ m / 11 := by
  set P : Polynomial ℂ := exAF_boxPoly Λ w with hPdef
  set ρ : PowerSeries ℂ := (exAE_boxRho Λ).map (exAF_boxEvC w) with hρ
  have hspec := congrArg (PowerSeries.map (exAF_boxEvC w)) (exAE_boxRho_spec Λ hΛ)
  rw [map_mul, map_mul, map_mul, map_natCast, exAF_boxQ_mapC, PowerSeries.map_X,
    ← exAE_ld_derivative_map, exAF_boxQ_mapC] at hspec
  have hφ : ((Λ.card : PowerSeries ℂ) * ρ) * (P : PowerSeries ℂ) =
      ((Polynomial.X * Polynomial.derivative P : Polynomial ℂ) : PowerSeries ℂ) := by
    rw [Polynomial.coe_mul, Polynomial.coe_X, ← PowerSeries.derivative_coe, mul_assoc]
    exact hspec
  have hcau := exAF_cauchy_quot P (Polynomial.X * Polynomial.derivative P) _ hφ (1 / 34)
    ((Λ.card : ℝ) / 11) (by norm_num)
    (fun z hz ↦ exAF_boxPoly_ne_zero Λ w z hw hz)
    (fun z hz ↦ by
      rw [Polynomial.eval_mul, Polynomial.eval_X]
      exact exAF_boxPoly_density Λ w z hw hz.le) m
  have hN : (0 : ℝ) < Λ.card := by exact_mod_cast hΛ.card_pos
  have hcoef : PowerSeries.coeff m ((Λ.card : PowerSeries ℂ) * ρ) =
      -((Λ.card : ℂ) * Polynomial.aeval w (exAE_boxq Λ m)) := by
    rw [← map_natCast (PowerSeries.C (R := ℂ)), PowerSeries.coeff_C_mul, hρ,
      PowerSeries.coeff_map, exAE_boxq, map_neg, exAF_boxEvC_apply]
    ring
  rw [hcoef, norm_neg, norm_mul, Complex.norm_natCast] at hcau
  have h34 : ((Λ.card : ℝ) / 11) / (1 / 34) ^ m = Λ.card * (34 ^ m / 11) := by
    rw [one_div, inv_pow, div_inv_eq_mul]
    ring
  rw [h34] at hcau
  exact le_of_mul_le_mul_left hcau hN

/-- **The bound on the unit circle, sharp form.** For every `m` and every complex `y` with
`|y| = 1`, `|q_m(y)| ≤ 34^m/11`: the finite-volume bound `exAF_boxq_norm_le` at `w` with
`w² = y`, in the limit over the cubes `[0, L]³`. -/
theorem exAF_q_norm_le (m : ℕ) (y : ℂ) (hy : ‖y‖ = 1) :
    ‖Polynomial.aeval y (exAE_q m)‖ ≤ 34 ^ m / 11 := by
  obtain ⟨w, hw2⟩ := IsAlgClosed.exists_pow_nat_eq y (n := 2) (by norm_num)
  have hw : ‖w‖ = 1 := by
    have h1 : ‖w‖ ^ 2 = 1 := by rw [← norm_pow, hw2, hy]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg w) two_ne_zero).1 h1
  set pk : ℕ → Polynomial ℝ := fun L ↦
    (exAE_boxq (box fun _ : Fin 3 ↦ L + 1) m).map (algebraMap ℚ ℝ) with hpk
  set p : Polynomial ℝ :=
    ((exAE_q m).comp (Polynomial.X ^ 2)).map (algebraMap ℤ ℝ) with hp
  have hS : (Set.range fun K : ℝ ↦ Real.exp (-2 * K)).Infinite := by
    refine Set.infinite_range_of_injective fun a b h ↦ ?_
    have h1 : -2 * a = -2 * b := Real.exp_injective h
    linarith
  have hdeg : ∀ L, (pk L).natDegree ≤ 6 * m := fun L ↦
    Polynomial.natDegree_map_le.trans (exAE_boxq_natDegree_le _ m)
  have hpdeg : p.natDegree ≤ 6 * m := by
    refine Polynomial.natDegree_map_le.trans (Polynomial.natDegree_comp_le.trans ?_)
    rw [Polynomial.natDegree_X_pow]
    have := exAE_q_natDegree_le m
    omega
  have hlim : ∀ x ∈ Set.range fun K : ℝ ↦ Real.exp (-2 * K),
      Tendsto (fun L ↦ (pk L).eval x) atTop (𝓝 (p.eval x)) := by
    rintro _ ⟨K, rfl⟩
    have h1 := exAE_boxq_tendsto K m
    rw [exAE_q_eval m K, ← exAE_q_comp_sq_eval m K] at h1
    simpa only [hpk, hp, Polynomial.eval_map_algebraMap] using h1
  have hT := exAF_tendsto_aeval atTop (6 * m) pk p _ hS hdeg hpdeg hlim w
  have hval : Polynomial.aeval w p = Polynomial.aeval y (exAE_q m) := by
    rw [hp, Polynomial.aeval_map_algebraMap, Polynomial.aeval_comp, map_pow, Polynomial.aeval_X,
      hw2]
  rw [hval] at hT
  refine le_of_tendsto ((continuous_norm.tendsto _).comp hT) (Eventually.of_forall fun L ↦ ?_)
  simp only [Function.comp_apply, hpk, Polynomial.aeval_map_algebraMap]
  exact exAF_boxq_norm_le _ (exAE_cube_nonempty L) w hw m

/-- **`|q_m(y)| ≤ 34^m` on the unit circle** (tex 3922, J101): "its normalized inverse power sums
therefore obey `|q_m(y)| ≤ 34^m` after stabilization". -/
theorem exAF_q_bound (m : ℕ) (y : ℂ) (hy : ‖y‖ = 1) :
    ‖Polynomial.aeval y (exAE_q m)‖ ≤ 34 ^ m :=
  (exAF_q_norm_le m y hy).trans (div_le_self (by positivity) (by norm_num))

end

end Ising3D
