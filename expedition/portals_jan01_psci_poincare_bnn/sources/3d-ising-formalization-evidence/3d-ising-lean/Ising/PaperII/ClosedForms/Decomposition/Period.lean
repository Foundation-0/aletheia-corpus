import Ising.PaperII.ClosedForms.Decomposition.Definitions
import Ising.PaperII.Automata.GreenFunctions.Period
import Ising.PaperII.Automata.MarkedSupports.Marked
import Ising.Shared.Lattice.Periods.TorusDetTrace

/-!
# Stage NoGoD: the trace of the periodised Green matrix and the Pfaffian part on finite tori

The Pfaffian `Pf A_L` of the decorated torus of size `L` stabilises below degree `L`: its
logarithmic derivative is, coefficient by coefficient, `L³/2` times the constant term in the
angles of `Tr(𝒜₁ 𝒢)`.

* `noGoD_trace_period`: `[z^k] Tr(A₁ G_L) = L³ τ_k` for `k + 1 < L`. The periodisation
  `cubAK_pd_per L` is a ring homomorphism, `[z^k] G_L` is the periodisation of `[z^k] 𝒢`
  (`cubAK_pd_GL_coeffMat`), a diagonal entry of the periodisation of `M` at a vertex of label
  `α` is the sum of the coefficients of `M_{αα}` over the windings `r ∈ L ℤ³`
  (`cubAK_pd_per_apply`), and by the light cone (`noGoD_cone_A1G`) only `r = 0` occurs when
  `k + 1 < L` (`noGoD_mapDomain_zero`).
* `noGoD_pf_euler`: `2 [z^{k+1}] z (Pf A_L)' / Pf A_L = L³ τ_k` for `k + 1 < L`, for every `L`
  (no parity condition). The derivative of the Pfaffian is `cubAI_derivative_Pf`; `G_L` and the
  intercell part of `A_L` are skew (`noGoD_GL_skew`), so the sum over pairs `u < v` is `-½` of
  the trace (`noGoD_sum_symm`).
-/

set_option autoImplicit false

open Finset

namespace Ising3D

/-! ### The light cone of `𝒜₁ · [z^k] 𝒢` -/

/-- The entries of `[z^k] 𝒢` are supported in the cone `‖r‖₁ ≤ k`. -/
theorem noGoD_cone_G (k : ℕ) (α β : Fin 18) :
    cubAK_gr_cone k ((cubAK_G.map (PowerSeries.coeff k)) α β) := by
  rw [cubAK_G_coeff]
  simpa using cubAK_gr_cone_matMul (cubAK_gr_cone_pow k) cubAK_gr_cone_B α β

/-- The entries of `𝒜₁ · [z^k] 𝒢` are supported in the cone `‖r‖₁ ≤ k + 1`. -/
theorem noGoD_cone_A1G (k : ℕ) (α β : Fin 18) :
    cubAK_gr_cone (k + 1) ((cubAK_A1 * cubAK_G.map (PowerSeries.coeff k)) α β) := by
  have h := cubAK_gr_cone_matMul cubAK_gr_cone_A1 (noGoD_cone_G k) α β
  rwa [add_comm] at h

/-! ### The trace of a periodised matrix -/

/-- Reduction modulo `X_i^L = 1` does not change the constant term of a Laurent polynomial
supported in the cone `‖r‖₁ ≤ k` with `k < L`: the only winding `r ∈ L ℤ³` in the cone is
`r = 0`. -/
theorem noGoD_mapDomain_zero (L : ℕ) [NeZero L] (k : ℕ) (hk : k < L) (f : cubAK_Lau)
    (hf : cubAK_gr_cone k f) :
    Finsupp.mapDomain (cubAK_pd_red L) f.coeff 0 = f.coeff 0 := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum,
    Finset.sum_eq_single (0 : Fin 3 → ℤ)]
  · rw [(cubAK_pd_red L).map_zero, Finsupp.single_eq_same]
  · intro r hr hr0
    refine Finsupp.single_eq_of_ne fun hred ↦ hr0 ?_
    funext i
    have h1 : (L : ℤ) ∣ r i := by
      have h : ((r i : ℤ) : ZMod L) = 0 := (congrFun hred i).symm
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have h2 : |r i| ≤ (k : ℤ) :=
      le_trans (Finset.single_le_sum (f := fun j ↦ |r j|) (fun j _ ↦ abs_nonneg (r j))
        (Finset.mem_univ i)) (hf r hr)
    have h3 : |r i| < (L : ℤ) := lt_of_le_of_lt h2 (by exact_mod_cast hk)
    exact Int.eq_zero_of_abs_lt_dvd h1 h3
  · intro h0
    rw [Finsupp.notMem_support_iff.mp h0, Finsupp.single_zero, Finsupp.zero_apply]

/-- The trace of the periodisation of an `18 × 18` matrix `M` over the Laurent polynomial ring:
`L³` times the sum over the labels `γ` of the constant term of the reduction of `M_{γγ}` modulo
`X_i^L = 1`. -/
theorem noGoD_trace_per (L : ℕ) [NeZero L] (M : Matrix (Fin 18) (Fin 18) cubAK_Lau) :
    Matrix.trace (cubAK_pd_per L M) =
      (L : ℤ) ^ 3 * ∑ γ : Fin 18, Finsupp.mapDomain (cubAK_pd_red L) (M γ γ).coeff 0 := by
  rw [Matrix.trace, cubAK_pd_sum_vtx]
  simp only [Matrix.diag_apply, cubAK_pd_per_apply, cubAK_label_cell, cubAK_site_cell, sub_self]
  rw [Finset.sum_const, Finset.card_univ, torusDet_card_site, nsmul_eq_mul]
  push_cast
  rfl

/-- The trace of the periodised matrix `A₁ G_L`: for `k + 1 < L` no winding contributes and
`[z^k] Tr(A₁ G_L) = L³ τ_k`. -/
theorem noGoD_trace_period (L : ℕ) [NeZero L] (k : ℕ) (hk : k + 1 < L) :
    Matrix.trace (cubAK_pd_per L cubAK_A1 * (cubAK_GL L).map (PowerSeries.coeff k)) =
      (L : ℤ) ^ 3 * noGoD_tau k := by
  rw [cubAK_pd_GL_coeffMat, ← map_mul, noGoD_trace_per]
  refine congrArg (fun x : ℤ ↦ (L : ℤ) ^ 3 * x) ?_
  rw [noGoD_tau, Matrix.trace, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun γ _ ↦
    noGoD_mapDomain_zero L (k + 1) hk _ (noGoD_cone_A1G k γ γ)

/-! ### The Pfaffian part on the torus of size `L` -/

/-- The torus Green function `G_L = A_L⁻¹` is skew-symmetric. -/
theorem noGoD_GL_skew (L : ℕ) [NeZero L] (u v : cubAK_Vtx L) :
    cubAK_GL L v u = -cubAK_GL L u v := by
  have hA := cubAK_AL_isAlt (L := L) (PowerSeries ℤ) PowerSeries.X
  have hAG := (cubAK_GL_inv L).2.1
  have hAT : (cubAK_AL (PowerSeries ℤ) L PowerSeries.X).transpose =
      -cubAK_AL (PowerSeries ℤ) L PowerSeries.X :=
    Matrix.ext fun i j ↦ hA.1 i j
  have hT : -(cubAK_GL L).transpose * cubAK_AL (PowerSeries ℤ) L PowerSeries.X = 1 := by
    have h := congrArg Matrix.transpose hAG
    rw [Matrix.transpose_mul, Matrix.transpose_one, hAT, Matrix.mul_neg] at h
    rw [Matrix.neg_mul]
    exact h
  have hG : -(cubAK_GL L).transpose = cubAK_GL L := by
    calc -(cubAK_GL L).transpose
        = -(cubAK_GL L).transpose *
            (cubAK_AL (PowerSeries ℤ) L PowerSeries.X * cubAK_GL L) := by
          rw [hAG, Matrix.mul_one]
      _ = cubAK_GL L := by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have h := congrFun (congrFun hG u) v
  rw [Matrix.neg_apply, Matrix.transpose_apply] at h
  rw [← h, neg_neg]

/-- A double sum of a symmetric function vanishing on the diagonal is twice the sum over the
ordered pairs `u < v`. -/
theorem noGoD_sum_symm {V : Type*} [Fintype V] [LinearOrder V] {M : Type*} [AddCommMonoid M]
    (h : V → V → M) (hs : ∀ u v, h v u = h u v) (hd : ∀ u, h u u = 0) :
    ∑ u, ∑ v, h u v =
      ∑ u, ∑ v ∈ univ.filter (fun v ↦ u < v), h u v +
        ∑ u, ∑ v ∈ univ.filter (fun v ↦ u < v), h u v := by
  have h1 : ∀ u v, h u v = (if u < v then h u v else 0) + (if v < u then h v u else 0) := by
    intro u v
    rcases lt_trichotomy u v with hlt | rfl | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hd]
    · simp [hgt, not_lt_of_gt hgt, hs u v]
  calc ∑ u, ∑ v, h u v
      = ∑ u, ∑ v, ((if u < v then h u v else 0) + (if v < u then h v u else 0)) :=
        Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ h1 u v
    _ = ∑ u, ∑ v, (if u < v then h u v else 0) + ∑ u, ∑ v, (if v < u then h v u else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ u, ∑ v, (if u < v then h u v else 0) + ∑ v, ∑ u, (if v < u then h v u else 0) := by
        rw [Finset.sum_comm (f := fun u v ↦ if v < u then h v u else 0)]
    _ = _ := by simp only [Finset.sum_filter]

/-- The `z`-derivative of an entry of `A_L(z)` is the corresponding entry of the periodised
intercell part. -/
theorem noGoD_derivative_AL (L : ℕ) [NeZero L] (u v : cubAK_Vtx L) :
    PowerSeries.derivative (cubAK_AL (PowerSeries ℤ) L PowerSeries.X u v) =
      PowerSeries.C (cubAK_pd_per L cubAK_A1 u v) := by
  rw [cubAK_pd_AL_X, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.map_apply,
    smul_eq_mul, map_add, PowerSeries.derivative_C, zero_add, Derivation.leibniz,
    PowerSeries.derivative_C, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_zero,
    zero_add, mul_one]

/-- **Stabilisation of the Pfaffian part**: `2 [z^{k+1}] z (Pf A_L)'/Pf A_L = L³ τ_k` for
`k + 1 < L` (every `L`, no parity condition). -/
theorem noGoD_pf_euler (L : ℕ) [NeZero L] (k : ℕ) (hk : k + 1 < L) :
    2 * PowerSeries.coeff (k + 1)
        (PowerSeries.X *
          PowerSeries.derivative (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) *
          Ring.inverse (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X))) =
      (L : ℤ) ^ 3 * noGoD_tau k := by
  rw [← noGoD_trace_period L k hk]
  have hA := cubAK_AL_isAlt (L := L) (PowerSeries ℤ) PowerSeries.X
  have hP : IsUnit (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) :=
    cubAJ_isUnit_Pf _ (cubAK_constantCoeff_Pf_AL L)
  have hd := cubAI_derivative_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X) (cubAK_GL L) hA
    (cubAK_GL_inv L).2.2
  have hsym := noGoD_sum_symm
    (fun u v ↦ PowerSeries.derivative (cubAK_AL (PowerSeries ℤ) L PowerSeries.X u v) *
      cubAK_GL L u v)
    (fun u v ↦ by
      rw [hA.1 u v, map_neg, noGoD_GL_skew L u v, neg_mul_neg])
    (fun u ↦ by rw [hA.2 u, map_zero, zero_mul])
  have hX : PowerSeries.X *
      PowerSeries.derivative (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) *
        Ring.inverse (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X)) =
      -(PowerSeries.X * ∑ u, ∑ v ∈ univ.filter (fun v ↦ u < v),
        PowerSeries.derivative (cubAK_AL (PowerSeries ℤ) L PowerSeries.X u v) *
          cubAK_GL L u v) := by
    rw [hd]
    calc _ = -(PowerSeries.X * ∑ u, ∑ v ∈ univ.filter (fun v ↦ u < v),
            PowerSeries.derivative (cubAK_AL (PowerSeries ℤ) L PowerSeries.X u v) *
              cubAK_GL L u v) *
          (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X) *
            Ring.inverse (cubAI_Pf (cubAK_AL (PowerSeries ℤ) L PowerSeries.X))) := by ring
      _ = _ := by rw [Ring.mul_inverse_cancel _ hP, mul_one]
  rw [hX, map_neg, PowerSeries.coeff_succ_X_mul, two_mul, ← neg_add, ← map_add, ← hsym,
    Matrix.trace]
  simp only [map_sum, noGoD_derivative_AL, PowerSeries.coeff_C_mul, Matrix.diag_apply,
    Matrix.mul_apply, Matrix.map_apply]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [noGoD_GL_skew L u v, map_neg, mul_neg]

end Ising3D
