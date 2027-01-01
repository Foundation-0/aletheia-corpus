import Ising.PaperII.Results.Definitions.Identification
import Ising.PaperII.Arithmetic.Folding.Kummer
import Ising.PaperII.Moments.Heights.Main
import Ising.PaperII.Pressure.LeeYang.Zeros
import Ising.PaperII.Moments.Tori.Lattice

set_option autoImplicit false

/-!
# Paper II challenge: C1, C3, C4, C8, C10

The statements are copied verbatim from Part II of `IsingGaloisPressure/Challenge.lean`; a
script compares them (`evidence/paper2_2026_12_16/challenge_proofs/compare.py`). The proofs use the
library.
-/

open Polynomial Filter Topology Metric MeasureTheory
open scoped PowerSeries TensorProduct

namespace IsingGalois

/-- On the cube of side `L > 2m ≥ 2` the normalized Newton sum is the library's `q_m`. -/
theorem ch_aux_newtonSum_eq (m : ℕ) (hm : 1 ≤ m) (L : ℕ) [NeZero L] (hL : 2 * m < L) :
    newtonSum L m = (Ising3D.exAE_q m).map (Int.castRingHom ℚ) := by
  have h1 : logDerivCoeff (QV L) m = -(((L : ℤ[X])) ^ 3 * Ising3D.exAE_q m) := by
    rw [ch_QV_eq L (by omega)]
    exact Ising3D.p2B_H_torus L m hm (by omega)
  have hL0 : ((L : ℕ) : ℚ) ^ 3 ≠ 0 := pow_ne_zero 3 (Nat.cast_ne_zero.2 (NeZero.ne L))
  rw [newtonSum, h1, Polynomial.map_neg, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_natCast, smul_neg, neg_neg, ← Polynomial.C_eq_natCast, ← C_pow,
    ← smul_eq_C_mul, smul_smul, inv_mul_cancel₀ hL0, one_smul]

/-- `couplingOf y = -¼ log y ≥ 0` and `e^{-4 couplingOf y} = y` for `0 < y ≤ 1`. -/
theorem ch_aux_couplingOf (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    0 ≤ couplingOf y ∧ Ising3D.exAE_y (couplingOf y) = y := by
  refine ⟨?_, ?_⟩
  · have := Real.log_nonpos hy0.le hy1
    rw [couplingOf]
    linarith
  · rw [Ising3D.exAE_y, couplingOf, show -4 * (-(1 / 4) * Real.log y) = Real.log y by ring,
      Real.exp_log hy0]

/-- **C1 (Theorem `thm:kummer`, Kummer construction).** Over `k₀ = ℚ(ζ₇)(t, y)` and for every
finite set `Λ` of vertices: `L_G/E_G^*` is a Picard–Vessiot extension for the system
`δ_v Y = P_v Y` (eq:vertex-system); its differential Galois group is `(C₇)^V` and its degree is
`7^V`. For every finite graph `G` on `Λ` whose vertices have degree at most six (the periodic cube,
or a finite induced subgraph of `ℤ³` with plus boundary conditions), the normalized trace of the
product `Φ_G` is `Q_G(t, y)` (eq:trace), and so is the differential projector applied to `Φ_G`
(eq:vertex-projector). -/
theorem kummer_construction (Λ : Type) [Fintype Λ] [DecidableEq Λ] :
    IsPicardVessiot (KummerBaseField KummerBase Λ)
        (fun v : Λ ↦ intDer (eulerDer KummerBase v))
        (fun v : Λ ↦ vertexMatrix Λ (KummerBaseField KummerBase Λ) v) ∧
    Nonempty (Multiplicative (Λ → ZMod 7) ≃*
      diffGaloisGroup (KummerBaseField KummerBase Λ)
        (fun v : Λ ↦ intDer (eulerDer KummerBase v))) ∧
    Module.finrank (KummerBaseField KummerBase Λ) (KummerField KummerBase Λ) =
      7 ^ Fintype.card Λ ∧
    ∀ (G : SimpleGraph Λ) [DecidableRel G.Adj], (∀ v, G.degree v ≤ 6) →
      (((7 : KummerBaseField KummerBase Λ)⁻¹) ^ Fintype.card Λ *
          Algebra.trace (KummerBaseField KummerBase Λ) (KummerField KummerBase Λ)
            (incidenceProduct KummerBase G kT kY) =
        algebraMap KummerBase (KummerBaseField KummerBase Λ) (evalTY (Qpoly G))) ∧
      vertexProjector KummerBase G (incidenceProduct KummerBase G kT kY) =
        algebraMap KummerBase (KummerField KummerBase Λ) (evalTY (Qpoly G)) := by
  have hPV := Ising3D.p2A_k0_picardVessiot (Λ := Λ)
  refine ⟨⟨hPV.stable, hPV.fund, hPV.no_new_constants⟩, ⟨Ising3D.p2A_k0_dGalEquiv Λ⟩,
    Ising3D.p2A_k0_finrank Λ, ?_⟩
  · intro G _ hG
    obtain ⟨-, -, hT⟩ := Ising3D.p2S_kummer_graph G hG
    have hQ : evalTY (Qpoly G) = ∑ S : Finset Λ, Ising3D.p2A_t0 ^ S.card *
        Ising3D.p2A_y0 ^ (3 * S.card - (G.edgeFinset.filter fun e ↦ e.toFinset ⊆ S).card) := by
      simp only [evalTY, Qpoly, map_sum, map_mul, map_pow, edgesIn, coe_eval₂RingHom,
        eval₂_C, eval₂_X]
      exact Finset.sum_congr rfl fun S _ ↦ mul_comm _ _
    have hΦ : incidenceProduct KummerBase G kT kY = (∏ v : Λ, (1 +
        algebraMap Ising3D.p2A_k0 (Ising3D.p2A_L Ising3D.p2A_k0 Λ)
          (Ising3D.p2A_t0 * Ising3D.p2A_y0 ^ 3) *
        (Ising3D.p2A_z Ising3D.p2A_k0 v ^ G.degree v)⁻¹)) *
          ∏ e ∈ G.edgeFinset, Ising3D.p2A_edgeFactor Ising3D.p2A_k0 Ising3D.p2A_y0⁻¹ e := by
      simp only [incidenceProduct, zpow_neg, zpow_natCast]
      rfl
    obtain ⟨h1, h2⟩ := hT _ _ hΦ hQ
    refine ⟨?_, ?_⟩
    · rw [inv_pow]
      exact h1.symm
    · rw [← Ising3D.p2I_projector_list] at h2
      exact h2.symm

/-- **C3 (Lemma `lem:stabilize`, volume independence on the torus).** For each `m ≥ 1`,
`V⁻¹ H_m[Q_V](y)` is the same polynomial on all periodic cubes of side `L > 2m`. (The second
sentence of the lemma, that the value is determined by the ball of radius `m - 1`, is the method of
proof and is not stated.) -/
theorem volume_independence (m : ℕ) (hm : 1 ≤ m) (L L' : ℕ) [NeZero L] [NeZero L']
    (hL : 2 * m < L) (hL' : 2 * m < L') : newtonSum L m = newtonSum L' m := by
  rw [ch_aux_newtonSum_eq m hm L hL, ch_aux_newtonSum_eq m hm L' hL']

/-- **C4 (Proposition `prop:Gint`, integrality of the normalized Newton sums).** For every
`m ≥ 1`, `G_m(y) ∈ ℤ[y]` and `deg G_m ≤ 3m` (eq:Gint). -/
theorem newton_sums_integral (m : ℕ) (hm : 1 ≤ m) :
    ∃ P : ℤ[X], P.map (Int.castRingHom ℚ) = G m ∧ P.natDegree ≤ 3 * m :=
  ⟨Ising3D.exAE_q m, (ch_G_eq m hm).symm, Ising3D.exAH_q_natDegree_le m⟩

/-- **C8 (Theorem `thm:integrality`, divisibility and degree bound).** For every `n ≥ 1`,
`C_n(y) ∈ (1 - y)^n ℤ[y]` (eq:divisibility); consequently `B_n(y) = C_n(y)/(1 - y)^n ∈ ℤ[y]` and
`deg B_n ≤ 2n` (eq:degree). -/
theorem divisibility_and_degree (n : ℕ) (hn : 1 ≤ n) :
    ∃ P : ℤ[X], Cpoly n = (1 - X) ^ n * P.map (Int.castRingHom ℚ) ∧
      Bpoly n = P.map (Int.castRingHom ℚ) ∧ P.natDegree ≤ 2 * n := by
  obtain ⟨-, hC, hdeg⟩ := Ising3D.exAE_main_J36 n hn
  refine ⟨Ising3D.exAE_B n, ?_, ch_Bpoly_eq n hn, hdeg⟩
  rw [ch_Cpoly_eq n hn, hC, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_one, Polynomial.map_X]

/-- **C10 (Proposition `prop:roots`, Lee–Yang zeros on a finite torus).** For `0 < y ≤ 1` the
polynomial `Q_V(t, y)` has degree `V` in `t`, and its `V` zeros `r_j(y)`, counted with
multiplicity, satisfy `|r_j(y)| = 1` and `r_j(y) ≠ 1` (eq:leeyang). -/
theorem lee_yang_zeros (L : ℕ) [NeZero L] (hL : 3 ≤ L) (y : ℝ) (hy0 : 0 < y) (hy1 : y ≤ 1) :
    ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).natDegree = L ^ 3 ∧
    Multiset.card ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots = L ^ 3 ∧
    ∀ r ∈ ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots, ‖r‖ = 1 ∧ r ≠ 1 := by
  obtain ⟨hK, hy⟩ := ch_aux_couplingOf y hy0 hy1
  have hmap : (QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ)) =
      (Ising3D.exAH_QR L (couplingOf y)).map (algebraMap ℝ ℂ) := by
    rw [ch_QV_eq L hL, Ising3D.exAH_QR, Polynomial.map_map, hy]
    congr 1
    ext <;> simp
  have hroots : ((QV L).map (eval₂RingHom (Int.castRingHom ℂ) (y : ℂ))).roots =
      Ising3D.exAH_zeros L (couplingOf y) := by
    rw [hmap, Ising3D.exAH_zeros, Polynomial.aroots_def]
  obtain ⟨hcard, hnorm⟩ := Ising3D.p2E_prop_roots L (couplingOf y) hK
  refine ⟨?_, by rw [hroots, hcard], fun r hr ↦ hnorm r (hroots ▸ hr)⟩
  rw [ch_QV_eq L hL, (Ising3D.exAH_Q_monic L).natDegree_map, Ising3D.exAH_Q_natDegree]

end IsingGalois
