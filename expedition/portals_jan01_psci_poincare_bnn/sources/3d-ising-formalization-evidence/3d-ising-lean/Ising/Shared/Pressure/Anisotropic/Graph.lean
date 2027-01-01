import Ising.Shared.Pressure.Anisotropic.Finite

/-!
# The boundary series of a finite graph with arbitrary nonnegative couplings (stages A1–A5)

For a finite graph on the vertex type `V` with edge set `E : Finset (Sym2 V)` and couplings
`J e ≥ 0`, the cut polynomial `P_G(z) = Σ_{S ⊆ V} z^{|S|} exp(-2 Σ_{e ∈ ∂S} J_e)` is a Lee–Yang
polynomial of size `|V|` (`anisoBS_graphPoly_isLeeYangPoly`):

* **A1** `anisoBS_graphPoly_aeval_ne_zero`: no zero in the open unit disc (Asano contraction
  with the per-edge weight `e^{-2 J_e} ∈ (0, 1]`);
* **A2** `anisoBS_graph_exists_roots`: `P_G = Π_{i < |V|} (1 - c_i z)` with `|c_i| = 1`;
* **A3** `anisoBS_graph_abs_logCoeff_le`: `|[zⁿ] log P_G| ≤ |V| / n`;
* **A4** `anisoBS_graph_boundary_error`: the boundary series with error `(H_N + log 2) / N`;
* **A5** `anisoBS_graph_taper_error`: the centered linear taper.
-/

open Filter Topology
open scoped Polynomial PowerSeries

namespace Ising3D

noncomputable section

open Classical

/-- The edge `{a, b}` is cut by `S` exactly when one of `a`, `b` lies in `S` and the other does
not. -/
theorem anisoBS_isCut_mk {V : Type*} [DecidableEq V] (S : Finset V) (a b : V) :
    anisoBS_isCut S s(a, b) ↔ ¬(a ∈ S ↔ b ∈ S) := by
  simp only [anisoBS_isCut, Sym2.mem_iff]
  constructor
  · rintro ⟨⟨x, hx | hx, hxS⟩, ⟨y, hy | hy, hyS⟩⟩ <;> subst hx <;> subst hy <;> tauto
  · intro h
    by_cases ha : a ∈ S
    · have hb : b ∉ S := fun hb ↦ h ⟨fun _ ↦ hb, fun _ ↦ ha⟩
      exact ⟨⟨a, Or.inl rfl, ha⟩, ⟨b, Or.inr rfl, hb⟩⟩
    · have hb : b ∈ S := by
        by_contra hb
        exact h ⟨fun h' ↦ absurd h' ha, fun h' ↦ absurd h' hb⟩
      exact ⟨⟨b, Or.inr rfl, hb⟩, ⟨a, Or.inl rfl, ha⟩⟩

/-- The cut condition in terms of a chosen pair of end points of the edge. -/
theorem anisoBS_isCut_iff_out {V : Type*} [DecidableEq V] (S : Finset V) (e : Sym2 V) :
    anisoBS_isCut S e ↔ ¬((Quot.out e).1 ∈ S ↔ (Quot.out e).2 ∈ S) := by
  rw [← anisoBS_isCut_mk, Sym2.mk_fst_out_snd_out]

/-- The empty set cuts no edge. -/
theorem anisoBS_not_isCut_empty {V : Type*} (e : Sym2 V) :
    ¬anisoBS_isCut (∅ : Finset V) e := by
  rintro ⟨⟨x, -, hx⟩, -⟩
  exact absurd hx (Finset.notMem_empty x)

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A set and its complement cut the same edges. -/
theorem anisoBS_isCut_compl (S : Finset V) (e : Sym2 V) :
    anisoBS_isCut (Finset.univ \ S) e ↔ anisoBS_isCut S e := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [anisoBS_isCut_mk, anisoBS_isCut_mk]
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto

/-- The cut polynomial of a finite graph with nonnegative couplings is a Lee–Yang polynomial of
size `|V|`. -/
theorem anisoBS_graphPoly_isLeeYangPoly (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) :
    anisoBS_IsLeeYangPoly (anisoBS_graphPoly E J) (Fintype.card V) := by
  rw [anisoBS_graphPoly_eq_setPoly, ← Finset.card_univ]
  refine anisoBS_setPoly_isLeeYangPoly _ _ ?_ (fun S _ ↦ (Real.exp_pos _).le) (fun S _ ↦ ?_)
    fun z hz ↦ ?_
  · have h : E.filter (anisoBS_isCut (∅ : Finset V)) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun e _ ↦ anisoBS_not_isCut_empty e
    simp only [h, Finset.sum_empty, mul_zero, Real.exp_zero]
  · have h : E.filter (anisoBS_isCut (Finset.univ \ S)) = E.filter (anisoBS_isCut S) :=
      Finset.filter_congr fun e _ ↦ anisoBS_isCut_compl S e
    simp only [h]
  · refine anisoBS_setPoly_aeval_ne_zero Finset.univ E (fun e ↦ (Quot.out e).1)
      (fun e ↦ (Quot.out e).2) (fun e ↦ Real.exp (-2 * J e))
      (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩) (fun e he ↦ ?_) _ (fun S _ ↦ ?_) z hz
    · rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      linarith [hJ e he]
    · rw [← Real.exp_sum, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr (Finset.filter_congr fun e _ ↦ anisoBS_isCut_iff_out S e)
        fun _ _ ↦ rfl

/-- **Stage A1 (Lee–Yang circle theorem, general finite graph).** For nonnegative couplings the
cut polynomial has no zero in the open unit disc. (Asano contraction; the library proves this
for subsets of `ℤ³` with one coupling, `gasMv_ne_zero`.) -/
theorem anisoBS_graphPoly_aeval_ne_zero (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (z : ℂ) (hz : ‖z‖ < 1) :
    Polynomial.aeval z (anisoBS_graphPoly E J) ≠ 0 :=
  (anisoBS_graphPoly_isLeeYangPoly E J hJ).2.2.2.2 z hz

/-- **Stage A2 (factorisation on the circle).** `P_G = Π_{i < |V|} (1 - c_i z)` over `ℂ` with
all `|c_i| = 1` (Lee–Yang plus the spin-flip symmetry `S ↦ Sᶜ`). -/
theorem anisoBS_graph_exists_roots (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) :
    ∃ c : Fin (Fintype.card V) → ℂ, (∀ i, ‖c i‖ = 1) ∧
      (anisoBS_graphPoly E J).map (algebraMap ℝ ℂ) =
        ∏ i, (1 - Polynomial.C (c i) * Polynomial.X) :=
  anisoBS_poly_exists_roots (anisoBS_graphPoly_isLeeYangPoly E J hJ)

/-- **Stage A3 (coefficient bound).** `|[zⁿ] log P_G| ≤ |V| / n` for `n ≥ 1`. -/
theorem anisoBS_graph_abs_logCoeff_le (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (n : ℕ) (hn : 1 ≤ n) :
    |anisoBS_graphLogCoeff E J n| ≤ (Fintype.card V : ℝ) / n :=
  anisoBS_poly_abs_logCoeff_le (anisoBS_graphPoly_isLeeYangPoly E J hJ) n hn

/-- **Stage A4 (BS (1), finite graph).** For a nonempty finite graph with arbitrary finite
nonnegative couplings and every `N ≥ 1`,
`| v⁻¹ log P_G(1) - Σ_{n=1}^{N} v⁻¹ [zⁿ] log P_G | ≤ (H_N + log 2)/N`, `v = |V|`. -/
theorem anisoBS_graph_boundary_error [Nonempty V] (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (N : ℕ) (hN : 1 ≤ N) :
    |Real.log ((anisoBS_graphPoly E J).eval 1) / (Fintype.card V : ℝ) -
        ∑ n ∈ Finset.Icc 1 N, anisoBS_graphLogCoeff E J n / (Fintype.card V : ℝ)| ≤
      ((∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / n) + Real.log 2) / N :=
  anisoBS_poly_boundary_error (anisoBS_graphPoly_isLeeYangPoly E J hJ) Fintype.card_pos N hN

/-- **Stage A5 (BS centered taper, finite graph).** With `m = N + 1`,
`| v⁻¹ log P_G(1) - (Σ_{n=1}^{N} (1 - n/m) v⁻¹ [zⁿ] log P_G + 1/(2m)) | ≤ 2/m + 2/(m + 1/2)`. -/
theorem anisoBS_graph_taper_error [Nonempty V] (E : Finset (Sym2 V)) (J : Sym2 V → ℝ)
    (hJ : ∀ e ∈ E, 0 ≤ J e) (N : ℕ) (hN : 1 ≤ N) :
    |Real.log ((anisoBS_graphPoly E J).eval 1) / (Fintype.card V : ℝ) -
        (∑ n ∈ Finset.Icc 1 N, (1 - (n : ℝ) / (N + 1)) *
            (anisoBS_graphLogCoeff E J n / (Fintype.card V : ℝ)) + 1 / (2 * (N + 1)))| ≤
      2 / (N + 1) + 2 / (N + 3 / 2) :=
  anisoBS_poly_taper_error (anisoBS_graphPoly_isLeeYangPoly E J hJ) Fintype.card_pos N hN

end Graph

end

end Ising3D
