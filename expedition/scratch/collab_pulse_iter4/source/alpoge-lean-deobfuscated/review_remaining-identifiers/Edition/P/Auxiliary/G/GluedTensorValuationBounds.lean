/- Reading edition
Given GluingValuationBound ε m q, nonempty Q, m, h > 0, ε ≥ 0, and log 2 ≤ ε log |Q|,
bounds boundaryTensorWithDiagonal by a comparison tensor via valuation rescaling.
-/

module

public import P.Auxiliary.G.GridTensorsInFlatPlanes

@[expose] public section

open Finset Filter Topology

namespace AuxiliaryTheory

open TensorWordExpansion

namespace ThreeStepRestriction

def GluingValuationBound (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (CellSide → Q) → ℚ) (τ : CellMultiplicities (2 * m * h) k)
    (μ : GridCell (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : TensorValuation (ExtendedGridPoint m)) (σ : ℝ), BoundedOffDiagonals F.d →
    (∀ α, F.val (mkLabeled (L 0) (target α)) ≤ σ) →
    F.val (mkLabeled (multiplicityContraction L τ) fun e => boundaryTarget (coarsenBoundary e)) + h * k * q * Real.log (Fintype.card Q) * diagonalCost F.d ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev SubMultiplicity (g k : ℕ) := {p : CellMultiplicities g k × (GridCell g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def totalMultiplicity {g k : ℕ} (p : SubMultiplicity g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem card_sites (g : ℕ) : Fintype.card (GridCell g) = g ^ 2 := by simp

theorem totalMultiplicity_le {g k : ℕ} (p : SubMultiplicity g k) : totalMultiplicity p ≤ k * g ^ 2 := by
  have : totalMultiplicity p ≤ ∑ _s : GridCell g, k := sum_le_sum fun s _ => Nat.lt_succ_iff.1 (p.1.2 s).2
  rwa [sum_const, card_univ, card_sites, smul_eq_mul, mul_comm] at this

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def boundaryTensorWithDiagonal (q : ℕ) (B : (BoundaryIndex (2 * m * h) → Fin k → Q) → ℚ) :
    (ExtendedGridPoint m → (BoundaryIndex (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  tensor2 (push (fun e => boundaryTarget (coarsenBoundary e)) B) (diagonal2 m (Fin (h * k * q) → Q))

noncomputable def gluingError (ε : ℝ) (q : ℕ) (p : SubMultiplicity (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - totalMultiplicity p) * 4 / (2 * m * h : ℕ) + (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem gluingError_nonneg (hε : 0 ≤ ε) (p : SubMultiplicity (2 * m * h) k) : 0 ≤ gluingError ε q p := by
  have : (0 : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 - totalMultiplicity p := sub_nonneg.2 (by exact_mod_cast totalMultiplicity_le p)
  unfold gluingError
  positivity

theorem boundaryTensorWithDiagonal_val_le [Nonempty Q] (F : TensorValuation (ExtendedGridPoint m)) (B : (BoundaryIndex (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (mkLabeled (boundaryTensorWithDiagonal q B) id) ≤
      F.val (mkLabeled B fun e => boundaryTarget (coarsenBoundary e)) + h * k * q * Real.log (Fintype.card Q) * diagonalCost F.d := by
  refine (F.val_prod_le_add _ _ _).trans (add_le_add (le_of_eq (F.push' _ _ _)) (le_of_eq ?_))
  rw [val_diagonal]
  simp [mul_comm]

theorem sum_log_choose_le {g : ℕ} (μ : GridCell g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  have : ∑ s, Real.log (k.choose (μ s)) ≤ ∑ _s : GridCell g, k * Real.log 2 := sum_le_sum fun s _ => by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s)) (by exact_mod_cast Nat.choose_le_two_pow ..)
  rwa [sum_const, card_univ, card_sites, nsmul_eq_mul, Nat.cast_pow] at this

theorem glued_val_le_of_uniform_bound [Nonempty Q] (hb : GluingValuationBound ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (CellSide → Q) → ℚ) (p : SubMultiplicity (2 * m * h) k)
    (F : TensorValuation (ExtendedGridPoint m)) (σ : ℝ) (hF : BoundedOffDiagonals F.d) (hσ : ∀ α, F.val (mkLabeled (L 0) (target α)) ≤ σ) :
    F.val (mkLabeled (boundaryTensorWithDiagonal q (multiplicityContraction L p.1.1)) id) ≤
      totalMultiplicity p / (2 * m * h : ℕ) * σ + gluingError ε q p * Real.log (Fintype.card Q) := by
  refine (boundaryTensorWithDiagonal_val_le F _).trans ((hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ).trans ?_)
  have hLogChooseSum := sum_log_choose_le (fun s => (p.1.2 s : ℕ)) fun s => Nat.lt_succ_iff.1 (p.1.2 s).2
  rw [← Nat.cast_sum, ← totalMultiplicity, gluingError]
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := by positivity
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  generalize Real.log (Fintype.card Q) = u at *
  generalize ∑ s, Real.log (k.choose (p.1.2 s)) = names at *
  have h1 : names / g ≤ ε * k * g * u := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ g ^ 2 * k)
    nlinarith
  have h2 : (totalMultiplicity p * σ + (k * g ^ 2 - totalMultiplicity p) * (4 * u) + 4 * names) / g =
      totalMultiplicity p / g * σ + (k * g ^ 2 - totalMultiplicity p) * 4 / g * u + 4 * (names / g) := by ring
  rw [h2]
  nlinarith

theorem glued_val_le_of_comparison [Nonempty Q] (hb : GluingValuationBound ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (CellSide → Q) → ℚ) {D : (CellSide → Q) → ℚ}
    (hD : ∀ (F : TensorValuation (ExtendedGridPoint m)) y, F.val (mkLabeled (L 0) y) ≤ F.val (mkLabeled D y)) (p : SubMultiplicity (2 * m * h) k)
    (F : TensorValuation (ExtendedGridPoint m)) :
    F.val (mkLabeled (boundaryTensorWithDiagonal q (multiplicityContraction L p.1.1)) id) ≤ totalMultiplicity p / (2 * m * h : ℕ) * F.val (mkLabeled (gridSum m D) id) +
      gluingError ε q p * F.val (mkLabeled (weightedEdgeTensor (offDiagonalPairs m) pairDist (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs, hd, hgauge⟩ := F.exists_max_edge_slope_and_val_lower_bound (pairDist_pos hm)
  have hu0 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  have hc := gluingError_nonneg (q := q) hε p
  have hScaledGaugeLe := mul_le_mul_of_nonneg_left (hgauge _ hu0) hc
  have key : ∀ s', s < s' → F.val (mkLabeled (boundaryTensorWithDiagonal q (multiplicityContraction L p.1.1)) id) ≤
      totalMultiplicity p / (2 * m * h : ℕ) * F.val (mkLabeled (gridSum m D) id) + gluingError ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs.trans_lt hs'
    have hF := scaled_bounded_of_pair_le F h0 fun e he =>
      (hd e he).trans (mul_le_mul_of_nonneg_right hs'.le (pairDist_pos hm e he).le)
    have := glued_val_le_of_uniform_bound hb hm hh hu L p _ _ hF fun α => (hD _ _).trans (val_le_gridSum _ D α)
    rw [TensorValuation.scale_val, TensorValuation.scale_val, inv_mul_le_iff₀ h0] at this
    refine this.trans_eq ?_
    field_simp
  have hlim : Tendsto (fun s' => totalMultiplicity p / (2 * m * h : ℕ) * F.val (mkLabeled (gridSum m D) id) +
      gluingError ε q p * Real.log (Fintype.card Q) * s') (𝓝[>] s) (𝓝 (totalMultiplicity p / (2 * m * h : ℕ) *
        F.val (mkLabeled (gridSum m D) id) + gluingError ε q p * Real.log (Fintype.card Q) * s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)).trans ?_
  linarith

end ThreeStepRestriction

end AuxiliaryTheory
