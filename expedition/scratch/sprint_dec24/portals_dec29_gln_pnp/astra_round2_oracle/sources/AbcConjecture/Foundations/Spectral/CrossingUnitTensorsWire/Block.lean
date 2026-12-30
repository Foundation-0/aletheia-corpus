module

public import AbcConjecture.Foundations.Spectral.CrossingUnitTensorsWire.Defs

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open SpectralArray

namespace IsEdgeNumberingWire

def BlockBound (ε : ℝ) (m q : ℕ) : Prop := ∀ (h k : ℕ), 0 < h →
  ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (L : Fin 3 → (Leg → Q) → ℚ) (τ : Counts (2 * m * h) k)
    (μ : Site (2 * m * h) → ℕ), (∀ s, μ s ≤ τ s 0) → ∀ (F : PFun (Grid m)) (σ : ℝ), OffDiag F.d →
    (∀ α, F.val (at' (L 0) (target α)) ≤ σ) →
    F.val (at' (block L τ) fun e => home (coarse e)) + h * k * q * Real.log (Fintype.card Q) * diagSum F.d ≤
      ((∑ s, (μ s : ℝ)) * σ + (k * (2 * m * h : ℕ) ^ 2 - ∑ s, (μ s : ℝ)) * (4 * Real.log (Fintype.card Q)) +
        4 * ∑ s, Real.log (k.choose (μ s))) / (2 * m * h : ℕ) +
      (ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2)) * Real.log (Fintype.card Q)

abbrev Marked (g k : ℕ) := {p : Counts g k × (Site g → Fin (k + 1)) // ∀ s, (p.2 s : ℕ) ≤ p.1 s 0}

def marks {g k : ℕ} (p : Marked g k) : ℕ := ∑ s, (p.1.2 s : ℕ)

theorem card_site (g : ℕ) : Fintype.card (Site g) = g ^ 2 := by simp

theorem marks_le {g k : ℕ} (p : Marked g k) : marks p ≤ k * g ^ 2 := by
  have : marks p ≤ ∑ _s : Site g, k := sum_le_sum fun s _ => Nat.lt_succ_iff.1 (p.1.2 s).2
  rwa [sum_const, card_univ, card_site, smul_eq_mul, mul_comm] at this

variable {Q : Type} [Fintype Q] [DecidableEq Q] {m h k q : ℕ} {ε : ℝ}

def gridRoundedTensor (q : ℕ) (B : (End (2 * m * h) → Fin k → Q) → ℚ) :
    (Grid m → (End (2 * m * h) → Fin k → Q) × (Bool → Fin (h * k * q) → Q)) → ℚ :=
  kr (push (fun e => home (coarse e)) B) (diag m (Fin (h * k * q) → Q))

noncomputable def blockGaugeCopiesCost (ε : ℝ) (q : ℕ) (p : Marked (2 * m * h) k) : ℝ :=
  (k * (2 * m * h : ℕ) ^ 2 - marks p) * 4 / (2 * m * h : ℕ) + (5 * ε * k * (2 * m * h : ℕ) + h * k * q * (8 * √2))

theorem blockGaugeCopiesCost_nonneg (hε : 0 ≤ ε) (p : Marked (2 * m * h) k) : 0 ≤ blockGaugeCopiesCost ε q p := by
  have : (0 : ℝ) ≤ k * (2 * m * h : ℕ) ^ 2 - marks p := sub_nonneg.2 (by exact_mod_cast marks_le p)
  unfold blockGaugeCopiesCost
  positivity

theorem val_gridRoundedTensor_le [Nonempty Q] (F : PFun (Grid m)) (B : (End (2 * m * h) → Fin k → Q) → ℚ) :
    F.val (at' (gridRoundedTensor q B) id) ≤
      F.val (at' B fun e => home (coarse e)) + h * k * q * Real.log (Fintype.card Q) * diagSum F.d := by
  refine (F.mul_le _ _ _).trans (add_le_add (le_of_eq (F.push' _ _ _)) (le_of_eq ?_))
  rw [val_diag]
  simp [mul_comm]

theorem sum_log_choose_le {g : ℕ} (μ : Site g → ℕ) (hμ : ∀ s, μ s ≤ k) :
    ∑ s, Real.log (k.choose (μ s)) ≤ g ^ 2 * (k * Real.log 2) := by
  have : ∑ s, Real.log (k.choose (μ s)) ≤ ∑ _s : Site g, k * Real.log 2 := sum_le_sum fun s _ => by
    rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.choose_pos (hμ s)) (by exact_mod_cast Nat.choose_le_two_pow ..)
  rwa [sum_const, card_univ, card_site, nsmul_eq_mul, Nat.cast_pow] at this

theorem val_block_offDiag [Nonempty Q] (hb : BlockBound ε m q) (hm : 0 < m) (hh : 0 < h)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (Leg → Q) → ℚ) (p : Marked (2 * m * h) k)
    (F : PFun (Grid m)) (σ : ℝ) (hF : OffDiag F.d) (hσ : ∀ α, F.val (at' (L 0) (target α)) ≤ σ) :
    F.val (at' (gridRoundedTensor q (block L p.1.1)) id) ≤
      marks p / (2 * m * h : ℕ) * σ + blockGaugeCopiesCost ε q p * Real.log (Fintype.card Q) := by
  refine (val_gridRoundedTensor_le F _).trans ((hb h k hh Q L p.1.1 (fun s => p.1.2 s) p.2 F σ hF hσ).trans ?_)
  have hname := sum_log_choose_le (fun s => (p.1.2 s : ℕ)) fun s => Nat.lt_succ_iff.1 (p.1.2 s).2
  rw [← Nat.cast_sum, ← marks, blockGaugeCopiesCost]
  have hg : (0 : ℝ) < (2 * m * h : ℕ) := by positivity
  generalize ((2 * m * h : ℕ) : ℝ) = g at *
  generalize Real.log (Fintype.card Q) = u at *
  generalize ∑ s, Real.log (k.choose (p.1.2 s)) = names at *
  have h1 : names / g ≤ ε * k * g * u := by
    rw [div_le_iff₀ hg]
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ g ^ 2 * k)
    nlinarith
  have h2 : (marks p * σ + (k * g ^ 2 - marks p) * (4 * u) + 4 * names) / g =
      marks p / g * σ + (k * g ^ 2 - marks p) * 4 / g * u + 4 * (names / g) := by ring
  rw [h2]
  nlinarith

theorem val_block_le [Nonempty Q] (hb : BlockBound ε m q) (hm : 0 < m) (hh : 0 < h) (hε : 0 ≤ ε)
    (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q)) (L : Fin 3 → (Leg → Q) → ℚ) {D : (Leg → Q) → ℚ}
    (hD : ∀ (F : PFun (Grid m)) y, F.val (at' (L 0) y) ≤ F.val (at' D y)) (p : Marked (2 * m * h) k)
    (F : PFun (Grid m)) :
    F.val (at' (gridRoundedTensor q (block L p.1.1)) id) ≤ marks p / (2 * m * h : ℕ) * F.val (at' (cells m D) id) +
      blockGaugeCopiesCost ε q p * F.val (at' (gauge (offPairs m) pairLen (Real.log (Fintype.card Q))) id) := by
  obtain ⟨s, hs, hd, hgauge⟩ := F.exists_scale (pairLen_pos hm)
  have hu0 : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  have hc := blockGaugeCopiesCost_nonneg (q := q) hε p
  have hpay := mul_le_mul_of_nonneg_left (hgauge _ hu0) hc
  have key : ∀ s', s < s' → F.val (at' (gridRoundedTensor q (block L p.1.1)) id) ≤
      marks p / (2 * m * h : ℕ) * F.val (at' (cells m D) id) + blockGaugeCopiesCost ε q p * Real.log (Fintype.card Q) * s' := by
    intro s' hs'
    have h0 : 0 < s' := hs.trans_lt hs'
    have hF := offDiag_scale F h0 fun e he =>
      (hd e he).trans (mul_le_mul_of_nonneg_right hs'.le (pairLen_pos hm e he).le)
    have := val_block_offDiag hb hm hh hu L p _ _ hF fun α => (hD _ _).trans (le_val_cells _ D α)
    rw [PFun.scale_val, PFun.scale_val, inv_mul_le_iff₀ h0] at this
    refine this.trans_eq ?_
    field_simp
  have hlim : Tendsto (fun s' => marks p / (2 * m * h : ℕ) * F.val (at' (cells m D) id) +
      blockGaugeCopiesCost ε q p * Real.log (Fintype.card Q) * s') (𝓝[>] s) (𝓝 (marks p / (2 * m * h : ℕ) *
        F.val (at' (cells m D) id) + blockGaugeCopiesCost ε q p * Real.log (Fintype.card Q) * s)) :=
    (Continuous.tendsto (by fun_prop) s).mono_left nhdsWithin_le_nhds
  refine (ge_of_tendsto hlim (eventually_nhdsWithin_of_forall key)).trans ?_
  linarith

end IsEdgeNumberingWire

end AbcFoundations
