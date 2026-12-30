module

public import AbcConjecture.Foundations.Spectral.BlockValue
public import AbcConjecture.Foundations.Spectral.Gauge
public import AbcConjecture.Foundations.Spectral.PreorderDuality
public import AbcConjecture.Foundations.Spectral.CrossingUnitTensorsWire.Defs
import AbcConjecture.Foundations.Spectral.CrossingUnitTensorsWire.Relation
import AbcConjecture.Foundations.Spectral.CrossingUnitTensorsWire.LetterNorms

@[expose] public section

open Finset Filter Topology

namespace AbcFoundations

open SpectralArray IsEdgeNumberingWire

private theorem val_le_of_tLe {Λ : Type} [Fintype Λ] [DecidableEq Λ] [Nonempty Λ] {X Y₁ Y₂ : Λ → Type}
    [∀ v, Fintype (X v)] [∀ v, Fintype (Y₁ v)] [∀ v, Fintype (Y₂ v)] {S : (∀ v, X v) → ℚ} {T₁ : (∀ v, Y₁ v) → ℚ}
    {T₂ : (∀ v, Y₂ v) → ℚ} {F : PFun Λ} (hF : F.MonotoneModOne) (h₁ : Integral T₁ ∧ T₁ ≠ 0) (h₂ : Integral T₂ ∧ T₂ ≠ 0)
    {a β : ℕ} (h : TensorLeModOne ThresholdClass.any S (kr (pw a T₁) (pw β T₂))) :
    F.val (at' S id) ≤ a * F.val (at' T₁ id) + β * F.val (at' T₂ id) := by
  rw [← F.pow, ← F.pow]
  exact (PFun.Mod.le' hF ((h₁.1.pw _).kr (h₂.1.pw _)) (kronecker_ne_zero₂ (tensorPow_ne_zero h₁.2 _) (tensorPow_ne_zero h₂.2 _)) h id).trans
    (F.mul_le ..)

private theorem val_source_le {Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {m q ρ β : ℕ} {ε e b c : ℝ}
    {L : Fin 3 → (Leg → Q) → ℚ} (hL : Split L e b) (herr : 3 ^ (ρ + 2) * e ^ ρ * b ^ 2 ≤ 1 / 2)
    (hb : BlockBound ε m q) (hm : 0 < m) (hε : 0 ≤ ε) (hu : Real.log 2 ≤ ε * Real.log (Fintype.card Q))
    (hβ : rate ε m q (ρ + 2) + 1 ≤ β) (F : Flat) (hF : F.MonotoneModOne)
    (hc₁ : ∀ D : (Leg → Q) → ℚ, (F.comap gridPos).val (at' (cells m D) id) ≤ F.val (at' D unitEnd) + c)
    (hc₂ : ∀ u : ℝ, 0 ≤ u → (F.comap gridPos).val (at' (gauge (offPairs m) pairLen u) id) ≤ u + c) :
    (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) * Real.log (Fintype.card Q) ≤
      (2 * m + 1) * (F.val (at' (L 0) unitEnd) + c) + β * (Real.log (Fintype.card Q) + c) := by
  obtain ⟨D, hint, hD0, hD⟩ := exists_integral (L 0)
  have h₁ : Integral (cells m D) ∧ cells m D ≠ 0 := ⟨integral_cells hint, cells_ne_zero hm hD0⟩
  have h₂ := And.intro (integral_gauge (E := offPairs m) (len := pairLen) (ρ := Real.log (Fintype.card Q)))
    (gauge_ne_zero (len := pairLen) (ρ := Real.log (Fintype.card Q)) (offPairs_nonempty hm))
  have hle := source_tLe hL herr (fun h k hh => val_block_le hb hm hh hε hu L fun G y => (hD _ G y).ge) h₁ h₂ hε hm hβ
  have hval := val_le_of_tLe (F := F.comap gridPos) (PFun.Mod.comap hF gridPos) h₁ h₂ hle
  have hlow := le_val_source (A := Fin (ρ + 2) → Q) (B := Fin ((ρ + 2) * q) → Q) hm F
  have h1 := mul_le_mul_of_nonneg_left (hc₁ D) (2 * m + 1).cast_nonneg
  have h2 := mul_le_mul_of_nonneg_left (hc₂ _ (Real.log_natCast_nonneg (Fintype.card Q))) β.cast_nonneg
  rw [hD] at h1
  simp only [Fintype.card_pi, prod_const, card_univ, Fintype.card_fin, Nat.cast_pow, Real.log_pow] at hlow
  push_cast at *
  linarith

theorem crossing_wires_not_shortened (K ε : ℝ) (hε : 0 < ε) : ∃ q₀ : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q],
    q₀ ≤ Fintype.card Q → ∀ F : Flat, F.MonotoneModOne → ∀ (D : (Leg → Q) → ℚ) (Z : (Leg → Q) → ℤ),
      (∀ z, |(crossingWiresTensor Q z : ℝ) / 2 - D z - Z z| ≤ 1 / (Fintype.card Q : ℝ) ^ 6) →
      (∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ K) →
      (4 - ε) * Real.log (Fintype.card Q) ≤ F.val (at' D unitEnd) := by
  set ρ := 2 * (⌈K⌉₊ + 7) + 1 with hρ
  set ε' := ε / (10 * (ρ + 2 : ℕ)) with hε'
  have hε0 : 0 < ε' := by positivity
  obtain ⟨m, ⟨q, hb⟩, hm, hmε⟩ := ((block_value hε0).and ((eventually_gt_atTop 0).and
    (tendsto_natCast_atTop_atTop.eventually_ge_atTop (7 / ε)))).exists
  obtain ⟨c, hc⟩ := exists_const hm
  set β := ⌈rate ε' m q (ρ + 2) + 1⌉₊
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 ((eventually_ge_atTop (2 * 3 ^ (ρ + 2))).and
    ((hlog.eventually_ge_atTop (Real.log 2 / ε')).and (hlog.eventually_ge_atTop ((2 * m + 1 + β) * c))))
  refine ⟨q₀, fun Q _ _ hQ F hF D Z hE hD => ?_⟩
  obtain ⟨hcard, hname, hconst⟩ := hq₀ _ hQ
  have hQ2 : 2 ≤ Fintype.card Q := (Nat.le_mul_of_pos_right 2 (by positivity)).trans hcard
  have : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  have hD' : ∀ z, |(D z : ℝ)| ≤ (Fintype.card Q : ℝ) ^ ⌈K⌉₊ := fun z => (hD z).trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_two.trans hQ2) (Nat.le_ceil K)
  have key := val_source_le (split_letters hQ2 hE hD') (weight_le (by exact_mod_cast hcard)) hb hm hε0.le
    ((div_le_iff₀' hε0).1 hname) (Nat.le_ceil _) F hF ((hc F).1 Q) (hc F).2
  have hD2 : F.val (at' (letters D Z 0) unitEnd) = F.val (at' D unitEnd) := F.smul two_ne_zero D unitEnd
  have hrate : rate ε' m q (ρ + 2) = (8 * m + 8 * √2 * q) * (ρ + 2 : ℕ) - 8 * m + ε * m := by
    rw [rate, hε']
    field_simp
    ring
  have hβ : (β : ℝ) ≤ rate ε' m q (ρ + 2) + 2 :=
    (Nat.ceil_lt_add_one (add_nonneg (rate_nonneg hε0.le (by omega)) zero_le_one)).le.trans_eq (by ring)
  have hu : 0 ≤ Real.log (Fintype.card Q) := Real.log_natCast_nonneg _
  rw [hD2, ← hρ] at key
  generalize Real.log (Fintype.card Q) = u at *
  have h1 := mul_le_mul_of_nonneg_right hβ hu
  have h2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).1 hmε) hu
  rw [hrate] at h1
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * m + 1)
  linarith [mul_nonneg hε.le hu]

end AbcFoundations
