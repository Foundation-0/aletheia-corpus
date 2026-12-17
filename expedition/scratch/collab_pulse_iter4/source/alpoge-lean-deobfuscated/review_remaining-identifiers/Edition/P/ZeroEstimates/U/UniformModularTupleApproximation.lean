/- Reading edition
Approximates coordinate-reduced integer tuple families away from a distinguished index by
uniform modular tuples with explicit mismatch probability bounds in terms of the basis
degree and system parameters.
-/

module
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences
public import P.ZeroEstimates.J.JointModularApproximationTransfer

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace ZeroEstimates.Field
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace ChainGluingData
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : ChainGluingData b c)

theorem exists_large_coord_reduction {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : SampleDomain → (Fin (G.n + 1) → ResidueVector D m), Uniform2 E ∧
      prob (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ coordReduce b m (G.digitPrefix k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.b0_pos
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := exists_nondegenerate_indep (Fin (G.n + 1) → ResidueVector D m) (FiniteProbability.loc_const ())
    refine ⟨E, hE, ?_⟩
    rw [FiniteProbability.prob_eq_zero_of_impossible fun ω ⟨j, _, hNonzero⟩ => hNonzero (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  by_cases hmLe4 : m ≤ G.B₀
  · obtain ⟨F, hF, hErrorBound17⟩ := StageConstruction.exists_residue_approx_family G G.Z (StageConstruction.nondegenerate_coords_base G) m hmLe4 hmLe4
    have affine_height_le_projection_add_const : ∀ j < k, G.digitPrefix k j = StageConstruction.initialNodeLabel G G.Z j := fun j hj => by
      unfold digitPrefix StageConstruction.initialNodeLabel
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.digitPrefix k G.n = StageConstruction.initialNodeLabel G G.Z G.n := fun hUpper13 => by
      unfold digitPrefix StageConstruction.initialNodeLabel
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
      funext ω
      simp [largeRecursionAtLevel, largeRec]
    have hchain : ∀ j, k < j → j < G.n →
        prob (fun ω => G.digitPrefix k j ω ≠ StageConstruction.initialNodeLabel G G.Z j ω +
          (fun _ => ((G.s : ℕ) : 𝓞 L)) j * G.digitPrefix k (j + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
      intro j hkj hjn
      have e1 : G.digitPrefix k j = G.largeRecursionAtLevel j := by unfold digitPrefix; rw [ite_eq_right (by omega)]
      have e2 : G.digitPrefix k (j + 1) = G.largeRecursionAtLevel (j + 1) := by unfold digitPrefix; rw [ite_eq_right (by omega)]
      have hExpEqPow2 : StageConstruction.initialNodeLabel G G.Z j = fun ω => lift2 b (G.X j ω) := by
        unfold StageConstruction.initialNodeLabel; rw [ite_eq_left hjn]
      rw [e1, e2, hExpEqPow2]
      exact G.digit_recurrence_prob_le hjn
    obtain ⟨E, hE, hESpec10⟩ := ChainApproximation2.exists_approx_of_chain_recurrence b G.n k (fun _ => ((G.s : ℕ) : 𝓞 L)) hk
      (StageConstruction.initialNodeLabel G G.Z) (G.digitPrefix k) hF _ hErrorBound17 (by positivity) affine_height_le_projection_add_const htop hchain
    refine ⟨E, hE, le_trans hESpec10 ?_⟩
    rw [StageConstruction.sum_ite_lt_last]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hy : (0 : ℝ) ≤ Fintype.card D / (G.u : ℝ) := by positivity
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx, mul_nonneg hn hy]
  · obtain ⟨E, hE, -⟩ := exists_nondegenerate_indep (Fin (G.n + 1) → ResidueVector D m) (FiniteProbability.loc_const ())
    refine ⟨E, hE, le_trans (FiniteProbability.prob_le_one2 _) ?_⟩
    have h1 : (1 : ℝ) ≤ m / G.B₀ := by
      rw [le_div_iff₀ hB, one_mul]
      exact_mod_cast (not_le.mp hmLe4).le
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u := by
      have : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
      rw [mul_div_assoc]
      nlinarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

theorem exists_small_coord_reduction {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : SampleDomain → (Fin (G.n + 1) → ResidueVector D m), Uniform2 E ∧
      prob (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ coordReduce b m (G.smallWithTop c₀ k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.topModulus + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.b0_pos
  have hQ : (0 : ℝ) < G.topModulus := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.topModulus)
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := exists_nondegenerate_indep (Fin (G.n + 1) → ResidueVector D m) (FiniteProbability.loc_const ())
    refine ⟨E, hE, ?_⟩
    rw [FiniteProbability.prob_eq_zero_of_impossible fun ω ⟨j, _, hNonzero⟩ => hNonzero (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) ≤ G.n := by positivity
  by_cases hm : m ≤ G.B₀ ∧ m ≤ G.topModulus
  · obtain ⟨F, hF, hErrorBound17⟩ :=
      StageConstruction.exists_residue_approx_family G G.R (StageConstruction.nondegenerate_coords_remainder G) m hm.1 hm.2
    have affine_height_le_projection_add_const : ∀ j < k, G.smallWithTop c₀ k j = StageConstruction.initialNodeLabel G G.R j := fun j hj => by
      unfold smallWithTop StageConstruction.initialNodeLabel
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.smallWithTop c₀ k G.n = StageConstruction.initialNodeLabel G G.R G.n := fun hUpper13 => by
      unfold smallWithTop StageConstruction.initialNodeLabel
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (lt_irrefl _)]
    have hchain : ∀ j, k < j → j < G.n →
        prob (fun ω => G.smallWithTop c₀ k j ω ≠ StageConstruction.initialNodeLabel G G.R j ω +
          (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.smallWithTop c₀ k (j + 1) ω) ≤
            1 / (G.u : ℝ) := by
      intro j hkj hjn
      have e1 : G.smallWithTop c₀ k j = G.small (G.scaledTop c₀) j := by
        unfold smallWithTop; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have hExpEqPow2 : ∀ ω, StageConstruction.initialNodeLabel G G.R j ω = lift2 b (G.X j ω) := fun ω => by
        unfold StageConstruction.initialNodeLabel; rw [ite_eq_left hjn]
      have e2 : ∀ ω, (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.smallWithTop c₀ k (j + 1) ω =
          G.π j * G.small (G.scaledTop c₀) (j + 1) ω := fun ω => by
        by_cases hj1 : j + 1 = G.n
        · have hs : G.small (G.scaledTop c₀) (j + 1) = G.scaledTop c₀ := by
            unfold small
            rw [show G.n - (j + 1) = 0 by omega]
            rfl
          have hh : G.smallWithTop c₀ k (j + 1) = fun ω => lift2 b (G.R ω) := by
            unfold smallWithTop; rw [ite_eq_right (by omega), ite_eq_left hj1]
          simp only [ite_eq_left hj1, hs, hh, scaledTop, mul_assoc]
        · have hh : G.smallWithTop c₀ k (j + 1) = G.small (G.scaledTop c₀) (j + 1) := by
            unfold smallWithTop; rw [ite_eq_right (by omega), ite_eq_right hj1]
          simp only [ite_eq_right hj1, hh, mul_one]
      refine le_trans (le_of_eq (FiniteProbability.prob_congr fun ω => ?_)) (G.small_recurrence_prob_le hc hjn)
      rw [e1, hExpEqPow2 ω, e2 ω]
    obtain ⟨E, hE, hESpec10⟩ := ChainApproximation2.exists_approx_of_chain_recurrence b G.n k
      (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) hk
      (StageConstruction.initialNodeLabel G G.R) (G.smallWithTop c₀ k) hF _ hErrorBound17 (by positivity) affine_height_le_projection_add_const htop hchain
    refine ⟨E, hE, le_trans hESpec10 ?_⟩
    rw [StageConstruction.sum_ite_lt_last]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hz : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.topModulus := by positivity
    have hy : (G.n : ℝ) * (1 / G.u) ≤ ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) :=
      mul_le_mul (by linarith) (div_le_div_of_nonneg_right hd hu0.le) (by positivity) (by positivity)
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.topModulus + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + 2 * (Fintype.card D * (m : ℝ) / G.topModulus) +
          ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx]
  · obtain ⟨E, hE, -⟩ := exists_nondegenerate_indep (Fin (G.n + 1) → ResidueVector D m) (FiniteProbability.loc_const ())
    refine ⟨E, hE, le_trans (FiniteProbability.prob_le_one2 _) ?_⟩
    have h0 : (0 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by positivity
    have hTwiceMQuotientNonneg : (0 : ℝ) ≤ 2 * m / G.topModulus := by positivity
    have hSuccNDivUNonneg : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.topModulus + ((G.n : ℝ) + 1) / G.u := by
      rcases not_and_or.mp hm with h | h
      · have h1 : (1 : ℝ) ≤ m / G.B₀ := by
          rw [le_div_iff₀ hB, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by
          rw [mul_div_assoc]
          nlinarith
        linarith
      · have h1 : (1 : ℝ) ≤ m / G.topModulus := by
          rw [le_div_iff₀ hQ, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * m / G.topModulus := by
          rw [mul_div_assoc]
          linarith
        linarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

end ChainGluingData
end ZeroEstimates.Field
