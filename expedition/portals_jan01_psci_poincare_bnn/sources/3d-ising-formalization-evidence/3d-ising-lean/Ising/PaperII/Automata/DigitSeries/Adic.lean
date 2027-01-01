import Ising.PaperII.Automata.DigitSeries.Recovery

/-!
# Stage AQ, part 4: the `2`-adic digit expansion of `H₃`

Proposition `mod:prop-adic-reconstruction` of `manuscript/cubic_ising_ams.tex`
(tex 3475-3513). With the zero-one lifts `B̃_j(z) = Σ_n β_j(n) zⁿ ∈ ℤ⟦z⟧` of the digit series:

* `H₃(z) = Σ_{j ≥ 0} 2^j B̃_j(z)` in `ℤ₂⟦z⟧` (`ℤ₂ = PadicInt 2`), as a convergent sum for the
  coefficientwise (product) topology of `ℤ₂⟦z⟧` (`PowerSeries.WithPiTopology`), i.e. for every
  `n` the `2`-adic series `Σ_j 2^j β_j(n)` converges to `h_n`;
* for every `p` the first `p` summands equal `H₃` coefficientwise modulo `2^p`;
* the partial digit sums are the residues `r_p(n+1)` of the state recursions, and the digits in
  positions `< π(n) = 6n + 6` determine `h_n` as an ordinary integer (Theorem `bulk:recovery`).

`H₃` with its integer coefficients is `cubAQ_H3Z` (`cubAQ_map_H3Z`: its image in `ℚ⟦z⟧` is the
formal energy `H₃` of stage AB).
-/

set_option autoImplicit false

namespace Ising3D

open PowerSeries Filter Topology
open scoped PowerSeries.WithPiTopology

/-- The digit sums are the residues of the state recursions:
`Σ_{j<p} 2^j β_j(n) = r_p(n+1) = ⟨h_n⟩_p`. -/
theorem cubAQ_sum_beta (p n : ℕ) :
    ∑ j ∈ Finset.range p, 2 ^ j * cubAQ_beta j n = cubAQ_r p (n + 1) := by
  rw [cubAQ_r_succ]
  exact cubAQ_sum_digitZ p _

/-- `Σ_{j<p} 2^j β_j(n) ≡ h_n (mod 2^p)` (proof of Proposition
`mod:prop-adic-reconstruction`, tex 3500-3504). -/
theorem cubAQ_sum_beta_modEq (p n : ℕ) :
    ((∑ j ∈ Finset.range p, 2 ^ j * cubAQ_beta j n : ℕ) : ℤ) ≡ cubAO_hint n [ZMOD 2 ^ p] := by
  rw [cubAQ_sum_beta, cubAQ_r_succ, cubAQ_rep_cast]
  exact Int.mod_modEq _ _

/-- An integer divisible by `2^p` has `2`-adic norm `≤ (1/2)^p`. -/
theorem cubAQ_norm_le_of_dvd {k : ℤ} {p : ℕ} (h : (2 : ℤ) ^ p ∣ k) :
    ‖(k : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ p := by
  have h2 : ((2 : ℕ) : ℤ) ^ p ∣ k := by exact_mod_cast h
  have := (PadicInt.norm_int_le_pow_iff_dvd (p := 2)).mpr h2
  rw [zpow_neg, zpow_natCast] at this
  rw [one_div, inv_pow]
  exact_mod_cast this

/-- **The `2`-adic digit series of one coefficient**: `Σ_{j ≥ 0} 2^j β_j(n) = h_n` in `ℤ₂`. -/
theorem cubAQ_hasSum_coeff (n : ℕ) :
    HasSum (fun j ↦ (2 : ℤ_[2]) ^ j * (cubAQ_beta j n : ℤ_[2])) (cubAO_hint n : ℤ_[2]) := by
  have hnorm : ∀ j, ‖(2 : ℤ_[2]) ^ j * (cubAQ_beta j n : ℤ_[2])‖ ≤ (1 / 2 : ℝ) ^ j := by
    intro j
    have h := cubAQ_norm_le_of_dvd (k := 2 ^ j * (cubAQ_beta j n : ℤ)) (p := j)
      (dvd_mul_right _ _)
    push_cast at h
    exact h
  have hs : Summable fun j ↦ (2 : ℤ_[2]) ^ j * (cubAQ_beta j n : ℤ_[2]) :=
    Summable.of_norm_bounded summable_geometric_two hnorm
  rw [hs.hasSum_iff_tendsto_nat, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun p : ℕ ↦ (1 / 2 : ℝ) ^ p) (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  have hd : (2 : ℤ) ^ p ∣
      ((∑ j ∈ Finset.range p, 2 ^ j * cubAQ_beta j n : ℕ) : ℤ) - cubAO_hint n :=
    Int.ModEq.dvd (cubAQ_sum_beta_modEq p n).symm
  have h := cubAQ_norm_le_of_dvd hd
  push_cast at h
  exact h

/-- **`H₃ = Σ_j 2^j B̃_j` in `ℤ₂⟦z⟧`** (eq. `mod:eq-adic-reconstruction`), for the coefficientwise
topology. -/
theorem cubAQ_hasSum_H3 :
    HasSum (fun j ↦ (2 : ℤ_[2]) ^ j • PowerSeries.map (Int.castRingHom ℤ_[2]) (cubAQ_Btilde j))
      (PowerSeries.map (Int.castRingHom ℤ_[2]) cubAQ_H3Z) := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  simp only [PowerSeries.coeff_smul, PowerSeries.coeff_map, cubAQ_Btilde, cubAQ_H3Z,
    PowerSeries.coeff_mk, eq_intCast, Int.cast_natCast, smul_eq_mul]
  exact cubAQ_hasSum_coeff n

/-- The first `p` summands equal `H₃` coefficientwise modulo `2^p`. -/
theorem cubAQ_partial_sum_mod (p : ℕ) :
    PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (∑ j ∈ Finset.range p, (2 : ℤ) ^ j • cubAQ_Btilde j) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) cubAQ_H3Z := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, map_sum]
  simp only [map_zsmul, cubAQ_Btilde, cubAQ_H3Z, PowerSeries.coeff_mk, smul_eq_mul,
    eq_intCast]
  have h := (ZMod.intCast_eq_intCast_iff _ _ (2 ^ p)).mpr
    (by exact_mod_cast cubAQ_sum_beta_modEq p n)
  push_cast at h
  rw [← h]
  push_cast
  rfl

/-- **Proposition `mod:prop-adic-reconstruction` (I87, tex 3475-3513).** Let `ℤ₂ = PadicInt 2`
and `B̃_j(z) = Σ_n β_j(n) zⁿ ∈ ℤ⟦z⟧` the coefficientwise zero-one lift of the digit series
(`β_j(n) ∈ {0, 1}`). With `H₃ ∈ ℤ⟦z⟧` (`cubAQ_H3Z`, whose image in `ℚ⟦z⟧` is the formal energy
`H₃`):
1. in `ℤ₂⟦z⟧`, `H₃(z) = Σ_{j=0}^∞ 2^j B̃_j(z)` (`HasSum` for the coefficientwise topology;
   coefficientwise, `Σ_j 2^j β_j(n) = h_n` in `ℤ₂` for every integer value `h_n`);
2. for every `p` (the paper: `p ≥ 1`) the first `p` summands equal `H₃` coefficientwise
   modulo `2^p`;
3. the residue recursions determine every `h_n` as an ordinary integer: the digit sums are the
   residues `Σ_{j<p} 2^j β_j(n) = r_p(n+1)` of the state recursions, and
   `h_n = bal_{2^{π(n)}}(Σ_{j<π(n)} 2^j β_j(n))` (Theorem `bulk:recovery`). -/
theorem cubAQ_prop_adic :
    PowerSeries.map (Int.castRingHom ℚ) cubAQ_H3Z = cubAB_H3 ∧
    (∀ j n, cubAQ_beta j n = 0 ∨ cubAQ_beta j n = 1) ∧
    HasSum (fun j ↦ (2 : ℤ_[2]) ^ j • PowerSeries.map (Int.castRingHom ℤ_[2]) (cubAQ_Btilde j))
      (PowerSeries.map (Int.castRingHom ℤ_[2]) cubAQ_H3Z) ∧
    (∀ (n : ℕ) (k : ℤ), cubAB_h n = k →
      HasSum (fun j ↦ (2 : ℤ_[2]) ^ j * (cubAQ_beta j n : ℤ_[2])) (k : ℤ_[2])) ∧
    (∀ p : ℕ, PowerSeries.map (Int.castRingHom (ZMod (2 ^ p)))
        (∑ j ∈ Finset.range p, (2 : ℤ) ^ j • cubAQ_Btilde j) =
      PowerSeries.map (Int.castRingHom (ZMod (2 ^ p))) cubAQ_H3Z) ∧
    (∀ p n : ℕ, ∑ j ∈ Finset.range p, 2 ^ j * cubAQ_beta j n = cubAQ_r p (n + 1)) ∧
    (∀ n : ℕ, cubAB_h n = (cubAQ_bal (cubAQ_pi n)
      ((∑ j ∈ Finset.range (cubAQ_pi n), 2 ^ j * cubAQ_beta j n : ℕ) : ℤ) : ℚ)) := by
  refine ⟨cubAQ_map_H3Z, cubAQ_beta_cases, cubAQ_hasSum_H3, fun n k hk ↦ ?_,
    cubAQ_partial_sum_mod, cubAQ_sum_beta, fun n ↦ ?_⟩
  · have : cubAO_hint n = k := by exact_mod_cast (cubAO_hint_spec n).symm.trans hk
    rw [← this]
    exact cubAQ_hasSum_coeff n
  · rw [cubAQ_sum_beta, cubAQ_h_eq_bal]

end Ising3D
