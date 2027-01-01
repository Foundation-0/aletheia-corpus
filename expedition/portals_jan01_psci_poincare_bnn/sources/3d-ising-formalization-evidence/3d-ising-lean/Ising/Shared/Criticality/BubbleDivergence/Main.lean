import Ising.Shared.Criticality.BubbleDivergence.Phi
import Ising.Shared.Criticality.BubbleDivergence.SixLimit
import Ising.Shared.Criticality.BubbleDivergence.Symmetry
import Ising.Shared.Criticality.BubbleDivergence.Diagonal
import Ising.Shared.Criticality.BubbleDivergence.Average
import Ising.Shared.Criticality.BubbleDivergence.Decay

/-!
# Bubble divergence at criticality in dimension three (L10)

`bubble_not_summable_criticalCoupling : ¬ Summable (fun x ↦ twoPoint criticalCoupling x ^ 2)`.

Assembly (by contradiction, assuming `B = Σ_x G(x)² < ∞` at `β_c`), with `g(m) = G(m e₀)`,
`χ_m = Σ_{Λ_m} G` and `a(n) = bubbleDirTerm β_c (0, true) n`:

* `bubble_axis_step`: `1 - 6 g(2n) ≤ 6 β_c a(n)` for `n ≥ 1`, from the six-box inequality in
  infinite volume (`bubble_sixbox_limit`), `φ_{β_c} ≥ 1` (`bubble_phi_ge_one`) and the lattice
  symmetries (`bubble_twoPoint_refl_zero`, `bubble_dirTerm_eq`);
* `bubble_summable_axis`: `Σ_k k² g(k)² ≤ 9 B < ∞`, from the cone bound
  `bubble_twoPoint_cone_ge` and the injection `(k, a, b) ↦ (k - a - b, a, b)`, `a, b ≤ k/3`;
* `bubbleChi_sq_le`: `χ_m² ≤ (2m + 1)³ B` (Cauchy–Schwarz);
* `g(m) → 0`, so `6 g(2n) ≤ 1/2` for large `n` (this replaces the infrared bound);
* the averaged inequality `bubble_window_sum_le` and the decay lemma `bubble_decay_tendsto`:
  `(N + 1)/2 ≤ 6 β_c Σ_{n=N}^{2N} a(n) ≤ 6 β_c (N + 1) o(1)`, a contradiction.
-/

open Filter Topology

namespace Ising3D

/-- The axis values of the two-point function are nonnegative. -/
theorem bubbleAxis_nonneg (β : ℝ) (hβ : 0 ≤ β) (m : ℕ) : 0 ≤ bubbleAxis β m :=
  twoPoint_nonneg β hβ _

/-- The axis values of the two-point function decrease with the distance. -/
theorem bubbleAxis_antitone (β : ℝ) (hβ : 0 ≤ β) : Antitone (bubbleAxis β) := by
  refine antitone_nat_of_succ_le fun m ↦ ?_
  unfold bubbleAxis
  rw [succ_nsmul]
  refine twoPoint_add_unitVec_le β hβ 0 _ ?_
  simp [unitVec]

/-- The truncated susceptibility is nonnegative. -/
theorem bubbleChi_nonneg (β : ℝ) (hβ : 0 ≤ β) (m : ℕ) : 0 ≤ bubbleChi β m :=
  Finset.sum_nonneg fun x _ ↦ twoPoint_nonneg β hβ x

/-- Cauchy–Schwarz: `χ_m² ≤ (2m + 1)³ Σ_x G(x)²`. -/
theorem bubbleChi_sq_le (β : ℝ) (hB : Summable fun x : Site ↦ twoPoint β x ^ 2) (m : ℕ) :
    bubbleChi β m ^ 2 ≤ (2 * (m : ℝ) + 1) ^ 3 * ∑' x : Site, twoPoint β x ^ 2 := by
  have h1 : bubbleChi β m ^ 2 ≤ ((cube m).card : ℝ) * ∑ x ∈ cube m, twoPoint β x ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h2 : ∑ x ∈ cube m, twoPoint β x ^ 2 ≤ ∑' x : Site, twoPoint β x ^ 2 :=
    hB.sum_le_tsum _ fun x _ ↦ sq_nonneg _
  have h3 : ((cube m).card : ℝ) = (2 * (m : ℝ) + 1) ^ 3 := by
    rw [bubble_card_cube]
    push_cast
    ring
  rw [h3] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

/-- The lattice point `(k - a - b, a, b)` attached to a triple `(k, (a, b))`. -/
def bubbleConePt (t : (_ : ℕ) × ℕ × ℕ) : Site := fun i ↦
  if i = 0 then (t.1 : ℤ) - t.2.1 - t.2.2 else if i = 1 then (t.2.1 : ℤ) else t.2.2

/-- The first coordinate of the point attached to `(k, (a, b))` is `k - a - b`. -/
theorem bubbleConePt_zero (t : (_ : ℕ) × ℕ × ℕ) :
    bubbleConePt t 0 = (t.1 : ℤ) - t.2.1 - t.2.2 := by
  simp [bubbleConePt]

/-- The second coordinate of the point attached to `(k, (a, b))` is `a`. -/
theorem bubbleConePt_one (t : (_ : ℕ) × ℕ × ℕ) : bubbleConePt t 1 = (t.2.1 : ℤ) := by
  simp [bubbleConePt]

/-- The third coordinate of the point attached to `(k, (a, b))` is `b`. -/
theorem bubbleConePt_two (t : (_ : ℕ) × ℕ × ℕ) : bubbleConePt t 2 = (t.2.2 : ℤ) := by
  simp [bubbleConePt]

/-- The points `(k - a - b, a, b)` determine the triple `(k, a, b)`. -/
theorem bubbleConePt_injective : Function.Injective bubbleConePt := by
  rintro ⟨k, a, b⟩ ⟨k', a', b'⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp only [bubbleConePt_zero, bubbleConePt_one, bubbleConePt_two] at h0 h1 h2
  have ha : a = a' := by omega
  have hb : b = b' := by omega
  have hk : k = k' := by omega
  subst ha hb hk
  rfl

/-- **Second-moment bound on the axis**: if the bubble is finite then `Σ_k k² g(k)² < ∞`. Each
`k` is paired with the `(⌊k/3⌋ + 1)²` points `(k - a - b, a, b)`, `a, b ≤ k/3`, of the cone
`|x₁|, |x₂| ≤ x₀`, where `G ≥ g(k)` by `bubble_twoPoint_cone_ge`. -/
theorem bubble_summable_axis (β : ℝ) (hβ : 0 ≤ β)
    (hB : Summable fun x : Site ↦ twoPoint β x ^ 2) :
    Summable fun k : ℕ ↦ (k : ℝ) ^ 2 * bubbleAxis β k ^ 2 := by
  refine summable_of_sum_range_le (c := 9 * ∑' x : Site, twoPoint β x ^ 2)
    (fun k ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)) fun n ↦ ?_
  have hterm : ∀ k ∈ Finset.range n, (k : ℝ) ^ 2 * bubbleAxis β k ^ 2 ≤
      9 * ∑ q ∈ Finset.range (k / 3 + 1) ×ˢ Finset.range (k / 3 + 1),
        twoPoint β (bubbleConePt ⟨k, q⟩) ^ 2 := by
    intro k _
    have hpt : ∀ q ∈ Finset.range (k / 3 + 1) ×ˢ Finset.range (k / 3 + 1),
        bubbleAxis β k ^ 2 ≤ twoPoint β (bubbleConePt ⟨k, q⟩) ^ 2 := by
      rintro ⟨a, b⟩ hq
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hq
      have hcone := bubble_twoPoint_cone_ge β hβ (bubbleConePt ⟨k, (a, b)⟩)
        (by
          rw [bubbleConePt_zero, bubbleConePt_one, abs_of_nonneg (by positivity)]
          simp only
          omega)
        (by
          rw [bubbleConePt_zero, bubbleConePt_two, abs_of_nonneg (by positivity)]
          simp only
          omega)
      have hk : ((bubbleConePt ⟨k, (a, b)⟩) 0 + |(bubbleConePt ⟨k, (a, b)⟩) 1| +
          |(bubbleConePt ⟨k, (a, b)⟩) 2|).toNat = k := by
        rw [bubbleConePt_zero, bubbleConePt_one, bubbleConePt_two,
          abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
        simp only
        omega
      rw [hk] at hcone
      exact pow_le_pow_left₀ (bubbleAxis_nonneg β hβ k) hcone 2
    have hcard : ((k / 3 + 1 : ℕ) : ℝ) ^ 2 * bubbleAxis β k ^ 2 ≤
        ∑ q ∈ Finset.range (k / 3 + 1) ×ˢ Finset.range (k / 3 + 1),
          twoPoint β (bubbleConePt ⟨k, q⟩) ^ 2 := by
      refine le_trans (le_of_eq ?_) (Finset.sum_le_sum hpt)
      rw [Finset.sum_const, Finset.card_product, Finset.card_range, nsmul_eq_mul]
      push_cast
      ring
    have hk3 : (k : ℝ) ≤ 3 * ((k / 3 + 1 : ℕ) : ℝ) := by
      have : k ≤ 3 * (k / 3 + 1) := by omega
      exact_mod_cast this
    have hsq : (k : ℝ) ^ 2 ≤ 9 * ((k / 3 + 1 : ℕ) : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg k) hk3 2
      linarith [this]
    calc (k : ℝ) ^ 2 * bubbleAxis β k ^ 2
        ≤ 9 * ((k / 3 + 1 : ℕ) : ℝ) ^ 2 * bubbleAxis β k ^ 2 :=
          mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      _ = 9 * (((k / 3 + 1 : ℕ) : ℝ) ^ 2 * bubbleAxis β k ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by norm_num)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Finset.sum_sigma (Finset.range n)
    (fun k ↦ Finset.range (k / 3 + 1) ×ˢ Finset.range (k / 3 + 1))
    (fun t ↦ twoPoint β (bubbleConePt t) ^ 2),
    ← Finset.sum_image (f := fun x : Site ↦ twoPoint β x ^ 2)
      fun s _ t _ hst ↦ bubbleConePt_injective hst]
  exact hB.sum_le_tsum _ fun x _ ↦ sq_nonneg _

/-- If the bubble is finite, the axis values of the two-point function tend to `0`. -/
theorem bubble_tendsto_axis_sq (β : ℝ) (hB : Summable fun x : Site ↦ twoPoint β x ^ 2) :
    Tendsto (fun m : ℕ ↦ bubbleAxis β m ^ 2) atTop (𝓝 0) := by
  have hinj : Function.Injective fun k : ℕ ↦ (k • unitVec 0 : Site) := by
    intro a b hab
    have h0 := congrFun hab 0
    simpa [unitVec] using h0
  exact (hB.comp_injective hinj).tendsto_atTop_zero

/-- **One step of the six-box inequality at criticality**: `1 - 6 g(2n) ≤ 6 β_c a(n)` for
`n ≥ 1`. -/
theorem bubble_axis_step (n : ℕ) (hn : 1 ≤ n) :
    1 - 6 * bubbleAxis criticalCoupling (2 * n) ≤
      6 * criticalCoupling * bubbleDirTerm criticalCoupling (0, true) n := by
  have hβ := criticalCoupling_pos.le
  have h := bubble_sixbox_limit criticalCoupling hβ n hn fun S _ h0 ↦ bubble_phi_ge_one S h0
  have hcard : (Finset.univ : Finset (Fin 3 × Bool)).card = 6 := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have e1 : ∑ k : Fin 3 × Bool, twoPoint criticalCoupling (bubbleRefl k n 0) =
      6 * bubbleAxis criticalCoupling (2 * n) := by
    rw [Finset.sum_congr rfl fun k _ ↦ bubble_twoPoint_refl_zero criticalCoupling hβ k n,
      Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  have e2 : ∑ k : Fin 3 × Bool, bubbleDirTerm criticalCoupling k n =
      6 * bubbleDirTerm criticalCoupling (0, true) n := by
    rw [Finset.sum_congr rfl fun k _ ↦ bubble_dirTerm_eq criticalCoupling hβ k n,
      Finset.sum_const, hcard, nsmul_eq_mul]
    norm_num
  rw [e1, e2] at h
  linarith

/-- **Bubble divergence at criticality in dimension three** (Duminil-Copin–Panis,
arXiv:2404.05700v2, Theorem 1.8; referee L10). -/
theorem bubble_not_summable_criticalCoupling :
    ¬ Summable (fun x : Site ↦ twoPoint criticalCoupling x ^ 2) := by
  intro hB
  have hβpos := criticalCoupling_pos
  have hβ := hβpos.le
  -- the right side of the averaged inequality, divided by `N + 1`, tends to `0`
  have hdec := bubble_decay_tendsto (bubbleAxis criticalCoupling)
    (bubbleAxis_nonneg criticalCoupling hβ) (bubbleAxis_antitone criticalCoupling hβ)
    (bubble_summable_axis criticalCoupling hβ hB) (bubbleChi criticalCoupling)
    (∑' x : Site, twoPoint criticalCoupling x ^ 2) (bubbleChi_nonneg criticalCoupling hβ)
    (bubbleChi_sq_le criticalCoupling hB)
  -- `g(m) ≤ 1/12` for large `m`
  have hsmall : ∀ᶠ m : ℕ in atTop, bubbleAxis criticalCoupling m ≤ 1 / 12 := by
    have h := (tendsto_order.1 (bubble_tendsto_axis_sq criticalCoupling hB)).2
      ((1 / 12 : ℝ) ^ 2) (by norm_num)
    filter_upwards [h] with m hm
    exact (lt_of_pow_lt_pow_left₀ 2 (by norm_num) hm).le
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 hsmall
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1
    ((tendsto_order.1 hdec).2 (1 / (12 * criticalCoupling)) (by positivity))
  set N : ℕ := max (max N₁ N₂) 2 with hNdef
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hN3 : 2 ≤ N := le_max_right _ _
  have hR := hN₂ N hN2
  have hsumle := bubble_window_sum_le criticalCoupling hβ N hN3
  -- the lower bound `(N + 1)/2 ≤ 6 β_c Σ_{n=N}^{2N} a(n)`
  have hcard : (Finset.Icc N (2 * N)).card = N + 1 := by
    rw [Nat.card_Icc]
    omega
  have hlow : ((N : ℝ) + 1) / 2 ≤ 6 * criticalCoupling *
      ∑ n ∈ Finset.Icc N (2 * N), bubbleDirTerm criticalCoupling (0, true) n := by
    rw [Finset.mul_sum]
    calc ((N : ℝ) + 1) / 2 = ∑ _n ∈ Finset.Icc N (2 * N), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn' := Finset.mem_Icc.1 hn
          have h1 := bubble_axis_step n (by omega)
          have h2 := hN₁ (2 * n) (by omega)
          linarith
  have hupper := hlow.trans
    (mul_le_mul_of_nonneg_left hsumle (mul_nonneg (by norm_num) hβ))
  have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hNpos] at hR
  have h6 : (0 : ℝ) < 6 * criticalCoupling := by positivity
  have hfin := mul_lt_mul_of_pos_left hR h6
  have e : 6 * criticalCoupling * (1 / (12 * criticalCoupling) * ((N : ℝ) + 1)) =
      ((N : ℝ) + 1) / 2 := by
    field_simp
    ring
  rw [e] at hfin
  exact absurd hupper (not_le.2 hfin)

end Ising3D
