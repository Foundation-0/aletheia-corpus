import Ising.Shared.Foundations.ApproxAdditive
import Ising.Shared.Foundations.BoxSplit

/-!
# Existence of the thermodynamic limit of the pressure

For all couplings and fields, `N⁻¹ log Z_Λ` converges along boxes with all sides tending to
infinity; the limit is the `pressure` of `PhysDefs.lean`.
-/

open Filter Topology

namespace Ising3D

/-- Passing a defect bound to the limit: if `|u n - v n - w n| ≤ C n` for all `n` and `u n / n`,
`v n / n`, `w n / n` converge to `x`, `y`, `z`, then `|x - y - z| ≤ C`. -/
theorem abs_sub_sub_le_of_tendsto_div {u v w : ℕ → ℝ} {x y z C : ℝ}
    (hu : Tendsto (fun n : ℕ ↦ u n / n) atTop (𝓝 x))
    (hv : Tendsto (fun n : ℕ ↦ v n / n) atTop (𝓝 y))
    (hw : Tendsto (fun n : ℕ ↦ w n / n) atTop (𝓝 z))
    (hC : ∀ n : ℕ, |u n - v n - w n| ≤ C * n) : |x - y - z| ≤ C := by
  refine le_of_tendsto ((hu.sub hv).sub hw).abs ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← sub_div, ← sub_div, abs_div, abs_of_pos hn', div_le_iff₀ hn']
  exact hC n

/-- The pressure is a genuine limit over boxes. -/
theorem tendsto_pressure (K : Fin 3 → ℝ) (h : ℝ) :
    Tendsto (fun L : Fin 3 → ℕ ↦
        Real.log (partitionFn (box L) K h) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop
      (𝓝 (pressure K h)) := by
  set G : ℕ → ℕ → ℕ → ℝ := fun a b c ↦ Real.log (partitionFn (box ![a, b, c]) K h)
  have A0 : ∀ a a' b c : ℕ, |G (a + a') b c - G a b c - G a' b c| ≤ |K 0| * (b * c) := by
    intro a a' b c
    have H := abs_log_partitionFn_box_update_add_le K h ![0, b, c] 0 a a'
    have e : ∀ x : ℕ, Function.update ![0, b, c] 0 x = ![x, b, c] := by
      intro x; funext i; fin_cases i <;> simp
    have hp : ∏ i ∈ Finset.univ.erase (0 : Fin 3), ((![0, b, c] i : ℕ) : ℝ) = b * c := by
      rw [show Finset.univ.erase (0 : Fin 3) = {1, 2} from by decide,
        Finset.prod_pair (by decide)]
      simp
    simp only [e, hp] at H
    exact H
  have A1 : ∀ a b b' c : ℕ, |G a (b + b') c - G a b c - G a b' c| ≤ |K 1| * (a * c) := by
    intro a b b' c
    have H := abs_log_partitionFn_box_update_add_le K h ![a, 0, c] 1 b b'
    have e : ∀ x : ℕ, Function.update ![a, 0, c] 1 x = ![a, x, c] := by
      intro x; funext i; fin_cases i <;> simp
    have hp : ∏ i ∈ Finset.univ.erase (1 : Fin 3), ((![a, 0, c] i : ℕ) : ℝ) = a * c := by
      rw [show Finset.univ.erase (1 : Fin 3) = {0, 2} from by decide,
        Finset.prod_pair (by decide)]
      simp
    simp only [e, hp] at H
    exact H
  have A2 : ∀ a b c c' : ℕ, |G a b (c + c') - G a b c - G a b c'| ≤ |K 2| * (a * b) := by
    intro a b c c'
    have H := abs_log_partitionFn_box_update_add_le K h ![a, b, 0] 2 c c'
    have e : ∀ x : ℕ, Function.update ![a, b, 0] 2 x = ![a, b, x] := by
      intro x; funext i; fin_cases i <;> simp
    have hp : ∏ i ∈ Finset.univ.erase (2 : Fin 3), ((![a, b, 0] i : ℕ) : ℝ) = a * b := by
      rw [show Finset.univ.erase (2 : Fin 3) = {0, 1} from by decide,
        Finset.prod_pair (by decide)]
      simp
    simp only [e, hp] at H
    exact H
  have S1 : ∀ b c : ℕ, ∃ l : ℝ, Tendsto (fun a : ℕ ↦ G a b c / a) atTop (𝓝 l) ∧
      ∀ a : ℕ, |G a b c - a * l| ≤ |K 0| * (b * c) := fun b c ↦
    exists_tendsto_div_of_approxAdditive (fun a ↦ G a b c) _ fun m n ↦ A0 m n b c
  choose l0 hl0 hb0 using S1
  have S2 : ∀ c : ℕ, ∃ l : ℝ, Tendsto (fun b : ℕ ↦ l0 b c / b) atTop (𝓝 l) ∧
      ∀ b : ℕ, |l0 b c - b * l| ≤ |K 1| * c := fun c ↦
    exists_tendsto_div_of_approxAdditive (fun b ↦ l0 b c) _ fun m n ↦
      abs_sub_sub_le_of_tendsto_div (hl0 (m + n) c) (hl0 m c) (hl0 n c) fun a ↦
        (A1 a m n c).trans_eq (by ring)
  choose l1 hl1 hb1 using S2
  have A2' : ∀ b c c' : ℕ, |l0 b (c + c') - l0 b c - l0 b c'| ≤ |K 2| * b := fun b c c' ↦
    abs_sub_sub_le_of_tendsto_div (hl0 b (c + c')) (hl0 b c) (hl0 b c') fun a ↦
      (A2 a b c c').trans_eq (by ring)
  obtain ⟨l, -, hl⟩ := exists_tendsto_div_of_approxAdditive l1 (|K 2|) fun m n ↦
    abs_sub_sub_le_of_tendsto_div (hl1 (m + n)) (hl1 m) (hl1 n) fun b ↦ A2' b m n
  have S4 : ∀ a b c : ℕ, |G a b c - a * b * c * l| ≤
      |K 0| * (b * c) + |K 1| * (a * c) + |K 2| * (a * b) := by
    intro a b c
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have hab : (0 : ℝ) ≤ a * b := by positivity
    have e : G a b c - a * b * c * l = (G a b c - a * l0 b c) + a * (l0 b c - b * l1 c) +
        a * b * (l1 c - c * l) := by ring
    rw [e]
    calc _ ≤ |G a b c - a * l0 b c| + |a * (l0 b c - b * l1 c)| +
          |a * b * (l1 c - c * l)| := abs_add_three _ _ _
      _ = |G a b c - a * l0 b c| + a * |l0 b c - b * l1 c| +
          a * b * |l1 c - c * l| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hab]
      _ ≤ |K 0| * (b * c) + a * (|K 1| * c) + a * b * |K 2| :=
        add_le_add (add_le_add (hb0 b c a) (mul_le_mul_of_nonneg_left (hb1 c b) ha))
          (mul_le_mul_of_nonneg_left (hl c) hab)
      _ = _ := by ring
  have hbox : ∀ L : Fin 3 → ℕ, box L = box ![L 0, L 1, L 2] := by
    intro L; congr 1; funext i; fin_cases i <;> rfl
  have S5 : ∀ L : Fin 3 → ℕ, 1 ≤ L 0 → 1 ≤ L 1 → 1 ≤ L 2 →
      |Real.log (partitionFn (box L) K h) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) - l| ≤
        |K 0| / L 0 + |K 1| / L 1 + |K 2| / L 2 := by
    intro L h0 h1 h2
    have p0 : (0 : ℝ) < L 0 := by exact_mod_cast h0
    have p1 : (0 : ℝ) < L 1 := by exact_mod_cast h1
    have p2 : (0 : ℝ) < L 2 := by exact_mod_cast h2
    have hN : (0 : ℝ) < L 0 * L 1 * L 2 := by positivity
    have e : Real.log (partitionFn (box L) K h) / ((L 0 * L 1 * L 2 : ℕ) : ℝ) - l =
        (G (L 0) (L 1) (L 2) - L 0 * L 1 * L 2 * l) / (L 0 * L 1 * L 2) := by
      rw [hbox L]
      push_cast
      field_simp
      rfl
    rw [e, abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine (S4 (L 0) (L 1) (L 2)).trans_eq ?_
    field_simp
  have hcoord : ∀ i : Fin 3, Tendsto (fun L : Fin 3 → ℕ ↦ L i) atTop atTop := fun i ↦
    tendsto_atTop_atTop_of_monotone (fun _ _ hLM ↦ hLM i) fun n ↦ ⟨fun _ ↦ n, le_rfl⟩
  have hbd : Tendsto (fun L : Fin 3 → ℕ ↦ |K 0| / (L 0 : ℝ) + |K 1| / L 1 + |K 2| / L 2)
      atTop (𝓝 0) := by
    have := (((tendsto_const_div_atTop_nhds_zero_nat (|K 0|)).comp (hcoord 0)).add
      ((tendsto_const_div_atTop_nhds_zero_nat (|K 1|)).comp (hcoord 1))).add
      ((tendsto_const_div_atTop_nhds_zero_nat (|K 2|)).comp (hcoord 2))
    simpa using this
  have hT : Tendsto (fun L : Fin 3 → ℕ ↦
      Real.log (partitionFn (box L) K h) / ((L 0 * L 1 * L 2 : ℕ) : ℝ)) atTop (𝓝 l) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbd
    filter_upwards [eventually_ge_atTop (fun _ ↦ 1)] with L hL
    rw [Real.norm_eq_abs]
    exact S5 L (hL 0) (hL 1) (hL 2)
  have hp : pressure K h = l := hT.limUnder_eq
  rw [hp]
  exact hT

end Ising3D
