import Ising.Shared.HighField.Operator.Definitions
import Ising.Shared.HighField.Operator.ShearBox
import Ising.Shared.Pressure.Convergence.PressureExists

/-!
# AOO construction, stage S8: the sheared torus against free boxes

The trace of the `M`-th power of the layer transfer matrix on `(ℤ/L)²` is the partition
function of the model on the sheared torus `ℤ³ / ⟨(-L, 0, L), (0, -L, L), (0, 0, M)⟩`. Opening
its seams and tiling large free boxes compares its pressure with the thermodynamic pressure,
with the error `2 b_{L,M}`, `b_{L,M} = 3K/M + 2K (1/L - 1/(LM))` ((9.2)-(9.3) of the source).

Route. The ordinary box `[0, L) × [0, L) × [0, M)` is itself a fundamental domain of the period
lattice (`AooShearBox.lean`), so the sheared torus is this box with `2LM + L²` twisted wrap
bonds, and `|log tr T^M - log Z_box| ≤ K (2LM + L²)` (`aooShear_abs_log_trace_sub_le`). The
free box is compared with the pressure by stacking `N³` copies of it into the box of sides
`NL, NL, NM` (`aooPressure_abs_log_partitionFn_box_sub_le`), which costs `K (2LM + L²)` again.
The total `2K (2LM + L²) / (L² M) = 4K/L + 2K/M` is at most `2 b_{L,M}`.
-/

open Filter Topology

namespace Ising3D

/-- Iterating approximate additivity: if `|u (m + n) - u m - u n| ≤ c` for all `m, n`, then
`|u ((n + 1) a) - (n + 1) u a| ≤ n c`. -/
theorem aooPressure_abs_mul_sub_le {u : ℕ → ℝ} {c : ℝ}
    (h : ∀ m n : ℕ, |u (m + n) - u m - u n| ≤ c) (n a : ℕ) :
    |u ((n + 1) * a) - (n + 1) * u a| ≤ n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 := h ((n + 1) * a) a
    have e : (n + 1 + 1) * a = (n + 1) * a + a := by ring
    rw [e]
    push_cast
    rw [abs_le] at h1 ih ⊢
    constructor <;> linarith

/-- **Free boxes against the pressure**: for a box with sides `a, b, c ≥ 1`,
`|log Z_{a,b,c} - abc Ψ| ≤ |K₀| bc + |K₁| ac + |K₂| ab`. The box of sides `Na, Nb, Nc` is cut
into `N³` translates of the box of sides `a, b, c`. -/
theorem aooPressure_abs_log_partitionFn_box_sub_le (K : Fin 3 → ℝ) (h : ℝ) {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    |Real.log (partitionFn (box ![a, b, c]) K h) - a * b * c * pressure K h| ≤
      |K 0| * (b * c) + |K 1| * (a * c) + |K 2| * (a * b) := by
  set G : ℕ → ℕ → ℕ → ℝ := fun a b c ↦ Real.log (partitionFn (box ![a, b, c]) K h) with hG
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
  set B : ℝ := |K 0| * (b * c) + |K 1| * (a * c) + |K 2| * (a * b) with hB
  have hB0 : 0 ≤ B := by positivity
  -- the stacked box against `N³` copies, `N = n + 1`
  have key : ∀ n : ℕ, |G ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) -
      ((n : ℝ) + 1) ^ 3 * G a b c| ≤ ((n : ℝ) + 1) ^ 3 * B := by
    intro n
    have h0 := aooPressure_abs_mul_sub_le
      (u := fun x ↦ G x ((n + 1) * b) ((n + 1) * c)) (fun m k ↦ A0 m k _ _) n a
    have h1 := aooPressure_abs_mul_sub_le
      (u := fun x ↦ G a x ((n + 1) * c)) (fun m k ↦ A1 a m k _) n b
    have h2 := aooPressure_abs_mul_sub_le (u := fun x ↦ G a b x) (fun m k ↦ A2 a b m k) n c
    push_cast at h0 h1 h2
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hN : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
    have e : G ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) - ((n : ℝ) + 1) ^ 3 * G a b c =
        (G ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) -
            ((n : ℝ) + 1) * G a ((n + 1) * b) ((n + 1) * c)) +
          ((n : ℝ) + 1) * (G a ((n + 1) * b) ((n + 1) * c) -
            ((n : ℝ) + 1) * G a b ((n + 1) * c)) +
          ((n : ℝ) + 1) ^ 2 * (G a b ((n + 1) * c) - ((n : ℝ) + 1) * G a b c) := by ring
    rw [e]
    calc _ ≤ |G ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) -
            ((n : ℝ) + 1) * G a ((n + 1) * b) ((n + 1) * c)| +
          |((n : ℝ) + 1) * (G a ((n + 1) * b) ((n + 1) * c) -
            ((n : ℝ) + 1) * G a b ((n + 1) * c))| +
          |((n : ℝ) + 1) ^ 2 * (G a b ((n + 1) * c) - ((n : ℝ) + 1) * G a b c)| :=
          abs_add_three _ _ _
      _ = |G ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) -
            ((n : ℝ) + 1) * G a ((n + 1) * b) ((n + 1) * c)| +
          ((n : ℝ) + 1) * |G a ((n + 1) * b) ((n + 1) * c) -
            ((n : ℝ) + 1) * G a b ((n + 1) * c)| +
          ((n : ℝ) + 1) ^ 2 * |G a b ((n + 1) * c) - ((n : ℝ) + 1) * G a b c| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hN, abs_of_nonneg (pow_nonneg hN 2)]
      _ ≤ (n : ℝ) * (|K 0| * (((n : ℝ) + 1) * b * (((n : ℝ) + 1) * c))) +
          ((n : ℝ) + 1) * ((n : ℝ) * (|K 1| * (a * (((n : ℝ) + 1) * c)))) +
          ((n : ℝ) + 1) ^ 2 * ((n : ℝ) * (|K 2| * (a * b))) :=
          add_le_add (add_le_add h0 (mul_le_mul_of_nonneg_left h1 hN))
            (mul_le_mul_of_nonneg_left h2 (pow_nonneg hN 2))
      _ = (n : ℝ) * ((n : ℝ) + 1) ^ 2 * B := by rw [hB]; ring
      _ ≤ ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 * B :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hN 2)) hB0
      _ = ((n : ℝ) + 1) ^ 3 * B := by ring
  -- the stacked boxes exhaust the lattice
  have hseq : Tendsto (fun n : ℕ ↦ (![(n + 1) * a, (n + 1) * b, (n + 1) * c] : Fin 3 → ℕ))
      atTop atTop := by
    refine tendsto_atTop_atTop.2 fun L ↦ ⟨L 0 + L 1 + L 2, fun n hn i ↦ ?_⟩
    have hle : ∀ x : ℕ, 0 < x → n ≤ (n + 1) * x := fun x hx ↦
      (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ hx)
    have h0 : L 0 ≤ (n + 1) * a := le_trans (by omega) (hle a ha)
    have h1 : L 1 ≤ (n + 1) * b := le_trans (by omega) (hle b hb)
    have h2 : L 2 ≤ (n + 1) * c := le_trans (by omega) (hle c hc)
    fin_cases i
    exacts [h0, h1, h2]
  have hT : Tendsto (fun n : ℕ ↦ G ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) /
      ((((n + 1) * a) * ((n + 1) * b) * ((n + 1) * c) : ℕ) : ℝ)) atTop
      (𝓝 (pressure K h)) := (tendsto_pressure K h).comp hseq
  have hT' : Tendsto (fun n : ℕ ↦ |G ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) /
      ((n : ℝ) + 1) ^ 3 - G a b c|) atTop (𝓝 |a * b * c * pressure K h - G a b c|) := by
    refine (((hT.const_mul ((a : ℝ) * b * c)).sub_const (G a b c)).abs).congr fun n ↦ ?_
    have ha' : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.2 ha.ne'
    have hb' : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hb.ne'
    have hc' : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
    have hn' : (n : ℝ) + 1 ≠ 0 := by positivity
    congr 2
    push_cast
    field_simp
  rw [abs_sub_comm]
  refine le_of_tendsto hT' (Eventually.of_forall fun n ↦ ?_)
  have hN : (0 : ℝ) < ((n : ℝ) + 1) ^ 3 := by positivity
  have e : G ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) / ((n : ℝ) + 1) ^ 3 - G a b c =
      (G ((n + 1) * a) ((n + 1) * b) ((n + 1) * c) - ((n : ℝ) + 1) ^ 3 * G a b c) /
        ((n : ℝ) + 1) ^ 3 := by
    field_simp
  rw [e, abs_div, abs_of_pos hN, div_le_iff₀ hN]
  exact (key n).trans_eq (mul_comm _ _)

/-- **[S8] Sheared torus against free boxes** (9.3):
`|Ψ(K, h) - (L² M)⁻¹ log tr T^M| ≤ 2 b_{L,M}`, `b_{L,M} = 3K/M + 2K (1/L - 1/(LM))`. -/
theorem abs_pressure_sub_aooTransfer_log_trace_le (L M : ℕ) [NeZero L] (hL : 3 ≤ L)
    (hM : 3 ≤ M) {K h : ℝ} (hK : 0 ≤ K) :
    |pressure (fun _ ↦ K) h -
        Real.log ((aooTransfer L K h ^ M).trace) / ((L : ℝ) ^ 2 * M)| ≤
      2 * (3 * K / M + 2 * K * (1 / L - 1 / (L * M))) := by
  have hL0 : 0 < L := by omega
  have hM0 : 0 < M := by omega
  have : NeZero M := ⟨hM0.ne'⟩
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL0
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM0
  have h1 := aooShear_abs_log_trace_sub_le L M hK h
  have h2 := aooPressure_abs_log_partitionFn_box_sub_le (fun _ ↦ K) h hL0 hL0 hM0
  simp only [abs_of_nonneg hK] at h2
  have hN : (0 : ℝ) < (L : ℝ) ^ 2 * M := by positivity
  have e : pressure (fun _ ↦ K) h -
      Real.log ((aooTransfer L K h ^ M).trace) / ((L : ℝ) ^ 2 * M) =
      ((L : ℝ) * L * M * pressure (fun _ ↦ K) h -
        Real.log ((aooTransfer L K h ^ M).trace)) / ((L : ℝ) ^ 2 * M) := by
    field_simp
  have e' : 2 * (3 * K / M + 2 * K * (1 / L - 1 / (L * M))) * ((L : ℝ) ^ 2 * M) =
      6 * K * (L : ℝ) ^ 2 + 4 * K * L * M - 4 * K * L := by
    field_simp
    ring
  rw [e, abs_div, abs_of_pos hN, div_le_iff₀ hN, e']
  rw [abs_le] at h1 h2 ⊢
  have hKL : 0 ≤ K * L * ((L : ℝ) - 1) := mul_nonneg (mul_nonneg hK (by linarith)) (by linarith)
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, hKL]

end Ising3D
