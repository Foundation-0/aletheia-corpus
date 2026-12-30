import PCurvature.Units.Borel.Digits
import PCurvature.Units.Borel.VanishingAtPole
import PCurvature.Units.Fredholm.SerreFredholmDeterminant
import PCurvature.Units.BorelDwork.Main

namespace PCurvatureTheory.Diag
open Finset Filter Topology PowerSeries Kernel Fredholm
variable {p : ℕ} [Fact p.Prime]

namespace Borel
variable (M : Machine p Unit) {n : ℕ} {α : ℂ_[p]}

noncomputable def twist (n : ℕ) (α : ℂ_[p]) (i j : M.I) : ℂ_[p] := ∑ a ∈ range (p ^ n), α ^ a * M.word (digits p n fun _ => a) i j

theorem twist_le (hn : 0 < n) (α : ℂ_[p]) : ∃ c : M.I → ℝ, Null c ∧ ∀ i j, ‖twist M n α i j‖ ≤ c j := by
  choose c hc le using fun a : ℕ => M.exists_bound (w := digits p n fun _ => a) (List.ne_nil_of_length_pos (by simpa))
  exact ⟨fun j => ∑ a ∈ range (p ^ n), ‖α ^ a‖ * c a j, by simpa using tendsto_finsetSum _ fun a _ => (hc a).const_mul ‖α ^ a‖,
    fun i j => norm_sum_le_of_le _ fun a _ => norm_mul_le_of_le le_rfl (le a i j)⟩

theorem iterate_twist (hα : α ^ p ^ n = α) {u : M.I → ℂ_[p]} (hu : Bdd u) (m : ℕ) (i) :
    (act (twist M n α))^[m] u i = ∑ a ∈ range ((p ^ n) ^ m), α ^ a * M.run u (digits p (n * m) fun _ => a) i := by
  induction m generalizing i with
  | zero => simp [digits]
  | succ m ih =>
    rw [Function.iterate_succ_apply', act, pow_succ', sum_range_mul]
    simp only [ih, mul_sum]
    simp only [twist, sum_mul]
    refine (hasSum_sum fun b hb => hasSum_sum fun a ha => ?_).tsum_eq
    rw [Nat.mul_succ, digits_add (mem_range.1 ha) (by simpa [pow_mul] using hb), M.run_append _ _ hu, pow_add, pow_mul, hα]
    exact ((summable_mul ((M.rows_word _).null i) (M.bdd_run _ hu)).hasSum.mul_left _).congr_fun fun k => by ring

theorem trace_twist (hn : 0 < n) (hα : α ^ p ^ n = α) (m : ℕ) : ∑' k, (act (twist M n α))^[m] (twist M n α · k) k =
    ∑ a ∈ range ((p ^ n) ^ (m + 1)), α ^ a * ∑' k, M.word (digits p (n * (m + 1)) fun _ => a) k k := by
  classical
  refine ((hasSum_sum fun a _ => (summable (M.null_diag (List.ne_nil_of_length_pos (by simpa)))).hasSum.mul_left _).congr_fun
    fun k => ?_).tsum_eq
  have e : act (twist M n α) (fun j => if j = k then 1 else 0) = (twist M n α · k) := by ext; simp [act]
  simpa [e, Machine.run] using iterate_twist M hα (u := fun j => if j = k then 1 else 0) ⟨1, fun j => by by_cases j = k <;> simp [*]⟩ (m + 1) k

end Borel
open Borel

theorem Geo.integral {f : ℕ → ℂ_[p]} (hf : Geo f) {n : ℕ} (hn : 0 < n) {α β : ℂ_[p]} (hα : α ^ p ^ n = α) (hβ : ‖β‖ = 1)
    (h : ∀ ε > 0, ∃ (S : Finset ℕ) (e : ℕ → ℂ_[p]), ∀ m : ℕ,
      ‖∑ N ∈ S, e N * ∑ a ∈ Finset.range ((p ^ n) ^ m), α ^ a * f ((p ^ n) ^ m * N + a) - β ^ m‖ ≤ ε) :
    ∃ k : ℕ, IsIntegral ℤ ((p : ℂ_[p]) ^ k * β) := by
  obtain ⟨M, v, ℓ, ⟨C, C', hM⟩, hv, hℓ, hf⟩ : Automatic fun N : Unit → ℕ => f (N ()) := hf
  obtain ⟨c, hc, le⟩ := twist_le M hn α
  obtain ⟨D, D0, hD, small⟩ := exists_det hc le
  simp only [trace_twist M hn hα] at hD
  refine integral_of_zero (fun R hR => ?_) D0 (C := C) (B := ((p ^ n) ^ (C' + 1) : ℕ))
    (s := fun m => ∑ a ∈ range ((p ^ n) ^ m), α ^ a * ∑' k, M.word (digits p (n * m) fun _ => a) k k) hD hn (fun m hm => ?_) ?_
  · obtain ⟨b, hb, -⟩ := small R⁻¹ (by positivity)
    exact ⟨b, fun m => (le_mul_inv_iff₀ (by positivity)).1 (inv_pow R m ▸ hb m)⟩
  · have : α ^ p ^ (n * m) = α := by simpa [pow_mul] using Function.iterate_fixed (f := (· ^ p ^ n)) hα m
    obtain ⟨J, _, ζ, hJ, hζ, e⟩ := sum_words (hM _ (mul_pos hn hm)) (mul_pos hn hm) this
    refine ⟨J, ‹_›, 1, ζ, ?_, hζ, by simp [← e, mul_sum, pow_mul, mul_left_comm]⟩
    have : Fintype.card J ≤ ((p ^ n) ^ (C' + 1)) ^ m := hJ.trans_eq (by ring)
    simpa using (Nat.cast_le (α := ℝ)).2 this
  obtain ⟨b, hb, res⟩ := small 2⁻¹ (by positivity)
  have lim {a : ℝ} {F : ℂ_[p]⟦X⟧} (h : Below 2⁻¹ a F) : Tendsto (coeff · F) atTop (𝓝 0) :=
    squeeze_zero_norm h (mul_zero a ▸ (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num) (by norm_num)).const_mul a)
  let U (N : ℕ) : ℂ_[p]⟦X⟧ := .mk fun m => ∑ a ∈ range ((p ^ n) ^ m), α ^ a * f ((p ^ n) ^ m * N + a)
  have key (N) : Tendsto (coeff · (D * U N)) atTop (𝓝 0) := by
    obtain ⟨w, hw⟩ := exists_word (p := p) fun _ : Unit => N
    have hu := M.bdd_run w hℓ
    have e (m) : HasSum (fun i => v i * (act (twist M n α))^[m] (M.run ℓ w) i) (coeff m (U N)) := by
      simp only [iterate_twist M hα hu, U, coeff_mk, mul_sum, mul_left_comm (v _), ← M.run_append _ _ hℓ]
      refine hasSum_sum fun a ha => .mul_left _ ((summable_mul hv (M.bdd_run _ hℓ)).hasSum_iff.2 ((hf _).symm.trans ?_))
      have : a < p ^ (n * m) := by simpa [pow_mul] using ha
      simp [val_append, hw, val_digits fun _ : Unit => this, pow_mul, add_comm]
    obtain ⟨B, hB⟩ := hu
    obtain ⟨V, V0, hV⟩ := exists_le (tendsto_zero_iff_norm_tendsto_zero.1 hv)
    refine lim (a := V * (b * |B|)) fun m => ?_
    have b0 : 0 ≤ b := by simpa using (norm_nonneg _).trans (hb 0)
    convert norm_tsum_le V0 (by positivity) hV fun i => res _ _ (fun i => (hB i).trans (le_abs_self B)) i m using 1
    · simp only [coeff_mul, mul_sum, mul_left_comm (v _), coeff_mk]
      rw [(hasSum_sum fun x _ => (e _).mul_left _).tsum_eq]
    · ring
  refine Borel.hasSum_zero (lim hb) hβ fun ε hε => ?_
  obtain ⟨S, e, he⟩ := h ε hε
  exact ⟨∑ N ∈ S, e N • U N, by simpa [U] using he, by simpa [mul_sum] using tendsto_finsetSum S fun N _ => (key N).const_mul (e N)⟩

end PCurvatureTheory.Diag
