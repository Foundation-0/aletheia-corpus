import PCurvature.Units.GaussDworkTraceFormula.DecayingSeries
import PCurvature.Units.Defs
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

noncomputable section
namespace PCurvatureTheory.Diag.Gauss
open PowerSeries Finset Filter Topology
variable {p : ℕ} [hp : Fact p.Prime] {θ : ℂ_[p]⟦X⟧} {ρ : ℂ_[p]}

def read (b : Bool) : List (Unit → Fin p) → ℕ
  | [] => 0
  | d :: w => p * read b w + (cond b (d ()).rev (d ()) : Fin p)

theorem read_false (w : List (Unit → Fin p)) : read false w = val w () := by
  induction w with
  | nil => rfl
  | cons d w ih => simp [read, ih, val, Nat.ofDigits_cons, add_comm]

theorem read_add (w : List (Unit → Fin p)) : read true w + val w () + 1 = p ^ w.length := by
  rw [← read_false]
  induction w with
  | nil => rfl
  | cons d w ih =>
    have := (d ()).2
    simp only [read, cond, Fin.val_rev, List.length_cons, pow_succ', ← ih, mul_add]; omega

variable (h0 : ρ ≠ 0) (h1 : ‖ρ‖ < 1) (hθ : Decay ‖ρ‖ θ) (b : Bool)

abbrev dwork (κ : ℂ_[p]) : Machine p Unit where
  I := ℕ
  ψ d i j := κ * (ρ ^ i * coeff (p * j + (cond b (d ()).rev (d ()) : Fin p)) (X ^ i * θ) / ρ ^ j)
  bound j := ‖κ‖ * ‖ρ‖ ^ j
  tendsto_bound := ((summable_geometric_of_lt_one (norm_nonneg ρ) h1).mul_left _).tendsto_cofinite_zero
  norm_le d i j := by
    have h : Decay ‖ρ‖ (C ρ * X) := fun m => by rw [coeff_C_mul, coeff_X]; split_ifs <;> simp [*]
    rw [norm_mul, norm_div, ← coeff_C_mul, ← mul_assoc, map_pow, ← mul_pow]; gcongr
    rw [div_le_iff₀ (by simp [h0]), norm_pow, ← pow_add]
    exact ((h.pow i).mul hθ _).trans (pow_le_pow_of_le_one (norm_nonneg _) h1.le (le_add_right (by nlinarith [hp.out.two_le])))

theorem dwork_word (κ : ℂ_[p]) (w) (i j : ℕ) : (dwork h0 h1 hθ b κ).word w i j =
    κ ^ w.length * (ρ ^ i / ρ ^ j) * coeff (p ^ w.length * j + read b w) (X ^ i * tower p θ w.length) := by
  induction w generalizing i with
  | nil => by_cases h : i = j <;> simp [Machine.word, read, tower, coeff_X_pow, h, h0, eq_comm (a := j)]
  | cons d w ih =>
    rw [Machine.word, read, List.length_cons, tower, pow_succ' p, mul_assoc p, ← add_assoc, ← mul_add, ← mul_assoc (X ^ i),
      coeff_mul_expand _ _ _ _ (Fin.is_lt _), ← tsum_mul_left]
    refine tsum_congr fun m : ℕ => ?_
    rw [ih, pow_succ]; dsimp only; field_simp

variable (c1 : constantCoeff θ = 1) (hv : ∀ n τ, ‖τ‖ ≤ 1 → τ ^ p ^ n = τ → value (tower p θ n) τ ^ p = 1) {c : ℕ} (hc : c ≤ p)
include h0 h1 hθ c1 hv hc

theorem dwork_integral : (dwork h0 h1 hθ b (c / p)).Integral := by
  refine ⟨1, 3, fun n hn => ?_⟩
  have q1 := Nat.one_lt_pow hn.ne' hp.out.one_lt
  obtain ⟨q, hq⟩ : ∃ q, p ^ n = q + 1 := ⟨p ^ n - 1, by omega⟩
  have q0 : NeZero q := ⟨by omega⟩
  obtain ⟨ω, hω⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ_[p] q
  have fix (t : ℕ) : (ω ^ t) ^ p ^ n = ω ^ t := by rw [pow_right_comm, hq, pow_succ, hω.pow_eq_one, one_mul]
  let τ (t : Fin q × Bool) := cond t.2 (ω ^ (t.1 : ℕ)) 0
  have hτ (t) : τ t ^ p ^ n = τ t := by rcases t with ⟨t, _ | _⟩ <;> simp [τ, fix, hp.out.ne_zero]
  refine ⟨Fin (c ^ n) × Fin q × Bool, inferInstance, fun t => cond t.2.2 (value (tower p θ n) (τ t.2)) (-1),
    fun t _ => cond b (τ t.2) 1, fun t _ => cond b 1 (τ t.2), ?_, ?_, by cases b <;> simp [hτ], fun w hw => ?_⟩
  · simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, pow_three]; gcongr <;> omega
  · rintro ⟨_, t, _ | _⟩
    · simp
    · simp [τ, pow_mul', hv n _ (by rw [norm_pow, (hω.isOfFinOrder q0.1).norm_eq_one, one_pow]) (fix t)]
  have t0 (n) : constantCoeff (tower p θ n) = 1 := by induction n <;> simp [tower, *]
  have hr := read_add w
  have hf := read_false w
  rw [hw] at hr
  have key := (Over.tower (q := p) ⟨_, h1, hθ⟩ n).progression (t0 n) hω q0.1 (a := read b w) (b := read (!b) w) (by cases b <;> simp <;> omega)
  have e (i : ℕ) : p ^ n * i + read b w = q * i + read b w + i := by rw [hq]; ring
  have q' : (p : ℂ_[p]) ^ n - 1 = q := by rw [← Nat.cast_pow, hq]; simp
  have p0 : (p : ℂ_[p]) ≠ 0 := mod_cast hp.out.ne_zero
  trans c ^ n * (q * ∑' i, coeff (q * i + read b w) (tower p θ n))
  · simp only [dwork_word, hw, e, coeff_X_pow_mul, div_self (pow_ne_zero _ h0), tsum_mul_left, q', div_pow]; field_simp
  · rw [key, show p ^ n - 1 = read true w + val w () by omega]
    cases b <;> simp [Fintype.sum_prod_type, τ, hf, sub_eq_add_neg]

theorem geo_dwork {f : ℕ → ℂ_[p]} (v ℓ : ℕ → ℂ_[p]) (v0 : Tendsto (fun i => v i / ρ ^ i) atTop (𝓝 0)) (hℓ : ∃ C, ∀ j, ‖ρ ^ j * ℓ j‖ ≤ C)
    (h : ∀ n N a, a + N + 1 = p ^ n →
      f N = ∑' i, v i * ((c / p) ^ n * ∑' j, coeff (p ^ n * j + cond b a N) (X ^ i * tower p θ n) * ℓ j)) : Geo f := by
  change Automatic (σ := Unit) fun N => f (N ())
  refine ⟨dwork h0 h1 hθ b (c / p), fun i : ℕ => v i / ρ ^ i, _, dwork_integral h0 h1 hθ b c1 hv hc, Nat.cofinite_eq_atTop ▸ v0, hℓ, fun w => ?_⟩
  refine (h _ _ _ (read_add w)).trans (tsum_congr fun i => ?_)
  simp only [← tsum_mul_left, dwork_word, show cond b (read true w) (val w ()) = read b w by cases b <;> simp [read_false]]
  exact tsum_congr fun j => by field_simp

end PCurvatureTheory.Diag.Gauss
