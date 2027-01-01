import Ising.Shared.ClosedForms.Onsager.CountDer

/-!
# Counting lemma, part 3: operator values of a rational series lie in a window

Let `B g = A` with `A ∈ W(d_A, L_A)` and `B ∈ W(d_B, L_B)`. For a derivation `D` of
`onsager_Ser n m` the identity `B^{k+1} D h = B · D(B^k h) - k · D B · B^k h` shows: if
`B^k h ∈ W(d, L)` and `D` maps `W(d, L)` into `W(d, L + 1)`, then
`B^{k+1} D h ∈ W(d + d_B, L + L_B + 1)`. Iterating over the derivatives in an operator monomial
`t^α δ^a ∂_z^γ` whose entries are at most `N`, and padding with powers of `B`, gives

`B^{S+1} · t^α δ^a ∂_z^γ g ∈ W(N + d_A + S d_B, L_A + S (L_B + 1))`, where `S = (n + m) N`.
-/

namespace Ising3D

/-- For a derivation `D`: `B^{k+1} D h = B · D(B^k h) - k · (D B · B^k h)`. -/
theorem onsager_cnt_der_identity {n m : ℕ}
    (D : Derivation ℂ (onsager_Ser n m) (onsager_Ser n m)) (B h : onsager_Ser n m) (k : ℕ) :
    B ^ (k + 1) * D h = B * D (B ^ k * h) - k • (D B * (B ^ k * h)) := by
  rcases k with _ | k
  · simp
  · rw [Derivation.leibniz, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul, Nat.add_sub_cancel]
    push_cast
    ring

/-- One derivation step: if `B ∈ W(d_B, L_B)`, `D` maps each `W(d, L)` into `W(d, L + 1)` and
`B^k h ∈ W(d, L)`, then `B^{k+1} D h ∈ W(d + d_B, L + L_B + 1)`. -/
theorem onsager_cnt_step {n m : ℕ} (D : Derivation ℂ (onsager_Ser n m) (onsager_Ser n m))
    (hD : ∀ d L (h : onsager_Ser n m), h ∈ onsager_cnt_win d L →
      D h ∈ onsager_cnt_win d (L + 1))
    {B : onsager_Ser n m} {dB LB : ℕ} (hB : B ∈ onsager_cnt_win dB LB)
    {h : onsager_Ser n m} {k d L : ℕ} (hh : B ^ k * h ∈ onsager_cnt_win d L) :
    B ^ (k + 1) * D h ∈ onsager_cnt_win (d + dB) (L + LB + 1) := by
  rw [onsager_cnt_der_identity]
  refine Submodule.sub_mem _ ?_ (nsmul_mem ?_ k)
  · exact onsager_cnt_win_mono (by omega) (by omega) (onsager_cnt_mul_mem hB (hD _ _ _ hh))
  · exact onsager_cnt_win_mono (by omega) (by omega) (onsager_cnt_mul_mem (hD _ _ _ hB) hh)

/-- The bookkeeping predicate after `s` derivation steps:
`B^{s+1} h ∈ W(d_A + s d_B, L_A + s (L_B + 1))`. -/
def onsager_cnt_good {n m : ℕ} (B : onsager_Ser n m) (dA LA dB LB s : ℕ)
    (h : onsager_Ser n m) : Prop :=
  B ^ (s + 1) * h ∈ onsager_cnt_win (dA + s * dB) (LA + s * (LB + 1))

/-- One more derivation step keeps the bookkeeping predicate, with `s` replaced by `s + 1`. -/
theorem onsager_cnt_good_step {n m : ℕ} {B : onsager_Ser n m} {dA LA dB LB : ℕ}
    (hB : B ∈ onsager_cnt_win dB LB) (D : Derivation ℂ (onsager_Ser n m) (onsager_Ser n m))
    (hD : ∀ d L (h : onsager_Ser n m), h ∈ onsager_cnt_win d L →
      D h ∈ onsager_cnt_win d (L + 1))
    {s : ℕ} {h : onsager_Ser n m} (hh : onsager_cnt_good B dA LA dB LB s h) :
    onsager_cnt_good B dA LA dB LB (s + 1) (D h) := by
  have := onsager_cnt_step D hD hB hh
  unfold onsager_cnt_good
  exact onsager_cnt_win_mono (le_of_eq (by ring)) (le_of_eq (by ring)) this

/-- The Euler powers: `δ^a` costs `Σ_i a_i` derivation steps. -/
theorem onsager_cnt_good_eulerPow {n m : ℕ} {B : onsager_Ser n m} {dA LA dB LB : ℕ}
    (hB : B ∈ onsager_cnt_win dB LB) (a : Fin n →₀ ℕ) :
    ∀ s (h : onsager_Ser n m), onsager_cnt_good B dA LA dB LB s h →
      onsager_cnt_good B dA LA dB LB (s + ∑ i, a i) (onsager_eulerPow a h) := by
  induction a using Finsupp.induction_linear with
  | zero =>
    intro s h hh
    simpa [onsager_cnt_eulerPow_zero] using hh
  | add f g hf hg =>
    intro s h hh
    have h1 := hf _ _ (hg s h hh)
    rw [onsager_cnt_eulerPow_add]
    have e : s + ∑ i, (f + g) i = s + ∑ i, g i + ∑ i, f i := by
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      ring
    rwa [e]
  | single i b =>
    intro s h hh
    have hsum : ∑ k, (Finsupp.single i b : Fin n →₀ ℕ) k = b := by
      simp [Finsupp.single_apply]
    rw [hsum]
    clear hsum
    induction b with
    | zero => simpa [onsager_cnt_eulerPow_zero] using hh
    | succ b ih =>
      rw [show b + 1 = 1 + b by ring, Finsupp.single_add, onsager_cnt_eulerPow_add,
        onsager_cnt_eulerPow_single, show s + (1 + b) = s + b + 1 by ring]
      exact onsager_cnt_good_step hB (onsager_cnt_eulerD i)
        (fun _ _ _ h' ↦ onsager_cnt_eulerD_mem' i h') ih

/-- A linear map on Laurent polynomials applied coefficientwise to a series. -/
noncomputable def onsager_cnt_cw {n m : ℕ} (T : Module.End ℂ (onsager_Angle m))
    (h : onsager_Ser n m) : onsager_Ser n m :=
  fun e ↦ T (MvPowerSeries.coeff e h)

/-- The identity map acts trivially coefficientwise. -/
theorem onsager_cnt_cw_one {n m : ℕ} (h : onsager_Ser n m) : onsager_cnt_cw 1 h = h :=
  rfl

/-- Coefficientwise application of a composite is the composite of the applications. -/
theorem onsager_cnt_cw_mul {n m : ℕ} (T T' : Module.End ℂ (onsager_Angle m))
    (h : onsager_Ser n m) :
    onsager_cnt_cw (T * T') h = onsager_cnt_cw T (onsager_cnt_cw T' h) :=
  rfl

/-- Coefficientwise `∂/∂z_j` is the derivation `onsager_cnt_dzD j`. -/
theorem onsager_cnt_cw_dz {n m : ℕ} (j : Fin m) (h : onsager_Ser n m) :
    onsager_cnt_cw (onsager_dz j) h = onsager_cnt_dzD j h :=
  rfl

/-- `(∂/∂z_j)^k` costs `k` derivation steps. -/
theorem onsager_cnt_good_dzPow_aux {n m : ℕ} {B : onsager_Ser n m} {dA LA dB LB : ℕ}
    (hB : B ∈ onsager_cnt_win dB LB) (j : Fin m) (k : ℕ) :
    ∀ s (h : onsager_Ser n m), onsager_cnt_good B dA LA dB LB s h →
      onsager_cnt_good B dA LA dB LB (s + k) (onsager_cnt_cw (onsager_dz j ^ k) h) := by
  induction k with
  | zero =>
    intro s h hh
    rwa [pow_zero, onsager_cnt_cw_one]
  | succ k ih =>
    intro s h hh
    rw [pow_succ', onsager_cnt_cw_mul, onsager_cnt_cw_dz]
    exact onsager_cnt_good_step hB (onsager_cnt_dzD j)
      (fun _ _ _ h' ↦ onsager_cnt_dzD_mem j h') (ih s h hh)

/-- A product `∏_{j ∈ l} (∂/∂z_j)^{γ_j}` costs `Σ_{j ∈ l} γ_j` derivation steps. -/
theorem onsager_cnt_good_list {n m : ℕ} {B : onsager_Ser n m} {dA LA dB LB : ℕ}
    (hB : B ∈ onsager_cnt_win dB LB) (γ : Fin m →₀ ℕ) (l : List (Fin m)) :
    ∀ s (h : onsager_Ser n m), onsager_cnt_good B dA LA dB LB s h →
      onsager_cnt_good B dA LA dB LB (s + (l.map γ).sum)
        (onsager_cnt_cw (l.map fun j ↦ onsager_dz j ^ γ j).prod h) := by
  induction l with
  | nil =>
    intro s h hh
    simp only [List.map_nil, List.prod_nil, List.sum_nil, add_zero, onsager_cnt_cw_one]
    exact hh
  | cons j l ih =>
    intro s h hh
    simp only [List.map_cons, List.prod_cons, List.sum_cons, onsager_cnt_cw_mul]
    have := onsager_cnt_good_dzPow_aux hB j (γ j) _ _ (ih s h hh)
    rwa [show s + (γ j + (l.map γ).sum) = s + (l.map γ).sum + γ j by ring]

/-- Padding with powers of `B`: after `s ≤ S` steps,
`B^{S+1} h ∈ W(d_A + S d_B, L_A + S (L_B + 1))`. -/
theorem onsager_cnt_good_pad {n m : ℕ} {B : onsager_Ser n m} {dA LA dB LB : ℕ}
    (hB : B ∈ onsager_cnt_win dB LB) {s S : ℕ} (hs : s ≤ S) {h : onsager_Ser n m}
    (hh : onsager_cnt_good B dA LA dB LB s h) :
    B ^ (S + 1) * h ∈ onsager_cnt_win (dA + S * dB) (LA + S * (LB + 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  have hp := onsager_cnt_mul_mem (onsager_cnt_pow_mem hB t) hh
  rw [← mul_assoc, ← pow_add] at hp
  rw [show s + t + 1 = t + (s + 1) by ring]
  refine onsager_cnt_win_mono ?_ ?_ hp
  · exact le_of_eq (by ring)
  · have : t * LB + (LA + s * (LB + 1)) + t = LA + (s + t) * (LB + 1) := by ring
    omega

/-- **Window bound for operator values.** If `B g = A` with `A ∈ W(d_A, L_A)` and
`B ∈ W(d_B, L_B)`, then for every operator monomial `t^α δ^a ∂_z^γ` with all entries at most `N`,
`B^{S+1} · t^α δ^a ∂_z^γ g ∈ W(N + d_A + S d_B, L_A + S (L_B + 1))` where `S = (n + m) N`. -/
theorem onsager_cnt_op_mem {n m : ℕ} {g A B : onsager_Ser n m} {dA LA dB LB : ℕ}
    (hBA : B * g = A) (hA : A ∈ onsager_cnt_win dA LA) (hB : B ∈ onsager_cnt_win dB LB)
    {N : ℕ} {α a : Fin n →₀ ℕ} {γ : Fin m →₀ ℕ}
    (hα : ∀ i, α i ≤ N) (ha : ∀ i, a i ≤ N) (hγ : ∀ j, γ j ≤ N) :
    B ^ ((n + m) * N + 1) * onsager_op α a γ g ∈
      onsager_cnt_win (N + dA + (n + m) * N * dB) (LA + (n + m) * N * (LB + 1)) := by
  have h0 : onsager_cnt_good B dA LA dB LB 0 g := by
    unfold onsager_cnt_good
    simpa [hBA] using hA
  have h1 := onsager_cnt_good_list hB γ (List.finRange m) 0 g h0
  have h2 := onsager_cnt_good_eulerPow hB a _ _ h1
  have hl : ((List.finRange m).map γ).sum ≤ m * N := by
    have := List.sum_le_length_nsmul ((List.finRange m).map γ) N (by
      intro x hx
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
      exact hγ j)
    simpa using this
  have hs : ∑ i, a i ≤ n * N := by
    have := Finset.sum_le_card_nsmul Finset.univ (fun i ↦ a i) N (fun i _ ↦ ha i)
    simpa using this
  have hS : 0 + ((List.finRange m).map γ).sum + ∑ i, a i ≤ (n + m) * N := by
    rw [add_mul]
    omega
  have h3 := onsager_cnt_good_pad hB hS h2
  have h4 := onsager_cnt_mul_mem (onsager_cnt_monomial_mem (m := m) hα) h3
  have e : onsager_op α a γ g = MvPowerSeries.monomial α 1 *
      onsager_eulerPow a (onsager_cnt_cw (onsager_dzPow γ) g) := rfl
  rw [e, mul_left_comm]
  refine onsager_cnt_win_mono (le_of_eq (by ring)) (le_of_eq (by ring)) h4

end Ising3D
