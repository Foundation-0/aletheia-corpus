module

public import AbcConjecture.Foundations.HadamardValuedLattices

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory.FreshCopies
open HCone Hadamard

section Space
variable {X : Type} [MetricSpace X] [Hadamard X]

theorem proj_closure_mem {D L : Set X} (hC : IsClosedConvexNonempty (closure D)) (hL : IsClosed L) (u : X)
    (h : ∀ y ∈ D, ∃ y' ∈ D, y' ∈ L ∧ dist u y' ≤ dist u y) : proj (closure D) u ∈ L := by
  obtain ⟨hp, angle⟩ := proj_spec hC u
  set p := proj (closure D) u
  obtain ⟨y, hy, lim⟩ := mem_closure_iff_seq_limit.1 hp
  choose y' hD hL' near using fun n => h (y n) (hy n)
  have small : Tendsto (fun n => √(dist u (y n) ^ 2 - dist u p ^ 2)) atTop (𝓝 0) := by
    have := (((tendsto_const_nhds (x := u)).dist lim).pow 2).sub_const (dist u p ^ 2) |>.sqrt
    simpa using this
  refine hL.mem_of_tendsto (tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) ?_ small))
    (.of_forall hL')
  intro n
  refine Real.le_sqrt_of_sq_le ?_
  have h₁ := angle _ (subset_closure (hD n))
  have h₂ := pow_le_pow_left₀ dist_nonneg (near n) 2
  rw [dist_comm (y' n)]
  linarith
end Space

variable {X : Type} [MetricSpace X] [HCone X] [Hadamard X]

theorem dist_proj_sq {K : Set X} (h : IsClosedConvexNonempty K) (hs : ∀ (a : ℝ≥0), ∀ x ∈ K, a • x ∈ K) (z : X) :
    dist z (proj K z) ^ 2 = nrm z ^ 2 - nrm (proj K z) ^ 2 := by
  rw [dist_sq_eq, (ip_proj_variance₂ h hs z).1]; ring

theorem foldr_mem {K : Set X} (h0 : (0 : X) ∈ K) (hb : ∀ x ∈ K, ∀ y ∈ K, x ⊞₂ y ∈ K) {l : List X}
    (hl : ∀ x ∈ l, x ∈ K) : l.foldr (· ⊞₂ ·) 0 ∈ K := by
  induction l with
  | nil => exact h0
  | cons a l ih => exact hb _ (hl a (by simp)) _ (ih fun x hx => hl x (by simp [hx]))

theorem foldr_perm {K : Set X} (h : FlatCone K) {l l' : List X} (e : l.Perm l') (hl : ∀ x ∈ l, x ∈ K) :
    l.foldr (· ⊞₂ ·) 0 = l'.foldr (· ⊞₂ ·) 0 := by
  induction e with
  | nil => rfl
  | cons a _ ih => simp only [List.foldr_cons, ih fun x hx => hl x (by simp [hx])]
  | swap a b l =>
    have ha := hl a (by simp)
    have hb := hl b (by simp)
    have hr := foldr_mem h.zero h.box fun x (hx : x ∈ l) => hl x (by simp [hx])
    simp only [List.foldr_cons]
    rw [← h.assoc hb ha hr, ← h.assoc ha hb hr, box_comm a b]
  | trans e₁ _ ih₁ ih₂ => exact (ih₁ hl).trans (ih₂ fun x hx => hl x (e₁.mem_iff.2 hx))

def Apart (x : ℕ → X) (p : X) : Prop := ∀ N i, ∃ K : Set X, IsClosedConvexNonempty K ∧ (∀ (a : ℝ≥0), ∀ y ∈ K, a • y ∈ K) ∧
  (∀ j ≤ N, j ≠ i → x j ∈ K) ∧ proj K (x i) = p

variable {x : ℕ → X} {p : X} {r : ℝ}

theorem Apart.dist_le (h : Apart x p) (hr : ∀ i, nrm (x i) ≤ r) (i : ℕ) : dist (x i) p ≤ r := by
  obtain ⟨K, hK, hs, -, e⟩ := h 0 i
  obtain ⟨y, hy⟩ := hK.ne
  exact e ▸ (dist_proj_le hK (x i) (by simpa using hs 0 y hy)).trans (hr i)

theorem Apart.mean (h : Apart x p) (hr : ∀ i, nrm (x i) ≤ r) (n : ℕ) :
    dist (indMean x n) p ^ 2 ≤ r ^ 2 / (n + 1) := by
  refine indMean_sq_le n (fun i _ => h.dist_le hr i) fun i _ => ?_
  obtain ⟨K, hK, -, hx, e⟩ := h i (i + 1)
  have := (proj_spec hK (x (i + 1))).2 _ (indMean_mem hK.convex i fun j hj => hx j hj (by omega))
  rw [e] at this
  rw [dist_comm _ p, dist_comm p (x _), dist_comm _ (x _)]
  linarith

variable [Nonempty X]

private theorem weights (N : ℕ) : (∀ i ∈ Finset.range (N + 1), (0 : ℝ) ≤ 1 / (N + 1 : ℝ)) ∧
    ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) = 1 :=
  ⟨fun _ _ => by positivity, by simp; field_simp⟩

private theorem Apart.inner_barycenter_le (h : Apart x p) (hr : ∀ i, nrm (x i) ≤ r) (N : ℕ) {i : ℕ} (hi : i ≤ N) :
    ip (x i) (bary (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) ≤
      ip p (bary (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) + 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := weights N
  obtain ⟨K, hK, hs, hx, e⟩ := h N i
  have hp : p ∈ K := e ▸ proj_mem hK _
  set β := bary (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  set β' := bary (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) (Function.update x i p)
  have mem : β' ∈ K := bary_mem _ _ _ w₀ w₁ hK fun j hj => by
    by_cases hji : j = i
    · simpa [hji] using hp
    · simpa [hji] using hx j (by simpa [Nat.lt_succ_iff] using hj) hji
  have near : dist β β' ≤ r / (N + 1) := by
    refine (dist_bary_bary _ _ _ w₀ w₁ _).trans ?_
    rw [Finset.sum_eq_single i (fun j _ hji => by simp [hji]) (by simp; omega), Function.update_self, mul_comm,
      mul_one_div]
    gcongr
    exact h.dist_le hr i
  have np : nrm p ≤ r := by
    have h₁ := dist_proj_sq hK hs (x i)
    rw [e] at h₁
    exact (le_of_sq_le_sq (by nlinarith [sq_nonneg (dist (x i) p)]) (nrm_nonneg _)).trans (hr i)
  have r₀ : 0 ≤ r := (nrm_nonneg _).trans np
  have h₁ := (ip_proj_variance₂ hK hs (x i)).2 _ mem
  have h₂ := (product_sub_product_le (x i) β β').trans (mul_le_mul (hr i) near dist_nonneg r₀)
  have h₃ := (product_sub_product_le p β' β).trans (mul_le_mul np (dist_comm β β' ▸ near) dist_nonneg r₀)
  rw [e] at h₁
  have : 2 * r ^ 2 / (N + 1) = r * (r / (N + 1)) + r * (r / (N + 1)) := by ring
  linarith

theorem Apart.bary_sq (h : Apart x p) (hr : ∀ i, nrm (x i) ≤ r) (N : ℕ) :
    dist (bary (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) p ^ 2 ≤ 2 * r ^ 2 / (N + 1) := by
  obtain ⟨w₀, w₁⟩ := weights N
  obtain ⟨low, self⟩ := ip_barycenter_variance₂ _ _ x w₀ w₁
  have const : ∀ c : ℝ, ∑ _i ∈ Finset.range (N + 1), 1 / (N + 1 : ℝ) * c = c := fun c => by
    rw [← Finset.sum_mul, w₁, one_mul]
  set β := bary (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x
  have h₁ : nrm β ^ 2 ≤ ip p β + 2 * r ^ 2 / (N + 1) := by
    rw [← self, ← const (ip p β + _)]
    exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (h.inner_barycenter_le hr N (by simpa [Nat.lt_succ_iff] using hi)) (w₀ i hi)
  have h₂ : nrm p ^ 2 ≤ ip β p := by
    refine le_trans (le_of_eq ?_) (low p)
    rw [← const (nrm p ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    obtain ⟨K, hK, hs, -, e⟩ := h N i
    rw [← e, (ip_proj_variance₂ hK hs (x i)).1]
  rw [dist_sq_eq, coneInner_comm p β] at *
  linarith

theorem Apart.tendsto_bary (h : Apart x p) (hr : ∀ i, nrm (x i) ≤ r) :
    Tendsto (fun N : ℕ => bary (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) x) atTop (𝓝 p) := by
  have small : Tendsto (fun N : ℕ => √(2 * r ^ 2 / (N + 1))) atTop (𝓝 0) := by
    have := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2 * r ^ 2)).sqrt
    simpa [div_eq_mul_inv] using this
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun N => Real.le_sqrt_of_sq_le (h.bary_sq hr N)) small)

end AbcFoundations.JetTheory.FreshCopies
