import Ising.Shared.Foundations.Prelude

/-!
# Kronecker's rationality criterion for Hankel determinants

For a sequence `a` in a field and `k, n ∈ ℕ`, `artMerHankel a k n` is the Hankel matrix
`(a_{n+i+j})_{0 ≤ i, j ≤ k}`. Kronecker's criterion (`artMer_kronecker`): if, for some `k`, the
Hankel determinants `det (a_{n+i+j})_{i,j ≤ k}` vanish for all large `n`, then `a` satisfies a
nontrivial linear recurrence `Σ_{j ≤ k} μ_j a_{m+j} = 0` for all large `m`.

Proof by induction on `k`. If the determinants of size `k` (one less) also vanish eventually,
use the induction hypothesis. Otherwise one of them is nonzero at some `N`; then they are nonzero
at every `n ≥ N` (`artMer_hankel_det_ne_zero_succ`, a linear-algebra substitute for the
Desnanot–Jacobi identity), so for `n ≥ N` the windows `w_n, …, w_{n+k}` are independent and
`w_{n+k+1}` lies in their span; a relation `β` killing `w_N, …, w_{N+k+1}` then kills all
`w_m`, `m ≥ N` (`w_m = (a_{m+j})_{j ≤ k+1}`).
-/

noncomputable section

namespace Ising3D

variable {F : Type*} [Field F]

/-- The Hankel matrix `(a_{n+i+j})_{0 ≤ i, j ≤ k}`. -/
def artMerHankel (a : ℕ → F) (k n : ℕ) : Matrix (Fin (k + 1)) (Fin (k + 1)) F :=
  Matrix.of fun i j ↦ a (n + i + j)

/-- `μ` annihilates the Hankel window of size `k + 1` at `n`:
`Σ_{j ≤ k} μ_j a_{n+j+i} = 0` for every `i ≤ k`. -/
def artMerAnn (a : ℕ → F) (k n : ℕ) (μ : ℕ → F) : Prop :=
  ∀ i ≤ k, ∑ j ∈ Finset.range (k + 1), μ j * a (n + j + i) = 0

/-- `μ` is nonzero in the indices `j ≤ k`. -/
def artMerNontriv (k : ℕ) (μ : ℕ → F) : Prop := ∃ j ≤ k, μ j ≠ 0

/-- A Hankel determinant vanishes iff a nontrivial `μ` annihilates the window. -/
theorem artMer_hankel_det_eq_zero_iff (a : ℕ → F) (k n : ℕ) :
    (artMerHankel a k n).det = 0 ↔ ∃ μ, artMerNontriv k μ ∧ artMerAnn a k n μ := by
  classical
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv, hMv⟩
    refine ⟨fun j ↦ if h : j < k + 1 then v ⟨j, h⟩ else 0, ?_, fun i hi ↦ ?_⟩
    · by_contra h
      simp only [artMerNontriv, not_exists, not_and, not_not] at h
      apply hv
      funext j
      have := h j (Nat.lt_succ_iff.mp j.2)
      simpa [j.2] using this
    · have := congrFun hMv ⟨i, Nat.lt_succ_of_le hi⟩
      simp only [Matrix.mulVec, dotProduct, artMerHankel, Matrix.of_apply, Pi.zero_apply] at this
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦ (if h : j < k + 1 then v ⟨j, h⟩ else 0) *
        a (n + j + i))]
      rw [← this]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [j.2, ↓reduceDIte, Fin.eta]
      rw [mul_comm, add_right_comm]
  · rintro ⟨μ, ⟨j₀, hj₀, hμ⟩, hann⟩
    refine ⟨fun j ↦ μ j, fun h ↦ hμ ?_, ?_⟩
    · exact congrFun h ⟨j₀, Nat.lt_succ_of_le hj₀⟩
    · funext i
      have := hann i (Nat.lt_succ_iff.mp i.2)
      simp only [Matrix.mulVec, dotProduct, artMerHankel, Matrix.of_apply, Pi.zero_apply]
      rw [← this, ← Fin.sum_univ_eq_sum_range (fun j ↦ μ j * a (n + j + i))]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, add_right_comm]

/-- **Propagation of nonvanishing.** If `det H_{k+1}(m) = 0` and `det H_k(m+1) ≠ 0`, then
`det H_k(m+2) ≠ 0`. -/
theorem artMer_hankel_det_ne_zero_succ (a : ℕ → F) (k m : ℕ)
    (h1 : (artMerHankel a (k + 1) m).det = 0) (h2 : (artMerHankel a k (m + 1)).det ≠ 0) :
    (artMerHankel a k (m + 2)).det ≠ 0 := by
  intro h3
  rw [artMer_hankel_det_eq_zero_iff] at h1 h3
  obtain ⟨β, ⟨jβ, hjβ, hβ⟩, hβann⟩ := h1
  obtain ⟨μ, ⟨jμ, hjμ, hμ⟩, hμann⟩ := h3
  have hind : ∀ ν, artMerNontriv k ν → ¬ artMerAnn a k (m + 1) ν := fun ν hν hann ↦
    h2 ((artMer_hankel_det_eq_zero_iff a k (m + 1)).mpr ⟨ν, hν, hann⟩)
  -- the relation `μ` (window at `m + 2`), row `i`
  have hμrow : ∀ i ≤ k, ∑ j ∈ Finset.range k, μ j * a (m + 2 + j + i) =
      -(μ k * a (m + 2 + k + i)) := fun i hi ↦ by
    have := hμann i hi
    rw [Finset.sum_range_succ] at this
    exact eq_neg_of_add_eq_zero_left this
  -- the relation `β` (window at `m`), row `i + 1`, rewritten at `m + 1`
  have hβrow : ∀ i ≤ k, ∑ j ∈ Finset.range (k + 1), β j * a (m + 1 + j + i) =
      -(β (k + 1) * a (m + 2 + k + i)) := fun i hi ↦ by
    have := hβann (i + 1) (by omega)
    rw [Finset.sum_range_succ] at this
    have e1 : ∀ j, m + j + (i + 1) = m + 1 + j + i := fun j ↦ by omega
    simp only [e1] at this
    rw [show m + 1 + (k + 1) + i = m + 2 + k + i by omega] at this
    exact eq_neg_of_add_eq_zero_left this
  -- `μ_k ≠ 0`
  have hμk : μ k ≠ 0 := by
    intro h0
    refine hind (fun j ↦ if j = 0 then 0 else μ (j - 1)) ?_ fun i hi ↦ ?_
    · have hjk : jμ < k := lt_of_le_of_ne hjμ fun h ↦ hμ (by rw [h]; exact h0)
      exact ⟨jμ + 1, by omega, by simpa using hμ⟩
    · simp only [Finset.sum_range_succ', Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
        zero_mul, add_zero]
      rw [show (∑ j ∈ Finset.range k, μ j * a (m + 1 + (j + 1) + i)) =
        ∑ j ∈ Finset.range k, μ j * a (m + 2 + j + i) from
          Finset.sum_congr rfl fun j _ ↦ by rw [show m + 1 + (j + 1) + i = m + 2 + j + i by omega],
        hμrow i hi, h0, zero_mul, neg_zero]
  -- `β_0 ≠ 0`
  have hβ0 : β 0 ≠ 0 := by
    intro h0
    refine hind (fun j ↦ β (j + 1)) ?_ fun i hi ↦ ?_
    · have hj0 : jβ ≠ 0 := fun h ↦ hβ (by rw [h]; exact h0)
      refine ⟨jβ - 1, by omega, ?_⟩
      show β (jβ - 1 + 1) ≠ 0
      rwa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hj0)]
    · have := hβann i (by omega)
      rw [Finset.sum_range_succ', h0, zero_mul, add_zero] at this
      rw [← this]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [show m + 1 + j + i = m + (j + 1) + i by omega]
  -- the combination `ν = μ_k β - β_{k+1} (shifted μ)` annihilates the window at `m + 1`
  refine hind (fun j ↦ μ k * β j - β (k + 1) * (if j = 0 then 0 else μ (j - 1)))
    ⟨0, Nat.zero_le _, by simpa using mul_ne_zero hμk hβ0⟩ fun i hi ↦ ?_
  simp only [sub_mul, Finset.sum_sub_distrib, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum, hβrow i hi, Finset.sum_range_succ']
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, zero_mul, add_zero]
  rw [show (∑ j ∈ Finset.range k, μ j * a (m + 1 + (j + 1) + i)) =
    ∑ j ∈ Finset.range k, μ j * a (m + 2 + j + i) from
      Finset.sum_congr rfl fun j _ ↦ by rw [show m + 1 + (j + 1) + i = m + 2 + j + i by omega],
    hμrow i hi]
  ring

/-- **Kronecker's criterion.** If `det (a_{n+i+j})_{i,j ≤ k} = 0` for all `n ≥ n₀`, then some
`μ`, nonzero in the indices `≤ k`, satisfies `Σ_{j ≤ k} μ_j a_{m+j} = 0` for all large `m`. -/
theorem artMer_kronecker (k : ℕ) : ∀ (a : ℕ → F) (n₀ : ℕ),
    (∀ n ≥ n₀, (artMerHankel a k n).det = 0) →
      ∃ μ : ℕ → F, artMerNontriv k μ ∧ ∃ N, ∀ m ≥ N,
        ∑ j ∈ Finset.range (k + 1), μ j * a (m + j) = 0 := by
  induction k with
  | zero =>
    intro a n₀ h
    refine ⟨fun _ ↦ 1, ⟨0, le_rfl, one_ne_zero⟩, n₀, fun m hm ↦ ?_⟩
    have := (artMer_hankel_det_eq_zero_iff a 0 m).mp (h m hm)
    obtain ⟨μ, ⟨j, hj, hμ⟩, hann⟩ := this
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    have := hann 0 le_rfl
    simp only [zero_add, Finset.sum_range_one, add_zero] at this
    simpa using (mul_eq_zero.mp this).resolve_left hμ
  | succ k ih =>
    intro a n₀ h
    by_cases hA : ∃ n₁, ∀ n ≥ n₁, (artMerHankel a k n).det = 0
    · -- the smaller determinants vanish eventually: induction hypothesis
      obtain ⟨n₁, hn₁⟩ := hA
      obtain ⟨μ, ⟨j, hj, hμ⟩, N, hN⟩ := ih a n₁ hn₁
      refine ⟨fun j ↦ if j ≤ k then μ j else 0, ⟨j, by omega, by simpa [hj] using hμ⟩, N,
        fun m hm ↦ ?_⟩
      rw [Finset.sum_range_succ]
      simp only [show ¬ (k + 1 ≤ k) by omega, ↓reduceIte, zero_mul, add_zero]
      refine (Finset.sum_congr rfl fun j hj ↦ ?_).trans (hN m hm)
      simp only [Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), ↓reduceIte]
    · push Not at hA
      obtain ⟨N, hN, hNdet⟩ := hA (n₀ + 1)
      -- nonvanishing propagates
      have hprop : ∀ n ≥ N, (artMerHankel a k n).det ≠ 0 := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => exact hNdet
        | succ n hn ihn =>
          obtain ⟨p, rfl⟩ : ∃ p, n = p + 1 := ⟨n - 1, by omega⟩
          exact artMer_hankel_det_ne_zero_succ a k p (h p (by omega)) ihn
      -- the relation at `N` and its extension
      obtain ⟨β, hβ, hβann⟩ := (artMer_hankel_det_eq_zero_iff a (k + 1) N).mp (h N (by omega))
      refine ⟨β, hβ, N, fun m hm ↦ ?_⟩
      induction m using Nat.strong_induction_on with
      | _ m ihm =>
        by_cases hmN : m ≤ N + (k + 1)
        · have := hβann (m - N) (by omega)
          rw [← this]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [show N + j + (m - N) = m + j by omega]
        · -- `w_m` is a combination of `w_{n}, …, w_{n+k}`, `n = m - (k + 1)`
          set n := m - (k + 1) with hn
          have hnN : N ≤ n := by omega
          obtain ⟨γ, hγ, hγann⟩ := (artMer_hankel_det_eq_zero_iff a (k + 1) n).mp (h n (by omega))
          have hγk : γ (k + 1) ≠ 0 := by
            intro h0
            refine hprop n hnN ((artMer_hankel_det_eq_zero_iff a k n).mpr ⟨γ, ?_, fun i hi ↦ ?_⟩)
            · obtain ⟨j, hj, hγj⟩ := hγ
              have hjk : j ≠ k + 1 := fun e ↦ hγj (by rw [e]; exact h0)
              exact ⟨j, by omega, hγj⟩
            · have := hγann i (by omega)
              rwa [Finset.sum_range_succ, h0, zero_mul, add_zero] at this
          have hprev : ∀ j ≤ k, ∑ i ∈ Finset.range (k + 2), β i * a (n + j + i) = 0 :=
            fun j hj ↦ ihm (n + j) (by omega) (by omega)
          have key : γ (k + 1) * ∑ i ∈ Finset.range (k + 2), β i * a (m + i) = 0 := by
            rw [Finset.mul_sum]
            have e : ∀ i ∈ Finset.range (k + 2), γ (k + 1) * (β i * a (m + i)) =
                -(β i * ∑ j ∈ Finset.range (k + 1), γ j * a (n + j + i)) := by
              intro i hi
              have := hγann i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
              rw [Finset.sum_range_succ] at this
              rw [show n + (k + 1) + i = m + i by omega] at this
              rw [mul_left_comm, eq_neg_of_add_eq_zero_right this]
              ring
            rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib, neg_eq_zero]
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            have hj' := hprev j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
            calc ∑ i ∈ Finset.range (k + 2), β i * (γ j * a (n + j + i))
                = γ j * ∑ i ∈ Finset.range (k + 2), β i * a (n + j + i) := by
                  rw [Finset.mul_sum]
                  exact Finset.sum_congr rfl fun i _ ↦ by ring
              _ = 0 := by rw [hj', mul_zero]
          exact (mul_eq_zero.mp key).resolve_left hγk

end Ising3D
