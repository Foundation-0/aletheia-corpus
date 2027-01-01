import Ising.Shared.HighField.Operator.Row

/-!
# AOO construction, stage S3: the all-source moments

On the parameter domain `w ∈ [0, 1]`, `|z| ≤ 1/32`, `‖u‖ < 1/3` the moment recursion
`Γ_A = Σ_C F_{i(A), C} Γ_{(A \ {i(A)}) ∪ C}`, `Γ_∅ = 1`, with the lexicographic pivot `i(A)`,
is an affine `ρ`-contraction on bounded families (`ρ = 21/43`). Its solution `aooMoments` (the
limit of the iterates started from zero) satisfies the recursion (`aooMoments_eq`), is bounded
by `ρ` (`norm_aooMoments_le`), and is Lipschitz in `u` with constant `C_Γ = 672/473`
(`norm_aooMoments_sub_le`).

The contraction argument is carried out for an abstract recursion
`Γ_a = Σ_c S a c * Γ'_{nxt a c}`, `Γ'_{none} = 1`, in a Banach algebra, whose rows `S a` have
`ℓ¹` norm at most `ρ < 1`: the iterates `aooMomentIter S nxt m` started from zero stay bounded
by `ρ`, consecutive iterates differ by at most `ρ^{m+1}`, they converge to `aooMomentLim S nxt`
(with the error `ρ^{m+1} / (1 - ρ)` after `m` updates), the limit solves the recursion, and two
recursions whose rows differ by at most `δ` in `ℓ¹` norm have solutions that differ by at most
`δ / (1 - ρ)`.
-/

open Filter Topology

namespace Ising3D

/-! ### The abstract moment recursion -/

section Core

variable {ν γ 𝔸 : Type*} [NormedRing 𝔸] [NormOneClass 𝔸]

omit [NormOneClass 𝔸] in
/-- The zeroth iterate of the moment recursion vanishes. -/
theorem aooMomentIter_zero (S : ν → γ → 𝔸) (nxt : ν → γ → Option ν) (a : ν) :
    aooMomentIter S nxt 0 a = 0 := rfl

omit [NormOneClass 𝔸] in
/-- One update of the moment recursion. -/
theorem aooMomentIter_succ (S : ν → γ → 𝔸) (nxt : ν → γ → Option ν) (m : ℕ) (a : ν) :
    aooMomentIter S nxt (m + 1) a =
      ∑' c : γ, S a c * (nxt a c).elim 1 (aooMomentIter S nxt m) := rfl

/-- The successor component of a family bounded by `1` is bounded by `1` (`Γ'_{none} = 1`). -/
theorem aoo_norm_elim_le {G : ν → 𝔸} (hG : ∀ b, ‖G b‖ ≤ 1) (o : Option ν) :
    ‖o.elim 1 G‖ ≤ 1 := by
  cases o with
  | none => simp
  | some b => exact hG b

omit [NormOneClass 𝔸] in
/-- The successor components of two families that differ by at most `e` differ by at most
`e`. -/
theorem aoo_norm_elim_sub_le {G G' : ν → 𝔸} {e : ℝ} (he : 0 ≤ e) (hG : ∀ b, ‖G b - G' b‖ ≤ e)
    (o : Option ν) : ‖o.elim 1 G - o.elim 1 G'‖ ≤ e := by
  cases o with
  | none => simpa using he
  | some b => exact hG b

variable [CompleteSpace 𝔸]

omit [NormOneClass 𝔸] in
/-- A row of `ℓ¹` norm at most `ρ` applied to a family bounded by `M`: the series converges
and its sum is bounded by `ρ M`. -/
theorem aoo_row_tsum_le {s : γ → 𝔸} {ρ : ℝ} (hs : Summable fun c ↦ ‖s c‖)
    (hρ : ∑' c, ‖s c‖ ≤ ρ) {E : γ → 𝔸} {M : ℝ} (hM : 0 ≤ M) (hE : ∀ c, ‖E c‖ ≤ M) :
    Summable (fun c ↦ s c * E c) ∧ ‖∑' c, s c * E c‖ ≤ ρ * M := by
  have hle : ∀ c, ‖s c * E c‖ ≤ ‖s c‖ * M := fun c ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hE c) (norm_nonneg _))
  have hsn : Summable fun c ↦ ‖s c * E c‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle (hs.mul_right M)
  refine ⟨hsn.of_norm, ?_⟩
  calc ‖∑' c, s c * E c‖ ≤ ∑' c, ‖s c * E c‖ := norm_tsum_le_tsum_norm hsn
    _ ≤ ∑' c, ‖s c‖ * M := hsn.tsum_le_tsum hle (hs.mul_right M)
    _ = (∑' c, ‖s c‖) * M := tsum_mul_right
    _ ≤ ρ * M := mul_le_mul_of_nonneg_right hρ hM

variable {S S' : ν → γ → 𝔸} {nxt : ν → γ → Option ν} {ρ : ℝ}

/-- The iterates of the moment recursion are bounded by `ρ`. -/
theorem norm_aooMomentIter_le (hs : ∀ a, Summable fun c ↦ ‖S a c‖)
    (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) (a : ν) :
    ‖aooMomentIter S nxt m a‖ ≤ ρ := by
  induction m generalizing a with
  | zero => simpa [aooMomentIter_zero] using hρ0
  | succ m ih =>
    rw [aooMomentIter_succ]
    have h := (aoo_row_tsum_le (hs a) (hρ a) zero_le_one
      (fun c ↦ aoo_norm_elim_le (fun b ↦ (ih b).trans hρ1) (nxt a c))).2
    simpa using h

/-- The series of one update of the moment recursion converges. -/
theorem summable_aooMomentIter (hs : ∀ a, Summable fun c ↦ ‖S a c‖)
    (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) (a : ν) :
    Summable fun c ↦ S a c * (nxt a c).elim 1 (aooMomentIter S nxt m) :=
  (aoo_row_tsum_le (hs a) (hρ a) zero_le_one (fun c ↦ aoo_norm_elim_le
    (fun b ↦ (norm_aooMomentIter_le hs hρ hρ0 hρ1 m b).trans hρ1) (nxt a c))).1

/-- Consecutive iterates of the moment recursion differ by at most `ρ^{m+1}`. -/
theorem norm_aooMomentIter_succ_sub_le (hs : ∀ a, Summable fun c ↦ ‖S a c‖)
    (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (m : ℕ) (a : ν) :
    ‖aooMomentIter S nxt (m + 1) a - aooMomentIter S nxt m a‖ ≤ ρ ^ (m + 1) := by
  induction m generalizing a with
  | zero =>
    rw [aooMomentIter_zero, sub_zero, pow_one]
    exact norm_aooMomentIter_le hs hρ hρ0 hρ1 1 a
  | succ m ih =>
    rw [aooMomentIter_succ S nxt (m + 1), aooMomentIter_succ S nxt m,
      ← (summable_aooMomentIter hs hρ hρ0 hρ1 (m + 1) a).tsum_sub
        (summable_aooMomentIter hs hρ hρ0 hρ1 m a)]
    simp only [← mul_sub]
    have h := (aoo_row_tsum_le (hs a) (hρ a) (pow_nonneg hρ0 (m + 1))
      (fun c ↦ aoo_norm_elim_sub_le (pow_nonneg hρ0 (m + 1)) ih (nxt a c))).2
    rwa [← pow_succ'] at h

/-- The iterates of the moment recursion converge to `aooMomentLim` when `ρ < 1`. -/
theorem tendsto_aooMomentIter (hs : ∀ a, Summable fun c ↦ ‖S a c‖)
    (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a : ν) :
    Tendsto (fun m : ℕ ↦ aooMomentIter S nxt m a) atTop (𝓝 (aooMomentLim S nxt a)) := by
  have hc : CauchySeq fun m : ℕ ↦ aooMomentIter S nxt m a := by
    refine cauchySeq_of_le_geometric ρ ρ hρ1 fun m ↦ ?_
    rw [dist_comm, dist_eq_norm, ← pow_succ']
    exact norm_aooMomentIter_succ_sub_le hs hρ hρ0 hρ1.le m a
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- **Iteration error**: after `m` updates the iterate is within `ρ^{m+1} / (1 - ρ)` of the
solution. -/
theorem norm_aooMomentIter_sub_lim_le (hs : ∀ a, Summable fun c ↦ ‖S a c‖)
    (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (m : ℕ) (a : ν) :
    ‖aooMomentIter S nxt m a - aooMomentLim S nxt a‖ ≤ ρ ^ (m + 1) / (1 - ρ) := by
  have h := dist_le_of_le_geometric_of_tendsto ρ ρ hρ1
    (f := fun m : ℕ ↦ aooMomentIter S nxt m a) (fun m ↦ by
      rw [dist_comm, dist_eq_norm, ← pow_succ']
      exact norm_aooMomentIter_succ_sub_le hs hρ hρ0 hρ1.le m a)
    (tendsto_aooMomentIter hs hρ hρ0 hρ1 a) m
  rwa [dist_eq_norm, ← pow_succ'] at h

/-- The solution of the moment recursion is bounded by `ρ`. -/
theorem norm_aooMomentLim_le (hs : ∀ a, Summable fun c ↦ ‖S a c‖)
    (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a : ν) :
    ‖aooMomentLim S nxt a‖ ≤ ρ :=
  le_of_tendsto' (tendsto_aooMomentIter hs hρ hρ0 hρ1 a).norm
    fun m ↦ norm_aooMomentIter_le hs hρ hρ0 hρ1.le m a

/-- **The limit solves the moment recursion**:
`Γ_a = Σ_c S a c * Γ'_{nxt a c}` with `Γ'_{none} = 1`. -/
theorem aooMomentLim_eq (hs : ∀ a, Summable fun c ↦ ‖S a c‖)
    (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a : ν) :
    aooMomentLim S nxt a = ∑' c : γ, S a c * (nxt a c).elim 1 (aooMomentLim S nxt) := by
  have h1 : Tendsto (fun m : ℕ ↦ aooMomentIter S nxt (m + 1) a) atTop
      (𝓝 (aooMomentLim S nxt a)) :=
    (tendsto_aooMomentIter hs hρ hρ0 hρ1 a).comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun m : ℕ ↦ aooMomentIter S nxt (m + 1) a) atTop
      (𝓝 (∑' c : γ, S a c * (nxt a c).elim 1 (aooMomentLim S nxt))) := by
    simp only [aooMomentIter_succ]
    refine tendsto_tsum_of_dominated_convergence (bound := fun c ↦ ‖S a c‖) (hs a)
      (fun c ↦ ?_) (Eventually.of_forall fun m c ↦ ?_)
    · refine Tendsto.const_mul _ ?_
      cases nxt a c with
      | none => exact tendsto_const_nhds
      | some b => exact tendsto_aooMomentIter hs hρ hρ0 hρ1 b
    · refine (norm_mul_le _ _).trans ?_
      have h := aoo_norm_elim_le (G := aooMomentIter S nxt m)
        (fun b ↦ (norm_aooMomentIter_le hs hρ hρ0 hρ1.le m b).trans hρ1.le) (nxt a c)
      exact mul_le_of_le_one_right (norm_nonneg _) h
  exact tendsto_nhds_unique h1 h2

/-- The iterates of two moment recursions with the same successor map whose rows differ by at
most `δ` in `ℓ¹` norm differ by at most `δ / (1 - ρ)`. -/
theorem norm_aooMomentIter_sub_le (hs : ∀ a, Summable fun c ↦ ‖S a c‖)
    (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hs' : ∀ a, Summable fun c ↦ ‖S' a c‖)
    (hρ' : ∀ a, ∑' c, ‖S' a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ a, ∑' c, ‖S a c - S' a c‖ ≤ δ) (m : ℕ) (a : ν) :
    ‖aooMomentIter S nxt m a - aooMomentIter S' nxt m a‖ ≤ δ / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := by linarith
  have he : 0 ≤ δ / (1 - ρ) := div_nonneg hδ0 h1ρ.le
  induction m generalizing a with
  | zero => simpa [aooMomentIter_zero] using he
  | succ m ih =>
    have hsd : Summable fun c ↦ ‖S a c - S' a c‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun c ↦ norm_sub_le _ _)
        ((hs a).add (hs' a))
    have hE : ∀ c, ‖(nxt a c).elim 1 (aooMomentIter S nxt m)‖ ≤ 1 := fun c ↦
      aoo_norm_elim_le (fun b ↦ (norm_aooMomentIter_le hs hρ hρ0 hρ1.le m b).trans hρ1.le) _
    obtain ⟨hT1s, hT1⟩ := aoo_row_tsum_le hsd (hδ a) zero_le_one hE
    obtain ⟨hT2s, hT2⟩ := aoo_row_tsum_le (hs' a) (hρ' a) he
      (fun c ↦ aoo_norm_elim_sub_le he ih (nxt a c))
    have hsplit : aooMomentIter S nxt (m + 1) a - aooMomentIter S' nxt (m + 1) a =
        (∑' c, (S a c - S' a c) * (nxt a c).elim 1 (aooMomentIter S nxt m)) +
          ∑' c, S' a c * ((nxt a c).elim 1 (aooMomentIter S nxt m) -
            (nxt a c).elim 1 (aooMomentIter S' nxt m)) := by
      rw [aooMomentIter_succ, aooMomentIter_succ,
        ← (summable_aooMomentIter hs hρ hρ0 hρ1.le m a).tsum_sub
          (summable_aooMomentIter hs' hρ' hρ0 hρ1.le m a), ← hT1s.tsum_add hT2s]
      refine tsum_congr fun c ↦ ?_
      rw [sub_mul, mul_sub]
      abel
    rw [hsplit]
    calc _ ≤ δ * 1 + ρ * (δ / (1 - ρ)) := (norm_add_le _ _).trans (add_le_add hT1 hT2)
      _ = δ / (1 - ρ) := by
          field_simp
          ring

/-- **Stability of the moment recursion**: the solutions of two recursions with the same
successor map whose rows differ by at most `δ` in `ℓ¹` norm differ by at most
`δ / (1 - ρ)`. -/
theorem norm_aooMomentLim_sub_le (hs : ∀ a, Summable fun c ↦ ‖S a c‖)
    (hρ : ∀ a, ∑' c, ‖S a c‖ ≤ ρ) (hs' : ∀ a, Summable fun c ↦ ‖S' a c‖)
    (hρ' : ∀ a, ∑' c, ‖S' a c‖ ≤ ρ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ a, ∑' c, ‖S a c - S' a c‖ ≤ δ) (a : ν) :
    ‖aooMomentLim S nxt a - aooMomentLim S' nxt a‖ ≤ δ / (1 - ρ) :=
  le_of_tendsto' ((tendsto_aooMomentIter hs hρ hρ0 hρ1 a).sub
    (tendsto_aooMomentIter hs' hρ' hρ0 hρ1 a)).norm
    fun m ↦ norm_aooMomentIter_sub_le hs hρ hs' hρ' hρ0 hρ1 hδ0 hδ m a

end Core

/-! ### The moments of the AOO construction -/

/-- The rows of the moment recursion are absolutely summable. -/
theorem aooMomentRow_summable (w : ℝ) (z : ℂ) (u : AooX) (A : AooNE) :
    Summable fun C ↦ ‖aooMomentRow w z u A C‖ :=
  summable_norm_aooSlice _

/-- The `ℓ¹` norm of a row of the moment recursion is the norm of the row `F_{i(A)}`. -/
theorem aooMomentRow_tsum (w : ℝ) (z : ℂ) (u : AooX) (A : AooNE) :
    ∑' C, ‖aooMomentRow w z u A C‖ = ‖aooRow w z u (aooPivot A)‖ :=
  tsum_norm_aooSlice _

/-- On the parameter domain the rows of the moment recursion have `ℓ¹` norm at most
`ρ = 21/43`. -/
theorem aooMomentRow_tsum_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u : AooX} (hu : ‖u‖ < 1 / 3) (A : AooNE) : ∑' C, ‖aooMomentRow w z u A C‖ ≤ 21 / 43 := by
  rw [aooMomentRow_tsum]
  exact norm_aooRow_le hw0 hw1 hz hu _

/-- The successor component of the moment recursion, spelled out. -/
theorem aooMomentNext_elim {𝔸 : Type*} [One 𝔸] (G : AooNE → 𝔸) (A : AooNE)
    (C : Finset AooL2) :
    (aooMomentNext A C).elim 1 G =
      if h : ((A.1.erase (aooPivot A)) ∪ C).Nonempty then
        G ⟨(A.1.erase (aooPivot A)) ∪ C, h⟩ else 1 := by
  unfold aooMomentNext
  split <;> rfl

/-- **[S3] The moment equation**: `Γ_A = Σ_C F_{i(A), C} Γ_{(A \ {i(A)}) ∪ C}` with
`Γ_∅ = 1`; the sum over the outgoing sets `C` converges absolutely in `𝒜`. -/
theorem aooMoments_eq {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u : AooX} (hu : ‖u‖ < 1 / 3) (A : AooNE) :
    aooMoments w z u A = ∑' C : Finset AooL2, aooSlice (aooRow w z u (aooPivot A)) C *
      (if h : ((A.1.erase (aooPivot A)) ∪ C).Nonempty then
        aooMoments w z u ⟨(A.1.erase (aooPivot A)) ∪ C, h⟩ else 1) := by
  have h := aooMomentLim_eq (nxt := aooMomentNext) (aooMomentRow_summable w z u)
    (aooMomentRow_tsum_le hw0 hw1 hz hu) (by norm_num) (by norm_num) A
  simp only [aooMomentNext_elim] at h
  exact h

/-- **[S3]** The moments are bounded by `ρ = 21/43`. -/
theorem norm_aooMoments_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / 32)
    {u : AooX} (hu : ‖u‖ < 1 / 3) (A : AooNE) : ‖aooMoments w z u A‖ ≤ 21 / 43 :=
  norm_aooMomentLim_le (aooMomentRow_summable w z u) (aooMomentRow_tsum_le hw0 hw1 hz hu)
    (by norm_num) (by norm_num) A

/-- **[S3] Lipschitz bound for the moments**, `C_Γ = 672/473`. -/
theorem norm_aooMoments_sub_le {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) {z : ℂ}
    (hz : ‖z‖ ≤ 1 / 32) {u u' : AooX} (hu : ‖u‖ < 1 / 3) (hu' : ‖u'‖ < 1 / 3) (A : AooNE) :
    ‖aooMoments w z u A - aooMoments w z u' A‖ ≤ 672 / 473 * ‖u - u'‖ := by
  have hδ : ∀ B : AooNE, ∑' C, ‖aooMomentRow w z u B C - aooMomentRow w z u' B C‖ ≤
      1344 / 1849 * ‖u - u'‖ := by
    intro B
    have h1 : ∀ C, aooMomentRow w z u B C - aooMomentRow w z u' B C =
        aooSlice (aooRow w z u (aooPivot B) - aooRow w z u' (aooPivot B)) C := fun C ↦
      (aooSlice_sub _ _ C).symm
    simp only [h1]
    rw [tsum_norm_aooSlice]
    exact norm_aooRow_sub_le hw0 hw1 hz hu hu' _
  have h := norm_aooMomentLim_sub_le (nxt := aooMomentNext) (aooMomentRow_summable w z u)
    (aooMomentRow_tsum_le hw0 hw1 hz hu) (aooMomentRow_summable w z u')
    (aooMomentRow_tsum_le hw0 hw1 hz hu') (by norm_num) (by norm_num)
    (mul_nonneg (by norm_num) (norm_nonneg (u - u'))) hδ A
  refine h.trans (le_of_eq ?_)
  norm_num
  ring

end Ising3D
