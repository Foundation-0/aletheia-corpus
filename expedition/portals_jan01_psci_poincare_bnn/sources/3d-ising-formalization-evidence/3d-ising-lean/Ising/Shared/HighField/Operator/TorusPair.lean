import Ising.Shared.HighField.Operator.Moments
import Ising.Shared.HighField.Operator.TorusRow

/-!
# AOO construction, stage S6 (finite torus): pairing identity, zero-freeness, moments

For an incoming configuration `n` and a potential `U = aooPotOf L Uh` on the layer torus, the
weights `e^{U(ξ)} ∏_{i ∈ ξ} α_i(n)` (`aooTorusWt`) define the unnormalised moments
`M_A(n) = Σ_{ξ ⊇ A} e^{U(ξ)} α(n)^ξ` (`aooTorusM`), with `M_∅ = Z_L(U; n)`.

* `aooTorusM_pairing` ((4.1) of the source): pairing the terms `ξ ∌ i` and `ξ ∪ {i}`, whose
  ratio is `Y_i = α_i e^{H_i}`, gives `M_A = Σ_C F_{i,C}(n) M_{(A \ {i}) ∪ C}` for every
  `i ∈ A`, with the outgoing coefficients `F_{i,C}` of the row `aooTorusRow`;
* `aooZL_ne_zero_of_norm_aooTorusH_le` (zero-freeness, (4.2)): the rows have `ℓ¹` norm at most
  `ρ = 21/43 < 1`, so if `M_∅ = Z_L` vanished, all `M_A` would vanish, contradicting
  `Σ_A (-1)^{|A|} M_A = e^{U(∅)} ≠ 0` (`aooTorus_sum_neg_one_pow_mul_M`);
* `aooTorusMoments`: the solution, in the incoming algebra of the torus, of the moment
  recursion with a pivot selector `p`; it is bounded by `ρ`, Lipschitz in `Uh`, and
  `M_A(n) = Z_L(n) Γ_A(n)` for every valid selector (`aooTorusM_eq_aooZL_mul`): the exact
  moments satisfy every pivot identity.
-/

open Finset

namespace Ising3D

/-! ### Finite combinatorial helpers -/

/-- A sum over all subsets of a finite type of terms supported on the subsets of `ξ` is the sum
over the powerset of `ξ`. -/
theorem aooTorus_sum_ite_subset {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (ξ : Finset α) (f : Finset α → M) :
    ∑ C : Finset α, (if C ⊆ ξ then f C else 0) = ∑ C ∈ ξ.powerset, f C := by
  rw [← Finset.sum_filter]
  congr 1
  ext C
  simp

/-- Splitting a sum over all subsets of a finite type according to whether they contain `i`:
`Σ_ξ G(ξ) = Σ_{ξ ∌ i} (G(ξ) + G(ξ ∪ {i}))`. -/
theorem aooTorus_sum_eq_sum_powerset_erase {α M : Type*} [Fintype α] [DecidableEq α]
    [AddCommMonoid M] (i : α) (G : Finset α → M) :
    ∑ ξ : Finset α, G ξ = ∑ ξ ∈ (univ.erase i).powerset, (G ξ + G (insert i ξ)) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_powerset_insert (Finset.notMem_erase i _),
    Finset.insert_erase (Finset.mem_univ i), Finset.powerset_univ]

/-- **Maximum principle for a strict contraction**: a complex family on a finite type, each
value of which either vanishes or is a combination `Σ_c F_c D_{s(c)}` of values of the family
with coefficients of `ℓ¹` norm at most `ρ < 1`, vanishes identically. -/
theorem aooTorus_eq_zero_of_contraction {κ γ : Type*} [Fintype κ] [Nonempty κ] [Fintype γ]
    {D : κ → ℂ} {ρ : ℝ} (hρ : ρ < 1)
    (h : ∀ a, D a = 0 ∨ ∃ (F : γ → ℂ) (s : γ → κ),
      ∑ c, ‖F c‖ ≤ ρ ∧ D a = ∑ c, F c * D (s c)) (a : κ) : D a = 0 := by
  obtain ⟨a₀, -, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun a ↦ ‖D a‖) Finset.univ_nonempty
  have h0 : D a₀ = 0 := by
    rcases h a₀ with h | ⟨F, s, hF, hD⟩
    · exact h
    · have hle : ‖D a₀‖ ≤ ρ * ‖D a₀‖ := by
        calc ‖D a₀‖ = ‖∑ c, F c * D (s c)‖ := by rw [← hD]
          _ ≤ ∑ c, ‖F c * D (s c)‖ := norm_sum_le _ _
          _ ≤ ∑ c, ‖F c‖ * ‖D a₀‖ := Finset.sum_le_sum fun c _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (hmax (s c) (Finset.mem_univ _)) (norm_nonneg _)
          _ = (∑ c, ‖F c‖) * ‖D a₀‖ := (Finset.sum_mul _ _ _).symm
          _ ≤ ρ * ‖D a₀‖ := mul_le_mul_of_nonneg_right hF (norm_nonneg _)
      refine norm_le_zero_iff.1 (le_of_not_gt fun hpos ↦ ?_)
      nlinarith [mul_pos (sub_pos.2 hρ) hpos]
  have h1 := hmax a (Finset.mem_univ _)
  rw [h0, norm_zero] at h1
  exact norm_le_zero_iff.1 h1

variable (L : ℕ) [NeZero L]

/-- The weight `e^{U(ξ)} ∏_{i ∈ ξ} α_i(n)` of the outgoing configuration `ξ`. -/
noncomputable def aooTorusWt (w : ℝ) (z : ℂ) (U : Finset (AooTL L) → ℂ)
    (n ξ : Finset (AooTL L)) : ℂ :=
  Complex.exp (U ξ) * ∏ i ∈ ξ, aooAlphaL L w z i n

/-- The layer partition function is the sum of the weights. -/
theorem aooZL_eq_sum_aooTorusWt (w : ℝ) (z : ℂ) (U : Finset (AooTL L) → ℂ)
    (n : Finset (AooTL L)) :
    aooZL L w z U n = ∑ ξ : Finset (AooTL L), aooTorusWt L w z U n ξ := rfl

/-- The unnormalised moments `M_A(n) = Σ_{ξ ⊇ A} e^{U(ξ)} ∏_{i ∈ ξ} α_i(n)`. -/
noncomputable def aooTorusM (w : ℝ) (z : ℂ) (U : Finset (AooTL L) → ℂ)
    (n A : Finset (AooTL L)) : ℂ :=
  ∑ ξ : Finset (AooTL L), if A ⊆ ξ then aooTorusWt L w z U n ξ else 0

/-- The empty moment is the layer partition function. -/
theorem aooTorusM_empty (w : ℝ) (z : ℂ) (U : Finset (AooTL L) → ℂ) (n : Finset (AooTL L)) :
    aooTorusM L w z U n ∅ = aooZL L w z U n := by
  simp [aooTorusM, aooZL_eq_sum_aooTorusWt]

omit [NeZero L] in
/-- Adding a site `i ∉ ξ` to the outgoing configuration multiplies the weight by
`α_i(n) e^{U(ξ ∪ {i}) - U(ξ)}`. -/
theorem aooTorusWt_insert (w : ℝ) (z : ℂ) (U : Finset (AooTL L) → ℂ) (n : Finset (AooTL L))
    {i : AooTL L} {ξ : Finset (AooTL L)} (hi : i ∉ ξ) :
    aooTorusWt L w z U n (insert i ξ) = aooTorusWt L w z U n ξ *
      (aooAlphaL L w z i n * Complex.exp (U (insert i ξ) - U ξ)) := by
  have h : Complex.exp (U (insert i ξ)) =
      Complex.exp (U ξ) * Complex.exp (U (insert i ξ) - U ξ) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  unfold aooTorusWt
  rw [Finset.prod_insert hi, h]
  ring

/-- **Möbius identity** ((4.2) of the source): `Σ_A (-1)^{|A|} M_A(n) = e^{U(∅)}` (only the
empty outgoing configuration survives). -/
theorem aooTorus_sum_neg_one_pow_mul_M (w : ℝ) (z : ℂ) (U : Finset (AooTL L) → ℂ)
    (n : Finset (AooTL L)) :
    ∑ A : Finset (AooTL L), (-1 : ℂ) ^ A.card * aooTorusM L w z U n A = Complex.exp (U ∅) := by
  have key : ∀ ξ : Finset (AooTL L), ∑ A : Finset (AooTL L),
      (-1 : ℂ) ^ A.card * (if A ⊆ ξ then aooTorusWt L w z U n ξ else 0) =
        if ξ = ∅ then aooTorusWt L w z U n ξ else 0 := by
    intro ξ
    have h1 : ∑ A ∈ ξ.powerset, (-1 : ℂ) ^ A.card = if ξ = ∅ then 1 else 0 := by
      exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (Finset.sum_powerset_neg_one_pow_card (x := ξ))
    simp only [mul_ite, mul_zero]
    rw [aooTorus_sum_ite_subset ξ, ← Finset.sum_mul, h1]
    split_ifs <;> simp
  unfold aooTorusM
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [key, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp [aooTorusWt]

/-- Summation by parts: `Σ_ξ V(ξ) e^{U(ξ)} α(n)^ξ = Σ_A Vh_A M_A(n)` for `V = aooPotOf L Vh`
(the derivative of `Z_L` in the direction `V`). -/
theorem aooTorus_sum_potOf_mul_wt (w : ℝ) (z : ℂ) (U Vh : Finset (AooTL L) → ℂ)
    (n : Finset (AooTL L)) :
    ∑ ξ : Finset (AooTL L), aooPotOf L Vh ξ * aooTorusWt L w z U n ξ =
      ∑ A : Finset (AooTL L), Vh A * aooTorusM L w z U n A := by
  unfold aooPotOf aooTorusM
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ξ _ ↦ ?_
  simp only [mul_ite, mul_zero]
  rw [aooTorus_sum_ite_subset ξ]

section Pairing

variable {L} {w : ℝ} {z : ℂ} {Uh Uh' : Finset (AooTL L) → ℂ}

/-- **Pairing identity** ((4.1) of the source): for `i ∈ A`,
`M_A(n) = Σ_C F_{i,C}(n) M_{(A \ {i}) ∪ C}(n)`, where `F_{i,C}(n)` is the value at `n` of the
outgoing coefficient `C` of the row `F_i`. -/
theorem aooTorusM_pairing (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32) {i : AooTL L}
    (hH : ‖aooTorusH L Uh i‖ ≤ 1 / 3) {A : Finset (AooTL L)} (hi : i ∈ A)
    (n : Finset (AooTL L)) :
    aooTorusM L w z (aooPotOf L Uh) n A = ∑ C : Finset (AooTL L),
      aooWl1Eval n (aooWl1Slice (aooTorusRow L w z Uh i) C) *
        aooTorusM L w z (aooPotOf L Uh) n (A.erase i ∪ C) := by
  -- the values of `Y_i` and of the row `F_i = Y_i / (1 + Y_i)`
  have hY : ∀ ξ : Finset (AooTL L), aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i) =
      aooAlphaL L w z i n *
        Complex.exp (aooPotOf L Uh (insert i ξ) - aooPotOf L Uh (ξ.erase i)) :=
    fun ξ ↦ aooWl1Eval_aooTorusRowY w z Uh i ξ n
  have hY1 : ∀ ξ : Finset (AooTL L),
      1 + aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i) ≠ 0 := by
    intro ξ h0
    have h1 := norm_aooWl1Eval_aooTorusRowY_le hw0 hw1 hz hH ξ n
    rw [eq_neg_of_add_eq_zero_right h0, norm_neg, norm_one] at h1
    norm_num at h1
  have hg : ∀ ξ : Finset (AooTL L), aooWl1Eval (ξ, n) (aooTorusRow L w z Uh i) =
      aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i) /
        (1 + aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i)) :=
    fun ξ ↦ aooWl1Eval_aooTorusRow hw0 hw1 hz hH ξ n
  -- the right-hand side as a sum over the outgoing configurations
  have hR : ∑ C : Finset (AooTL L), aooWl1Eval n (aooWl1Slice (aooTorusRow L w z Uh i) C) *
        aooTorusM L w z (aooPotOf L Uh) n (A.erase i ∪ C) =
      ∑ ξ : Finset (AooTL L), if A.erase i ⊆ ξ then
        aooTorusWt L w z (aooPotOf L Uh) n ξ *
          aooWl1Eval (ξ, n) (aooTorusRow L w z Uh i) else 0 := by
    unfold aooTorusM
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ξ _ ↦ ?_
    rw [aooWl1Eval_eq_sum_slice]
    by_cases h : A.erase i ⊆ ξ
    · simp only [h, ↓reduceIte]
      rw [Finset.mul_sum, ← aooTorus_sum_ite_subset ξ]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      by_cases hC : C ⊆ ξ
      · have h1 : A.erase i ∪ C ⊆ ξ := Finset.union_subset h hC
        simp only [h1, hC, ↓reduceIte]
        exact mul_comm _ _
      · have h1 : ¬ A.erase i ∪ C ⊆ ξ := fun h' ↦ hC (Finset.subset_union_right.trans h')
        simp only [h1, hC, ↓reduceIte, mul_zero]
    · have h1 : ∀ C : Finset (AooTL L), ¬ A.erase i ∪ C ⊆ ξ := fun C h' ↦
        h (Finset.subset_union_left.trans h')
      simp only [h, h1, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  -- pair the configurations `ξ ∌ i` and `ξ ∪ {i}` on both sides
  rw [hR, aooTorusM, aooTorus_sum_eq_sum_powerset_erase i,
    aooTorus_sum_eq_sum_powerset_erase i]
  refine Finset.sum_congr rfl fun ξ hξ ↦ ?_
  have hiξ : i ∉ ξ := fun h ↦ Finset.notMem_erase i _ (Finset.mem_powerset.1 hξ h)
  have h1 : ¬ A ⊆ ξ := fun h ↦ hiξ (h hi)
  have h2 : A ⊆ insert i ξ ↔ A.erase i ⊆ ξ := Finset.subset_insert_iff
  have h3 : A.erase i ⊆ insert i ξ ↔ A.erase i ⊆ ξ := by
    rw [Finset.subset_insert_iff, Finset.erase_idem]
  simp only [h1, h2, h3, ↓reduceIte, zero_add]
  by_cases h : A.erase i ⊆ ξ
  · simp only [h, ↓reduceIte]
    have hw : aooTorusWt L w z (aooPotOf L Uh) n (insert i ξ) =
        aooTorusWt L w z (aooPotOf L Uh) n ξ *
          aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i) := by
      rw [hY ξ, Finset.erase_eq_of_notMem hiξ]
      exact aooTorusWt_insert L w z _ n hiξ
    have hYi : aooWl1Eval (insert i ξ, n) (aooTorusRowY L w z Uh i) =
        aooWl1Eval (ξ, n) (aooTorusRowY L w z Uh i) := by
      rw [hY, hY, Finset.insert_idem, Finset.erase_insert_eq_erase]
    have hne := hY1 ξ
    rw [hg ξ, hg (insert i ξ), hYi, hw]
    field_simp
  · simp only [h, ↓reduceIte, add_zero]

/-- **Zero-freeness from the row bound**: if `‖H_i‖ ≤ 1/3` at every site (and `|z| ≤ 1/32`,
`w ∈ [0, 1]`), the layer partition function `Z_L(U; n)` does not vanish. -/
theorem aooZL_ne_zero_of_norm_aooTorusH_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) (n : Finset (AooTL L)) :
    aooZL L w z (aooPotOf L Uh) n ≠ 0 := by
  intro hZ
  have hM : ∀ A : Finset (AooTL L), aooTorusM L w z (aooPotOf L Uh) n A = 0 := by
    refine aooTorus_eq_zero_of_contraction (γ := Finset (AooTL L)) (ρ := 21 / 43)
      (by norm_num) fun A ↦ ?_
    rcases A.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · left
      rw [aooTorusM_empty, hZ]
    · right
      exact ⟨fun C ↦ aooWl1Eval n (aooWl1Slice (aooTorusRow L w z Uh i) C),
        fun C ↦ A.erase i ∪ C,
        (aooWl1_sum_norm_eval_slice_le _ n).trans (norm_aooTorusRow_le hw0 hw1 hz (hH i)),
        aooTorusM_pairing hw0 hw1 hz (hH i) hi n⟩
  have h := aooTorus_sum_neg_one_pow_mul_M L w z (aooPotOf L Uh) n
  simp only [hM, mul_zero, Finset.sum_const_zero] at h
  exact Complex.exp_ne_zero _ h.symm

end Pairing

/-! ### The moments in the incoming algebra -/

/-- Nonempty subsets of the layer torus (the outgoing sources of the moments). -/
abbrev AooTorusNE : Type := {A : Finset (AooTL L) // A.Nonempty}

/-- A pivot selector on the torus: some element of each nonempty set. -/
noncomputable def aooTorusPivot (A : AooTorusNE L) : AooTL L := A.2.choose

omit [NeZero L] in
/-- The pivot of a nonempty set belongs to it. -/
theorem aooTorusPivot_mem (A : AooTorusNE L) : aooTorusPivot L A ∈ A.1 := A.2.choose_spec

/-- The successor source `(A \ {p(A)}) ∪ C` of the torus moment recursion with pivot selector
`p` (`none` if it is empty). -/
def aooTorusNext (p : AooTorusNE L → AooTL L) (A : AooTorusNE L) (C : Finset (AooTL L)) :
    Option (AooTorusNE L) :=
  if h : ((A.1.erase (p A)) ∪ C).Nonempty then some ⟨_, h⟩ else none

omit [NeZero L] in
/-- The successor component of the torus moment recursion, spelled out. -/
theorem aooTorusNext_elim {𝔸 : Type*} [One 𝔸] (p : AooTorusNE L → AooTL L)
    (G : AooTorusNE L → 𝔸) (A : AooTorusNE L) (C : Finset (AooTL L)) :
    (aooTorusNext L p A C).elim 1 G =
      if h : ((A.1.erase (p A)) ∪ C).Nonempty then G ⟨(A.1.erase (p A)) ∪ C, h⟩ else 1 := by
  unfold aooTorusNext
  split <;> rfl

/-- The torus moments `Γ_A` in the incoming algebra: the limit of the iterates, started from
zero, of the recursion `Γ_A = Σ_C F_{p(A), C} Γ_{(A \ {p(A)}) ∪ C}`, `Γ_∅ = 1`, with the pivot
selector `p`. -/
noncomputable def aooTorusMoments (w : ℝ) (z : ℂ) (Uh : Finset (AooTL L) → ℂ)
    (p : AooTorusNE L → AooTL L) : AooTorusNE L → AooWl1 (Finset (AooTL L)) :=
  aooMomentLim (fun A C ↦ aooWl1Slice (aooTorusRow L w z Uh (p A)) C) (aooTorusNext L p)

section Moments

variable {L} {w : ℝ} {z : ℂ} {Uh Uh' : Finset (AooTL L) → ℂ}

/-- The torus moments are bounded by `ρ = 21/43`. -/
theorem norm_aooTorusMoments_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) (p : AooTorusNE L → AooTL L) (A : AooTorusNE L) :
    ‖aooTorusMoments L w z Uh p A‖ ≤ 21 / 43 :=
  norm_aooMomentLim_le (fun _ ↦ summable_norm_aooWl1Slice _)
    (fun B ↦ (tsum_norm_aooWl1Slice _).trans_le (norm_aooTorusRow_le hw0 hw1 hz (hH (p B))))
    (by norm_num) (by norm_num) A

/-- **The torus moment equation**: `Γ_A = Σ_C F_{p(A), C} Γ_{(A \ {p(A)}) ∪ C}`, `Γ_∅ = 1`. -/
theorem aooTorusMoments_eq (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) (p : AooTorusNE L → AooTL L) (A : AooTorusNE L) :
    aooTorusMoments L w z Uh p A = ∑ C : Finset (AooTL L),
      aooWl1Slice (aooTorusRow L w z Uh (p A)) C *
        (if h : ((A.1.erase (p A)) ∪ C).Nonempty then
          aooTorusMoments L w z Uh p ⟨(A.1.erase (p A)) ∪ C, h⟩ else 1) := by
  have h := aooMomentLim_eq (nxt := aooTorusNext L p)
    (S := fun A C ↦ aooWl1Slice (aooTorusRow L w z Uh (p A)) C)
    (fun _ ↦ summable_norm_aooWl1Slice _)
    (fun B ↦ (tsum_norm_aooWl1Slice _).trans_le (norm_aooTorusRow_le hw0 hw1 hz (hH (p B))))
    (by norm_num) (by norm_num) A
  simp only [aooTorusNext_elim, tsum_fintype] at h
  exact h

/-- **Lipschitz bound for the torus moments**, `C_Γ = 672/473`: if the increments of the
difference are bounded by `δ` at every site, the moments differ by at most `C_Γ δ`. -/
theorem norm_aooTorusMoments_sub_le (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) (hH' : ∀ i, ‖aooTorusH L Uh' i‖ ≤ 1 / 3) {δ : ℝ}
    (hδ : ∀ i, ‖aooTorusH L (Uh - Uh') i‖ ≤ δ) (p : AooTorusNE L → AooTL L)
    (A : AooTorusNE L) :
    ‖aooTorusMoments L w z Uh p A - aooTorusMoments L w z Uh' p A‖ ≤ 672 / 473 * δ := by
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans (hδ 0)
  have hrow : ∀ B : AooTorusNE L, ∑' C, ‖aooWl1Slice (aooTorusRow L w z Uh (p B)) C -
      aooWl1Slice (aooTorusRow L w z Uh' (p B)) C‖ ≤ 1344 / 1849 * δ := by
    intro B
    simp only [← aooWl1Slice_sub]
    rw [tsum_norm_aooWl1Slice]
    exact (norm_aooTorusRow_sub_le hw0 hw1 hz (hH _) (hH' _)).trans
      (mul_le_mul_of_nonneg_left (hδ _) (by norm_num))
  have h := norm_aooMomentLim_sub_le (nxt := aooTorusNext L p)
    (S := fun A C ↦ aooWl1Slice (aooTorusRow L w z Uh (p A)) C)
    (S' := fun A C ↦ aooWl1Slice (aooTorusRow L w z Uh' (p A)) C)
    (fun _ ↦ summable_norm_aooWl1Slice _)
    (fun B ↦ (tsum_norm_aooWl1Slice _).trans_le (norm_aooTorusRow_le hw0 hw1 hz (hH (p B))))
    (fun _ ↦ summable_norm_aooWl1Slice _)
    (fun B ↦ (tsum_norm_aooWl1Slice _).trans_le (norm_aooTorusRow_le hw0 hw1 hz (hH' (p B))))
    (by norm_num) (by norm_num) (mul_nonneg (by norm_num) hδ0) hrow A
  refine h.trans (le_of_eq ?_)
  norm_num
  ring

/-- **The exact moments**: for every valid pivot selector, `M_A(n) = Z_L(n) Γ_A(n)` at every
incoming configuration `n` (the difference solves the homogeneous recursion, which is a strict
contraction). In particular the moments do not depend on the selector. -/
theorem aooTorusM_eq_aooZL_mul (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (hz : ‖z‖ ≤ 1 / 32)
    (hH : ∀ i, ‖aooTorusH L Uh i‖ ≤ 1 / 3) {p : AooTorusNE L → AooTL L}
    (hp : ∀ A, p A ∈ A.1) (A : AooTorusNE L) (n : Finset (AooTL L)) :
    aooTorusM L w z (aooPotOf L Uh) n A.1 =
      aooZL L w z (aooPotOf L Uh) n * aooWl1Eval n (aooTorusMoments L w z Uh p A) := by
  -- the values `Γ_B(n)` of the moments, extended by `Γ_∅ = 1`
  obtain ⟨G, hG1, hG0⟩ : ∃ G : Finset (AooTL L) → ℂ,
      (∀ (B : Finset (AooTL L)) (h : B.Nonempty),
        G B = aooWl1Eval n (aooTorusMoments L w z Uh p ⟨B, h⟩)) ∧ G ∅ = 1 := by
    refine ⟨fun B ↦ if h : B.Nonempty then
      aooWl1Eval n (aooTorusMoments L w z Uh p ⟨B, h⟩) else 1, fun B h ↦ ?_, ?_⟩
    · simp only [h, ↓reduceDIte]
    · simp
  -- the difference `M_B - Z Γ_B` solves the homogeneous recursion
  have hD : ∀ B : Finset (AooTL L),
      aooTorusM L w z (aooPotOf L Uh) n B - aooZL L w z (aooPotOf L Uh) n * G B = 0 := by
    refine aooTorus_eq_zero_of_contraction (γ := Finset (AooTL L)) (ρ := 21 / 43)
      (by norm_num) fun B ↦ ?_
    rcases B.eq_empty_or_nonempty with rfl | hB
    · left
      rw [aooTorusM_empty, hG0, mul_one, sub_self]
    · right
      refine ⟨fun C ↦ aooWl1Eval n (aooWl1Slice (aooTorusRow L w z Uh (p ⟨B, hB⟩)) C),
        fun C ↦ B.erase (p ⟨B, hB⟩) ∪ C,
        (aooWl1_sum_norm_eval_slice_le _ n).trans
          (norm_aooTorusRow_le hw0 hw1 hz (hH (p ⟨B, hB⟩))), ?_⟩
      have h1 : aooTorusM L w z (aooPotOf L Uh) n B = ∑ C : Finset (AooTL L),
          aooWl1Eval n (aooWl1Slice (aooTorusRow L w z Uh (p ⟨B, hB⟩)) C) *
            aooTorusM L w z (aooPotOf L Uh) n (B.erase (p ⟨B, hB⟩) ∪ C) :=
        aooTorusM_pairing hw0 hw1 hz (hH (p ⟨B, hB⟩)) (hp ⟨B, hB⟩) n
      have h3 : aooWl1Eval n (aooTorusMoments L w z Uh p ⟨B, hB⟩) =
          aooWl1Eval n (∑ C : Finset (AooTL L),
            aooWl1Slice (aooTorusRow L w z Uh (p ⟨B, hB⟩)) C *
              (if h : (B.erase (p ⟨B, hB⟩) ∪ C).Nonempty then
                aooTorusMoments L w z Uh p ⟨B.erase (p ⟨B, hB⟩) ∪ C, h⟩ else 1)) :=
        congrArg (aooWl1Eval n) (aooTorusMoments_eq hw0 hw1 hz hH p ⟨B, hB⟩)
      have h2 : G B = ∑ C : Finset (AooTL L),
          aooWl1Eval n (aooWl1Slice (aooTorusRow L w z Uh (p ⟨B, hB⟩)) C) *
            G (B.erase (p ⟨B, hB⟩) ∪ C) := by
        rw [hG1 B hB, h3, map_sum]
        refine Finset.sum_congr rfl fun C _ ↦ ?_
        rw [map_mul]
        by_cases h4 : (B.erase (p ⟨B, hB⟩) ∪ C).Nonempty
        · simp only [h4, ↓reduceDIte]
          rw [hG1 _ h4]
        · simp only [h4, ↓reduceDIte, map_one]
          rw [Finset.not_nonempty_iff_eq_empty.1 h4, hG0]
      rw [h1, h2, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      ring
  have h := hD A.1
  rw [hG1 A.1 A.2] at h
  exact sub_eq_zero.1 h

end Moments

end Ising3D
