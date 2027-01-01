import Ising.Shared.Analyticity.BlockDynamics.DynProb
import Ising.Shared.Analyticity.BlockDynamics.DynBasic

/-!
# Stage C of the Ott route: one coordinate of the noise and the single-site heat-bath kernel

Tools for the probabilistic statements of `OttDynLaw`.

* Product weights (generic): the law of one coordinate (`ottDyn_sum_prodWeight_coord`), Fubini
  for a function of two independent groups of coordinates (`ottDyn_sum_prodWeight_diag`),
  integration of one coordinate (`ottDyn_sum_prodWeight_peel`), and independence of the weights of
  the coordinates a function does not read (`ottDyn_sum_prodWeight_congr`); their forms for the
  sample space of the dynamics (`ottDyn_mean_diag`, `ottDyn_mean_peel`, `ottDyn_mean_congr_q`).
* The heat-bath probabilities: `|k| ≤ 6` for the neighbour sum (`ottDyn_abs_nbrSum_le`), the
  code is at most `k + 6` with probability `p(k)` (`ottDyn_sum_codeWeight_ite`).
* `ottDyn_law β Λ Q σ`: the block conditional measure `μ^σ_Q` as a law on the configurations of
  `Λ` (the spins outside `Q` are those of `σ`); for `Q = Λ` it is the Gibbs measure `μ_Λ`
  (`ottDyn_law_univ`).
* **Single-site invariance** `ottDyn_law_update`: a heat-bath update at a site of `Q` with a code
  of law `ottConst_codeWeight β` preserves `ottDyn_law β Λ Q σ` (detailed balance,
  `ottDyn_weight_insert`).
-/

namespace Ising3D

/-! ### Product weights -/

section ProductWeights

variable {I : Type*} [DecidableEq I] [Fintype I] {Ω : I → Type*} [∀ i, Fintype (Ω i)]
  {R : Type*} [CommSemiring R]

/-- **One coordinate.** Under a product of normalised weights, the expectation of a function of
the coordinate `i₀` is its sum against the weight `p i₀`. -/
theorem ottDyn_sum_prodWeight_coord (p : ∀ i, Ω i → R) (hp : ∀ i, ∑ a, p i a = 1) (i₀ : I)
    (h : Ω i₀ → R) :
    ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * h (ω i₀) = ∑ a, p i₀ a * h a := by
  have key : ∀ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * h (ω i₀) =
      ∏ i, (p i (ω i) * if e : i = i₀ then h (e ▸ ω i) else 1) := by
    intro ω
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_eq_single i₀ (fun i _ hi ↦ dite_eq_right hi)
      fun h' ↦ absurd (Finset.mem_univ _) h']
    simp
  simp only [key]
  rw [← Fintype.prod_sum fun i a ↦ p i a * if e : i = i₀ then h (e ▸ a) else 1,
    Finset.prod_eq_single i₀ _ fun h' ↦ absurd (Finset.mem_univ _) h']
  · simp
  · intro i _ hi
    simp [hi, hp i]

/-- **Fubini.** If `G ω ω'` reads `ω` only through the coordinates of `J` and `ω'` only through
the other coordinates, then the expectation of `G ω ω` under a product weight is the iterated
expectation of `G ω ω'` over two independent samples. -/
theorem ottDyn_sum_prodWeight_diag (p : ∀ i, Ω i → R) (hp : ∀ i, ∑ a, p i a = 1) (J : Finset I)
    (G : (∀ i, Ω i) → (∀ i, Ω i) → R)
    (h1 : ∀ ω₁ ω₂ ω', (∀ i ∈ J, ω₁ i = ω₂ i) → G ω₁ ω' = G ω₂ ω')
    (h2 : ∀ ω ω₁ ω₂, (∀ i, i ∉ J → ω₁ i = ω₂ i) → G ω ω₁ = G ω ω₂) :
    ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * G ω ω =
      ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * ∑ ω' : ∀ i, Ω i, (∏ i, p i (ω' i)) * G ω ω' := by
  rw [← ottPolymer_sum_merge p hp J fun ω ↦ G ω ω]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω' _ ↦ ?_
  rw [h1 (ottPolymer_merge J ω ω') ω _ fun i hi ↦ by simp [ottPolymer_merge, hi],
    h2 ω (ottPolymer_merge J ω ω') ω' fun i hi ↦ by simp [ottPolymer_merge, hi]]
  ring

/-- **Integrating one coordinate.** If `G a ω` does not read the coordinate `i₀` of `ω`, then
the expectation of `G (ω i₀) ω` is the average over `a` (with the weight `p i₀`) of the
expectations of `G a`. -/
theorem ottDyn_sum_prodWeight_peel (p : ∀ i, Ω i → R) (hp : ∀ i, ∑ a, p i a = 1) (i₀ : I)
    (G : Ω i₀ → (∀ i, Ω i) → R)
    (hG : ∀ a ω ω', (∀ i, i ≠ i₀ → ω i = ω' i) → G a ω = G a ω') :
    ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * G (ω i₀) ω =
      ∑ a, p i₀ a * ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * G a ω := by
  rw [ottDyn_sum_prodWeight_diag p hp {i₀} (fun ω ω' ↦ G (ω i₀) ω')
    (fun ω₁ ω₂ ω' h ↦ by rw [h i₀ (Finset.mem_singleton_self i₀)])
    fun ω ω₁ ω₂ h ↦ hG _ _ _ fun i hi ↦ h i (by simpa using hi)]
  exact ottDyn_sum_prodWeight_coord p hp i₀ fun a ↦ ∑ ω' : ∀ i, Ω i, (∏ i, p i (ω' i)) * G a ω'

/-- **Irrelevant weights.** The expectation of a function that does not read the coordinates of
`J` does not depend on the (normalised) weights of these coordinates. -/
theorem ottDyn_sum_prodWeight_congr (p p' : ∀ i, Ω i → R) (hp : ∀ i, ∑ a, p i a = 1)
    (hp' : ∀ i, ∑ a, p' i a = 1) (J : Finset I) (hJ : ∀ i, i ∉ J → p i = p' i)
    (F : (∀ i, Ω i) → R) (hF : ∀ ω ω', (∀ i, i ∉ J → ω i = ω' i) → F ω = F ω') :
    ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * F ω = ∑ ω : ∀ i, Ω i, (∏ i, p' i (ω i)) * F ω := by
  have h1 := Equiv.sum_comp (ottPolymer_swap_involutive (Ω := Ω) J).toPerm
    fun x ↦ (∏ i, p i (x.1 i)) * (∏ i, p' i (x.2 i)) * F x.2
  have hw : ∀ x : (∀ i, Ω i) × (∀ i, Ω i),
      (∏ i, p i ((ottPolymer_swap J x).1 i)) * ∏ i, p' i ((ottPolymer_swap J x).2 i) =
        (∏ i, p i (x.1 i)) * ∏ i, p' i (x.2 i) := by
    intro x
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [ottPolymer_swap, ottPolymer_merge]
    split_ifs with hi
    · rfl
    · rw [hJ i hi, mul_comm]
  have hF' : ∀ x : (∀ i, Ω i) × (∀ i, Ω i), F (ottPolymer_swap J x).2 = F x.1 := fun x ↦
    hF _ _ fun i hi ↦ by simp [ottPolymer_swap, ottPolymer_merge, hi]
  simp only [Function.Involutive.coe_toPerm, hw, hF'] at h1
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h1
  have e1 : ∑ ω : ∀ i, Ω i, ∑ ω' : ∀ i, Ω i, (∏ i, p i (ω i)) * (∏ i, p' i (ω' i)) * F ω =
      ∑ ω : ∀ i, Ω i, (∏ i, p i (ω i)) * F ω := by
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ottPolymer_sum_prodWeight p' hp', mul_one]
  have e2 : ∑ ω : ∀ i, Ω i, ∑ ω' : ∀ i, Ω i, (∏ i, p i (ω i)) * (∏ i, p' i (ω' i)) * F ω' =
      ∑ ω' : ∀ i, Ω i, (∏ i, p' i (ω' i)) * F ω' := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ω' _ ↦ ?_
    rw [← Finset.sum_mul, ← Finset.sum_mul, ottPolymer_sum_prodWeight p hp, one_mul]
  rw [← e1, h1, e2]

end ProductWeights

/-! ### The sample space of the dynamics -/

/-- The expectation of a constant. -/
theorem ottDyn_mean_const (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) (c : ℝ) :
    ottProb_mean β q Λ l S T (fun _ ↦ c) = c := by
  have h := ottProb_mean_one β q Λ l S T
  unfold ottProb_mean at h ⊢
  simp only [mul_one] at h
  rw [← Finset.sum_mul, h, one_mul]

/-- The expectation is linear. -/
theorem ottDyn_mean_sum_mul (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (F : ι → ottProb_space Λ l S T → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ ∑ j ∈ s, c j * F j ω) =
      ∑ j ∈ s, c j * ottProb_mean β q Λ l S T (F j) := by
  unfold ottProb_mean
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ω _ ↦ by ring

/-- **Fubini on the sample space.** If `G ω ω'` reads `ω` only through the coordinates of `J`
and `ω'` only through the other coordinates, then `E[G ω ω] = E_ω[E_ω'[G ω ω']]`. -/
theorem ottDyn_mean_diag (β q : ℝ) {Λ : Finset Site} {l S T : ℕ}
    (J : Finset (ottProb_idx Λ l S T))
    (G : ottProb_space Λ l S T → ottProb_space Λ l S T → ℝ)
    (h1 : ∀ ω₁ ω₂ ω', (∀ i ∈ J, ω₁ i = ω₂ i) → G ω₁ ω' = G ω₂ ω')
    (h2 : ∀ ω ω₁ ω₂, (∀ i, i ∉ J → ω₁ i = ω₂ i) → G ω ω₁ = G ω ω₂) :
    ottProb_mean β q Λ l S T (fun ω ↦ G ω ω) =
      ottProb_mean β q Λ l S T fun ω ↦ ottProb_mean β q Λ l S T fun ω' ↦ G ω ω' :=
  ottDyn_sum_prodWeight_diag _ (ottProb_sum_weight β q Λ l S T) J G h1 h2

/-- **Integrating one coordinate of the sample.** If `G a ω` does not read the coordinate `i₀`
of `ω`, then `E[G (ω i₀) ω] = Σ_a weight(a) E[G a]`. -/
theorem ottDyn_mean_peel (β q : ℝ) {Λ : Finset Site} {l S T : ℕ} (i₀ : ottProb_idx Λ l S T)
    (G : ottProb_fiber Λ l S T i₀ → ottProb_space Λ l S T → ℝ)
    (hG : ∀ a ω ω', (∀ i, i ≠ i₀ → ω i = ω' i) → G a ω = G a ω') :
    ottProb_mean β q Λ l S T (fun ω ↦ G (ω i₀) ω) =
      ∑ a, ottProb_weight β q Λ l S T i₀ a * ottProb_mean β q Λ l S T (G a) :=
  ottDyn_sum_prodWeight_peel _ (ottProb_sum_weight β q Λ l S T) i₀ G hG

/-- The law of one coordinate of the sample is its weight. -/
theorem ottDyn_mean_coord (β q : ℝ) {Λ : Finset Site} {l S T : ℕ} (i₀ : ottProb_idx Λ l S T)
    (h : ottProb_fiber Λ l S T i₀ → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ h (ω i₀)) =
      ∑ a, ottProb_weight β q Λ l S T i₀ a * h a :=
  ottDyn_sum_prodWeight_coord _ (ottProb_sum_weight β q Λ l S T) i₀ h

/-- The expectation of an observable that does not read the coins does not depend on the
parameter `q` of the coins. -/
theorem ottDyn_mean_congr_q (β q q' : ℝ) {Λ : Finset Site} {l S T : ℕ}
    (F : ottProb_space Λ l S T → ℝ)
    (hF : ∀ ω ω', (∀ i, (∀ c, i ≠ Sum.inr (Sum.inl c)) → ω i = ω' i) → F ω = F ω') :
    ottProb_mean β q Λ l S T F = ottProb_mean β q' Λ l S T F := by
  refine ottDyn_sum_prodWeight_congr _ _ (ottProb_sum_weight β q Λ l S T)
    (ottProb_sum_weight β q' Λ l S T)
    (Finset.univ.image fun c ↦ (Sum.inr (Sum.inl c) : ottProb_idx Λ l S T)) ?_ F ?_
  · intro i hi
    rcases i with u | c | c
    · rfl
    · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ c)) hi
    · rfl
  · intro ω ω' h
    refine hF ω ω' fun i hi ↦ h i fun hmem ↦ ?_
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hmem
    exact hi c rfl

/-! ### The heat-bath probabilities -/

/-- No site is its own neighbour. -/
theorem ottDyn_not_adj_self (x : Site) : ¬ottBlock_adj x x := by
  rintro (⟨d, hd⟩ | ⟨d, hd⟩) <;>
  · have h := congrFun hd d
    simp [unitVec] at h


/-- A site has at most six neighbours. -/
theorem ottDyn_card_nbrs_le (Λ : Finset Site) (x : Site) :
    (Λ.filter (ottBlock_adj x)).card ≤ 6 := by
  have hsub : Λ.filter (ottBlock_adj x) ⊆ (Finset.univ : Finset (Fin 3 × Bool)).image
      fun p ↦ if p.2 then x + unitVec p.1 else x - unitVec p.1 := by
    intro y hy
    rcases (Finset.mem_filter.1 hy).2 with ⟨d, hd⟩ | ⟨d, hd⟩
    · exact Finset.mem_image.2 ⟨(d, true), Finset.mem_univ _, by simp [hd]⟩
    · exact Finset.mem_image.2 ⟨(d, false), Finset.mem_univ _, by simp [hd]⟩
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))

/-- The sum of the neighbouring spins lies in `[-6, 6]`. -/
theorem ottDyn_abs_nbrSum_le (Λ σ : Finset Site) (x : Site) : |ottDyn_nbrSum Λ σ x| ≤ 6 := by
  unfold ottDyn_nbrSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ y ∈ Λ.filter (ottBlock_adj x), |(if y ∈ σ then (-1 : ℤ) else 1)| = 1 := by
    intro y _
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_one]
  exact_mod_cast ottDyn_card_nbrs_le Λ x

/-- **The law of the code.** For `|k| ≤ 6` the code is at most `k + 6` with probability
`p(k) = ottConst_thr β k`. -/
theorem ottDyn_sum_codeWeight_ite (β : ℝ) {k : ℤ} (hk : |k| ≤ 6) (a b : ℝ) :
    ∑ j : Fin 14, ottConst_codeWeight β j * (if (j.val : ℤ) ≤ k + 6 then a else b) =
      ottConst_thr β k * a + (1 - ottConst_thr β k) * b := by
  have h7 : ottConst_thr β 7 = 1 := by simp [ottConst_thr]
  have h7' : ottConst_thr β (-7) = 0 := by simp [ottConst_thr]
  obtain ⟨h1, h2⟩ := abs_le.1 hk
  interval_cases k <;>
  · simp only [ottConst_codeWeight, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
      Fin.val_succ]
    norm_num
    rw [h7, h7']
    ring

/-! ### Single-site invariance of the block conditional measure -/

/-- The neighbour sum as a real number: the sum of the neighbouring spins. -/
theorem ottDyn_nbrSum_cast (Λ σ : Finset Site) (x : Site) :
    ((ottDyn_nbrSum Λ σ x : ℤ) : ℝ) = ∑ y ∈ Λ.filter (ottBlock_adj x), spin σ y := by
  unfold ottDyn_nbrSum spin
  push_cast
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  split_ifs <;> simp

/-- The neighbour sum at `x` does not depend on the spin at `x`. -/
theorem ottDyn_nbrSum_insert_self (Λ σ : Finset Site) (x : Site) :
    ottDyn_nbrSum Λ (insert x σ) x = ottDyn_nbrSum Λ σ x := by
  unfold ottDyn_nbrSum
  refine Finset.sum_congr rfl fun y hy ↦ ?_
  have hne : y ≠ x := fun e ↦ ottDyn_not_adj_self x (e ▸ (Finset.mem_filter.1 hy).2)
  simp only [Finset.mem_insert, hne, false_or]

/-- A heat-bath update at a plus spin. -/
theorem ottDyn_update_of_notMem (Λ : Finset Site) (c : Fin 14) {σ : Finset Site} {x : Site}
    (hx : x ∉ σ) :
    ottDyn_update Λ c σ x = if (c.val : ℤ) ≤ ottDyn_nbrSum Λ σ x + 6 then σ else insert x σ := by
  unfold ottDyn_update
  rw [Finset.erase_eq_of_notMem hx]

/-- A heat-bath update at a minus spin. -/
theorem ottDyn_update_insert_self (Λ : Finset Site) (c : Fin 14) {σ : Finset Site} {x : Site}
    (hx : x ∉ σ) :
    ottDyn_update Λ c (insert x σ) x =
      if (c.val : ℤ) ≤ ottDyn_nbrSum Λ σ x + 6 then σ else insert x σ := by
  unfold ottDyn_update
  rw [ottDyn_nbrSum_insert_self, Finset.erase_insert hx, Finset.insert_idem]

/-- The heat-bath probability `p(k) = e^{βk} / (2 cosh βk)` for `|k| ≤ 6` is the conditional
probability of the heavier of two weights in the ratio `e^{2βk}`. -/
theorem ottDyn_thr_mul_add (β : ℝ) {k : ℤ} (hk : |k| ≤ 6) (W : ℝ) :
    ottConst_thr β k * (Real.exp (2 * (β * k)) * W + W) = Real.exp (2 * (β * k)) * W := by
  obtain ⟨h1, h2⟩ := abs_le.1 hk
  have h3 : ¬k ≤ -7 := by omega
  have h4 : ¬7 ≤ k := by omega
  have hc : (0 : ℝ) < Real.exp (β * k) + Real.exp (-(β * k)) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h5 : Real.exp (2 * (β * k)) = Real.exp (β * k) * Real.exp (β * k) := by
    rw [← Real.exp_add]
    ring_nf
  have h6 : Real.exp (β * k) * Real.exp (-(β * k)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  simp only [ottConst_thr, h3, h4, ↓reduceIte, Real.cosh_eq, h5]
  rw [div_mul_eq_mul_div, div_eq_iff (by positivity)]
  linear_combination (-(Real.exp (β * k) * W)) * h6

/-- The block conditional measure `μ^σ_Q` as a law on the configurations of `Λ`: the spins of `Q`
are distributed according to `ottBlock_gibbs β Λ Q σ` and the other spins are those of `σ`. -/
noncomputable def ottDyn_law (β : ℝ) (Λ Q σ : Finset Site) (A : Finset Site → ℝ) : ℝ :=
  ottBlock_gibbs β Λ Q σ fun S' ↦ A ((σ \ Q) ∪ S')

/-- For `Q = Λ` (and no spins outside) the law `ottDyn_law` is the Gibbs measure `μ_Λ`. -/
theorem ottDyn_law_univ (β : ℝ) (Λ : Finset Site) (A : Finset Site → ℝ) :
    ottDyn_law β Λ Λ ∅ A = gibbs Λ (fun _ ↦ β) 0 A := by
  have hg : ∀ x ∈ Λ, ottBlock_field β Λ Λ ∅ x = (0 : Site → ℝ) x := fun x _ ↦ by
    simp [ottBlock_field]
  rw [siteField_latticeCoupling_gibbs]
  unfold ottDyn_law ottBlock_gibbs
  rw [siteField_gibbs_congr Λ _ hg]
  simp

/-- The energy is affine in the field: raising the field by `2 h` adds `2 Σ_u h_u σ_u`. -/
theorem ottDyn_energy_add_sub (U : Finset Site) (J : Site → Site → ℝ) (g h : Site → ℝ)
    (S : Finset Site) :
    siteField_energy U J (g + h) S =
      siteField_energy U J (g - h) S + 2 * ∑ u ∈ U, h u * spin S u := by
  have e : ∑ x ∈ U, (g + h) x * spin S x =
      ∑ x ∈ U, (g - h) x * spin S x + 2 * ∑ u ∈ U, h u * spin S u := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  unfold siteField_energy
  rw [e, add_assoc]

/-- **Detailed balance.** In the block conditional measure on `Q = U ∪ {x}`, the weights of the
two configurations that differ at `x` are in the ratio `e^{2 β k}`, where `k` is the sum of the
neighbouring spins of `x` in `Λ` (those outside `Q` being the spins of `σ`). -/
theorem ottDyn_weight_insert (β : ℝ) {Λ U : Finset Site} (σ : Finset Site) {x : Site}
    (hx : x ∉ U) (hQ : insert x U ⊆ Λ) {S : Finset Site} (hS : S ⊆ U) :
    siteField_weight (insert x U) (siteField_latticeCoupling β)
        (ottBlock_field β Λ (insert x U) σ) S =
      Real.exp (2 * (β * (ottDyn_nbrSum Λ ((σ \ insert x U) ∪ S) x : ℤ))) *
        siteField_weight (insert x U) (siteField_latticeCoupling β)
          (ottBlock_field β Λ (insert x U) σ) (insert x S) := by
  have hxS : x ∉ S := fun h ↦ hx (hS h)
  have hlink : ∀ u, siteField_link (siteField_latticeCoupling β) x u * spin S u =
      β * if ottBlock_adj x u then spin S u else 0 := by
    intro u
    rw [siteField_link_latticeCoupling]
    by_cases hxu : ottBlock_adj x u
    · have hxu' : (∃ d : Fin 3, u = x + unitVec d) ∨ ∃ d : Fin 3, x = u + unitVec d := hxu
      simp only [hxu, hxu', ↓reduceIte]
    · have hxu' : ¬((∃ d : Fin 3, u = x + unitVec d) ∨ ∃ d : Fin 3, x = u + unitVec d) := hxu
      simp only [hxu, hxu', ↓reduceIte, zero_mul, mul_zero]
  have hk : ((ottDyn_nbrSum Λ ((σ \ insert x U) ∪ S) x : ℤ) : ℝ) =
      ∑ y ∈ (Λ \ insert x U).filter (ottBlock_adj x), spin σ y +
        ∑ u ∈ U, if ottBlock_adj x u then spin S u else 0 := by
    rw [ottDyn_nbrSum_cast, Finset.sum_filter, ← Finset.sum_sdiff hQ, Finset.sum_insert hx,
      Finset.sum_filter]
    simp only [ottDyn_not_adj_self, ↓reduceIte, zero_add]
    congr 1
    · refine Finset.sum_congr rfl fun y hy ↦ ?_
      have hy' : y ∉ insert x U := (Finset.mem_sdiff.1 hy).2
      have hyS : y ∉ S := fun h ↦ hy' (Finset.mem_insert_of_mem (hS h))
      simp only [spin, Finset.mem_union, Finset.mem_sdiff, hy', hyS, not_false_eq_true,
        and_true, or_false]
    · refine Finset.sum_congr rfl fun u hu ↦ ?_
      have hu' : u ∈ insert x U := Finset.mem_insert_of_mem hu
      simp only [spin, Finset.mem_union, Finset.mem_sdiff, hu', not_true_eq_false, and_false,
        false_or]
  unfold siteField_weight
  rw [← Real.exp_add]
  congr 1
  rw [siteField_energy_insert_plus U _ _ hx hxS, siteField_energy_insert_minus U _ _ S hx,
    ottDyn_energy_add_sub, hk, ottBlock_field_eq, Finset.sum_congr rfl fun u _ ↦ hlink u,
    ← Finset.mul_sum]
  ring

/-- **Single-site invariance.** A heat-bath update at a site `x ∈ Q`, with a code distributed
according to `ottConst_codeWeight β`, preserves the block conditional measure `μ^σ_Q`. -/
theorem ottDyn_law_update (β : ℝ) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (σ : Finset Site) {x : Site}
    (hx : x ∈ Q) (A : Finset Site → ℝ) :
    ∑ j : Fin 14, ottConst_codeWeight β j *
        ottDyn_law β Λ Q σ (fun τ ↦ A (ottDyn_update Λ j τ x)) = ottDyn_law β Λ Q σ A := by
  obtain ⟨U, hxU, rfl⟩ : ∃ U : Finset Site, x ∉ U ∧ Q = insert x U :=
    ⟨Q.erase x, Finset.notMem_erase x Q, (Finset.insert_erase hx).symm⟩
  have hpair : ∀ S ∈ U.powerset, ∑ j : Fin 14, ottConst_codeWeight β j *
      (A (ottDyn_update Λ j ((σ \ insert x U) ∪ S) x) *
          siteField_weight (insert x U) (siteField_latticeCoupling β)
            (ottBlock_field β Λ (insert x U) σ) S +
        A (ottDyn_update Λ j ((σ \ insert x U) ∪ insert x S) x) *
          siteField_weight (insert x U) (siteField_latticeCoupling β)
            (ottBlock_field β Λ (insert x U) σ) (insert x S)) =
      A ((σ \ insert x U) ∪ S) *
          siteField_weight (insert x U) (siteField_latticeCoupling β)
            (ottBlock_field β Λ (insert x U) σ) S +
        A ((σ \ insert x U) ∪ insert x S) *
          siteField_weight (insert x U) (siteField_latticeCoupling β)
            (ottBlock_field β Λ (insert x U) σ) (insert x S) := by
    intro S hS
    have hS' : S ⊆ U := Finset.mem_powerset.1 hS
    have hxτ : x ∉ (σ \ insert x U) ∪ S := by
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, true_or,
        not_true_eq_false, and_false, false_or]
      exact fun h ↦ hxU (hS' h)
    have hW := ottDyn_weight_insert β σ hxU hQ hS'
    have hthr := ottDyn_thr_mul_add β (ottDyn_abs_nbrSum_le Λ ((σ \ insert x U) ∪ S) x)
      (siteField_weight (insert x U) (siteField_latticeCoupling β)
        (ottBlock_field β Λ (insert x U) σ) (insert x S))
    rw [← hW] at hthr
    rw [Finset.union_insert]
    simp only [ottDyn_update_of_notMem Λ _ hxτ, ottDyn_update_insert_self Λ _ hxτ, apply_ite A,
      ite_mul, ite_add_ite]
    rw [ottDyn_sum_codeWeight_ite β (ottDyn_abs_nbrSum_le Λ _ x)]
    linear_combination (A ((σ \ insert x U) ∪ S) - A (insert x ((σ \ insert x U) ∪ S))) * hthr
  unfold ottDyn_law ottBlock_gibbs siteField_gibbs
  simp only [← mul_div_assoc]
  rw [← Finset.sum_div]
  congr 1
  unfold siteField_sum
  simp only [Finset.sum_powerset_insert hxU, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [← hpair S hS]

end Ising3D
