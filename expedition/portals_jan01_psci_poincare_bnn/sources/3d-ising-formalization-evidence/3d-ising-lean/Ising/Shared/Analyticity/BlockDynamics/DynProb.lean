import Ising.Shared.Analyticity.BlockDynamics.DynDefs
import Ising.Shared.Analyticity.BlockDynamics.BlockConst
import Ising.Shared.Analyticity.Polymers.PolymerProduct

/-!
# Stage C of the Ott route: the finite probability space of the dynamics (definitions)

The randomness of the dynamics on `Λ` up to time `T` is a finite product: one coordinate for the
initial configuration, one coin for every `(t, w)` and one code for every `(t, w, s, x)`, with
`t ∈ {1, …, T}` (encoded by `Fin T`, the element `i` standing for the step `i + 1`), `w` a block
centre in `ottDyn_centres Λ l`, `s < S` a sweep and `x ∈ Λ` a site.

* `ottProb_idx Λ l S T`: the index type `Unit ⊕ (Fin T × W) ⊕ (Fin T × W × Fin S × Λ)`.
* `ottProb_fiber Λ l S T i`: the value type of the coordinate `i` (configurations of `Λ`, `Bool`,
  `Fin 14`), and `ottProb_space Λ l S T` the product.
* `ottProb_weight β q Λ l S T i`: the weights: the Gibbs measure `μ_Λ` at coupling `β` (zero
  field, free boundary) for the initial configuration, Bernoulli(`q`) for the coins,
  `ottConst_codeWeight β` for the codes. They sum to `1` (`ottProb_sum_weight`), so the generic
  factorisation lemma `ottPolymer_expect_prod` applies.
* `ottProb_mean`, `ottProb_expect`, `ottProb_prob`: expectations (real and complex observables)
  and probabilities, as finite sums over the product.
* `ottProb_noise Λ l S T ω`: the noise `OttNoise` read off a sample `ω` (coins are tails and
  codes are `0` outside the index range), so that the chains of `OttDynDefs` become random
  variables, e.g. `fun ω ↦ ottDyn_global Λ l S (ottProb_noise Λ l S T ω) t`.
-/

namespace Ising3D

/-- The index type of the random coordinates: the initial configuration, the coins `(t, w)` and
the codes `(t, w, s, x)`. -/
abbrev ottProb_idx (Λ : Finset Site) (l S T : ℕ) : Type :=
  Unit ⊕ (Fin T × ↥(ottDyn_centres Λ l)) ⊕ (Fin T × ↥(ottDyn_centres Λ l) × Fin S × ↥Λ)

set_option synthInstance.maxSize 2048 in
instance ottProb_idxDecidableEq (Λ : Finset Site) (l S T : ℕ) :
    DecidableEq (ottProb_idx Λ l S T) :=
  inferInstance

set_option synthInstance.maxSize 2048 in
instance ottProb_idxFintype (Λ : Finset Site) (l S T : ℕ) : Fintype (ottProb_idx Λ l S T) :=
  inferInstance

/-- The value type of a random coordinate: a configuration of `Λ` (a subset of `Λ`, the set of
minus spins), a coin, or a code. -/
def ottProb_fiber (Λ : Finset Site) (l S T : ℕ) : ottProb_idx Λ l S T → Type :=
  Sum.elim (fun _ ↦ ↥Λ.powerset) (Sum.elim (fun _ ↦ Bool) fun _ ↦ Fin 14)

instance ottProb_fiberFintype (Λ : Finset Site) (l S T : ℕ) :
    ∀ i, Fintype (ottProb_fiber Λ l S T i)
  | Sum.inl _ => inferInstanceAs (Fintype ↥Λ.powerset)
  | Sum.inr (Sum.inl _) => inferInstanceAs (Fintype Bool)
  | Sum.inr (Sum.inr _) => inferInstanceAs (Fintype (Fin 14))

/-- The sample space of the dynamics: the product of the coordinate types. -/
abbrev ottProb_space (Λ : Finset Site) (l S T : ℕ) : Type :=
  ∀ i : ottProb_idx Λ l S T, ottProb_fiber Λ l S T i

/-- The weights of the coordinates: `μ_Λ` (coupling `β`, zero field, free boundary) for the
initial configuration, Bernoulli(`q`) for a coin, `ottConst_codeWeight β` for a code. -/
noncomputable def ottProb_weight (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) :
    ∀ i : ottProb_idx Λ l S T, ottProb_fiber Λ l S T i → ℝ
  | Sum.inl _ => fun σ : ↥Λ.powerset ↦
      boltzmann Λ (fun _ ↦ β) 0 σ.1 / partitionFn Λ (fun _ ↦ β) 0
  | Sum.inr (Sum.inl _) => fun c : Bool ↦ if c = true then q else 1 - q
  | Sum.inr (Sum.inr _) => fun j : Fin 14 ↦ ottConst_codeWeight β j

/-- The heat-bath code weights sum to `1`. -/
theorem ottConst_sum_codeWeight (β : ℝ) : ∑ j : Fin 14, ottConst_codeWeight β j = 1 := by
  have h7 : ottConst_thr β 7 = 1 := by simp [ottConst_thr]
  have h7' : ottConst_thr β (-7) = 0 := by simp [ottConst_thr]
  simp only [ottConst_codeWeight, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero,
    Fin.val_succ]
  norm_num
  rw [h7, h7']
  ring

/-- The weights of every coordinate sum to `1`. -/
theorem ottProb_sum_weight (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) (i : ottProb_idx Λ l S T) :
    ∑ a, ottProb_weight β q Λ l S T i a = 1 := by
  rcases i with u | c | c
  · change ∑ σ : ↥Λ.powerset, boltzmann Λ (fun _ ↦ β) 0 σ.1 / partitionFn Λ (fun _ ↦ β) 0 = 1
    rw [← Finset.sum_div, Finset.sum_coe_sort Λ.powerset fun S ↦ boltzmann Λ (fun _ ↦ β) 0 S]
    exact div_self (partitionFn_pos Λ _ 0).ne'
  · change ∑ c : Bool, (if c = true then q else 1 - q) = 1
    simp
  · exact ottConst_sum_codeWeight β

/-- The expectation of a real observable `F` on the sample space. -/
noncomputable def ottProb_mean (β q : ℝ) (Λ : Finset Site) (l S T : ℕ)
    (F : ottProb_space Λ l S T → ℝ) : ℝ :=
  ∑ ω : ottProb_space Λ l S T, (∏ i, ottProb_weight β q Λ l S T i (ω i)) * F ω

/-- The expectation of a complex observable `F` on the sample space. -/
noncomputable def ottProb_expect (β q : ℝ) (Λ : Finset Site) (l S T : ℕ)
    (F : ottProb_space Λ l S T → ℂ) : ℂ :=
  ∑ ω : ottProb_space Λ l S T, ((∏ i, ottProb_weight β q Λ l S T i (ω i) : ℝ) : ℂ) * F ω

open Classical in
/-- The probability of an event `E` of the sample space. -/
noncomputable def ottProb_prob (β q : ℝ) (Λ : Finset Site) (l S T : ℕ)
    (E : ottProb_space Λ l S T → Prop) : ℝ :=
  ottProb_mean β q Λ l S T fun ω ↦ if E ω then 1 else 0

/-- The noise read off a sample `ω`: the coin `(t, w)` is the coordinate `(t - 1, w)` for
`1 ≤ t ≤ T` and `w` a centre, and tails otherwise; the code `(t, w, s, x)` is the coordinate
`(t - 1, w, s, x)` for `1 ≤ t ≤ T`, `w` a centre, `s < S` and `x ∈ Λ`, and `0` otherwise. -/
def ottProb_noise (Λ : Finset Site) (l S T : ℕ) (ω : ottProb_space Λ l S T) : OttNoise where
  init := (show ↥Λ.powerset from ω (Sum.inl ())).1
  coin t w := if h : (1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l then
      (show Bool from ω (Sum.inr (Sum.inl (⟨t - 1, by omega⟩, ⟨w, h.2⟩))))
    else false
  code t w s x := if h : ((1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l) ∧ s < S ∧ x ∈ Λ then
      (show Fin 14 from
        ω (Sum.inr (Sum.inr (⟨t - 1, by omega⟩, ⟨w, h.1.2⟩, ⟨s, h.2.1⟩, ⟨x, h.2.2⟩))))
    else 0

/-- The coin `(t, w)` of a sample, for `1 ≤ t ≤ T` and `w` a centre, is the coordinate
`(t - 1, w)`. -/
theorem ottProb_noise_coin (Λ : Finset Site) (l S T : ℕ) (ω : ottProb_space Λ l S T) {t : ℕ}
    {w : Site} (h : (1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l) :
    (ottProb_noise Λ l S T ω).coin t w =
      (show Bool from ω (Sum.inr (Sum.inl (⟨t - 1, by omega⟩, ⟨w, h.2⟩)))) :=
  dite_eq_left h

/-- The coins of a sample outside the index range are tails. -/
theorem ottProb_noise_coin_of_not (Λ : Finset Site) (l S T : ℕ) (ω : ottProb_space Λ l S T)
    {t : ℕ} {w : Site} (h : ¬((1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l)) :
    (ottProb_noise Λ l S T ω).coin t w = false :=
  dite_eq_right h

/-- The code `(t, w, s, x)` of a sample, for `1 ≤ t ≤ T`, `w` a centre, `s < S` and `x ∈ Λ`, is
the coordinate `(t - 1, w, s, x)`. -/
theorem ottProb_noise_code (Λ : Finset Site) (l S T : ℕ) (ω : ottProb_space Λ l S T) {t : ℕ}
    {w : Site} {s : ℕ} {x : Site}
    (h : ((1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l) ∧ s < S ∧ x ∈ Λ) :
    (ottProb_noise Λ l S T ω).code t w s x = (show Fin 14 from
      ω (Sum.inr (Sum.inr (⟨t - 1, by omega⟩, ⟨w, h.1.2⟩, ⟨s, h.2.1⟩, ⟨x, h.2.2⟩)))) :=
  dite_eq_left h

/-- The codes of a sample outside the index range are `0`. -/
theorem ottProb_noise_code_of_not (Λ : Finset Site) (l S T : ℕ) (ω : ottProb_space Λ l S T)
    {t : ℕ} {w : Site} {s : ℕ} {x : Site}
    (h : ¬(((1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l) ∧ s < S ∧ x ∈ Λ)) :
    (ottProb_noise Λ l S T ω).code t w s x = 0 :=
  dite_eq_right h

/-- The initial configuration of a sample lies in `Λ`. -/
theorem ottProb_noise_init_subset (Λ : Finset Site) (l S T : ℕ) (ω : ottProb_space Λ l S T) :
    (ottProb_noise Λ l S T ω).init ⊆ Λ :=
  Finset.mem_powerset.1 (show ↥Λ.powerset from ω (Sum.inl ())).2

/-- The total weight of the sample space is `1`. -/
theorem ottProb_mean_one (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) :
    ottProb_mean β q Λ l S T (fun _ ↦ 1) = 1 := by
  simp only [ottProb_mean, mul_one]
  exact ottPolymer_sum_prodWeight _ (ottProb_sum_weight β q Λ l S T)

/-- The complex expectation of a real observable is the real expectation. -/
theorem ottProb_expect_ofReal (β q : ℝ) (Λ : Finset Site) (l S T : ℕ)
    (F : ottProb_space Λ l S T → ℝ) :
    ottProb_expect β q Λ l S T (fun ω ↦ (F ω : ℂ)) = (ottProb_mean β q Λ l S T F : ℂ) := by
  simp only [ottProb_expect, ottProb_mean, Complex.ofReal_sum, Complex.ofReal_mul]

end Ising3D
