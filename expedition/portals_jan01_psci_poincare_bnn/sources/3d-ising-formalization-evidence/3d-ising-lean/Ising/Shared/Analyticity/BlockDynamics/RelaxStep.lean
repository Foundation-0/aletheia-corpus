import Ising.Shared.Analyticity.BlockDynamics.RelaxDefs
import Ising.Shared.Analyticity.BlockDynamics.DynBasic
import Ising.Shared.Analyticity.BlockDynamics.DynSite

/-!
# Stage D of the Ott route: one step of the local chains (tools for D1)

Tools for the one-step inequality D1 (`ottRelax_one_step`, in `OttRelaxBound`).

* Deterministic: at a site `x ∈ R` a step of the dynamics is the block update of the unique
  active centre within sup-distance `l` of `x`, or does nothing if there is none
  (`ottRelax_step_mem_of_active`, `ottRelax_step_mem_of_not_active`); hence the exact
  decomposition `ottRelax_step_indicator` of the indicator of a disagreement at `x` after the
  step.
* Coordinates: `ottRelax_kind` gives the step of a coordinate of the sample space and tells
  whether it is a coin; the coins and the codes of the step `t` only read the coordinates of that
  step (`ottRelax_noise_coin_congr`, `ottRelax_noise_code_congr`), and the chains at time `t` only
  read the coordinates of the steps `≤ t` (`ottRelax_run_congr`).
* Probability: a centre `w` is active at a given step with probability `ottRelax_actProb Λ l w`
  (`ottRelax_mean_active`), independently of every observable that does not read the coins of
  that step (`ottRelax_mean_active_mul`); linearity of the expectation (`ottRelax_mean_add`,
  `ottRelax_mean_sum`, `ottRelax_mean_const_mul`).
-/

namespace Ising3D

/-! ### One step at a site -/

/-- Two active centres within sup-distance `2 l + 2` of each other coincide. -/
theorem ottRelax_active_unique {l : ℕ} {coin : Site → Bool} {w w' : Site}
    (hw : ottDyn_active l coin w) (hw' : ottDyn_active l coin w')
    (h : w' ∈ ottBlock_ball w (2 * l + 2)) : w' = w := by
  by_contra hne
  have h1 := hw.2 w' h hne
  rw [hw'.1] at h1
  exact Bool.noConfusion h1

/-- If no centre within sup-distance `l` of `x` is active, the step does not change the spin at
`x`. -/
theorem ottRelax_step_mem_of_not_active (Λ R : Finset Site) (l S : ℕ) {coin : Site → Bool}
    (code : Site → ℕ → Site → Fin 14) (σ : Finset Site) {x : Site}
    (h : ∀ w ∈ ottBlock_ball x l, ¬ottDyn_active l coin w) :
    x ∈ ottDyn_step Λ R l S coin code σ ↔ x ∈ σ := by
  simp only [ottDyn_step, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨-, ⟨w, hw, hact, -⟩ | ⟨-, hx⟩⟩
    · exact absurd hact (h w hw)
    · exact hx
  · intro hx
    exact ⟨Or.inl hx, Or.inr ⟨h, hx⟩⟩

/-- If the centre `w` within sup-distance `l` of `x ∈ R` is active, the spin at `x` after the
step is its spin after the block update of `w`. -/
theorem ottRelax_step_mem_of_active (Λ R : Finset Site) (l S : ℕ) {coin : Site → Bool}
    (code : Site → ℕ → Site → Fin 14) (σ : Finset Site) {x w : Site} (hx : x ∈ R)
    (hw : w ∈ ottBlock_ball x l) (hact : ottDyn_active l coin w) :
    x ∈ ottDyn_step Λ R l S coin code σ ↔ x ∈ ottDyn_blockUpdate Λ R l S (code w) w σ := by
  simp only [ottDyn_step, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨-, ⟨w', hw', hact', hx'⟩ | ⟨hno, -⟩⟩
    · have h1 : w' ∈ ottBlock_ball w (2 * l + 2) :=
        ottBlock_ball_mono w (by omega)
          (ottBlock_mem_ball_add (ottBlock_mem_ball_comm.1 hw) hw')
      rw [ottRelax_active_unique hact hact' h1] at hx'
      exact hx'
    · exact absurd hact (hno w hw)
  · intro hxw
    exact ⟨Or.inr hx, Or.inl ⟨w, hw, hact, hxw⟩⟩

/-- **One step, pointwise.** For `x ∈ R`, the indicator of a disagreement at `x` between two
configurations after a common step is the indicator before the step, minus its part on the
event that some centre within `l` of `x` is active, plus, for each such centre `w`, the indicator
that `w` is active and that the two block updates of `w` disagree at `x`. -/
theorem ottRelax_step_indicator (Λ R : Finset Site) (l S : ℕ) (coin : Site → Bool)
    (code : Site → ℕ → Site → Fin 14) (σ τ : Finset Site) {x : Site} (hx : x ∈ R) :
    (if ¬(x ∈ ottDyn_step Λ R l S coin code σ ↔ x ∈ ottDyn_step Λ R l S coin code τ)
        then (1 : ℝ) else 0) =
      (if ¬(x ∈ σ ↔ x ∈ τ) then (1 : ℝ) else 0) -
        ∑ w ∈ ottBlock_ball x l, (if ottDyn_active l coin w then (1 : ℝ) else 0) *
          (if ¬(x ∈ σ ↔ x ∈ τ) then (1 : ℝ) else 0) +
        ∑ w ∈ ottBlock_ball x l, (if ottDyn_active l coin w then (1 : ℝ) else 0) *
          (if ¬(x ∈ ottDyn_blockUpdate Λ R l S (code w) w σ ↔
              x ∈ ottDyn_blockUpdate Λ R l S (code w) w τ) then (1 : ℝ) else 0) := by
  by_cases hex : ∃ w ∈ ottBlock_ball x l, ottDyn_active l coin w
  · obtain ⟨w₀, hw₀, hact⟩ := hex
    have hzero : ∀ w ∈ ottBlock_ball x l, w ≠ w₀ → ¬ottDyn_active l coin w := by
      intro w hw hne hact'
      exact hne (ottRelax_active_unique hact hact' (ottBlock_ball_mono w₀ (by omega)
        (ottBlock_mem_ball_add (ottBlock_mem_ball_comm.1 hw₀) hw)))
    rw [Finset.sum_eq_single w₀ (fun w hw hne ↦ by simp only [hzero w hw hne, ↓reduceIte,
        zero_mul]) (fun h ↦ absurd hw₀ h),
      Finset.sum_eq_single w₀ (fun w hw hne ↦ by simp only [hzero w hw hne, ↓reduceIte,
        zero_mul]) (fun h ↦ absurd hw₀ h)]
    simp only [ottRelax_step_mem_of_active Λ R l S code σ hx hw₀ hact,
      ottRelax_step_mem_of_active Λ R l S code τ hx hw₀ hact, hact, ↓reduceIte, one_mul,
      sub_self, zero_add]
  · have hno : ∀ w ∈ ottBlock_ball x l, ¬ottDyn_active l coin w :=
      fun w hw h ↦ hex ⟨w, hw, h⟩
    rw [Finset.sum_eq_zero (fun w hw ↦ by simp only [hno w hw, ↓reduceIte, zero_mul]),
      Finset.sum_eq_zero (fun w hw ↦ by simp only [hno w hw, ↓reduceIte, zero_mul])]
    simp only [ottRelax_step_mem_of_not_active Λ R l S code σ hno,
      ottRelax_step_mem_of_not_active Λ R l S code τ hno, sub_zero, add_zero]

/-- The plus local chain at time `t + 1` is one step (with the coins and codes of index `t + 1`)
of the chain at time `t`. -/
theorem ottRelax_plus_succ (Λ R : Finset Site) (l S : ℕ) (ν : OttNoise) {t₀ t : ℕ}
    (h : t₀ ≤ t) :
    ottDyn_plus Λ R l S ν t₀ (t + 1) =
      ottDyn_step Λ R l S (ν.coin (t + 1)) (ν.code (t + 1)) (ottDyn_plus Λ R l S ν t₀ t) := by
  have h1 : t + 1 - t₀ = t - t₀ + 1 := by omega
  have h2 : t₀ + (t - t₀) + 1 = t + 1 := by omega
  rw [ottDyn_plus, ottDyn_plus, h1, ottDyn_run, h2]

/-- The minus local chain at time `t + 1` is one step (with the coins and codes of index
`t + 1`) of the chain at time `t`. -/
theorem ottRelax_minus_succ (Λ R : Finset Site) (l S : ℕ) (ν : OttNoise) {t₀ t : ℕ}
    (h : t₀ ≤ t) :
    ottDyn_minus Λ R l S ν t₀ (t + 1) =
      ottDyn_step Λ R l S (ν.coin (t + 1)) (ν.code (t + 1)) (ottDyn_minus Λ R l S ν t₀ t) := by
  have h1 : t + 1 - t₀ = t - t₀ + 1 := by omega
  have h2 : t₀ + (t - t₀) + 1 = t + 1 := by omega
  rw [ottDyn_minus, ottDyn_minus, h1, ottDyn_run, h2]

/-- The plus local chain has fewer minus spins than the minus local chain. -/
theorem ottRelax_plus_subset_minus (Λ R : Finset Site) (l S : ℕ) (ν : OttNoise) (t₀ t : ℕ) :
    ottDyn_plus Λ R l S ν t₀ t ⊆ ottDyn_minus Λ R l S ν t₀ t :=
  ottDyn_run_mono Λ R l S ν t₀ (Finset.empty_subset Λ) (t - t₀)

/-- The minus local chain stays inside `Λ`. -/
theorem ottRelax_minus_subset {Λ R : Finset Site} (hR : R ⊆ Λ) (l S : ℕ) (ν : OttNoise)
    (t₀ t : ℕ) : ottDyn_minus Λ R l S ν t₀ t ⊆ Λ :=
  ottDyn_run_subset hR l S ν t₀ subset_rfl (t - t₀)

/-! ### Coordinates of the sample space -/

/-- The step of a coordinate of the sample space (`0` for the initial configuration, `i + 1` for
the coins and codes with time index `i : Fin T`) and whether it is a coin. -/
def ottRelax_kind (Λ : Finset Site) (l S T : ℕ) : ottProb_idx Λ l S T → ℕ × Bool
  | Sum.inl _ => (0, false)
  | Sum.inr (Sum.inl c) => (c.1.1 + 1, true)
  | Sum.inr (Sum.inr c) => (c.1.1 + 1, false)

/-- The coins of the step `t` of a sample only read the coin coordinates of the step `t`. -/
theorem ottRelax_noise_coin_congr (Λ : Finset Site) (l S T : ℕ) {ω ω' : ottProb_space Λ l S T}
    {t : ℕ} (h : ∀ i, ottRelax_kind Λ l S T i = (t, true) → ω i = ω' i) :
    (ottProb_noise Λ l S T ω).coin t = (ottProb_noise Λ l S T ω').coin t := by
  funext w
  by_cases hc : (1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l
  · rw [ottProb_noise_coin Λ l S T ω hc, ottProb_noise_coin Λ l S T ω' hc]
    refine h _ ?_
    simp only [ottRelax_kind, Prod.mk.injEq, and_true]
    omega
  · rw [ottProb_noise_coin_of_not Λ l S T ω hc, ottProb_noise_coin_of_not Λ l S T ω' hc]

/-- The codes of the step `t` of a sample only read the code coordinates of the step `t`. -/
theorem ottRelax_noise_code_congr (Λ : Finset Site) (l S T : ℕ) {ω ω' : ottProb_space Λ l S T}
    {t : ℕ} (h : ∀ i, ottRelax_kind Λ l S T i = (t, false) → ω i = ω' i) :
    (ottProb_noise Λ l S T ω).code t = (ottProb_noise Λ l S T ω').code t := by
  funext w s x
  by_cases hc : ((1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l) ∧ s < S ∧ x ∈ Λ
  · rw [ottProb_noise_code Λ l S T ω hc, ottProb_noise_code Λ l S T ω' hc]
    refine h _ ?_
    simp only [ottRelax_kind, Prod.mk.injEq, and_true]
    omega
  · rw [ottProb_noise_code_of_not Λ l S T ω hc, ottProb_noise_code_of_not Λ l S T ω' hc]

/-- The chain run from time `t₀` for `d` steps only reads the coordinates of the steps
`≤ t₀ + d`. -/
theorem ottRelax_run_congr (Λ R : Finset Site) (l S T : ℕ) {ω ω' : ottProb_space Λ l S T}
    (t₀ : ℕ) (σ₀ : Finset Site) {t : ℕ}
    (h : ∀ i, (ottRelax_kind Λ l S T i).1 ≤ t → ω i = ω' i) (d : ℕ) (hd : t₀ + d ≤ t) :
    ottDyn_run Λ R l S (ottProb_noise Λ l S T ω) t₀ σ₀ d =
      ottDyn_run Λ R l S (ottProb_noise Λ l S T ω') t₀ σ₀ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [ottDyn_run, ottDyn_run, ih (by omega),
      ottRelax_noise_coin_congr Λ l S T (ω := ω) (ω' := ω') (t := t₀ + d + 1)
        (fun i hi ↦ h i (by rw [hi]; omega)),
      ottRelax_noise_code_congr Λ l S T (ω := ω) (ω' := ω') (t := t₀ + d + 1)
        (fun i hi ↦ h i (by rw [hi]; omega))]

/-- The plus local chain at time `t` only reads the coordinates of the steps `≤ t`. -/
theorem ottRelax_plus_congr (Λ R : Finset Site) (l S T : ℕ) {ω ω' : ottProb_space Λ l S T}
    {t₀ t : ℕ} (ht : t₀ ≤ t) (h : ∀ i, (ottRelax_kind Λ l S T i).1 ≤ t → ω i = ω' i) :
    ottDyn_plus Λ R l S (ottProb_noise Λ l S T ω) t₀ t =
      ottDyn_plus Λ R l S (ottProb_noise Λ l S T ω') t₀ t :=
  ottRelax_run_congr Λ R l S T t₀ ∅ h (t - t₀) (by omega)

/-- The minus local chain at time `t` only reads the coordinates of the steps `≤ t`. -/
theorem ottRelax_minus_congr (Λ R : Finset Site) (l S T : ℕ) {ω ω' : ottProb_space Λ l S T}
    {t₀ t : ℕ} (ht : t₀ ≤ t) (h : ∀ i, (ottRelax_kind Λ l S T i).1 ≤ t → ω i = ω' i) :
    ottDyn_minus Λ R l S (ottProb_noise Λ l S T ω) t₀ t =
      ottDyn_minus Λ R l S (ottProb_noise Λ l S T ω') t₀ t :=
  ottRelax_run_congr Λ R l S T t₀ Λ h (t - t₀) (by omega)

/-! ### The probability that a centre is active -/

/-- The step and the centre of a coin coordinate of the sample space (`none` for the other
coordinates). -/
def ottRelax_coinOf (Λ : Finset Site) (l S T : ℕ) : ottProb_idx Λ l S T → Option (ℕ × Site)
  | Sum.inl _ => none
  | Sum.inr (Sum.inl c) => some (c.1.1 + 1, c.2.1)
  | Sum.inr (Sum.inr _) => none

/-- The coin `(t, w)` of a sample only reads the coin coordinate `(t, w)`. -/
theorem ottRelax_noise_coin_congr_site (Λ : Finset Site) (l S T : ℕ)
    {ω ω' : ottProb_space Λ l S T} {t : ℕ} {w : Site}
    (h : ∀ i, ottRelax_coinOf Λ l S T i = some (t, w) → ω i = ω' i) :
    (ottProb_noise Λ l S T ω).coin t w = (ottProb_noise Λ l S T ω').coin t w := by
  by_cases hc : (1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l
  · rw [ottProb_noise_coin Λ l S T ω hc, ottProb_noise_coin Λ l S T ω' hc]
    refine h _ ?_
    simp only [ottRelax_coinOf, Option.some.injEq, Prod.mk.injEq, and_true]
    omega
  · rw [ottProb_noise_coin_of_not Λ l S T ω hc, ottProb_noise_coin_of_not Λ l S T ω' hc]

/-- The law of the coin `(t, w)` of a sample, `1 ≤ t ≤ T`, `w` a centre, is Bernoulli(`q`). -/
theorem ottRelax_mean_coin (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {t : ℕ}
    (ht : 1 ≤ t ∧ t ≤ T) {w : Site} (hw : w ∈ ottDyn_centres Λ l) (h : Bool → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ h ((ottProb_noise Λ l S T ω).coin t w)) =
      q * h true + (1 - q) * h false := by
  have e : (fun ω : ottProb_space Λ l S T ↦ h ((ottProb_noise Λ l S T ω).coin t w)) =
      fun ω ↦ h (show Bool from ω (Sum.inr (Sum.inl (⟨t - 1, by omega⟩, ⟨w, hw⟩)))) :=
    funext fun ω ↦ by rw [ottProb_noise_coin Λ l S T ω ⟨ht, hw⟩]
  rw [e]
  refine (ottDyn_mean_coord β q (Sum.inr (Sum.inl (⟨t - 1, by omega⟩, ⟨w, hw⟩)) :
    ottProb_idx Λ l S T) (fun a : Bool ↦ h a)).trans ?_
  change ∑ a : Bool, (if a = true then q else 1 - q) * h a = _
  rw [Fintype.sum_bool]
  simp

/-- For a sample, the centre `w` is active at the step `t` iff among the centres within
sup-distance `2 l + 2` of `w` exactly the coin of `w` is heads. -/
theorem ottRelax_active_iff (Λ : Finset Site) (l S T : ℕ) (ω : ottProb_space Λ l S T) (t : ℕ)
    {w : Site} (hw : w ∈ ottDyn_centres Λ l) :
    ottDyn_active l ((ottProb_noise Λ l S T ω).coin t) w ↔
      ∀ w' ∈ ottDyn_centres Λ l ∩ ottBlock_ball w (2 * l + 2),
        ((ottProb_noise Λ l S T ω).coin t w' = true ↔ w' = w) := by
  constructor
  · rintro ⟨h1, h2⟩ w' hw'
    constructor
    · intro h
      by_contra hne
      rw [h2 w' (Finset.mem_inter.1 hw').2 hne] at h
      exact Bool.noConfusion h
    · rintro rfl
      exact h1
  · intro h
    refine ⟨(h w (Finset.mem_inter.2 ⟨hw, ottBlock_self_mem_ball w _⟩)).2 rfl, ?_⟩
    intro w' hw' hne
    by_cases hc : w' ∈ ottDyn_centres Λ l
    · have h1 := h w' (Finset.mem_inter.2 ⟨hc, hw'⟩)
      by_contra hcon
      exact hne (h1.1 (by simpa using hcon))
    · exact ottProb_noise_coin_of_not Λ l S T ω fun h' ↦ hc h'.2

/-- **Activity probability.** For `1 ≤ t ≤ T`, a centre `w` is active at the step `t` with
probability `q (1 - q)^{n_w}`, `n_w + 1` being the number of centres within sup-distance
`2 l + 2` of `w` (for `q = ottConst_q l` this is `ottRelax_actProb Λ l w`). -/
theorem ottRelax_mean_active (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {t : ℕ}
    (ht : 1 ≤ t ∧ t ≤ T) {w : Site} (hw : w ∈ ottDyn_centres Λ l) :
    ottProb_mean β q Λ l S T (fun ω ↦
        if ottDyn_active l ((ottProb_noise Λ l S T ω).coin t) w then (1 : ℝ) else 0) =
      q * (1 - q) ^ ((ottDyn_centres Λ l ∩ ottBlock_ball w (2 * l + 2)).card - 1) := by
  set C := ottDyn_centres Λ l ∩ ottBlock_ball w (2 * l + 2) with hC
  have hwC : w ∈ C := Finset.mem_inter.2 ⟨hw, ottBlock_self_mem_ball w _⟩
  have hprod := ottPolymer_expect_prod (ottProb_weight β q Λ l S T)
    (ottProb_sum_weight β q Λ l S T) C
    (fun w' ↦ Finset.univ.filter fun i ↦ ottRelax_coinOf Λ l S T i = some (t, w'))
    (fun a _ b _ hab ↦ Finset.disjoint_left.2 fun i hi hi' ↦ hab (by
      have h1 := (Finset.mem_filter.1 hi).2
      have h2 := (Finset.mem_filter.1 hi').2
      rw [h1, Option.some.injEq, Prod.mk.injEq] at h2
      exact h2.2))
    (fun w' ω ↦ if ((ottProb_noise Λ l S T ω).coin t w' = true ↔ w' = w) then (1 : ℝ) else 0)
    (fun w' _ ω ω' h ↦ by
      have e := ottRelax_noise_coin_congr_site Λ l S T (ω := ω) (ω' := ω') (t := t) (w := w')
        fun i hi ↦ h i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      simp only [e])
  have hcoord : ∀ w' ∈ C, ottProb_mean β q Λ l S T (fun ω ↦
      if ((ottProb_noise Λ l S T ω).coin t w' = true ↔ w' = w) then (1 : ℝ) else 0) =
        if w' = w then q else 1 - q := by
    intro w' hw'
    rw [ottRelax_mean_coin β q Λ l S T ht (Finset.mem_inter.1 hw').1
      fun a ↦ if (a = true ↔ w' = w) then (1 : ℝ) else 0]
    by_cases hww : w' = w <;> simp [hww]
  have hind : (fun ω : ottProb_space Λ l S T ↦
      if ottDyn_active l ((ottProb_noise Λ l S T ω).coin t) w then (1 : ℝ) else 0) =
      fun ω ↦ ∏ w' ∈ C,
        if ((ottProb_noise Λ l S T ω).coin t w' = true ↔ w' = w) then (1 : ℝ) else 0 := by
    funext ω
    rw [Finset.prod_boole]
    simp only [ottRelax_active_iff Λ l S T ω t hw, hC]
  rw [hind]
  refine hprod.trans ((Finset.prod_congr rfl hcoord).trans ?_)
  rw [← Finset.mul_prod_erase C _ hwC, ite_eq_left rfl,
    Finset.prod_congr rfl fun w' hw' ↦ ite_eq_right (Finset.ne_of_mem_erase hw'),
    Finset.prod_const, Finset.card_erase_of_mem hwC]

/-- **Independence of the activity.** For `1 ≤ t ≤ T` and a centre `w`, the event that `w` is
active at the step `t` is independent of every observable that does not read the coin
coordinates of the step `t`. -/
theorem ottRelax_mean_active_mul (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {t : ℕ}
    (ht : 1 ≤ t ∧ t ≤ T) {w : Site} (hw : w ∈ ottDyn_centres Λ l)
    (H : ottProb_space Λ l S T → ℝ)
    (hH : ∀ ω ω', (∀ i, ottRelax_kind Λ l S T i ≠ (t, true) → ω i = ω' i) → H ω = H ω') :
    ottProb_mean β q Λ l S T (fun ω ↦
        (if ottDyn_active l ((ottProb_noise Λ l S T ω).coin t) w then (1 : ℝ) else 0) * H ω) =
      q * (1 - q) ^ ((ottDyn_centres Λ l ∩ ottBlock_ball w (2 * l + 2)).card - 1) *
        ottProb_mean β q Λ l S T H := by
  rw [← ottRelax_mean_active β q Λ l S T ht hw]
  exact ottPolymer_expect_mul (ottProb_weight β q Λ l S T) (ottProb_sum_weight β q Λ l S T)
    (Finset.univ.filter fun i ↦ ottRelax_kind Λ l S T i = (t, true))
    (fun ω ↦ if ottDyn_active l ((ottProb_noise Λ l S T ω).coin t) w then (1 : ℝ) else 0) H
    (fun ω ω' h ↦ by
      have e := ottRelax_noise_coin_congr Λ l S T (ω := ω) (ω' := ω') (t := t)
        fun i hi ↦ h i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)
      simp only [e])
    fun ω ω' h ↦ hH ω ω' fun i hi ↦ h i fun hmem ↦ hi (Finset.mem_filter.1 hmem).2

/-! ### Linearity of the expectation -/

/-- `E[F + G] = E[F] + E[G]`. -/
theorem ottRelax_mean_add (β q : ℝ) (Λ : Finset Site) (l S T : ℕ)
    (F G : ottProb_space Λ l S T → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ F ω + G ω) =
      ottProb_mean β q Λ l S T F + ottProb_mean β q Λ l S T G := by
  unfold ottProb_mean
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- `E[Σ_j F_j] = Σ_j E[F_j]`. -/
theorem ottRelax_mean_sum (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {ι : Type*} (s : Finset ι)
    (F : ι → ottProb_space Λ l S T → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ ∑ j ∈ s, F j ω) =
      ∑ j ∈ s, ottProb_mean β q Λ l S T (F j) := by
  have h := ottDyn_mean_sum_mul β q Λ l S T s (fun _ ↦ 1) F
  simpa only [one_mul] using h

/-- `E[c F] = c E[F]`. -/
theorem ottRelax_mean_const_mul (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) (c : ℝ)
    (F : ottProb_space Λ l S T → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ c * F ω) = c * ottProb_mean β q Λ l S T F := by
  unfold ottProb_mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

end Ising3D
