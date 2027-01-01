import Ising.Shared.Analyticity.BlockDynamics.DynDefs

/-!
# Stage C of the Ott route: deterministic properties of the block dynamics

Statements about the dynamics as a function of an arbitrary noise (no probability):

* **C2** monotonicity: `ottDyn_update_mono`, `ottDyn_blockUpdate_mono`, `ottDyn_step_mono`,
  `ottDyn_run_mono` (configurations are sets of minus spins, so "monotone" is monotone for
  inclusion);
* frozen sites: `ottDyn_mem_blockUpdate_of_notMem` (a block update only changes spins of
  `B_l(w) ∩ R`), `ottDyn_step_mem_of_notMem` (a step restricted to `R` does not change the spins
  outside `R`);
* **C3** sandwich: `ottDyn_sandwich`: `X^{R,+}_{t₀,t} ≥ s_t ≥ X^{R,-}_{t₀,t}` on the whole of `Λ`;
* **C5** one-step locality: `ottDyn_step_local`;
* **C6** locality of the local chains: `ottDyn_run_local`.
-/

namespace Ising3D

/-- The sum of the neighbouring spins decreases when minus spins are added. -/
theorem ottDyn_nbrSum_anti (Λ : Finset Site) {σ σ' : Finset Site} (h : σ ⊆ σ') (x : Site) :
    ottDyn_nbrSum Λ σ' x ≤ ottDyn_nbrSum Λ σ x := by
  unfold ottDyn_nbrSum
  refine Finset.sum_le_sum fun y _ ↦ ?_
  by_cases hy : y ∈ σ
  · simp [hy, h hy]
  · by_cases hy' : y ∈ σ' <;> simp [hy, hy']

/-- **C2 (site update).** The single-site heat-bath update is monotone in the configuration. -/
theorem ottDyn_update_mono (Λ : Finset Site) (c : Fin 14) {σ σ' : Finset Site} (h : σ ⊆ σ')
    (x : Site) : ottDyn_update Λ c σ x ⊆ ottDyn_update Λ c σ' x := by
  have hk := ottDyn_nbrSum_anti Λ h x
  unfold ottDyn_update
  by_cases h1 : (c.val : ℤ) ≤ ottDyn_nbrSum Λ σ' x + 6
  · have h2 : (c.val : ℤ) ≤ ottDyn_nbrSum Λ σ x + 6 := by omega
    simp only [h1, h2, ↓reduceIte]
    exact Finset.erase_subset_erase x h
  · simp only [h1, ↓reduceIte]
    split_ifs
    · exact (Finset.erase_subset x σ).trans (h.trans (Finset.subset_insert x σ'))
    · exact Finset.insert_subset_insert x h

/-- A sweep is monotone in the configuration. -/
theorem ottDyn_sweep_mono (Λ : Finset Site) (sites : List Site) (c : Site → Fin 14)
    {σ σ' : Finset Site} (h : σ ⊆ σ') :
    ottDyn_sweep Λ sites c σ ⊆ ottDyn_sweep Λ sites c σ' := by
  unfold ottDyn_sweep
  induction sites generalizing σ σ' with
  | nil => exact h
  | cons x sites ih => exact ih (ottDyn_update_mono Λ (c x) h x)

/-- Successive sweeps are monotone in the configuration. -/
theorem ottDyn_sweeps_mono (Λ : Finset Site) (sites : List Site) (c : ℕ → Site → Fin 14)
    (s : ℕ) {σ σ' : Finset Site} (h : σ ⊆ σ') :
    ottDyn_sweeps Λ sites c s σ ⊆ ottDyn_sweeps Λ sites c s σ' := by
  induction s with
  | zero => exact h
  | succ s ih => exact ottDyn_sweep_mono Λ sites (c s) ih

/-- **C2 (block update).** A block update is monotone in the configuration. -/
theorem ottDyn_blockUpdate_mono (Λ R : Finset Site) (l S : ℕ) (c : ℕ → Site → Fin 14) (w : Site)
    {σ σ' : Finset Site} (h : σ ⊆ σ') :
    ottDyn_blockUpdate Λ R l S c w σ ⊆ ottDyn_blockUpdate Λ R l S c w σ' :=
  ottDyn_sweeps_mono Λ _ c S h

/-- **C2.** Every step of the dynamics is monotone in the configuration. -/
theorem ottDyn_step_mono (Λ R : Finset Site) (l S : ℕ) (coin : Site → Bool)
    (code : Site → ℕ → Site → Fin 14) {σ σ' : Finset Site} (h : σ ⊆ σ') :
    ottDyn_step Λ R l S coin code σ ⊆ ottDyn_step Λ R l S coin code σ' := by
  intro x hx
  simp only [ottDyn_step, Finset.mem_filter, Finset.mem_union] at hx ⊢
  obtain ⟨hx1, hx2⟩ := hx
  refine ⟨hx1.imp (fun a ↦ h a) id, ?_⟩
  rcases hx2 with ⟨w, hw, hact, hxw⟩ | ⟨hno, hxσ⟩
  · exact Or.inl ⟨w, hw, hact, ottDyn_blockUpdate_mono Λ R l S (code w) w h hxw⟩
  · exact Or.inr ⟨hno, h hxσ⟩

/-- **C2 (chains).** The dynamics is monotone in the initial configuration. -/
theorem ottDyn_run_mono (Λ R : Finset Site) (l S : ℕ) (ν : OttNoise) (t₀ : ℕ)
    {σ σ' : Finset Site} (h : σ ⊆ σ') (d : ℕ) :
    ottDyn_run Λ R l S ν t₀ σ d ⊆ ottDyn_run Λ R l S ν t₀ σ' d := by
  induction d with
  | zero => exact h
  | succ d ih => exact ottDyn_step_mono Λ R l S _ _ ih

/-- A single-site update at `x` does not change the other spins. -/
theorem ottDyn_mem_update_of_ne (Λ : Finset Site) (c : Fin 14) (σ : Finset Site) {x y : Site}
    (h : y ≠ x) : y ∈ ottDyn_update Λ c σ x ↔ y ∈ σ := by
  unfold ottDyn_update
  split_ifs
  · exact Finset.mem_erase.trans (and_iff_right h)
  · exact Finset.mem_insert.trans (or_iff_right h)

/-- A sweep does not change the spins outside its list of sites. -/
theorem ottDyn_mem_sweep_of_notMem (Λ : Finset Site) (sites : List Site) (c : Site → Fin 14)
    (σ : Finset Site) {y : Site} (h : y ∉ sites) : y ∈ ottDyn_sweep Λ sites c σ ↔ y ∈ σ := by
  unfold ottDyn_sweep
  induction sites generalizing σ with
  | nil => rfl
  | cons x sites ih =>
    rw [List.foldl_cons, ih _ fun h' ↦ h (List.mem_cons_of_mem _ h')]
    exact ottDyn_mem_update_of_ne Λ (c x) σ fun e ↦ h (e ▸ List.mem_cons_self)

/-- Successive sweeps do not change the spins outside their list of sites. -/
theorem ottDyn_mem_sweeps_of_notMem (Λ : Finset Site) (sites : List Site)
    (c : ℕ → Site → Fin 14) (s : ℕ) (σ : Finset Site) {y : Site} (h : y ∉ sites) :
    y ∈ ottDyn_sweeps Λ sites c s σ ↔ y ∈ σ := by
  induction s with
  | zero => rfl
  | succ s ih => exact (ottDyn_mem_sweep_of_notMem Λ sites (c s) _ h).trans ih

/-- A block update only changes spins of `B_l(w) ∩ R`. -/
theorem ottDyn_mem_blockUpdate_of_notMem (Λ R : Finset Site) (l S : ℕ) (c : ℕ → Site → Fin 14)
    (w : Site) (σ : Finset Site) {y : Site} (h : ¬(y ∈ ottBlock_ball w l ∧ y ∈ R)) :
    y ∈ ottDyn_blockUpdate Λ R l S c w σ ↔ y ∈ σ := by
  refine ottDyn_mem_sweeps_of_notMem Λ _ c S σ fun h' ↦ h ?_
  obtain ⟨h1, h2⟩ := List.mem_filter.1 h'
  exact ⟨ottDyn_mem_blockList.1 h1, of_decide_eq_true h2⟩

/-- **Frozen sites.** A step of the dynamics restricted to `R` does not change the spins outside
`R`. -/
theorem ottDyn_step_mem_of_notMem (Λ R : Finset Site) (l S : ℕ) (coin : Site → Bool)
    (code : Site → ℕ → Site → Fin 14) (σ : Finset Site) {x : Site} (hx : x ∉ R) :
    x ∈ ottDyn_step Λ R l S coin code σ ↔ x ∈ σ := by
  have hb : ∀ w, x ∈ ottDyn_blockUpdate Λ R l S (code w) w σ ↔ x ∈ σ := fun w ↦
    ottDyn_mem_blockUpdate_of_notMem Λ R l S (code w) w σ fun h ↦ hx h.2
  simp only [ottDyn_step, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨-, ⟨w, -, -, h⟩ | ⟨-, h⟩⟩
    · exact (hb w).1 h
    · exact h
  · intro h
    refine ⟨Or.inl h, ?_⟩
    by_cases hex : ∃ w ∈ ottBlock_ball x l, ottDyn_active l coin w
    · obtain ⟨w, hw, hact⟩ := hex
      exact Or.inl ⟨w, hw, hact, (hb w).2 h⟩
    · exact Or.inr ⟨fun w hw hact ↦ hex ⟨w, hw, hact⟩, h⟩

/-- A single-site update at `x` can only add the minus spin `x`. -/
theorem ottDyn_update_subset_insert (Λ : Finset Site) (c : Fin 14) (σ : Finset Site) (x : Site) :
    ottDyn_update Λ c σ x ⊆ insert x σ := by
  unfold ottDyn_update
  split_ifs
  · exact (Finset.erase_subset x σ).trans (Finset.subset_insert x σ)
  · exact subset_rfl

/-- A single-site update at `x` can only remove the minus spin `x`. -/
theorem ottDyn_erase_subset_update (Λ : Finset Site) (c : Fin 14) (σ : Finset Site) (x : Site) :
    σ.erase x ⊆ ottDyn_update Λ c σ x := by
  unfold ottDyn_update
  split_ifs
  · exact subset_rfl
  · exact (Finset.erase_subset x σ).trans (Finset.subset_insert x σ)

/-- **Lower half of the sandwich for sweeps.** For `R ⊆ Λ`, the sweeps over the sites of a list
lying in `R`, started from a set of minus spins `σ₁ ⊆ R`, stay below (as sets of minus spins) the
sweeps over the sites lying in `Λ` started from `σ₂ ⊇ σ₁`, and stay inside `R`. -/
theorem ottDyn_sweeps_restrict_subset {Λ R : Finset Site} (hR : R ⊆ Λ) (sites : List Site)
    (c : ℕ → Site → Fin 14) (s : ℕ) {σ₁ σ₂ : Finset Site} (h : σ₁ ⊆ σ₂) (h₁ : σ₁ ⊆ R) :
    ottDyn_sweeps Λ (sites.filter (· ∈ R)) c s σ₁ ⊆
        ottDyn_sweeps Λ (sites.filter (· ∈ Λ)) c s σ₂ ∧
      ottDyn_sweeps Λ (sites.filter (· ∈ R)) c s σ₁ ⊆ R := by
  induction s with
  | zero => exact ⟨h, h₁⟩
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih
    change ottDyn_sweep Λ _ (c s) _ ⊆ ottDyn_sweep Λ _ (c s) _ ∧ ottDyn_sweep Λ _ (c s) _ ⊆ R
    generalize ottDyn_sweeps Λ (sites.filter (· ∈ R)) c s σ₁ = τ₁ at ih1 ih2 ⊢
    generalize ottDyn_sweeps Λ (sites.filter (· ∈ Λ)) c s σ₂ = τ₂ at ih1 ⊢
    unfold ottDyn_sweep
    induction sites generalizing τ₁ τ₂ with
    | nil => exact ⟨ih1, ih2⟩
    | cons x sites ihs =>
      by_cases hxR : x ∈ R
      · have hxΛ : x ∈ Λ := hR hxR
        rw [List.filter_cons_of_pos (p := (· ∈ R)) (by simpa using hxR),
          List.filter_cons_of_pos (p := (· ∈ Λ)) (by simpa using hxΛ), List.foldl_cons,
          List.foldl_cons]
        exact ihs _
          ((ottDyn_update_subset_insert Λ (c s x) τ₁ x).trans (Finset.insert_subset hxR ih2)) _
          (ottDyn_update_mono Λ (c s x) ih1 x)
      · rw [List.filter_cons_of_neg (p := (· ∈ R)) (by simpa using hxR)]
        by_cases hxΛ : x ∈ Λ
        · rw [List.filter_cons_of_pos (p := (· ∈ Λ)) (by simpa using hxΛ), List.foldl_cons]
          refine ihs _ ih2 _ ?_
          refine (Finset.subset_erase.2 ⟨ih1, fun hx ↦ hxR (ih2 hx)⟩).trans ?_
          exact ottDyn_erase_subset_update Λ (c s x) τ₂ x
        · rw [List.filter_cons_of_neg (p := (· ∈ Λ)) (by simpa using hxΛ)]
          exact ihs _ ih2 _ ih1

/-- **Upper half of the sandwich for sweeps.** For `R ⊆ Λ`, the sweeps over the sites of a list
lying in `Λ`, started from `σ₂`, stay below (as sets of minus spins) the sweeps over the sites
lying in `R` started from `σ₃ ⊇ σ₂ ∪ (Λ \ R)`, and the latter keep all of `Λ \ R` minus. -/
theorem ottDyn_sweeps_subset_restrict {Λ R : Finset Site} (hR : R ⊆ Λ) (sites : List Site)
    (c : ℕ → Site → Fin 14) (s : ℕ) {σ₂ σ₃ : Finset Site} (h : σ₂ ⊆ σ₃) (h₃ : Λ \ R ⊆ σ₃) :
    ottDyn_sweeps Λ (sites.filter (· ∈ Λ)) c s σ₂ ⊆
        ottDyn_sweeps Λ (sites.filter (· ∈ R)) c s σ₃ ∧
      Λ \ R ⊆ ottDyn_sweeps Λ (sites.filter (· ∈ R)) c s σ₃ := by
  induction s with
  | zero => exact ⟨h, h₃⟩
  | succ s ih =>
    obtain ⟨ih1, ih2⟩ := ih
    change ottDyn_sweep Λ _ (c s) _ ⊆ ottDyn_sweep Λ _ (c s) _ ∧
      Λ \ R ⊆ ottDyn_sweep Λ _ (c s) _
    generalize ottDyn_sweeps Λ (sites.filter (· ∈ R)) c s σ₃ = τ₃ at ih1 ih2 ⊢
    generalize ottDyn_sweeps Λ (sites.filter (· ∈ Λ)) c s σ₂ = τ₂ at ih1 ⊢
    unfold ottDyn_sweep
    induction sites generalizing τ₂ τ₃ with
    | nil => exact ⟨ih1, ih2⟩
    | cons x sites ihs =>
      by_cases hxR : x ∈ R
      · have hxΛ : x ∈ Λ := hR hxR
        rw [List.filter_cons_of_pos (p := (· ∈ R)) (by simpa using hxR),
          List.filter_cons_of_pos (p := (· ∈ Λ)) (by simpa using hxΛ), List.foldl_cons,
          List.foldl_cons]
        refine ihs _ (fun u hu ↦ ?_) _ (ottDyn_update_mono Λ (c s x) ih1 x)
        have hu' := Finset.mem_sdiff.1 hu
        exact (ottDyn_mem_update_of_ne Λ (c s x) τ₃ fun e : u = x ↦ hu'.2 (e ▸ hxR)).2 (ih2 hu)
      · rw [List.filter_cons_of_neg (p := (· ∈ R)) (by simpa using hxR)]
        by_cases hxΛ : x ∈ Λ
        · rw [List.filter_cons_of_pos (p := (· ∈ Λ)) (by simpa using hxΛ), List.foldl_cons]
          refine ihs _ ih2 _ ?_
          refine (ottDyn_update_subset_insert Λ (c s x) τ₂ x).trans ?_
          exact Finset.insert_subset (ih2 (Finset.mem_sdiff.2 ⟨hxΛ, hxR⟩)) ih1
        · rw [List.filter_cons_of_neg (p := (· ∈ Λ)) (by simpa using hxΛ)]
          exact ihs _ ih2 _ ih1

/-- **One step of the sandwich.** If `σ₁ ⊆ σ₂ ⊆ σ₃` (as sets of minus spins), `σ₁ ⊆ R` and
`Λ \ R ⊆ σ₃`, then one step of the global dynamics from `σ₂` is squeezed between the steps of
the dynamics restricted to `R` from `σ₁` and from `σ₃`. -/
theorem ottDyn_step_sandwich {Λ R : Finset Site} (hR : R ⊆ Λ) (l S : ℕ) (coin : Site → Bool)
    (code : Site → ℕ → Site → Fin 14) {σ₁ σ₂ σ₃ : Finset Site} (h₁₂ : σ₁ ⊆ σ₂)
    (h₂₃ : σ₂ ⊆ σ₃) (h₁ : σ₁ ⊆ R) (h₃ : Λ \ R ⊆ σ₃) :
    ottDyn_step Λ R l S coin code σ₁ ⊆ ottDyn_step Λ Λ l S coin code σ₂ ∧
      ottDyn_step Λ Λ l S coin code σ₂ ⊆ ottDyn_step Λ R l S coin code σ₃ := by
  constructor
  · intro x hx
    simp only [ottDyn_step, Finset.mem_filter, Finset.mem_union] at hx ⊢
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨hx1.imp (fun a ↦ h₁₂ a) (fun a ↦ hR a), ?_⟩
    rcases hx2 with ⟨w, hw, hact, hxw⟩ | ⟨hno, hxσ⟩
    · exact Or.inl ⟨w, hw, hact, (ottDyn_sweeps_restrict_subset hR _ (code w) S h₁₂ h₁).1 hxw⟩
    · exact Or.inr ⟨hno, h₁₂ hxσ⟩
  · intro x hx
    simp only [ottDyn_step, Finset.mem_filter, Finset.mem_union] at hx ⊢
    obtain ⟨hx1, hx2⟩ := hx
    refine ⟨?_, ?_⟩
    · rcases hx1 with hx1 | hx1
      · exact Or.inl (h₂₃ hx1)
      · by_cases hxR : x ∈ R
        · exact Or.inr hxR
        · exact Or.inl (h₃ (Finset.mem_sdiff.2 ⟨hx1, hxR⟩))
    · rcases hx2 with ⟨w, hw, hact, hxw⟩ | ⟨hno, hxσ⟩
      · exact Or.inl ⟨w, hw, hact,
          (ottDyn_sweeps_subset_restrict hR _ (code w) S h₂₃ h₃).1 hxw⟩
      · exact Or.inr ⟨hno, h₂₃ hxσ⟩

/-- **C3 (sandwich).** For `R ⊆ Λ` and an initial configuration inside `Λ`, the global chain is
squeezed between the two local chains on `R` started at any earlier time `t₀`:
`X^{R,+}_{t₀,t} ≥ s_t ≥ X^{R,-}_{t₀,t}`, on the whole of `Λ` (outside `R` the local chains are
frozen at their extreme values). In terms of sets of minus spins the inclusions are reversed. -/
theorem ottDyn_sandwich {Λ R : Finset Site} (hR : R ⊆ Λ) (l S : ℕ) {ν : OttNoise}
    (hν : ν.init ⊆ Λ) {t₀ t : ℕ} (h : t₀ ≤ t) :
    ottDyn_plus Λ R l S ν t₀ t ⊆ ottDyn_global Λ l S ν t ∧
      ottDyn_global Λ l S ν t ⊆ ottDyn_minus Λ R l S ν t₀ t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  simp only [ottDyn_plus, ottDyn_minus, ottDyn_global, Nat.add_sub_cancel_left]
  suffices H : ∀ d, ottDyn_run Λ R l S ν t₀ ∅ d ⊆ ottDyn_run Λ Λ l S ν 0 ν.init (t₀ + d) ∧
      ottDyn_run Λ Λ l S ν 0 ν.init (t₀ + d) ⊆ ottDyn_run Λ R l S ν t₀ Λ d ∧
      ottDyn_run Λ R l S ν t₀ ∅ d ⊆ R ∧ Λ \ R ⊆ ottDyn_run Λ R l S ν t₀ Λ d from
    ⟨(H d).1, (H d).2.1⟩
  intro d
  induction d with
  | zero =>
    exact ⟨Finset.empty_subset _, ottDyn_run_subset subset_rfl l S ν 0 hν t₀,
      Finset.empty_subset _, Finset.sdiff_subset⟩
  | succ d ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    have hs := ottDyn_step_sandwich hR l S (ν.coin (t₀ + d + 1)) (ν.code (t₀ + d + 1)) h1 h2 h3 h4
    have hg : ottDyn_run Λ Λ l S ν 0 ν.init (t₀ + (d + 1)) =
        ottDyn_step Λ Λ l S (ν.coin (t₀ + d + 1)) (ν.code (t₀ + d + 1))
          (ottDyn_run Λ Λ l S ν 0 ν.init (t₀ + d)) := by
      rw [← Nat.add_assoc, ottDyn_run, Nat.zero_add]
    rw [hg]
    refine ⟨hs.1, hs.2, ?_, ?_⟩
    · exact (ottDyn_step_subset _ _ _ _ _ _ _).trans (Finset.union_subset h3 subset_rfl)
    · intro x hx
      exact (ottDyn_step_mem_of_notMem _ _ _ _ _ _ _ (Finset.mem_sdiff.1 hx).2).2 (h4 hx)

/-- A nearest neighbour of `x` lies in the sup-norm ball of radius `1` around `x`. -/
theorem ottDyn_adj_mem_ball {x u : Site} (h : ottBlock_adj x u) : u ∈ ottBlock_ball x 1 := by
  refine ottBlock_mem_ball.2 fun i ↦ ?_
  rcases h with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · simp only [Pi.add_apply, add_sub_cancel_left, unitVec, Pi.single_apply]
    split_ifs <;> simp
  · simp only [Pi.add_apply, sub_add_cancel_left, abs_neg, unitVec, Pi.single_apply]
    split_ifs <;> simp

/-- The single-site update at `x` only reads the spins of the neighbours of `x`: if two
configurations agree on a set `A` containing the neighbours of `x`, so do their updates. -/
theorem ottDyn_update_congr (Λ : Finset Site) (c : Fin 14) {σ σ' A : Finset Site} {x : Site}
    (hA : ∀ u, ottBlock_adj x u → u ∈ A) (h : ∀ u ∈ A, (u ∈ σ ↔ u ∈ σ')) :
    ∀ u ∈ A, (u ∈ ottDyn_update Λ c σ x ↔ u ∈ ottDyn_update Λ c σ' x) := by
  have hk : ottDyn_nbrSum Λ σ x = ottDyn_nbrSum Λ σ' x := by
    unfold ottDyn_nbrSum
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    simp only [h y (hA y (Finset.mem_filter.1 hy).2)]
  intro u hu
  unfold ottDyn_update
  rw [hk]
  split_ifs
  · simp only [Finset.mem_erase, h u hu]
  · simp only [Finset.mem_insert, h u hu]

/-- Successive sweeps over sites whose neighbours lie in `A` preserve the agreement of two
configurations on `A`. -/
theorem ottDyn_sweeps_congr (Λ : Finset Site) (sites : List Site) (c : ℕ → Site → Fin 14)
    (s : ℕ) {σ σ' A : Finset Site} (hA : ∀ x ∈ sites, ∀ u, ottBlock_adj x u → u ∈ A)
    (h : ∀ u ∈ A, (u ∈ σ ↔ u ∈ σ')) :
    ∀ u ∈ A, (u ∈ ottDyn_sweeps Λ sites c s σ ↔ u ∈ ottDyn_sweeps Λ sites c s σ') := by
  induction s with
  | zero => exact h
  | succ s ih =>
    change ∀ u ∈ A, (u ∈ ottDyn_sweep Λ sites (c s) _ ↔ u ∈ ottDyn_sweep Λ sites (c s) _)
    generalize ottDyn_sweeps Λ sites c s σ = τ at ih ⊢
    generalize ottDyn_sweeps Λ sites c s σ' = τ' at ih ⊢
    unfold ottDyn_sweep
    induction sites generalizing τ τ' with
    | nil => exact ih
    | cons x sites ihs =>
      exact ihs (fun y hy ↦ hA y (List.mem_cons_of_mem _ hy)) _ _
        (ottDyn_update_congr Λ (c s x) (hA x List.mem_cons_self) ih)

/-- Whether `w` is active only depends on the coins within sup-distance `2 l + 2` of `w`. -/
theorem ottDyn_active_congr (l : ℕ) {coin coin' : Site → Bool} {w : Site}
    (h : ∀ w' ∈ ottBlock_ball w (2 * l + 2), coin w' = coin' w') :
    ottDyn_active l coin w ↔ ottDyn_active l coin' w := by
  unfold ottDyn_active
  rw [h w (ottBlock_self_mem_ball w _)]
  exact and_congr_right' (forall₂_congr fun w' hw' ↦ by rw [h w' hw'])

/-- **C5 (one-step locality).** Whether `y` is a minus spin after one step depends only on the
configuration before the step within sup-distance `2 l + 1` of `y`, on the coins of the centres
within `3 l + 2` of `y` and on the codes of the centres within `l` of `y`. -/
theorem ottDyn_step_local (Λ R : Finset Site) (l S : ℕ) {coin coin' : Site → Bool}
    {code code' : Site → ℕ → Site → Fin 14} {σ σ' : Finset Site} {y : Site}
    (hσ : ∀ u ∈ ottBlock_ball y (2 * l + 1), (u ∈ σ ↔ u ∈ σ'))
    (hcoin : ∀ w ∈ ottBlock_ball y (3 * l + 2), coin w = coin' w)
    (hcode : ∀ w ∈ ottBlock_ball y l, ∀ (s : ℕ) (x : Site), code w s x = code' w s x) :
    y ∈ ottDyn_step Λ R l S coin code σ ↔ y ∈ ottDyn_step Λ R l S coin' code' σ' := by
  have hy : y ∈ σ ↔ y ∈ σ' := hσ y (ottBlock_self_mem_ball y _)
  have hact : ∀ w ∈ ottBlock_ball y l, (ottDyn_active l coin w ↔ ottDyn_active l coin' w) :=
    fun w hw ↦ ottDyn_active_congr l fun w' hw' ↦
      hcoin w' (ottBlock_ball_mono y (by omega) (ottBlock_mem_ball_add hw hw'))
  have hblk : ∀ w ∈ ottBlock_ball y l, (y ∈ ottDyn_blockUpdate Λ R l S (code w) w σ ↔
      y ∈ ottDyn_blockUpdate Λ R l S (code' w) w σ') := by
    intro w hw
    have hc : code w = code' w := funext fun s ↦ funext fun x ↦ hcode w hw s x
    rw [hc]
    refine ottDyn_sweeps_congr Λ _ (code' w) S (A := ottBlock_ball w (l + 1))
      (fun x hx u hu ↦ ottBlock_mem_ball_add
        (ottDyn_mem_blockList.1 (List.mem_filter.1 hx).1) (ottDyn_adj_mem_ball hu))
      (fun u hu ↦ hσ u ?_) y ?_
    · exact ottBlock_ball_mono y (by omega) (ottBlock_mem_ball_add hw hu)
    · exact ottBlock_ball_mono w (by omega) (ottBlock_mem_ball_comm.1 hw)
  simp only [ottDyn_step, Finset.mem_filter, Finset.mem_union, hy]
  refine and_congr Iff.rfl (or_congr ?_ (and_congr ?_ Iff.rfl))
  · exact exists_congr fun w ↦ and_congr_right fun hw ↦ and_congr (hact w hw) (hblk w hw)
  · exact forall₂_congr fun w hw ↦ not_congr (hact w hw)

/-- **C6 (locality of the local chains).** The chain restricted to `R`, run from time `t₀` for
`d` steps from a given configuration, depends only on the coins `(t, w)` with `t₀ < t ≤ t₀ + d`
and `w` within sup-distance `3 l + 2` of `R`, and on the codes `(t, w, ·, ·)` with `t₀ < t ≤ t₀ + d`
and `w` within `l` of `R`. In particular it does not depend on the initial configuration of the
noise. -/
theorem ottDyn_run_local (Λ R : Finset Site) (l S : ℕ) {ν ν' : OttNoise} (t₀ : ℕ)
    (σ₀ : Finset Site) (d : ℕ)
    (hcoin : ∀ t, t₀ < t → t ≤ t₀ + d → ∀ x ∈ R, ∀ w ∈ ottBlock_ball x (3 * l + 2),
      ν.coin t w = ν'.coin t w)
    (hcode : ∀ t, t₀ < t → t ≤ t₀ + d → ∀ x ∈ R, ∀ w ∈ ottBlock_ball x l,
      ∀ (s : ℕ) (x' : Site), ν.code t w s x' = ν'.code t w s x') :
    ottDyn_run Λ R l S ν t₀ σ₀ d = ottDyn_run Λ R l S ν' t₀ σ₀ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have ih' := ih (fun t h1 h2 ↦ hcoin t h1 (by omega)) fun t h1 h2 ↦ hcode t h1 (by omega)
    ext y
    change y ∈ ottDyn_step Λ R l S (ν.coin (t₀ + d + 1)) (ν.code (t₀ + d + 1))
        (ottDyn_run Λ R l S ν t₀ σ₀ d) ↔
      y ∈ ottDyn_step Λ R l S (ν'.coin (t₀ + d + 1)) (ν'.code (t₀ + d + 1))
        (ottDyn_run Λ R l S ν' t₀ σ₀ d)
    rw [ih']
    by_cases hy : y ∈ R
    · exact ottDyn_step_local Λ R l S (fun u _ ↦ Iff.rfl)
        (fun w hw ↦ hcoin (t₀ + d + 1) (by omega) (by omega) y hy w hw)
        fun w hw s x ↦ hcode (t₀ + d + 1) (by omega) (by omega) y hy w hw s x
    · rw [ottDyn_step_mem_of_notMem _ _ _ _ _ _ _ hy,
        ottDyn_step_mem_of_notMem _ _ _ _ _ _ _ hy]

end Ising3D
