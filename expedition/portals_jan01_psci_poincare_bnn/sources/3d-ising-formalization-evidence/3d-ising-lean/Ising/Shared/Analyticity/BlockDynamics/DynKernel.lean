import Ising.Shared.Analyticity.BlockDynamics.DynSite

/-!
# Stage C of the Ott route: composition of single-site heat-bath kernels

A block update, and a whole step of the dynamics for given coins, is a finite sequence of
single-site heat-bath updates, each reading its own code.

* `ottDyn_micro Λ code us σ`: the updates `u = (w, s, x)` of the list `us` applied in order, the
  update `u` acting at the site `x` with the code `code w s x`.
* `ottDyn_blockUpdate_eq_micro`, `ottDyn_seq_eq_micro`: a block update, resp. the successive
  block updates of a list of centres (`ottDyn_seq`), are such sequences (`ottDyn_blockMicro`).
* `ottDyn_step_eq_seq`: for given coins a step of the dynamics on `Λ` is the sequence of the
  block updates of the active centres (their blocks are at sup-distance at least `3`).
* **Invariance** `ottDyn_mean_micro`: if a functional `M` on observables is invariant under the
  heat-bath update at every site of `Q`, then it is invariant under any sequence of updates at
  sites of `Q` with distinct codes of the sample (the codes are independent); in particular
  under a block update (`ottDyn_mean_blockUpdate`).
* `ottDyn_mean_gibbs_step`: one step of the dynamics preserves the Gibbs measure `μ_Λ`.
-/

namespace Ising3D

/-! ### Sequences of single-site updates -/

/-- A sequence of single-site heat-bath updates: the entry `u = (w, s, x)` updates the site `x`
with the code `code w s x`. -/
def ottDyn_micro (Λ : Finset Site) (code : Site → ℕ → Site → Fin 14)
    (us : List (Site × ℕ × Site)) (σ : Finset Site) : Finset Site :=
  us.foldl (fun τ u ↦ ottDyn_update Λ (code u.1 u.2.1 u.2.2) τ u.2.2) σ

/-- The first update of a sequence. -/
theorem ottDyn_micro_cons (Λ : Finset Site) (code : Site → ℕ → Site → Fin 14)
    (u : Site × ℕ × Site) (us : List (Site × ℕ × Site)) (σ : Finset Site) :
    ottDyn_micro Λ code (u :: us) σ =
      ottDyn_micro Λ code us (ottDyn_update Λ (code u.1 u.2.1 u.2.2) σ u.2.2) :=
  rfl

/-- Concatenation of sequences of updates. -/
theorem ottDyn_micro_append (Λ : Finset Site) (code : Site → ℕ → Site → Fin 14)
    (us vs : List (Site × ℕ × Site)) (σ : Finset Site) :
    ottDyn_micro Λ code (us ++ vs) σ = ottDyn_micro Λ code vs (ottDyn_micro Λ code us σ) :=
  List.foldl_append

/-- A sequence of updates only reads the codes of its entries. -/
theorem ottDyn_micro_congr (Λ : Finset Site) {code code' : Site → ℕ → Site → Fin 14}
    (us : List (Site × ℕ × Site))
    (h : ∀ u ∈ us, code u.1 u.2.1 u.2.2 = code' u.1 u.2.1 u.2.2) (σ : Finset Site) :
    ottDyn_micro Λ code us σ = ottDyn_micro Λ code' us σ := by
  induction us generalizing σ with
  | nil => rfl
  | cons u us ih =>
    rw [ottDyn_micro_cons, ottDyn_micro_cons, h u List.mem_cons_self,
      ih fun v hv ↦ h v (List.mem_cons_of_mem _ hv)]

/-- The updates of the block update of centre `w`: for every sweep `s < S`, the sites of
`B_l(w) ∩ R` in lexicographic order. -/
def ottDyn_blockMicro (R : Finset Site) (l S : ℕ) (w : Site) : List (Site × ℕ × Site) :=
  (List.range S).flatMap fun s ↦ ((ottDyn_blockList l w).filter (· ∈ R)).map fun x ↦ (w, s, x)

/-- A sweep is a sequence of single-site updates. -/
theorem ottDyn_sweep_eq_micro (Λ : Finset Site) (sites : List Site)
    (code : Site → ℕ → Site → Fin 14) (w : Site) (s : ℕ) (σ : Finset Site) :
    ottDyn_sweep Λ sites (code w s) σ =
      ottDyn_micro Λ code (sites.map fun x ↦ (w, s, x)) σ := by
  unfold ottDyn_sweep ottDyn_micro
  rw [List.foldl_map]

/-- Successive sweeps are a sequence of single-site updates. -/
theorem ottDyn_sweeps_eq_micro (Λ : Finset Site) (sites : List Site)
    (code : Site → ℕ → Site → Fin 14) (w : Site) (n : ℕ) (σ : Finset Site) :
    ottDyn_sweeps Λ sites (code w) n σ =
      ottDyn_micro Λ code ((List.range n).flatMap fun s ↦ sites.map fun x ↦ (w, s, x)) σ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, ottDyn_micro_append, ← ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact ottDyn_sweep_eq_micro Λ sites code w n _

/-- A block update is a sequence of single-site updates. -/
theorem ottDyn_blockUpdate_eq_micro (Λ R : Finset Site) (l S : ℕ)
    (code : Site → ℕ → Site → Fin 14) (w : Site) (σ : Finset Site) :
    ottDyn_blockUpdate Λ R l S (code w) w σ =
      ottDyn_micro Λ code (ottDyn_blockMicro R l S w) σ :=
  ottDyn_sweeps_eq_micro Λ _ code w S σ

/-- The updates of a block update: the centre is `w`, the sweep is `< S`, the site lies in
`R ∩ B_l(w)`. -/
theorem ottDyn_mem_blockMicro {R : Finset Site} {l S : ℕ} {w : Site} {u : Site × ℕ × Site} :
    u ∈ ottDyn_blockMicro R l S w ↔ u.1 = w ∧ u.2.1 < S ∧ u.2.2 ∈ R ∩ ottBlock_ball w l := by
  obtain ⟨w', s, x⟩ := u
  simp only [ottDyn_blockMicro, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    ottDyn_mem_blockList, decide_eq_true_eq, Prod.mk.injEq, Finset.mem_inter]
  constructor
  · rintro ⟨s', hs', x', ⟨hx1, hx2⟩, rfl, rfl, rfl⟩
    exact ⟨rfl, hs', hx2, hx1⟩
  · rintro ⟨rfl, hs, hx2, hx1⟩
    exact ⟨s, hs, x, ⟨hx1, hx2⟩, rfl, rfl, rfl⟩

/-- The list of the sites of a block has no repetition. -/
theorem ottDyn_blockList_nodup (l : ℕ) (w : Site) : (ottDyn_blockList l w).Nodup := by
  unfold ottDyn_blockList
  refine List.nodup_flatMap.2 ⟨fun a _ ↦ List.nodup_flatMap.2 ⟨fun b _ ↦ ?_, ?_⟩, ?_⟩
  · refine List.Nodup.map (fun c c' h ↦ ?_) List.nodup_range
    have h2 := congrFun h 2
    simp only [Matrix.cons_val] at h2
    omega
  · refine List.nodup_range.pairwise_of_forall_ne fun b _ b' _ hbb' ↦ ?_
    refine List.disjoint_left.2 fun y hy hy' ↦ hbb' ?_
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨c', -, h⟩ := List.mem_map.1 hy'
    have h1 := congrFun h 1
    simp only [Matrix.cons_val] at h1
    omega
  · refine List.nodup_range.pairwise_of_forall_ne fun a _ a' _ haa' ↦ ?_
    refine List.disjoint_left.2 fun y hy hy' ↦ haa' ?_
    obtain ⟨b, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hy
    obtain ⟨b', -, hy'⟩ := List.mem_flatMap.1 hy'
    obtain ⟨c', -, h⟩ := List.mem_map.1 hy'
    have h0 := congrFun h 0
    simp only [Matrix.cons_val] at h0
    omega

/-- The updates of a block update are pairwise distinct. -/
theorem ottDyn_blockMicro_nodup (R : Finset Site) (l S : ℕ) (w : Site) :
    (ottDyn_blockMicro R l S w).Nodup := by
  unfold ottDyn_blockMicro
  refine List.nodup_flatMap.2 ⟨fun s _ ↦ ?_, ?_⟩
  · refine List.Nodup.map (fun x x' h ↦ ?_) ((ottDyn_blockList_nodup l w).filter _)
    exact (Prod.mk.inj (Prod.mk.inj h).2).2
  · refine List.nodup_range.pairwise_of_forall_ne fun s _ s' _ hss' ↦ ?_
    refine List.disjoint_left.2 fun u hu hu' ↦ hss' ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hu
    obtain ⟨x', -, h⟩ := List.mem_map.1 hu'
    exact ((Prod.mk.inj (Prod.mk.inj h).2).1).symm

/-! ### Successive block updates and the step of the dynamics -/

/-- The block updates of the centres of the list `ws`, one after the other. -/
def ottDyn_seq (Λ R : Finset Site) (l S : ℕ) (code : Site → ℕ → Site → Fin 14) (ws : List Site)
    (σ : Finset Site) : Finset Site :=
  ws.foldl (fun τ w ↦ ottDyn_blockUpdate Λ R l S (code w) w τ) σ

/-- Successive block updates are a sequence of single-site updates. -/
theorem ottDyn_seq_eq_micro (Λ R : Finset Site) (l S : ℕ) (code : Site → ℕ → Site → Fin 14)
    (ws : List Site) (σ : Finset Site) :
    ottDyn_seq Λ R l S code ws σ =
      ottDyn_micro Λ code (ws.flatMap (ottDyn_blockMicro R l S)) σ := by
  induction ws generalizing σ with
  | nil => rfl
  | cons w ws ih =>
    rw [List.flatMap_cons, ottDyn_micro_append, ← ottDyn_blockUpdate_eq_micro, ← ih]
    rfl

/-- The updates of the block updates of pairwise distinct centres are pairwise distinct. -/
theorem ottDyn_flatMap_blockMicro_nodup (R : Finset Site) (l S : ℕ) {ws : List Site}
    (hws : ws.Nodup) : (ws.flatMap (ottDyn_blockMicro R l S)).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun w _ ↦ ottDyn_blockMicro_nodup R l S w, ?_⟩
  refine hws.pairwise_of_forall_ne fun w _ w' _ hww' ↦ ?_
  refine List.disjoint_left.2 fun u hu hu' ↦ hww' ?_
  rw [← (ottDyn_mem_blockMicro.1 hu).1, ← (ottDyn_mem_blockMicro.1 hu').1]

/-- Successive block updates do not change the spins outside the blocks, nor outside `R`. -/
theorem ottDyn_mem_seq_of_notMem (Λ R : Finset Site) (l S : ℕ)
    (code : Site → ℕ → Site → Fin 14) (ws : List Site) (σ : Finset Site) {x : Site}
    (h : ∀ w ∈ ws, ¬(x ∈ ottBlock_ball w l ∧ x ∈ R)) :
    x ∈ ottDyn_seq Λ R l S code ws σ ↔ x ∈ σ := by
  induction ws generalizing σ with
  | nil => rfl
  | cons w ws ih =>
    exact (ih _ fun w' hw' ↦ h w' (List.mem_cons_of_mem _ hw')).trans
      (ottDyn_mem_blockUpdate_of_notMem Λ R l S (code w) w σ (h w List.mem_cons_self))

/-- A block update on `B_l(w)` only reads the configuration on `B_{l+1}(w)`. -/
theorem ottDyn_mem_blockUpdate_congr (Λ R : Finset Site) (l S : ℕ) (c : ℕ → Site → Fin 14)
    (w : Site) {σ σ' : Finset Site} (h : ∀ u ∈ ottBlock_ball w (l + 1), (u ∈ σ ↔ u ∈ σ')) :
    ∀ u ∈ ottBlock_ball w (l + 1),
      (u ∈ ottDyn_blockUpdate Λ R l S c w σ ↔ u ∈ ottDyn_blockUpdate Λ R l S c w σ') :=
  ottDyn_sweeps_congr Λ _ c S (fun _ hx _ hu ↦ ottBlock_mem_ball_add
    (ottDyn_mem_blockList.1 (List.mem_filter.1 hx).1) (ottDyn_adj_mem_ball hu)) h

/-- For centres pairwise at sup-distance more than `2 l + 2`, the successive block updates act
on the block of each centre as its own block update of the initial configuration. -/
theorem ottDyn_mem_seq_of_mem (Λ R : Finset Site) (l S : ℕ) (code : Site → ℕ → Site → Fin 14)
    {ws : List Site} (hfar : ws.Pairwise fun w w' ↦ w' ∉ ottBlock_ball w (2 * l + 2))
    (σ : Finset Site) {w x : Site} (hw : w ∈ ws) (hx : x ∈ ottBlock_ball w l) :
    x ∈ ottDyn_seq Λ R l S code ws σ ↔ x ∈ ottDyn_blockUpdate Λ R l S (code w) w σ := by
  induction ws generalizing σ with
  | nil => exact absurd hw List.not_mem_nil
  | cons w₀ ws ih =>
    obtain ⟨hfar₀, hfar'⟩ := List.pairwise_cons.1 hfar
    change x ∈ ottDyn_seq Λ R l S code ws (ottDyn_blockUpdate Λ R l S (code w₀) w₀ σ) ↔ _
    rcases List.mem_cons.1 hw with rfl | hw'
    · refine ottDyn_mem_seq_of_notMem Λ R l S code ws _ fun w' hw' hh ↦ hfar₀ w' hw' ?_
      exact ottBlock_ball_mono w (by omega)
        (ottBlock_mem_ball_add hx (ottBlock_mem_ball_comm.1 hh.1))
    · rw [ih hfar' _ hw']
      refine ottDyn_mem_blockUpdate_congr Λ R l S (code w) w (fun u hu ↦ ?_) x
        (ottBlock_ball_mono w (by omega) hx)
      refine ottDyn_mem_blockUpdate_of_notMem Λ R l S (code w₀) w₀ σ fun hh ↦ hfar₀ w hw' ?_
      exact ottBlock_ball_mono w₀ (by omega)
        (ottBlock_mem_ball_add hh.1 (ottBlock_mem_ball_comm.1 hu))

/-- **The step as a composition.** For given coins, a step of the dynamics on `Λ` is the
composition of the block updates of the active centres, in any order. -/
theorem ottDyn_step_eq_seq (Λ : Finset Site) (l S : ℕ) (coin : Site → Bool)
    (code : Site → ℕ → Site → Fin 14) {ws : List Site} (hnd : ws.Nodup)
    (hws : ∀ w, w ∈ ws ↔ w ∈ ottDyn_centres Λ l ∧ ottDyn_active l coin w) (σ : Finset Site) :
    ottDyn_step Λ Λ l S coin code σ = ottDyn_seq Λ Λ l S code ws σ := by
  have hfar : ws.Pairwise fun w w' ↦ w' ∉ ottBlock_ball w (2 * l + 2) :=
    hnd.pairwise_of_forall_ne fun w hw w' hw' hne hmem ↦ by
      have h1 := ((hws w).1 hw).2.2 w' hmem (Ne.symm hne)
      rw [((hws w').1 hw').2.1] at h1
      exact Bool.noConfusion h1
  ext x
  by_cases hxΛ : x ∈ Λ
  · by_cases hex : ∃ w ∈ ottBlock_ball x l, ottDyn_active l coin w
    · obtain ⟨w, hw, hact⟩ := hex
      have hwws : w ∈ ws := (hws w).2 ⟨ottDyn_mem_centres.2 ⟨x, hxΛ, hw⟩, hact⟩
      have hxw : x ∈ ottBlock_ball w l := ottBlock_mem_ball_comm.1 hw
      rw [ottDyn_mem_seq_of_mem Λ Λ l S code hfar σ hwws hxw]
      simp only [ottDyn_step, Finset.mem_filter, Finset.mem_union, hxΛ, or_true, true_and]
      constructor
      · rintro (⟨w', hw', hact', h⟩ | ⟨hno, -⟩)
        · have hww' : w' = w := by
            by_contra hne
            have h1 := hact.2 w' (ottBlock_ball_mono w (by omega)
              (ottBlock_mem_ball_add hxw hw')) hne
            rw [hact'.1] at h1
            exact Bool.noConfusion h1
          rw [← hww']
          exact h
        · exact absurd hact (hno w hw)
      · exact fun h ↦ Or.inl ⟨w, hw, hact, h⟩
    · rw [ottDyn_mem_seq_of_notMem Λ Λ l S code ws σ fun w hw hh ↦
        hex ⟨w, ottBlock_mem_ball_comm.1 hh.1, ((hws w).1 hw).2⟩]
      simp only [ottDyn_step, Finset.mem_filter, Finset.mem_union, hxΛ, or_true, true_and]
      constructor
      · rintro (⟨w', hw', hact', -⟩ | ⟨-, h⟩)
        · exact absurd ⟨w', hw', hact'⟩ hex
        · exact h
      · exact fun h ↦ Or.inr ⟨fun w hw hact ↦ hex ⟨w, hw, hact⟩, h⟩
  · rw [ottDyn_step_mem_of_notMem Λ Λ l S coin code σ hxΛ,
      ottDyn_mem_seq_of_notMem Λ Λ l S code ws σ fun w _ hh ↦ hxΛ hh.2]

/-! ### Invariance under sequences of updates with independent codes -/

/-- The code `(t, w', s', x')` of a sample does not read the coordinate `(t - 1, w, s, x)`,
unless `(w', s', x') = (w, s, x)`. -/
theorem ottDyn_noise_code_congr (Λ : Finset Site) (l S T : ℕ) {ω ω' : ottProb_space Λ l S T}
    {t : ℕ} (ht : 1 ≤ t ∧ t ≤ T) {w : Site} (hw : w ∈ ottDyn_centres Λ l) {s : ℕ} (hs : s < S)
    {x : Site} (hx : x ∈ Λ)
    (h : ∀ i, i ≠ Sum.inr (Sum.inr (⟨t - 1, by omega⟩, ⟨w, hw⟩, ⟨s, hs⟩, ⟨x, hx⟩)) → ω i = ω' i)
    {u : Site × ℕ × Site} (hne : u ≠ (w, s, x)) :
    (ottProb_noise Λ l S T ω).code t u.1 u.2.1 u.2.2 =
      (ottProb_noise Λ l S T ω').code t u.1 u.2.1 u.2.2 := by
  obtain ⟨w', s', x'⟩ := u
  by_cases hc : ((1 ≤ t ∧ t ≤ T) ∧ w' ∈ ottDyn_centres Λ l) ∧ s' < S ∧ x' ∈ Λ
  · rw [ottProb_noise_code Λ l S T ω hc, ottProb_noise_code Λ l S T ω' hc]
    refine h _ fun e ↦ hne ?_
    simp only [Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq, Fin.mk.injEq] at e
    rw [e.2.1, e.2.2.1, e.2.2.2]
  · rw [ottProb_noise_code_of_not Λ l S T ω hc, ottProb_noise_code_of_not Λ l S T ω' hc]

/-- **Invariance under a sequence of updates.** Let `M` be a functional on observables that is
invariant under the heat-bath update at every site of `Q ⊆ Λ` (with a code of law
`ottConst_codeWeight β`). Then `M` is invariant, on average over the sample, under any sequence
of updates at sites of `Q` reading pairwise distinct codes `(t, w, s, x)` of the sample. -/
theorem ottDyn_mean_micro (β q : ℝ) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (l S T : ℕ) {t : ℕ}
    (ht : 1 ≤ t ∧ t ≤ T) (M : (Finset Site → ℝ) → ℝ)
    (hM : ∀ x ∈ Q, ∀ A : Finset Site → ℝ,
      ∑ j : Fin 14, ottConst_codeWeight β j * M (fun τ ↦ A (ottDyn_update Λ j τ x)) = M A)
    (us : List (Site × ℕ × Site)) (hus : us.Nodup)
    (hmem : ∀ u ∈ us, u.1 ∈ ottDyn_centres Λ l ∧ u.2.1 < S ∧ u.2.2 ∈ Q) (A : Finset Site → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦
      M fun τ ↦ A (ottDyn_micro Λ ((ottProb_noise Λ l S T ω).code t) us τ)) = M A := by
  induction us generalizing A with
  | nil => exact ottDyn_mean_const β q Λ l S T (M A)
  | cons u us ih =>
    obtain ⟨w, s, x⟩ := u
    obtain ⟨hw, hs, hx⟩ := hmem (w, s, x) List.mem_cons_self
    obtain ⟨hnotMem, hnd⟩ := List.nodup_cons.1 hus
    have hcode : ∀ ω : ottProb_space Λ l S T, (ottProb_noise Λ l S T ω).code t w s x =
        ω (Sum.inr (Sum.inr (⟨t - 1, by omega⟩, ⟨w, hw⟩, ⟨s, hs⟩, ⟨x, hQ hx⟩))) := fun ω ↦
      ottProb_noise_code Λ l S T ω ⟨⟨ht, hw⟩, hs, hQ hx⟩
    have hpeel := ottDyn_mean_peel β q
      (Sum.inr (Sum.inr (⟨t - 1, by omega⟩, ⟨w, hw⟩, ⟨s, hs⟩, ⟨x, hQ hx⟩)) :
        ottProb_idx Λ l S T)
      (fun (j : Fin 14) ω ↦ M fun τ ↦
        A (ottDyn_micro Λ ((ottProb_noise Λ l S T ω).code t) us (ottDyn_update Λ j τ x)))
      (fun j ω ω' h ↦ by
        have hc : ∀ u ∈ us, (ottProb_noise Λ l S T ω).code t u.1 u.2.1 u.2.2 =
            (ottProb_noise Λ l S T ω').code t u.1 u.2.1 u.2.2 := fun u hu ↦
          ottDyn_noise_code_congr Λ l S T ht hw hs (hQ hx) h fun e ↦ hnotMem (e ▸ hu)
        simp only [ottDyn_micro_congr Λ us hc])
    have hfun : (fun ω : ottProb_space Λ l S T ↦ M fun τ ↦
        A (ottDyn_micro Λ ((ottProb_noise Λ l S T ω).code t) ((w, s, x) :: us) τ)) =
        fun ω ↦ M fun τ ↦ A (ottDyn_micro Λ ((ottProb_noise Λ l S T ω).code t) us
          (ottDyn_update Λ
            (ω (Sum.inr (Sum.inr (⟨t - 1, by omega⟩, ⟨w, hw⟩, ⟨s, hs⟩, ⟨x, hQ hx⟩)))) τ x)) := by
      funext ω
      simp only [ottDyn_micro_cons, hcode ω]
    rw [hfun, hpeel]
    change ∑ j : Fin 14, ottConst_codeWeight β j * ottProb_mean β q Λ l S T (fun ω ↦ M fun τ ↦
      A (ottDyn_micro Λ ((ottProb_noise Λ l S T ω).code t) us (ottDyn_update Λ j τ x))) = M A
    rw [← ottDyn_mean_sum_mul β q Λ l S T Finset.univ (ottConst_codeWeight β) fun j ω ↦
      M fun τ ↦ A (ottDyn_micro Λ ((ottProb_noise Λ l S T ω).code t) us (ottDyn_update Λ j τ x))]
    have hinv : (fun ω : ottProb_space Λ l S T ↦ ∑ j : Fin 14, ottConst_codeWeight β j *
        M fun τ ↦ A (ottDyn_micro Λ ((ottProb_noise Λ l S T ω).code t) us
          (ottDyn_update Λ j τ x))) =
        fun ω ↦ M fun τ ↦ A (ottDyn_micro Λ ((ottProb_noise Λ l S T ω).code t) us τ) :=
      funext fun ω ↦ hM x hx fun τ ↦ A (ottDyn_micro Λ ((ottProb_noise Λ l S T ω).code t) us τ)
    rw [hinv]
    exact ih hnd (fun u hu ↦ hmem u (List.mem_cons_of_mem _ hu)) A

/-- **Invariance under a block update.** A functional on observables that is invariant under the
heat-bath update at every site of `Q ⊇ R ∩ B_l(w)` is invariant, on average over the codes
`(t, w, ·, ·)` of the sample, under the block update of centre `w`. -/
theorem ottDyn_mean_blockUpdate (β q : ℝ) {Λ Q : Finset Site} (hQ : Q ⊆ Λ) (R : Finset Site)
    (l S T : ℕ) {t : ℕ} (ht : 1 ≤ t ∧ t ≤ T) {w : Site} (hw : w ∈ ottDyn_centres Λ l)
    (hRQ : R ∩ ottBlock_ball w l ⊆ Q) (M : (Finset Site → ℝ) → ℝ)
    (hM : ∀ x ∈ Q, ∀ A : Finset Site → ℝ,
      ∑ j : Fin 14, ottConst_codeWeight β j * M (fun τ ↦ A (ottDyn_update Λ j τ x)) = M A)
    (A : Finset Site → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ M fun τ ↦
      A (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w τ)) = M A := by
  simp only [ottDyn_blockUpdate_eq_micro]
  refine ottDyn_mean_micro β q hQ l S T ht M hM _ (ottDyn_blockMicro_nodup R l S w)
    (fun u hu ↦ ?_) A
  obtain ⟨h1, h2, h3⟩ := ottDyn_mem_blockMicro.1 hu
  exact ⟨h1 ▸ hw, h2, hRQ h3⟩

/-! ### One step of the dynamics preserves the Gibbs measure -/

/-- The coins of step `t` only read the coin coordinates of index `t - 1`. -/
theorem ottDyn_noise_coin_congr (Λ : Finset Site) (l S T : ℕ) {ω ω' : ottProb_space Λ l S T}
    {t : ℕ} (h : ∀ c : Fin T × ↥(ottDyn_centres Λ l), c.1.val + 1 = t →
      ω (Sum.inr (Sum.inl c)) = ω' (Sum.inr (Sum.inl c))) :
    (ottProb_noise Λ l S T ω).coin t = (ottProb_noise Λ l S T ω').coin t := by
  funext w
  by_cases hc : (1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l
  · rw [ottProb_noise_coin Λ l S T ω hc, ottProb_noise_coin Λ l S T ω' hc]
    exact h _ (by change t - 1 + 1 = t; omega)
  · rw [ottProb_noise_coin_of_not Λ l S T ω hc, ottProb_noise_coin_of_not Λ l S T ω' hc]

/-- The codes of step `t` only read the code coordinates of index `t - 1`. -/
theorem ottDyn_noise_code_congr_time (Λ : Finset Site) (l S T : ℕ)
    {ω ω' : ottProb_space Λ l S T} {t : ℕ}
    (h : ∀ c : Fin T × ↥(ottDyn_centres Λ l) × Fin S × ↥Λ, c.1.val + 1 = t →
      ω (Sum.inr (Sum.inr c)) = ω' (Sum.inr (Sum.inr c))) :
    (ottProb_noise Λ l S T ω).code t = (ottProb_noise Λ l S T ω').code t := by
  funext w s x
  by_cases hc : ((1 ≤ t ∧ t ≤ T) ∧ w ∈ ottDyn_centres Λ l) ∧ s < S ∧ x ∈ Λ
  · rw [ottProb_noise_code Λ l S T ω hc, ottProb_noise_code Λ l S T ω' hc]
    exact h _ (by change t - 1 + 1 = t; omega)
  · rw [ottProb_noise_code_of_not Λ l S T ω hc, ottProb_noise_code_of_not Λ l S T ω' hc]

/-- **Invariance of `μ_Λ` under a step with given coins**: the block updates of the active
centres, with the codes of step `t` of the sample, preserve the Gibbs measure. -/
theorem ottDyn_mean_gibbs_step_coin (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {t : ℕ}
    (ht : 1 ≤ t ∧ t ≤ T) (coin : Site → Bool) (A : Finset Site → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ gibbs Λ (fun _ ↦ β) 0 fun τ ↦
      A (ottDyn_step Λ Λ l S coin ((ottProb_noise Λ l S T ω).code t) τ)) =
        gibbs Λ (fun _ ↦ β) 0 A := by
  have hws : ∀ w, w ∈ ((ottDyn_centres Λ l).filter (ottDyn_active l coin)).toList ↔
      w ∈ ottDyn_centres Λ l ∧ ottDyn_active l coin w := fun w ↦ by
    rw [Finset.mem_toList, Finset.mem_filter]
  simp only [ottDyn_step_eq_seq Λ l S coin _ (Finset.nodup_toList _) hws, ottDyn_seq_eq_micro,
    ← ottDyn_law_univ]
  refine ottDyn_mean_micro β q (Finset.Subset.refl Λ) l S T ht (ottDyn_law β Λ Λ ∅)
    (fun x hx A ↦ ottDyn_law_update β (Finset.Subset.refl Λ) ∅ hx A) _
    (ottDyn_flatMap_blockMicro_nodup Λ l S (Finset.nodup_toList _)) (fun u hu ↦ ?_) A
  obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 hu
  obtain ⟨h1, h2, h3⟩ := ottDyn_mem_blockMicro.1 hu
  exact ⟨h1 ▸ ((hws w).1 hw).1, h2, (Finset.mem_inter.1 h3).1⟩

/-- **Invariance of `μ_Λ` under one step**: the step `t` of the dynamics on `Λ`, with the coins
and codes of the sample, preserves the Gibbs measure. -/
theorem ottDyn_mean_gibbs_step (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {t : ℕ}
    (ht : 1 ≤ t ∧ t ≤ T) (A : Finset Site → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ gibbs Λ (fun _ ↦ β) 0 fun τ ↦
      A (ottDyn_step Λ Λ l S ((ottProb_noise Λ l S T ω).coin t)
        ((ottProb_noise Λ l S T ω).code t) τ)) = gibbs Λ (fun _ ↦ β) 0 A := by
  rw [ottDyn_mean_diag β q
    (Finset.univ.image fun c ↦ (Sum.inr (Sum.inl c) : ottProb_idx Λ l S T))
    (fun ω ω' ↦ gibbs Λ (fun _ ↦ β) 0 fun τ ↦
      A (ottDyn_step Λ Λ l S ((ottProb_noise Λ l S T ω).coin t)
        ((ottProb_noise Λ l S T ω').code t) τ))
    (fun ω₁ ω₂ ω' h ↦ by
      rw [ottDyn_noise_coin_congr Λ l S T fun c _ ↦
        h _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))])
    fun ω ω₁ ω₂ h ↦ by
      rw [ottDyn_noise_code_congr_time Λ l S T fun c _ ↦ h _ (by simp)]]
  simp only [ottDyn_mean_gibbs_step_coin β q Λ l S T ht]
  exact ottDyn_mean_const β q Λ l S T _

/-! ### The global chain reads the past -/

/-- The step read by a coordinate of the sample: `0` for the initial configuration and `i + 1`
for the coins and the codes of index `i : Fin T`. -/
def ottDyn_idxTime {Λ : Finset Site} {l S T : ℕ} : ottProb_idx Λ l S T → ℕ
  | Sum.inl _ => 0
  | Sum.inr (Sum.inl c) => c.1.val + 1
  | Sum.inr (Sum.inr c) => c.1.val + 1

/-- One step of the global chain. -/
theorem ottDyn_global_succ (Λ : Finset Site) (l S : ℕ) (ν : OttNoise) (t : ℕ) :
    ottDyn_global Λ l S ν (t + 1) =
      ottDyn_step Λ Λ l S (ν.coin (t + 1)) (ν.code (t + 1)) (ottDyn_global Λ l S ν t) := by
  change ottDyn_step Λ Λ l S (ν.coin (0 + t + 1)) (ν.code (0 + t + 1)) _ = _
  rw [zero_add]
  rfl

/-- The global chain at time `d` only reads the coordinates of the steps `≤ d`. -/
theorem ottDyn_global_congr (Λ : Finset Site) (l S T : ℕ) {ω ω' : ottProb_space Λ l S T}
    (d : ℕ) (h : ∀ i, ottDyn_idxTime i ≤ d → ω i = ω' i) :
    ottDyn_global Λ l S (ottProb_noise Λ l S T ω) d =
      ottDyn_global Λ l S (ottProb_noise Λ l S T ω') d := by
  induction d with
  | zero =>
    change (show ↥Λ.powerset from ω (Sum.inl ())).1 = (show ↥Λ.powerset from ω' (Sum.inl ())).1
    rw [h (Sum.inl ()) le_rfl]
  | succ d ih =>
    rw [ottDyn_global_succ, ottDyn_global_succ, ih fun i hi ↦ h i (by omega),
      ottDyn_noise_coin_congr Λ l S T fun c hc ↦ h _ (le_of_eq hc),
      ottDyn_noise_code_congr_time Λ l S T fun c hc ↦ h _ (le_of_eq hc)]

end Ising3D
