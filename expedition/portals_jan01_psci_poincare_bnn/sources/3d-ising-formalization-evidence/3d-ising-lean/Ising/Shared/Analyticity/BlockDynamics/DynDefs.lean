import Ising.Shared.Analyticity.BlockDynamics.BlockDefs

/-!
# Stage C of the Ott route: the block heat-bath dynamics (deterministic definitions)

A discrete-time dynamics on the spin configurations of a finite region `Λ ⊆ ℤ³` (free boundary),
written as a deterministic function of a *noise* `ν : OttNoise`: an initial configuration,
activity coins `ν.coin t w` and heat-bath codes `ν.code t w s x` (step `t ≥ 1`, block centre `w`,
sweep `s`, site `x`). Nothing here refers to a probability measure or to the coupling `β`; the
measure on the noise is defined in `OttDynProb`.

Configurations are finite sets of minus spins (`spin σ x = -1` iff `x ∈ σ`), so the spin order is
the reverse inclusion.

* `ottDyn_update Λ c σ x`: single-site heat-bath update with code `c : Fin 14`: the spin at `x`
  becomes `+` iff `c ≤ k + 6`, where `k ∈ [-6, 6]` is the sum of the spins of the neighbours of
  `x` in `Λ`.
* `ottDyn_blockUpdate Λ R l S c w σ`: `S` sweeps, in lexicographic order, over the sites of the
  block `B_l(w)` lying in `R` (the sweep `s` uses the codes `c s x`).
* `ottDyn_active l coin w`: the centre `w` is active: its coin is heads and all other coins
  within sup-distance `2 l + 2` are tails. The blocks of two active centres are at sup-distance at
  least `3`, so their updates commute and do not read each other's sites.
* `ottDyn_step Λ R l S coin code σ`: one step: every active centre updates its block.
* `ottDyn_run Λ R l S ν t₀ σ₀ d`: the configuration at time `t₀ + d` started from `σ₀` at time
  `t₀` (the step leading to time `t` reads the coins and codes with index `t`).
* `ottDyn_global Λ l S ν t`: the global chain `s_t` (`R = Λ`, started from `ν.init` at time `0`).
* `ottDyn_plus Λ R l S ν t₀ t`, `ottDyn_minus Λ R l S ν t₀ t`: the local chains `X^{R,±}_{t₀,t}`,
  in which only the sites of `R` are updated, started at time `t₀` from all plus / all minus (so
  the sites of `Λ \ R` stay frozen).
-/

namespace Ising3D

/-- The randomness driving the dynamics: an initial configuration (its set of minus spins), the
activity coins `coin t w` and the heat-bath codes `code t w s x` (step `t`, centre `w`, sweep `s`,
site `x`). -/
structure OttNoise where
  /-- The set of minus spins of the initial configuration. -/
  init : Finset Site
  /-- The activity coin of the centre `w` at step `t`. -/
  coin : ℕ → Site → Bool
  /-- The heat-bath code used at step `t` by the block of centre `w` in sweep `s` at site `x`. -/
  code : ℕ → Site → ℕ → Site → Fin 14

/-- The sum of the spins of the neighbours of `x` in `Λ`, in the configuration with set of minus
spins `σ`; an integer in `[-6, 6]`. -/
def ottDyn_nbrSum (Λ σ : Finset Site) (x : Site) : ℤ :=
  ∑ y ∈ Λ.filter (ottBlock_adj x), if y ∈ σ then -1 else 1

/-- Single-site heat-bath update at `x` with code `c`: the spin at `x` becomes `+` iff
`c ≤ k + 6`, `k` being the sum of the neighbouring spins. -/
def ottDyn_update (Λ : Finset Site) (c : Fin 14) (σ : Finset Site) (x : Site) : Finset Site :=
  if (c.val : ℤ) ≤ ottDyn_nbrSum Λ σ x + 6 then σ.erase x else insert x σ

/-- The sites of the block `B_l(w)` in lexicographic order. -/
def ottDyn_blockList (l : ℕ) (w : Site) : List Site :=
  (List.range (2 * l + 1)).flatMap fun a : ℕ ↦ (List.range (2 * l + 1)).flatMap fun b : ℕ ↦
    (List.range (2 * l + 1)).map fun c : ℕ ↦
      ![w 0 - (l : ℤ) + (a : ℤ), w 1 - (l : ℤ) + (b : ℤ), w 2 - (l : ℤ) + (c : ℤ)]

/-- One sweep: single-site updates at the sites of the list, in order, the update at `x` using
the code `c x`. -/
def ottDyn_sweep (Λ : Finset Site) (sites : List Site) (c : Site → Fin 14) (σ : Finset Site) :
    Finset Site :=
  sites.foldl (fun τ x ↦ ottDyn_update Λ (c x) τ x) σ

/-- `n` successive sweeps over the same list of sites, the sweep `s < n` using the codes `c s`. -/
def ottDyn_sweeps (Λ : Finset Site) (sites : List Site) (c : ℕ → Site → Fin 14) :
    ℕ → Finset Site → Finset Site
  | 0, σ => σ
  | s + 1, σ => ottDyn_sweep Λ sites (c s) (ottDyn_sweeps Λ sites c s σ)

/-- The block update of centre `w`: `S` sweeps over the sites of `B_l(w)` that lie in `R`. -/
def ottDyn_blockUpdate (Λ R : Finset Site) (l S : ℕ) (c : ℕ → Site → Fin 14) (w : Site)
    (σ : Finset Site) : Finset Site :=
  ottDyn_sweeps Λ ((ottDyn_blockList l w).filter (· ∈ R)) c S σ

/-- The centre `w` is active for the coins `coin`: its coin is heads and the coins of all other
centres within sup-distance `2 l + 2` are tails. -/
def ottDyn_active (l : ℕ) (coin : Site → Bool) (w : Site) : Prop :=
  coin w = true ∧ ∀ w' ∈ ottBlock_ball w (2 * l + 2), w' ≠ w → coin w' = false

instance ottDyn_activeDecidable (l : ℕ) (coin : Site → Bool) :
    DecidablePred (ottDyn_active l coin) := fun w ↦ by
  unfold ottDyn_active
  infer_instance

/-- One step of the dynamics restricted to `R`: every active centre `w` performs its block update
on `B_l(w) ∩ R`; the other sites keep their spin. (At most one active centre lies within
sup-distance `l` of a given site.) -/
def ottDyn_step (Λ R : Finset Site) (l S : ℕ) (coin : Site → Bool)
    (code : Site → ℕ → Site → Fin 14) (σ : Finset Site) : Finset Site :=
  (σ ∪ R).filter fun x ↦
    (∃ w ∈ ottBlock_ball x l, ottDyn_active l coin w ∧
      x ∈ ottDyn_blockUpdate Λ R l S (code w) w σ) ∨
    ((∀ w ∈ ottBlock_ball x l, ¬ottDyn_active l coin w) ∧ x ∈ σ)

/-- The dynamics restricted to `R`, started from `σ₀` at time `t₀`: the configuration at time
`t₀ + d`. The step from time `t - 1` to time `t` uses the coins and codes of index `t`. -/
def ottDyn_run (Λ R : Finset Site) (l S : ℕ) (ν : OttNoise) (t₀ : ℕ) (σ₀ : Finset Site) :
    ℕ → Finset Site
  | 0 => σ₀
  | d + 1 => ottDyn_step Λ R l S (ν.coin (t₀ + d + 1)) (ν.code (t₀ + d + 1))
      (ottDyn_run Λ R l S ν t₀ σ₀ d)

/-- The global chain `s_t`: the dynamics on the whole of `Λ` started from `ν.init` at time `0`. -/
def ottDyn_global (Λ : Finset Site) (l S : ℕ) (ν : OttNoise) (t : ℕ) : Finset Site :=
  ottDyn_run Λ Λ l S ν 0 ν.init t

/-- The local chain `X^{R,+}_{t₀,t}`: only the sites of `R` are updated, started at time `t₀`
from the all-plus configuration. -/
def ottDyn_plus (Λ R : Finset Site) (l S : ℕ) (ν : OttNoise) (t₀ t : ℕ) : Finset Site :=
  ottDyn_run Λ R l S ν t₀ ∅ (t - t₀)

/-- The local chain `X^{R,-}_{t₀,t}`: only the sites of `R` are updated, started at time `t₀`
from the all-minus configuration of `Λ`. -/
def ottDyn_minus (Λ R : Finset Site) (l S : ℕ) (ν : OttNoise) (t₀ t : ℕ) : Finset Site :=
  ottDyn_run Λ R l S ν t₀ Λ (t - t₀)

/-- The block centres that matter for `Λ`: the sites within sup-distance `l` of `Λ`. -/
def ottDyn_centres (Λ : Finset Site) (l : ℕ) : Finset Site :=
  Λ.biUnion fun x ↦ ottBlock_ball x l

/-- Membership in the set of centres. -/
theorem ottDyn_mem_centres {Λ : Finset Site} {l : ℕ} {w : Site} :
    w ∈ ottDyn_centres Λ l ↔ ∃ x ∈ Λ, w ∈ ottBlock_ball x l := by
  simp only [ottDyn_centres, Finset.mem_biUnion]

/-- Membership in the list of the sites of a block. -/
theorem ottDyn_mem_blockList {l : ℕ} {w x : Site} :
    x ∈ ottDyn_blockList l w ↔ x ∈ ottBlock_ball w l := by
  simp only [ottDyn_blockList, List.mem_flatMap, List.mem_map, ottBlock_mem_ball]
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, rfl⟩ i
    have ha' := List.mem_range.1 ha
    have hb' := List.mem_range.1 hb
    have hc' := List.mem_range.1 hc
    rw [abs_le]
    fin_cases i
    · change -(l : ℤ) ≤ w 0 - l + a - w 0 ∧ w 0 - l + a - w 0 ≤ l
      omega
    · change -(l : ℤ) ≤ w 1 - l + b - w 1 ∧ w 1 - l + b - w 1 ≤ l
      omega
    · change -(l : ℤ) ≤ w 2 - l + c - w 2 ∧ w 2 - l + c - w 2 ≤ l
      omega
  · intro h
    have h0 := abs_le.1 (h 0)
    have h1 := abs_le.1 (h 1)
    have h2 := abs_le.1 (h 2)
    have e0 : (x 0 - w 0 + l).toNat < 2 * l + 1 := by omega
    have e1 : (x 1 - w 1 + l).toNat < 2 * l + 1 := by omega
    have e2 : (x 2 - w 2 + l).toNat < 2 * l + 1 := by omega
    refine ⟨(x 0 - w 0 + l).toNat, List.mem_range.2 e0, (x 1 - w 1 + l).toNat,
      List.mem_range.2 e1, (x 2 - w 2 + l).toNat, List.mem_range.2 e2, ?_⟩
    funext i
    fin_cases i
    · change w 0 - l + ((x 0 - w 0 + l).toNat : ℤ) = x 0
      omega
    · change w 1 - l + ((x 1 - w 1 + l).toNat : ℤ) = x 1
      omega
    · change w 2 - l + ((x 2 - w 2 + l).toNat : ℤ) = x 2
      omega

/-- A step of the dynamics restricted to `R` only adds minus spins inside `R`. -/
theorem ottDyn_step_subset (Λ R : Finset Site) (l S : ℕ) (coin : Site → Bool)
    (code : Site → ℕ → Site → Fin 14) (σ : Finset Site) :
    ottDyn_step Λ R l S coin code σ ⊆ σ ∪ R :=
  Finset.filter_subset _ _

/-- The dynamics restricted to `R ⊆ Λ` keeps the configurations inside `Λ`. -/
theorem ottDyn_run_subset {Λ R : Finset Site} (hR : R ⊆ Λ) (l S : ℕ) (ν : OttNoise) (t₀ : ℕ)
    {σ₀ : Finset Site} (hσ : σ₀ ⊆ Λ) (d : ℕ) : ottDyn_run Λ R l S ν t₀ σ₀ d ⊆ Λ := by
  induction d with
  | zero => exact hσ
  | succ d ih => exact (ottDyn_step_subset Λ R l S _ _ _).trans (Finset.union_subset ih hR)

end Ising3D
