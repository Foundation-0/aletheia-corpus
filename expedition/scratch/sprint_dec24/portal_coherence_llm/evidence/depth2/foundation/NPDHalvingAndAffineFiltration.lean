/-
Rung 0 (substrate) — NPD HALVING BOUND, MERGE-DEPTH COUNTEREXAMPLE, SYNCHRONIZED ZERO-DEPTH,
AND LINEAR HEBBIAN AFFINE FILTRATION.

Promoted from the 2026-11-12 formal NPD audit backing
`experiments/lm_core/organism/studies/d1250_readings/npd_lean.md`.

WHAT IS PROVEN (kernel-checked; standard Lean axioms only, 0 sorry):
1. `npd_le_log_of_halving`: if every coarsening step at least halves component count (`2 * comp k ≤ k`),
   then canonical structural depth satisfies `npd comp n ≤ Nat.log 2 n` (halving clause of Lemma 1.8).
2. `npd_pred_chain`, `log_bound_fails_without_halving`: without halving, `npd (· - 1) n = n - 2`,
   violating `Nat.log 2 n` (`Nat.log 2 16 = 4 < 14 = npd pred1 16`).
3. `merge_lowers_canon_depth`, `npdProgress_twoCliquesMerged`: merging two 6-cliques (`12 → 2 → 1`)
   strictly lowers canonical structural depth (`1 < 2`) while progress depth remains `1`.
4. `npd_zero_of_synchronized`: a globally synchronized phase snapshot has `npd = 0` for any
   connected threshold `τ ≤ 1`.
5. `coherentBond_affine`, `splits_affine`: an affine coupling map `a + b·C` (`b > 0`) induces the
   exact same coherence-gated graph and split predicate as `C` at shifted threshold `(τ - a) / b`.
6. `reachable_iff_same_block`, `hebb_affine`, `hebbB_strictMono`: gated reachability recovers any
   connected block partition separated across threshold `τ`, and decaying linear Hebbian updates
   `K' = (1 - λ) K + η C` preserve affine form with strictly increasing gain `b_t` (`η > 0, λ < 1`).
-/
import Foundation.Meta
import Foundation.Rung0_Substrate.NestedDepthProgress
import Foundation.Rung0_Substrate.NPDGeometricCoarsening

namespace Foundation.Rung0.NPDHalvingAndAffineFiltration

open Foundation.Meta Foundation.Rung0

/-! ### 1. The halving clause of canon Lemma 1.8, on the structural recursion -/

theorem npd_le_log_of_halving (comp : ℕ → ℕ) (hh : ∀ k, 2 * comp k ≤ k) (n : ℕ) :
    npd comp n ≤ Nat.log 2 n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [npd]
    split_ifs with h2 hlt
    · have h1 := ih (comp n) hlt
      have hc : comp n ≤ n / 2 := by have := hh n; omega
      have h3 : Nat.log 2 (comp n) ≤ Nat.log 2 (n / 2) := Nat.log_mono_right hc
      rw [Nat.log_div_base] at h3
      have hn : 2 ≤ n := by have := hh n; omega
      have hpos : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) hn
      omega
    · exfalso
      have := hh n
      omega
    · exact Nat.zero_le _

/-! ### 2. Without halving the log bound fails -/

def pred1 (k : ℕ) : ℕ := k - 1

theorem npd_pred_chain : ∀ n, 2 ≤ n → npd pred1 n = n - 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [npd]
    by_cases h3 : 3 ≤ n
    · have ha : 2 ≤ pred1 n := by unfold pred1; omega
      have hb : pred1 n < n := by unfold pred1; omega
      rw [if_pos ha, dif_pos hb, ih (pred1 n) hb (by unfold pred1; omega)]
      unfold pred1; omega
    · have ha : ¬ 2 ≤ pred1 n := by unfold pred1; omega
      rw [if_neg ha]
      omega

theorem log_bound_fails_without_halving : Nat.log 2 16 < npd pred1 16 := by
  rw [npd_pred_chain 16 (by norm_num), show (16 : ℕ) = 2 ^ 4 by norm_num, Nat.log_pow (by norm_num)]
  norm_num

/-! ### 3. Merging the two cliques lowers canon depth -/

/-- Two coherent 6-cliques whose super-nodes MERGE at the next level (12 → 2 → 1). -/
def twoCliquesMerged (n : ℕ) : ℕ := if n = 12 then 2 else if n = 2 then 1 else n

theorem npd_twoCliquesMerged : npd twoCliquesMerged 12 = 1 := by
  have h2 : npd twoCliquesMerged 2 = 0 := npd_eq_zero_of_lt_two _ _ (by decide)
  rw [npd, if_pos (by decide), dif_pos (by decide)]
  show 1 + npd twoCliquesMerged 2 = 1
  rw [h2]

theorem merge_lowers_canon_depth : npd twoCliquesMerged 12 < npd twoCliques 12 := by
  rw [npd_twoCliquesMerged, npd_twoCliques]; norm_num

theorem npdProgress_twoCliquesMerged : npdProgress twoCliquesMerged 12 = 1 := by
  have h2 : npdProgress twoCliquesMerged 2 = 0 := by
    rw [npdProgress, dif_neg (by decide)]
  rw [npdProgress, dif_pos (by decide)]
  show 1 + npdProgress twoCliquesMerged 2 = 1
  rw [h2]

/-! ### 4. A synchronized snapshot has structural depth zero -/

theorem npd_zero_of_synchronized (system : NPDGeometricComponentSystem) (n : ℕ)
    (θ : Fin n → ℝ)
    (hcos : ∀ a b, (system.level n).coherence a b = Real.cos (θ a - θ b))
    (hsync : ∀ a b, θ a = θ b)
    (hτ : (system.level n).threshold ≤ 1)
    (hconn : ∀ a b, Relation.ReflTransGen (system.level n).adj a b) :
    npd system.componentCount n = 0 := by
  apply system.npd_eq_zero_of_coherentConnected n
  have hns := not_splits_of_coherent (system.level n).adj (system.level n).coherence
    (system.level n).threshold
    (fun a b _ => by rw [hcos, hsync a b, sub_self, Real.cos_zero]; exact hτ) hconn
  rwa [splits_iff_not_connected, not_not] at hns

/-! ### 5. Hebbian-affine coupling fields gate like their source at a shifted threshold -/

theorem coherentBond_affine {ι : Type*} (adj : ι → ι → Prop) (C : ι → ι → ℝ) (a b τ : ℝ) (hb : 0 < b)
    (i j : ι) :
    CoherentBond adj (fun i j => a + b * C i j) τ i j ↔ CoherentBond adj C ((τ - a) / b) i j := by
  unfold CoherentBond
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [div_le_iff₀ hb]
    linarith
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [div_le_iff₀ hb] at h2
    linarith

theorem splits_affine {ι : Type*} (adj : ι → ι → Prop) (C : ι → ι → ℝ) (a b τ : ℝ) (hb : 0 < b) :
    Splits adj (fun i j => a + b * C i j) τ ↔ Splits adj C ((τ - a) / b) := by
  have e : CoherentBond adj (fun i j => a + b * C i j) τ = CoherentBond adj C ((τ - a) / b) := by
    funext i j
    exact propext (coherentBond_affine adj C a b τ hb i j)
  unfold Splits
  rw [e]

/-! ### 6. Block partition recovery and monotone linear Hebbian gain -/

theorem reachable_iff_same_block {ι β : Type*} (adj : ι → ι → Prop) (w : ι → ι → ℝ) (τ : ℝ)
    (blk : ι → β)
    (hconnIn : ∀ i j, blk i = blk j → Relation.ReflTransGen (fun a b => adj a b ∧ blk a = blk b) i j)
    (hgateIn : ∀ i j, adj i j → blk i = blk j → τ ≤ w i j)
    (hgateOut : ∀ i j, adj i j → blk i ≠ blk j → w i j < τ) :
    ∀ i j, Relation.ReflTransGen (CoherentBond adj w τ) i j ↔ blk i = blk j := by
  intro i j
  constructor
  · intro h
    induction h with
    | refl => rfl
    | tail _ hstep ih =>
      rw [ih]
      by_contra hne
      exact absurd hstep.2 (not_le.mpr (hgateOut _ _ hstep.1 hne))
  · intro hij
    exact reflTransGen_mono (fun a b hab => ⟨hab.1, hgateIn a b hab.1 hab.2⟩) (hconnIn i j hij)

/-- One step of linear Hebbian learning with decay keeps the affine form `a + b·C`. -/
theorem hebb_affine {ι : Type*} (C : ι → ι → ℝ) (a b η lam : ℝ) (i j : ι) :
    (1 - lam) * (a + b * C i j) + η * C i j = (1 - lam) * a + ((1 - lam) * b + η) * C i j := by
  ring

/-- The Hebbian scale `b_t` from `b₀ = 0`. -/
noncomputable def hebbB (η lam : ℝ) : ℕ → ℝ
  | 0 => 0
  | t + 1 => (1 - lam) * hebbB η lam t + η

theorem hebbB_succ_sub (η lam : ℝ) (t : ℕ) : hebbB η lam (t + 1) - hebbB η lam t = η * (1 - lam) ^ t := by
  induction t with
  | zero => simp [hebbB]
  | succ t ih =>
    have e : hebbB η lam (t + 2) - hebbB η lam (t + 1) =
        (1 - lam) * (hebbB η lam (t + 1) - hebbB η lam t) := by
      simp only [hebbB]; ring
    rw [e, ih]; ring

theorem hebbB_strictMono (η lam : ℝ) (hη : 0 < η) (hlam : lam < 1) : StrictMono (hebbB η lam) := by
  apply strictMono_nat_of_lt_succ
  intro t
  have h := hebbB_succ_sub η lam t
  have hp : 0 < η * (1 - lam) ^ t := mul_pos hη (pow_pos (by linarith) t)
  linarith

/-! ## Registered nodes -/

def node_npd_le_log_of_halving : NodeMeta :=
  { decl := ``npd_le_log_of_halving, rung := 0, kind := .proven, root := .mathematics,
    title := "NPD HALVING BOUND: if every coarsening step at least halves component count (2 * comp k <= k), then npd comp n <= Nat.log 2 n",
    paper := "experiments/lm_core/organism/studies/d1250_readings/npd_lean.md §0, §1" }

def node_log_bound_fails_without_halving : NodeMeta :=
  { decl := ``log_bound_fails_without_halving, rung := 0, kind := .proven, root := .mathematics,
    title := "NPD LOG BOUND COUNTEREXAMPLE WITHOUT HALVING: for pred1 (k - 1), npd pred1 16 = 14 > 4 = Nat.log 2 16",
    paper := "experiments/lm_core/organism/studies/d1250_readings/npd_lean.md §0" }

def node_merge_lowers_canon_depth : NodeMeta :=
  { decl := ``merge_lowers_canon_depth, rung := 0, kind := .proven, root := .mathematics,
    title := "MERGE LOWERS CANONICAL STRUCTURAL DEPTH: merging two 6-cliques (12 -> 2 -> 1) strictly lowers npd (1 < 2)",
    paper := "experiments/lm_core/organism/studies/d1250_readings/npd_lean.md §0" }

def node_npd_zero_of_synchronized : NodeMeta :=
  { decl := ``npd_zero_of_synchronized, rung := 0, kind := .proven, root := .mathematics,
    title := "SYNCHRONIZED SNAPSHOT HAS ZERO NPD: any connected globally phase-synchronized snapshot with threshold <= 1 has structural depth 0",
    paper := "experiments/lm_core/organism/studies/d1250_readings/npd_lean.md §4" }

def node_splits_affine : NodeMeta :=
  { decl := ``splits_affine, rung := 0, kind := .proven, root := .mathematics,
    title := "AFFINE COUPLING FILTRATION INVARIANCE: a + b*C (b > 0) splits iff C splits at the shifted threshold (tau - a)/b",
    paper := "experiments/lm_core/organism/studies/d1250_readings/npd_lean.md §4" }

def node_reachable_iff_same_block : NodeMeta :=
  { decl := ``reachable_iff_same_block, rung := 0, kind := .proven, root := .mathematics,
    title := "BLOCK PARTITION RECOVERY: when in-block bonds are connected above tau and cross-block bonds lie below tau, coherence-gated reachability is exact block equivalence",
    paper := "experiments/lm_core/organism/studies/d1250_readings/npd_lean.md §4" }

def node_hebbB_strictMono : NodeMeta :=
  { decl := ``hebbB_strictMono, rung := 0, kind := .proven, root := .mathematics,
    title := "MONOTONE LINEAR HEBBIAN GAIN: under K' = (1 - lam) K + eta C from b_0 = 0, the correlation gain b_t strictly increases for eta > 0 and lam < 1",
    paper := "experiments/lm_core/organism/studies/d1250_readings/npd_lean.md §4" }

end Foundation.Rung0.NPDHalvingAndAffineFiltration
