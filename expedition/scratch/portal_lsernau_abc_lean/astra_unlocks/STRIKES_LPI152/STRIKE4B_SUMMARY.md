# STRIKE 4B (LPI-152) SUMMARY — Gaussian GHZ Submodularity / SSA Peel (≤30 lines)

VERDICT: Submodularity theorem is REAL and load-bearing; SSA "verdict change" is shape-only (polymatroid), NOT physics. NO rigorous bridge to holographic/RT/quantum marginals reopened.

Core theorem (verbatim):
`Model/Gaussian/Layout/RateAdditivity.lean:37-38`:
```lean
theorem ghzRateOn_submodular {I} (left : I ≤ S) (right : I ≤ T) :
    F.ghzRateOn (S ⊔ T) + F.ghzRateOn I ≤ F.ghzRateOn S + F.ghzRateOn T := by
```
Proof mechanism (:38-48): Bool "bit" known on S, refined on T by fibres; `size_refineByFibres_le_mul_exp_sub` — a conditioning/counting argument (classical-SSA shape).

Supporting cast (verbatim signatures, file:line):
- `Model/Gaussian/Layout/GHZRate.lean:57` — `noncomputable def ghzRateOn (S : NonemptyCompacts Plane) : ℝ := ⨆ y : Σ n, Fin (n + 1) → S, F.ghzRate fun i => (y.2 i : Plane)`
- `Model/Gaussian/Layout/GHZRate.lean:91` — `theorem ghzRateOn_pair (p q : Plane) : F.ghzRateOn {p, q} = F.dist p q`
- `Model/Gaussian/Layout/GHZRate.lean:142` — `theorem ghzRateOn_smul {t : ℝ} (ht : 0 ≤ t) : F.ghzRateOn (t • S) = t * F.ghzRateOn S`
- `Model/Gaussian/Layout/GHZRate.lean:156` — `theorem ghzRateOn_add_le : F.ghzRateOn (S + T) ≤ F.ghzRateOn S + F.ghzRateOn T`
- `Model/Gaussian/Layout/RateAdditivity.lean:72` — `theorem ghzRateOn_add : F.ghzRateOn (S + T) = F.ghzRateOn S + F.ghzRateOn T` (proved FROM submodularity)
- `Model/Gaussian/Rank/Edge.lean:87` — `theorem ghzRateOn_insert_le {S} (ha : a ∈ S) (hb : b ∈ S) (c : Plane) : F.ghzRateOn (insert c S) ≤ F.ghzRateOn S + F.gromovProduct c a b` (uses `ghzRateOn_submodular`)
- `Model/Gaussian/Rank/Edge.lean:325-326` — `theorem tendsto_netRate [F.IsHomogeneous] (s t : ℝ) : Tendsto (·.netRate F s t) lateStages (𝓝 ((s - t) ^ 2 / 2))`
- Raw Seed obstruction: `Seed/Tensor/Functional.lean:134` — `@[simp] theorem apply_add (a b) : F (a + b) = F a * F b := F.map_add_eq_mul a b`; `:171` — `noncomputable def ghzRate (y : V → P) : ℝ := logb 2 (F.comap y (ghz Bool))`

SOP-25 RESOLUTION: raw `log F` is exactly additive on the Kronecker monoid (cannot satisfy entropy chain rule → SSA obstructed). The flip is the composition log-of-GHZ (`:171`) ∘ homogeneous plane magnification (step 2, `IsHomogeneous`) ∘ supremum over leg placements in compact sets (`ghzRateOn`, GHZRate.lean:57) — a DIFFERENT set function on plane sets under ∪/∩/Minkowski, not on tensor classes. Self-rate subtraction `netRate = M[V(s,t) − (V(s,s)+V(t,t))/2]` → `(C(x,x)+C(y,y))/2 − C(y,x) → (s−t)²/2` (Edge.lean:325) is mutual-information-shaped. `map_add_eq_mul'` is never contradicted; it reappears as Minkowski additivity `ghzRateOn_add`.

LAW-5 BARE-OPERATOR CHECK: theorem statement uses only `NonemptyCompacts Plane`, `⊔`, `≤`, `+` on ℝ — zero quantum operators (no density matrices, partial traces, subsystems). Zero smuggling confirmed.

BRIDGE VERDICT: NO. Minimal obstructions: (1) `ghzRateOn` is classical H_0-like sup-of-log-GHZ-values, not von Neumann entropy; (2) monoid mismatch persists (Kronecker vs state-tensor+partial-trace vs Minkowski); (3) `ghzRateOn` is exactly Minkowski-additive + degree-1 homogeneous + a metric on pairs — quantum entropy is none of these, so no homomorphic embedding of the quantum cone exists; (4) holographic cones need MMI etc., not implied by submodularity, unproved here.

KILL GATES (falsifiable): (A) any correlated ρ_AB with S(ρ_AB) < S(ρ_A)+S(ρ_B) strictly kills representation (violates forced `ghzRateOn_add` equality); (B) exhibit strict `ghzRateOn_submodular` instance vs tight Shannon SSA, or prove/disprove MMI on a concrete compact-set triple — one MMI violation separates the GHZ-rate cone from the holographic cone.
PROVENANCE CAVEAT: "changes the SSA verdict" is log commentary only (`lpi151_astra.log` line 112, item_55); no completed Seam-3 verdict was delivered (rescue audit, LPI151_ASTRA_SEAM_DEEPDIVE.md:213-218). This peel re-derives everything from source.
