# Receipt LPI-199: Fast JL Head-to-Head (Ours `5b4563d3` vs PR `#2580` @ `98d3d058`)
Date: 2026-12-20. Local repo untouched; PR inspected in `/tmp/pr2580_inspect`. Detailed report: `FASTJL_HEAD_TO_HEAD_REPORT.md`.

**A (Ours, `math0#290` + branch `feat/fast-jl-boosting-lean`, `5b4563d39f1938839d44b79bfbc80c0679dbee07`)**
- 4 Pure-`Init` modules, 1,424 lines, 117 theorem/lemma declarations, 0 Mathlib imports; isolated clean build **4.566 s**.
- All 117 locally axiom-audited: only `propext`, `Classical.choice`, `Quot.sound`; 0 `sorry`/`axiom`/`native_decide`.
- Key statements: `H_gram` (exact Walsh–Hadamard orthogonality); `vtDV_orthogonal`; `frobSq_submatrix_H` (`= s²`); `baseExp_first_crossing`/`baseExp_ninth_gt_quarter` (9-step `3/2` baseline); `sharpExp` (`2a-1/4096`): `sharpExp 5 = 993/4096 < 1/4`, `sharpExp 6 = 1985/4096 > 1/4`; `five_step_grid_le_993 : A 5 ≤ 993`; `five_step_rat_wall` (any ℚ sequence `a₀ ≤ 1/128`, `a_{n+1} < 2a_n` has `a₅ < 1/4`); `cauchy_schwarz`, `rayleigh_upper`, `decide` finite certs.
- Scope limit: analytic/probabilistic concentration, nets, subgaussian assembly and log-absorption remain written-proof only; status **partial**.

**B (PR `#2580`, OPEN, mergeable CONFLICTING, head `98d3d0584e4b59fb6d0368c3cc1cadd44f364a5b`)**
- PR: 1,485 files, +222,955/-340, **1,352 added Lean modules**; FastJL subtree 67 modules/4,776 lines; Lean `v4.35.0` + Mathlib `v4.35.0`.
- Main theorems: `FastJLMain.small_submatrices : ∃ C D > 0, ∀ n ∃ Q : Rotation (Fin 2^n), OrderBound Q C ∧ Q.cost ≤ D N log(2N)`; `FastJLEmbeddings.fast_johnson_lindenstrauss : ∃ K > 0, Embeddings K` (finite data-independent `Draw d k`: `k ≤ K min(d, log n/ε²)`, `cost K d log(2k)`, avg ≥5/6 for all pairs); `restricted_isometry : ∃ K > 0, RIP K` (`k ≤ K min(d, s log(e d/s)/δ²)`, avg ≥5/6 for all `s`-sparse vectors).
- Layers: written proof says 9 (`3/2`); Lean uses **6 real amplifications** `8→15→29→57→113→225→449` via `Powers.next`/`lift_profile` (`q↦2q²`) on `b^1024` grid (`449/1024 ≈ 0.4385 > 1/4`); no impossibility/optimality wall theorem.
- Audit: 0 `sorry`/`axiom`/`native_decide` in all 67 FastJL modules (source grep); scripts allow only `propext`, `Classical.choice`, `Quot.sound`. Hosted CI: prebuild-0/pass (2h55m), prebuild-1/pass (2h12m), **prebuild-2 IN_PROGRESS**, prebuild-3 pending, final `lean` axiom/kernel replay not started; PR body claims homelab strict audit/replay passed.
- Own caveat (`audit.md`): submatrix theorem fixes a good rotation per order; success probability of the written random layers is not estimated in Lean; cost excludes finding rotations/sampling; noncomputable Classical.

**License:** both MIT (`LICENSE`, Copyright (c) 2026 Repository contributors); reuse/porting allowed with notice + attribution to Cinna Davis / `1337isnot1337/solved-conjectures` and commit `98d3d058`.

**Scorecard:** end-to-end theorem strength → **B strong**; layer tightness → **both 6, A narrowly sharper** (δ=1/4096, `1985/4096`, universal 5-step wall, exact 993; B's real amplification formalized); kernel cleanliness/footprint → **A strong** (4 Pure-Init/4.57s vs 67 Mathlib modules/hours); novelty → **both**.

**Verdict: `COMPLEMENTARY_BOTH`.**
**Next action:** wait for #2580 prebuild-2/3 + final axiom/kernel gate and resolve conflict; then open a companion PR on `solved-conjectures` adding our 4 non-colliding `FastJohnsonLindenstrauss*` Pure-Init modules + `FORMALIZATION.md`, combine README/status without downgrading #2580's Complete status, and credit both commits. In `math0#290`, port/link #2580's 67-module end-to-end architecture with MIT attribution and retain ours as the Pure-Init sharpening/optimality companion. Do not claim ours replaces #2580 or formalizes the embedding.
