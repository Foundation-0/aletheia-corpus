# LPI-199 Fast JL Head-to-Head Report: Ours (`5b4563d3`) vs PR #2580 (`98d3d058`)

Audit date: 2026-12-20. Repository for both sides: `1337isnot1337/solved-conjectures` (MIT License, Copyright (c) 2026 Repository contributors). Local repo untouched; PR #2580 inspected sparsely in `/tmp/pr2580_inspect` at `98d3d0584e4b59fb6d0368c3cc1cadd44f364a5b`.

## 1. Metadata / footprint

| Item | A: Ours (`Foundation-0/math0#290`, branch `feat/fast-jl-boosting-lean`, `5b4563d39f1938839d44b79bfbc80c0679dbee07`) | B: `1337isnot1337/solved-conjectures` PR `#2580`, head `98d3d0584e4b59fb6d0368c3cc1cadd44f364a5b` |
|---|---|---|
| Author / state | Ahraz Arifuddin, local branch commit | 1337isnot1337 (Cinna Davis), **OPEN**, `mergeable: CONFLICTING` |
| Scope | 4 Pure-`Init` modules (`FastJohnsonLindenstrauss.lean` + 3 submodules), 1,424 lines, 117 theorem/lemma declarations | PR: 1,485 files, +222,955/-340, **1,352 added Lean modules**; FastJL subtree: 67 modules, 4,776 lines |
| Toolchain | Lean `v4.35.0`, **0 Mathlib imports** (`import Init` + local modules) | Lean `v4.35.0` + Mathlib `v4.35.0` (manifest pinned) |
| Build | Clean isolated build **4.566 s** (5 jobs) | Hosted prebuild-0: 2h55m30s pass; prebuild-1: 2h12m7s pass; **prebuild-2 in progress**; prebuild-3 pending; final `lean` audit/replay (6h timeout) not started |
| Forbidden constructs | 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` | 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe` in all 67 FastJL modules (and 66-module import closure); `Classical.choice` via noncomputable Classical |
| Axiom audit | Full local `#print axioms` over all 117: only `propext`, `Classical.choice`, `Quot.sound` (107 depend, 10 none) | Scripts whitelist only `propext`, `Classical.choice`, `Quot.sound` (`scripts/audit_lean_all_owned.py`, `scripts/verify_lean_candidate.py`); PR body says homelab strict axiom/kernel replay passed on 67 roots/1,526 closure modules, but **hosted final audit/kernel replay is still pending** |
| License | MIT (same fork) | MIT (`LICENSE`, Copyright (c) 2026 Repository contributors) |

## 2. Exact Lean statements

### A (Ours) — Pure `Init`, integer/rational kernel facts only

- `FastJohnsonLindenstrauss.WalshOrthogonal`:
  - `H_gram (k : Nat) (a b : Fin (d k)) : fsum (fun l => H k l a * H k l b) = if a = b then (d k : Int) else 0`
  - `vtDV_orthogonal` : if `V` is orthogonal (`V^T V = I`, `V V^T = I`) and `D` is a diagonal sign matrix (`D^T = D`, `D D = I`), then `let M := (V^T D) V` satisfies `transpose M = M ∧ matMul (transpose M) M = identity n`.
  - `energy_conservation` : `matMul (transpose M) M = identity n` implies `vecNormSq (matVecMul M x) = vecNormSq x`.
  - `frobSq_submatrix_H` : `frobSq (submatrix (H k) φ ψ) = (s : Int) * (s : Int)` for any `s × s` submatrix.
  - `topLeft_gram` / `topLeft_flat_spectrum` : top-left block has exact Gram `d j • I` and Rayleigh quotient `d j`.
  - `H_first_column`, `wall_witness`, `diag_mul_diag`, `permMatrix_transpose_mul_self`, `frobSq_orthogonal`, etc.
- `FastJohnsonLindenstrauss.ExponentBoost`:
  - `baseExp` (`baseExp 0 = 1/128`, `baseExp (n+1) = (3/2)*baseExp n`); `baseExp_first_crossing (n < 9) : baseExp n < 1/4`; `baseExp_ninth_gt_quarter : baseExp 9 > 1/4` (`baseExp 8 = 6561/32768`, `baseExp 9 = 19683/65536`).
  - `sharpExp` (`sharpExp 0 = 1/128`, `sharpExp (n+1) = 2*sharpExp n - 1/4096`); `sharpExp_fifth_lt_quarter : sharpExp 5 < 1/4` (`= 993/4096`); `sharpExp_sixth_gt_quarter : sharpExp 6 > 1/4` (`= 1985/4096`).
  - `five_step_grid_le_993 (A : Nat → Nat) (h0 : A 0 = 32) (hstep : ∀ n < 5, A (n+1) < 2*A n) : A 5 ≤ 993`.
  - `five_step_rat_wall (p : Nat → Int) (q : Nat → Nat) (hq : ∀ n ≤ 5, 0 < q n) (h0 : 128*p 0 ≤ q 0) (hstep : ∀ n < 5, p (n+1)*q n < 2*p n*q (n+1)) : 4*p 5 < q 5`.
  - `iteration_count_summary : baseExp 8 < 1/4 ∧ baseExp 9 > 1/4 ∧ sharpExp 5 < 1/4 ∧ sharpExp 6 > 1/4`.
- `FastJohnsonLindenstrauss.SubmatrixWall`:
  - `cauchy_schwarz` (division-free Lagrange double-sum over `Int`), `rayleigh_upper : vecNormSq (matVecMul A x) ≤ frobSq A * vecNormSq x`.
  - `decide`-checked finite certificates `cert_N4_s2_gram`, `cert_N4_s2_schatten4`, `cert_N8_s4_gram`, `cert_N8_s4_schatten4`, `cert_N4_s3_schatten4`, `cert_N4_allones_frob`, `cert_N4_allones_rayleigh`.

**Explicit scope limit (our FORMALIZATION.md):** analytic/probabilistic content (sign-tail concentration, nets, variance sum, subgaussian assembly `Z = D_2 Q^T D_3 Q D_1`, application cost) and the log-absorption justification for the sharpened step are NOT formalized. Status: **partial**.

### B (PR #2580) — Mathlib real-analysis end-to-end Fast JL + RIP

- `FastJLMain.small_submatrices`:
  ```lean
  ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ n : ℕ, ∃ Q : Rotation (Fin (2^n)),
    OrderBound Q C ∧ Q.cost ≤ D*↑(2^n:ℕ)*log (2*↑(2^n:ℕ))
  ```
  where `OrderBound Q C := ∀ k, 1 ≤ k → k ≤ N → ∀ x y, Ball k x → Ball k y → |ip (Q.act x) y|^128 * N ≤ C^128 * k`.
- `FastJLEmbeddings.fast_johnson_lindenstrauss : ∃ K : ℝ, 0 < K ∧ Embeddings K`, where `Embeddings K` quantifies `n d : ℕ`, `2 ≤ n`, `1 ≤ d`, `0 < ε < 1` and asserts existence of `k` and `F : Draw d k` (finite nonempty data-independent draw of linear maps) with `1 ≤ k`, `k ≤ K * min d (log n / ε^2)`, `F.cost (K*d*log(2*k))`, and for every `x : Fin n → V (Fin d)`, `5/6 ≤ avg (fun a => hit (∀ i j, preserve z y ∧ (1-ε) len z ≤ len y ∧ len y ≤ (1+ε) len z))`.
- `FastJLEmbeddings.restricted_isometry : ∃ K : ℝ, 0 < K ∧ RIP K`, where `RIP K` gives `k ≤ K * min d (s * log (exp 1*d/s) / δ^2)`, cost `K*d*log(2*k)`, and `5/6` average preservation for all `s`-sparse vectors.
- Cost model: inductive `Ops` charges additions/scalings, wiring free; `Draw.cost` bounds `Ops` for every outcome. `Rotation` packages forward/backward circuits, adjoint and norm preservation.

**#2580 caveats (from its own `audit.md` / verification doc):** the submatrix theorem chooses/fixes a good rotation for each power-of-two order (`Ensemble.choose`/finite existence), so the theorem's distribution can put probability one on it; “The formal argument does not estimate the success probability of the specific random layers in the written proof.” The written proof still says **nine** compositions (`(3/2)^9/128 = 19683/65536`); Lean uses a different six-amplification grid sequence. Cost excludes finding rotations or sampling the map. Noncomputable/Classical existence.

## 3. Layer / exponent comparison

| Aspect | A (Ours) | B (#2580) |
|---|---|---|
| Written baseline | 9 steps, `3/2` factor: `1/128 → … → 19683/65536 > 1/4`; Lean-proved exactly | Written proof 9 steps (`audit.md` still says nine); not the Lean sequence |
| Lean amplification sequence | `sharpExp`: `32 → 63 → 125 → 249 → 497 → 993 → 1985` on `1/4096` grid (`δ = 1/4096`); 5th `993/4096 < 1/4`, 6th `1985/4096 ≈ 0.4846 > 1/4`; **rational arithmetic only** | Six real amplifications `8 → 15 → 29 → 57 → 113 → 225 → 449` on `b^1024` grid via `powers_strong` / `Powers.next` (`q ↦ 2q²`), final `449/1024 ≈ 0.4385 > 1/4`, fifth `225/1024 ≈ 0.2197 < 1/4`; **real-analysis amplification `lift_profile` is Lean-proved and used in embedding** |
| Steps to cross `1/4` | **6** | **6** |
| Impossibility / optimality | **`five_step_rat_wall`** (any ℚ recurrence `a₀ ≤ 1/128`, `a_{n+1} < 2a_n` has `a₅ < 1/4`) and **`five_step_grid_le_993`** (`A₀=32`, strict cap, max `A₅=993<1024`) | No impossibility/lower-bound/optimality theorem; only documents six suffice |

Both use six amplifications; ours has a 4× finer penalty (`δ=1/4096` vs #2580's induced `1/1024`) and proves the universal five-step wall, but #2580's real step map is genuinely proved in Lean whereas our sharpened `sharpExp` is arithmetic + written log-absorption claim.

## 4. Scorecard

| Category | Winner | Why |
|---|---|---|
| End-to-end theorem strength | **B (strong)** | Full pair embedding + RIP + dimension/probability/cost theorems in Lean; A is partial algebra/arithmetic only |
| Constant / layer tightness | **A (narrow)** | Both reach 6; A also proves written 9-step baseline, sharper `1985/4096` trajectory, universal ℚ 5-step wall and exact `A₅ ≤ 993`; B's 6-step real amplification is formally integrated |
| Kernel cleanliness / footprint | **A (strong)** | 4 Pure-`Init` modules, 117 theorems, 0 Mathlib, 4.57 s build, full local axiom audit; B uses Mathlib, 67 FastJL modules (1,352 modules PR-wide), hours-long CI, hosted final audit pending |
| Unique novelty | **Both** | A: exact integer Walsh–Hadamard/Parseval algebra, submatrix energy certs, 9-step baseline, sharpened 6-step trajectory, universal 5-step impossibility wall. B: complete embedding/RIP architecture, `Draw`/`Ops` cost model, real `q↦2q²` amplification proof, subgaussian/block-sign transfer |

## 5. Verdict: **`COMPLEMENTARY_BOTH`**

Zero-ego bottom line: **#2580 is the end-to-end formalization; ours is a small, clean, complementary sharpening/optimality and exact-algebra companion.** Neither supersedes the other.

### (a) What #2580 upgrades in `Foundation-0/math0`
- Port/vendor or cite the 67-module `FastJL*` architecture and main theorems `FastJL.small_submatrices`, `FastJL.fast_johnson_lindenstrauss`, `FastJL.restricted_isometry` (MIT license permits reuse with notice/attribution: keep Copyright (c) 2026 Repository contributors, cite Cinna Davis / `1337isnot1337/solved-conjectures` PR #2580 at `98d3d058`).
- Adopt/point to its `Draw`/`Ops` cost model, `Rotation` abstraction, `Powers`/`lift_profile` amplification, subgaussian/block-sign transfer and RIP reduction. Update math0 FastJL status to **complete** only after #2580's hosted CI final audit/kernel replay finishes and PR merges; resolve #2580's `CONFLICTING` state first.

### (b) What ours genuinely adds to #2580 / `solved-conjectures`
- Add our 4 non-colliding `FastJohnsonLindenstrauss*` modules (vs #2580's `FastJL*`) as a Pure-`Init` companion, registered in `lean/Conjectures.lean` and `scripts/verify_lean.sh`.
- Unique theorems #2580 lacks: `five_step_rat_wall`, `five_step_grid_le_993`, `baseExp_first_crossing`/`baseExp_ninth_gt_quarter`, `sharpExp_sixth`, `H_gram`, `frobSq_submatrix_H`, `topLeft_flat_spectrum`, `vtDV_orthogonal`, `energy_conservation`, `cauchy_schwarz`, `rayleigh_upper`, and finite-`N` `decide` submatrix certificates.
- This strengthens the documentation honestly: keeps the written nine-step trajectory verified, shows six steps suffice under an explicit `2a-1/4096` trajectory, and proves five steps are impossible under any strict sub-doubling recurrence — explaining why six is sharp.

### Exact next action
1. Wait for PR #2580 prebuild-2/prebuild-3 and final `lean` axiom-audit/kernel-replay job; resolve its merge conflict.
2. Open a **companion** (not replacement) PR on `1337isnot1337/solved-conjectures` rebased onto #2580's head/merged main: add the 4 Pure-`Init` modules + `FORMALIZATION.md`, combine `results/fast-johnson-lindenstrauss/README.md` (full Lean status from #2580 + our sharpening/wall paragraph), and merge `docs/lean-status*.md` rows without downgrading #2580's `Complete` status (mark full result Complete, link our companion explicitly). Avoid overwriting #2580's `audit.md`/verification text; cite both `98d3d058` and `5b4563d3`.
3. In `Foundation-0/math0#290`, add/retain #2580's end-to-end modules with MIT attribution as the main formalization, and retain/describe ours as the Pure-`Init` boosting-core/wall companion.
