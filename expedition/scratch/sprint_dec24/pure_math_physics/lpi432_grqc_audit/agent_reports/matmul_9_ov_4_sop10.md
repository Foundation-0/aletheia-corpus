# SOP-10 read-only check: `lukehutch/matmul-9-ov-4`

2026-12-30. Fetched with `gh api` only, saved as text in `/tmp/matmul9_raw/3ab7066/`. All git blob SHA-1s match the tree. Nothing from the repo was built or run.

## Metadata
- **License `null` → all rights reserved**; names cited, content paraphrased, nothing copied.
- Only branch `main`, HEAD `3ab70665c47dd9a9d32b1ab4cbde0eb06c9a6a6f`; 0 PRs; 21 commits (all 2026-11-25); not a fork.
- Tree (27 entries): README, LaTeX paper and `.bib`, 4 figures, `verification/` (3 Python scripts, `bib.md`, `lean/`). `lean/` has `MatMul94.lean`, `AxiomAudit.lean` and 5 modules: `Log2Bracket`, `LayerConstraints`, `UniversalBounds`, `ConstructiveWitnesses`, `GeneralLimits`.
- `leanprover/lean4:v4.36.0`; **no Mathlib** (empty manifest, core `Init` only).

## What the repo actually is
**Not** a decomposition repo: a paper plus Lean/Python companion estimating the **hidden constants** (`v_k`, post-Bini `V`, `C(τ)`) of a cited constructive ω ≤ 9/4 algorithm (attributed to Pass, arXiv:2610.28627, building on reported OpenAI ω = 9/4 preprints; **sources not independently confirmed here**).

Headline claim: Pass's framework forces galactic sizes, e.g. `v_k > 10^(1.6·10^13)` at τ = 2.251.

## Main Lean theorems (paraphrased)
1. **`universal_vk_pow_gt_w_pow`**: if a parameter triple meets the author's Nat predicate `ValidPassTriple` at target τ = 9/4 + a/b, then `v_k^(4a) > w^(18b)`.
2. **`universal_vk_lb_<τ>` / `universal_post_bini_lb_<τ>`** at 8 benchmark exponents: every valid triple has `v_k` (or `v_k^h`) above a fixed power of 10.
3. **`witness_pre_*` / `witness_post_*`**: specific huge Nat tuples satisfy the predicate and sit inside stated 10-power brackets.
4. **`supermultiplicative_bound_le_9_4`**: a generic lemma. If R(n) ≤ C·n^(9/4+ε) for every ε and Φ is supermultiplicative with Φ ≤ R, then Φ(V) ≤ V^(9/4). It is stated with rationals encoded as Nat cross-multiplication.
5. **`primal_telescoping_identity`**: a finite telescoping identity for formal power series over **ℤ** (`Poly := Nat → Int`).
6. **`counterexample_strassen_1969` and `counterexample_pan_1978`**: only the **integer inequalities** `7^1000 < 2^2808` and `143640^5 < 70^14`. Neither the Strassen tensor nor the Pan tensor appears in Lean.

**Ring and domain:** essentially everything is about ℕ, with ℤ only for the polynomial telescoping lemma. **No matrix, tensor or bilinear map is defined anywhere in the Lean code**, so the Lean says nothing about rank over any ring.

**Proof method:** kernel `decide` (3,777), `omega` (887), `simp` (89), core `Nat.*` lemmas and a pure-Nat log₂ bracketing calculus. No `native_decide`, `norm_num` or `ring`.

**Trust boundary (main caveat):** the Lean proves exact inequalities about **author-chosen formulas** (e.g. `w_pass` uses floor division; `ValidPassTriple` is one Nat inequality). Nothing machine-checks that they encode Pass's Theorem 4.3 or any matmul tensor; the README concedes tensor-level constructions are text-only.

## Mechanical scan (code only; comments and strings stripped; clean-room `scan_lean.py`)
7 files, 7,623 lines, 715 theorems, 44 defs, 4 abbrevs.

| token | count |
|---|---|
| `axiom` (declaration) | **0** |
| `sorry` / `admit` | **0 / 0** |
| `opaque` / `unsafe` / `implemented_by` / `extern` | **0** |
| `native_decide` / `ofReduceBool` | **0** |
| `partial` / `noncomputable` / `Classical` / `set_option` | 0 |
| `axioms` (from `#print axioms` lines in AxiomAudit) | 85 |

No vacuous-on-its-face theorems (`True` conclusion, restated hypothesis, `x = x`). Not rebuilt (read-only task), so the README's axiom claim `{propext, Classical.choice, Quot.sound}` is unconfirmed, though the scan is consistent with it.

## Explicit decompositions and independent check
The only explicit decomposition in the repo is **Strassen's 2×2 rank-7** product list in the Python checker (`eq:exact_pp`). **The repo's own test checks only C11.** It supplies no decoders for C12, C21 or C22.

Fresh checker `scripts/verify_matmul9_decomp.py` (`-I -B`, exact ints, explicit raises):
- Parses m1..m7 and the c11 decoder from the file as data (tokenizer, no `eval`) and confirms C11 is exact.
- Recovers the other decoders by exhaustive search over {−1,0,1}⁷. Each is unique: C12 = m3+m5, C21 = m2+m4, C22 = m1−m2+m3+m6.
- **Result: PASS.** The full ⟨2,2,2⟩ rank-≤7 identity holds exactly over ℤ, so it holds over any ring.
- Controls: 20/20 sign-flip mutants killed; no 6-product subset decodes with {−1,0,1}; a corrupted input FAILs.
- Re-checks 7 concrete Lean integer facts (e.g. 143640^5 < 70^14, 19684^1000 < 81^2251) plus one false control. All pass.

Output: `agent_reports/matmul_9_ov_4_decomp_check.json`.

## Literature status
- Strassen 2×2/7 (1969) and Pan 70×70/143,640 (1978) are classical.
- No Laderman 3×3/23, AlphaTensor (4×4/47 over F₂) or AlphaEvolve (4×4/48 over ℂ) content.
- The τ = 2.371 row's label "Coppersmith–Winograd / AlphaEvolve" looks off (CW ≈ 2.376; AlphaEvolve ≈ 2.79).
- **No new rank bound is claimed or verified.** "9/4" is the exponent ω, not a decomposition.

## Transfer to math0
- math0 already has a stronger version of the only matmul content here. `packages/strassen-spectrum-dsi` (receipt in math0 at `bb2f250e`) describes `MatMul22RankCert` / `strassenCert`, a full rank-7 decomposition over ℤ proved in Lean.
- **Repo-hygiene flag:** that package's `.lean` sources are missing from the math0 working tree at `bb2f250e`; only the receipt, scripts and lake files are there. The sources do exist in `[REDACTED_SECRET:unix_home_path]/Projects/math0-strassen-positivstellensatz` on branch `feat/strassen-positivstellensatz-converse`.
- Transferable **as ideas only, re-derived from scratch (no license)**: the generic supermultiplicative ≤ V^(9/4) lemma (pairs with math0's `rank_cert_spectral_bound`) and pure-Nat log₂ bracketing for `decide`-checking huge powers. Do not vendor code, statements or tables.

## Verdict
The repo has **no genuine machine-verified fast-matmul identity in Lean.** Its Lean is clean (0 sorry, 0 axiom, 0 native_decide), but it is Nat-arithmetic about author-defined surrogate formulas, with an unverified link to an unconfirmed external algorithm. Its only explicit decomposition is textbook Strassen, which the repo checks only partially; this audit checked it fully. It adds no new algebra for math0.
