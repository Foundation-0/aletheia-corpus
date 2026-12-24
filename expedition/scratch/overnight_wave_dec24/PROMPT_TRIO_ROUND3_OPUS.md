ALETHEIA-SCOPE: pure-lean

# Frontier Trio Round 3 (Opus 5.6 Final Formalization & PR): Quotient Cochain Descent, Tight-Cut Rational Quadratic Error Bound & Bounded-Excursion Cycle Transversal (Zero-Mathlib Lean 4)

You are the Frontier Formal Mathematics Proof Architect (`claude-opus-5-6 --thinking high`), Round 3 of a **3-Model Frontier Trio Ping-Pong** (`Neon` Round 1 Structural Exploration -> `Astra 6.3` Round 2 Ruthless Adversarial Verification & Repair -> `Opus 5.6` Round 3 Final Zero-Mathlib Lean 4 Formalization & PR).

## Read Both Prior Rounds First (Exact Disk Sources!)
1. Round 1 Blueprint: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike1_trio_quotient_theory/ROUND1_NEON_BLUEPRINT.md`
2. Round 2 Adversarial Verdict (THIS IS AUTHORITATIVE ON ALL REPAIRS & KILLS — NEVER RE-INTRODUCE KILLED CLAIMS!):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike1_trio_quotient_theory/round2_astra/SUMMARY_ROUND2.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike1_trio_quotient_theory/round2_astra/ROUND2_ASTRA_ADVERSARIAL_VERDICT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike1_trio_quotient_theory/round2_astra/adversarial_round2_oracle.py`

## Mission — Formally Prove the Battle-Tested Surviving Core in Zero-Mathlib Lean 4 & Ship PR
Build a pristine, zero-Mathlib Lean 4 formalization (`0` `sorry`, `0` `native_decide`, `0` declared axioms, std-3 axioms ONLY: `propext`, `Classical.choice`, `Quot.sound`, verified by BOTH clean `lake build` AND `lake env leanchecker --fresh ...` under `flock /tmp/aletheia_lean_build.lock`) covering ALL FOUR surviving / repaired pillars from Round 2:

### Part 1 — Sign-Graded Quotient Descent & Ordered-Group `(L, R)`-Cooldown (Theorem 1, Repaired)
Formalize and strengthen the Round 2 compiled Lean core:
1. **`twoLoops` minimal counterexample:** Single vertex with `-1, 0` loops defeats naive pairwise-minimum quotients at $L \ge 1$.
2. **`signedPull` (sign-graded quotient preservation):** Preserving image signs repairs one-step / finite-excursion quotient soundness.
3. **`gaugeIff` + `listsGiveMins` (gauge-adjusted fiber-minimum reflection):** Finite-fiber opfibrations reflect $R$-potentials via gauge-adjusted fiber minima!
4. **`ray` counterexample:** A countable ray defeats unrestricted infinite-fiber descent.
5. **`cooldown` equivalence:** Over any ordered abelian group / stated ring, `(L, R)`-cooldown feasibility holds **iff** $L r \le R d$.

### Part 2 — Tight-Cut Rational Quadratic Error Bound & `{1, 2, ∞}` Dichotomy + SDP Degree Counterexample (Theorem 2, Repaired — THE HEADLINE RESULT!)
**CRITICAL HONESTY (Law 4):** Round 2 **KILLED** the loose "singularity degree $\le 1$" claim via a triangular $2 \times 2$ counterexample and noted Fadili–Nghia–Phan Thm 5.2 implies qualitative growth (`N1` quantitative specialization, NOT `N2`). Do NOT claim singularity degree $\le 1$! Instead, prove the **EXACT REPAIRED THEOREMS** in zero-Mathlib Lean 4 over `Rat` / exact algebra:
1. **Weighted Rational Path Bound (Explicit Quantitative $\gamma^* = 2$ Bound!):**
   Formalize the exact algebraic heart of Astra's quantitative bound over `Rat` (with exact table margins $\mu = \min$ normalized margins, observed dot $= 1$, connected mask graph of diameter $\le D$, zero square roots required!):
   - Prove the exact finite-graph path propagation inequality yielding $\|X - M\|_F^2 \le 4(1 + D^2)^2 (\delta/\mu + (\delta/\mu)^2)$ (or the exact rational algebraic inequality before taking the real SVD bridge — clearly document the exact boundary between the formally proved rational core and the real SVD bridge!).
2. **Exact `{1, 2, ∞}` Scaling Dichotomy:**
   - $m = 1$: linear $\gamma^* = 1$ (exact witness & bound).
   - Connected $m \ge 2$: quadratic $\gamma^* = 2$ (upper bound from the rational path inequality + explicit matching lower-bound family $M - \varepsilon H_I$ achieving quadratic $\Theta(\varepsilon^2)$!).
   - Disconnected mask: $\gamma^* = \infty$ (non-identifiable nullspace family at $\delta = 0$!).
3. **Uniform Directed Chain Sharp Modulus $\Theta(m^{-2})$ & Quotient-Diameter Failure:**
   - Prove the explicit rational lower/upper scaling showing the uniform directed chain modulus degrades as $\Theta(m^{-2})$ (and why naive quotient diameter fails).
4. **Triangular $2 \times 2$ SDP Singularity-Degree Counterexample:**
   - Formally prove the exact $2 \times 2$ triangular witness showing why standard trace-optimal SDP singularity degree is `2` when $m$ exceeds component count (killing the naive degree-$\le 1$ conjecture honestly and cleanly!).

### Part 3 — Bounded-Excursion Lifted-Cycle Transversal & Repaired Return Clamp (Theorem 3, Repaired)
1. Prove the **exact 3-way separation**:
   - Naive edge-zeroing fails (explicit counterexample creating new positive cycles!).
   - Base-ID deletion restores bounded-excursion feasibility **iff** the deleted base-ID set hits every positive simple lifted cycle (equivalently every repeatable closed walk of length $\le (L + 1) |V|$).
   - Reuse/build cleanly on `infeasible_iff_short_refutingCycle` (check existing `Foundation-0/quotient-lp-bounds` `main` structure — do NOT break or depend on unmerged PRs `#19`/`#20`, keep this folder 100% self-contained off `origin/main`!).
2. Prove the **repaired return-clamp threshold**: $P + m g > \max(0, M)$ (exact algebraic sufficiency and tightness!).

### Part 4 — Exact Dyadic Split-Boundary Non-Congruence Witness (Theorem 4, Honest Kill + Exact Audit)
1. Formally prove the exact rational counterexample killing the naive "strong lumpability preserves entropy" claim (deterministic branch merger / strong lump losing entropy).
2. Formally prove the cross-multiplied exact rational witness (`2/3` vs `1/2` forecasts; order-1 vs order-2/3 `7/4` per 4 symbols) documenting why the split-boundary obstruction disappears at order 2.

## Target Repository & Shipping Instructions
Ship directly as a clean, standalone PR to **`Foundation-0/quotient-lp-bounds`**!
- **CRITICAL AVOID-COLLISION RULE:** Open PRs `#19`, `#20`, and an in-flight Strike 4 PR (`certificates/simplex_curl_integrability/`) also target `Foundation-0/quotient-lp-bounds`. Branch strictly off `origin/main` as **`feat/trio-quotient-dichotomy-lean`**, and place ALL your files exclusively inside a brand-new independent folder **`certificates/trio_quotient_dichotomy/`** (with its own `lakefile.toml`/`lakefile.lean` + `lean-toolchain` matching `Foundation-0/ramanujan#8` / Lean 4.37.1 or the host's installed Lean toolchain, zero Mathlib!) so it has ZERO merge conflicts with `#19`, `#20`, or Strike 4!
- Clone into a fresh temporary worktree **`/tmp/wt_trio_quotient_dichotomy`** (NEVER touch `$HOME/Projects/*`, and delete `/tmp/wt_trio_quotient_dichotomy` when done!).
- Wrap EVERY `lake build` and `leanchecker --fresh` command in **`flock /tmp/aletheia_lean_build.lock ...`**!
- Include `Audit.lean` checking ALL theorems use ONLY `propext`, `Classical.choice`, `Quot.sound` (confirm planted `sorry` fails, then remove planted `sorry`), and run `lake env leanchecker --fresh ...` (must exit 0).
- Write a crystal-clear `README.md` with:
  1. **Plain-English first-principles explanation first** (what a quotient is, why naive compression lies, why connected vs disconnected masks split sharply into exponents 1, 2, and infinity, why naive cycle zeroing creates new bad loops while hitting lifted cycles works, and which over-strong conjectures were killed during adversarial testing!),
  2. Honest novelty/scope table (`N0`/`N1`, explicitly citing Fadili–Nghia–Phan Thm 5.2 and separating proved rational core from real SVD bridge),
  3. Complete Lean declaration table & exact build/verification commands.
- Apply `apros` prose rules strictly on ALL shipped text (README, comments, PR body, tracker comment): **ZERO** em dashes (`—`), **ZERO** internal IDs (`LPI-*`, `SOP-*`, `KG-*`, `Track S*`, `AUDIT-*`, `Round 1/2/3`, `Strike 1`, `Wave 1*`, `Neon`, `Astra`, `Opus`), **ZERO** `/home/<user>` paths, **ZERO** secrets.
- Push branch, open PR on `Foundation-0/quotient-lp-bounds` (verify `OPEN` + `MERGEABLE`), and post a concise update on `Foundation-0/quotient-lp-bounds#13`.
- Write a compact `<=25`-line summary with PR URL, commit SHA, Lean theorem count, `leanchecker --fresh` exit code, axiom audit, and SHA-256 hashes to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike1_trio_quotient_theory/round3_opus/SUMMARY_ROUND3.md`
