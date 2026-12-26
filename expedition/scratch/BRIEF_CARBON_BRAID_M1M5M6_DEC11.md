# Brief: `carbon-braid-m1m5m6` (`gemini-4-carbon-high`) — Cross-Family Adversarial Verification, `N1` Prior-Art Check & Grand Weight-Space Braid (Dec 11, 2026)

## Resource & Safety Guardrails (`K-06`, Mandatory)
- Work strictly inside `[REDACTED_SECRET:unix_home_path]/Projects/carbon-braid2-work/` (create this fresh directory; **NEVER modify `[REDACTED_SECRET:unix_home_path]/Projects/astra-*`**, `[REDACTED_SECRET:unix_home_path]/Projects/carbon-braid-work/`, `wc-*`, or `[REDACTED_SECRET:unix_home_path]/private-data/`).
- Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), **ZERO `lake build` / `leanchecker` calls** (another worker currently holds the Lean lock — do all verification via exact `fractions.Fraction`/`int`, independent C11/Python oracles, static `.lean` audit, and `search_web`!), peak RSS `<= 600 MiB`, `$0.00` spend.
- ZERO bare `assert`s in Python; `3x -I -B` parity; R5 mutants; `aletheia audit-check` PASS before exit.

## Mission — 3 High-EV Frontier Targets (Cross-Family Verification & `SOP-22b` Braiding)

### Target 1 — `N1` Full-Text Prior-Art Audit & Adversarial Check of Moonshot 1 (`Astra.Frame.unique_completion`)
Inspect READ-ONLY `[REDACTED_SECRET:unix_home_path]/Projects/astra-m1-stepanov` (`8781a397dd4a`, `README.md`, `PROOF.md`, `Astra/Rigidity.lean`, `Astra/Uniqueness.lean`, `Astra/Results.lean`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_M1_STEPANOV_DEC11.md`:
1. **Honest Law-4 `N0`/`N1`/`N2` Prior-Art Check (`search_web`):** Search full-text literature on **Barba matrices / Ehlich–Wojtas / maximum determinants of $\pm 1$ matrices / equiangular lines / nearly orthogonal $\{\pm 1\}$ vectors with $|x_i x_k^\top| \le 2$ ($4 \mid n$)** (e.g. Barba 1933, Neubauer–Radcliffe, Orrick, Brent–Osborn, Szöllősi, Greaves, Seidel). Determine honestly whether (a) the exact iff $M(n) = n+1 \iff \exists$ Barba matrix of order $n+1$ ($4 \mid n, n \ge 8$), (b) uniqueness of switches & extra column up to global sign, and (c) the dyadic consequence $M(2^t) = 2^t$ ($t \ge 3$) are `N0` (known in literature — cite exact theorem/paper!) or genuine `N1` (new converse/uniqueness/formalization)!
2. **Adversarial Edge-Case & Vacuity Audit (Read-Only):** Inspect `Astra/Rigidity.lean`, `Uniqueness.lean`, `Results.lean` for any subtle definition-mismatch, hidden edge case (e.g. $n=4$, $n=8$, $n=0$, duplicate rows, sign-flip symmetries), or non-trivial witness gap, AND check exact Law-5 bare-form bridges to `Foundation-0/math0` (Rayleigh / Gram / Hadamard) & `Foundation-0/incentre-lattices`!

### Target 2 — Grand Weight-Space Geometry Braid (`M4` Gauge Quotient × `M5` Farkas Tropical Folding × `M6` Joint Gauge Merge)
Inspect READ-ONLY `[REDACTED_SECRET:unix_home_path]/Projects/astra-m4-weightspace`, `[REDACTED_SECRET:unix_home_path]/Projects/astra-m5-tropical-compiler`, and `[REDACTED_SECRET:unix_home_path]/Projects/astra-m6-gauge-merge`:
1. **Exact Commutation Theorem (`M4 × M5 × M6`):** Prove rigorously (exact-$\mathbb{Q}$ verified + explicit algebraic derivation + counterexample boundary) whether **Farkas exact tropical ReLU folding (`M5`) commutes with $S_d \times \mathbb{R}_{>0}^d$ gauge alignment (`M6`) and Gauge-Quotient fingerprinting (`M4`)**:
   - Specifically: if $B = T_{P,D}(A)$ ($P \in S_d$, $D \in \mathbb{R}_{>0}^d$), prove that a Farkas dead/active certificate $\lambda \ge 0$ for unit $i$ of $A$ transforms explicitly into a valid certificate for unit $P(i)$ of $B$ (exact scaled Farkas multiplier formula!), AND test whether **folding BEFORE merging** vs **merging BEFORE folding** yields strictly lower barrier OR strictly smaller folded size — check for **destructive interference (`SOP-22b`)** when merging two networks with *different* active/dead masks!
2. **`SOP-25` Inversion of `M6`'s Single Outlier Failure (`Lookup pair 6108/6109` worsened `0.541 -> 0.559` under Joint Alignment!):**
   - Inspect why `6108/6109` worsened in `astra-m6-gauge-merge`! Isolate in 1 equation the hidden geometric/alignment assumption (e.g. head-permutation ambiguity vs $O(2)$ sign/reflection alignment vs non-convexity of independent per-layer alignment on discrete lookup attention) and test a clean principled fix across all 10 lookup pairs!

### Target 3 — Scale-Up Validation of `carbon-cross-adversary`'s $S_5$-Irrep `Hone-X` Fix (`G_inv + σ(b)·ΔG_std`) on Wave 3C's `421K` Scale!
Inspect READ-ONLY `[REDACTED_SECRET:unix_home_path]/Projects/carbon-braid-work` (the `S5-irrep` fix `G_inv + σ(b)·ΔG_std` that just won `2.7237 BPB` at `80K`!) and `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3c-honex-scale` (`421K` Shakespeare + Code benchmark where Stationary `v2` hit `2.5559 / 2.0173 BPB` vs Dynamic `2.5569 / 2.0269` vs RoPE `2.7185 / 2.2099`):
- Run a fast, strictly matched (`421K` params, exact same Shakespeare/Code splits & seeds or matched seed-17 budget, CPU `< 5 min`) head-to-head test of **`S5-Irrep v2`** (`G_inv + σ(b)·ΔG_std`) against Wave 3C's `Stationary v2`, `Dynamic v2`, and `RoPE` — AND test whether **keeping the readout in `INT8` while quantizing only wide hidden layers with `E8` (or `INT4`)** cures Wave 3C's `+0.95 BPB` `Hone-XE` destructive interference!

## Deliverables & Exit
1. Write full report to `[REDACTED_SECRET:unix_home_path]/Projects/carbon-braid2-work/REPORT_CARBON_BRAID2_DEC11.md` and `SHA256SUMS` (verified `sha256sum -c`).
2. Write compact receipt (`<=28` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_CARBON_BRAID2_DEC11.md`.
3. Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/carbon-braid2-work` (without `-I`) and verify `PASS` (`0` leaks, `0` bare asserts, `0` pycache).
4. Post concise (`<=8L`, `<=1,500 B`) `[done]` to `@coordinator` on the swarm board with exact verdicts (`N0`/`N1`, exact equations, numbers, receipt SHA-256), and call `swarm_wait` in the same final turn.
