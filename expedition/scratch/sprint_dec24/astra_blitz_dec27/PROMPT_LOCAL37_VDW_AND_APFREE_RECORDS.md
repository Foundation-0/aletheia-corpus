# Wave-10 Local Astra Strike #37 — Mixed Van der Waerden Numbers $W(k_1, \dots, k_r)$ & $k$-AP-Free Sets $r_k(N)$ World Records (Zero-Axiom Lean 4.37.1)

You are an autonomous frontier additive-combinatorics researcher and formal-verification engineer (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Your mission: beat **multiple live published lower bounds** for **Mixed Van der Waerden Numbers $W(k_1, \dots, k_r)$** (and/or **$k$-AP-free subset sizes $r_k(N)$**, Erdős–Turán / Szemerédi sequences `A003002`, `A005837`, `A005838`) against the latest published tables (Ahmed, Kullmann, Rabung–Lotts, Herwig–Heule–van Lambalgen–van Maaren, OEIS, Wikipedia Van der Waerden table, and 2024–2026 arXiv/SAT literature), and package every verified world record with **zero-axiom `Init`-only Lean 4.37.1 proofs**, dual independent Python oracles, C++17 deterministic replay, and strict prose/hygiene checks.

**TIME BUDGET:** Target completion in **16–20 minutes** so the deliverable is 100% finished, verified, checksummed, and clean before timeout!

## Mandatory Scientific & Engineering Rules
1. **Live Baseline Fetch & Anti-Stale Check (First 2 Minutes):**
   - Fetch the latest live published lower bounds for mixed Van der Waerden numbers $W(k_1, \dots, k_r)$ (especially $W(3, k)$ for $k \ge 20$, $W(4, k)$ for $k \ge 8$, $W(5, k)$ for $k \ge 6$, $W(6, k)$, $W(3, 3, k)$, $W(3, 4, k)$, $W(4, 4, k)$, $W(3, 3, 3, k)$, $W(3, 3, 4, k)$ — check Kullmann's table, Tanbir Ahmed's papers, Rabung–Lotts, OEIS `A005346`/`A135415`/etc., and 2024–2026 arXiv updates!) AND/OR $r_3(N), r_4(N), r_5(N)$ (OEIS `A003002`, `A005837`, `A005838`, Gasarch/O'Bryant tables). Record exact fetch date (`2026-12-27`), URLs, DOIs, and live baselines in `deliverable/sources.json` so ZERO stale beats are ever claimed!
   - Focus on cells where published lower bounds are open (lower < upper or no upper known) and $N \le 3{,}000$ (so exhaustive $O(N^2)$ verification in C++, Python, AND **zero-axiom `Init`-only Lean 4.37.1** runs in seconds!).
2. **Blazing-Fast C++17 Incremental AP-Delta Search (`-O3`, `OMP_NUM_THREADS=2`):**
   - Build a clean, deterministic, seeded C++17 search engine maintaining exact incremental monochromatic $k_i$-AP counts on $\{1, \dots, N\}$:
     - **Structured Algebraic Warm-Starts:** Quadratic-residue / higher-power-residue (Paley/cyclotomic/Rabung) templates modulo primes $p$, periodic-plus-perturbation templates, palindromic colourings ($c(i) = c(N+1-i)$), and step-up extensions from $N-1 \to N \to N+1 \to \dots$,
     - **Fast Simulated Annealing + Tabu + WalkSAT-Style Focused Repair:** Maintain for every position $x \in \{1,\dots,N\}$ and colour $c$ the exact violation count (or maintain the set of currently violating APs and focus flips on positions participating in active violations!). That runs at **millions of flips/second**, rapidly pushing $N$ past published lower bounds across many cells!
     - Run parallel multi-start across 2 threads (`OMP_NUM_THREADS=2`) with crisp per-cell time caps (e.g. 20–45s per promising cell, intensifying on cells reaching `violations <= 2`!).
   - Aim for **5–15+ rock-solid, strictly larger lower bounds** ($W(k_1, \dots, k_r) > N_{\text{new}} \ge N_{\text{pub}}$ — i.e., explicit valid colourings of $\{1,\dots,N_{\text{new}}\}$ proving $W \ge N_{\text{new}} + 1 > W_{\text{pub\_lower}}$; and/or $r_k(N) \ge m_{\text{new}} > m_{\text{pub}}$!).
   - Verify deterministic C++17 replay reproduces every winning colouring byte for byte.
3. **Zero-Shared-Code Independent Verification:**
   - Write **two independent stdlib-only Python verifiers** (`oracle_a.py` scanning all `(start, step)` APs directly; `oracle_b.py` scanning by colour-index position pairs & checking all multiples) that independently check:
     - Exact length $N$ and valid colour alphabet $\{0, \dots, r-1\}$,
     - ZERO monochromatic $k_i$-term arithmetic progressions in colour $i$ for EVERY $i$ (printing exact total AP tests checked!),
     - Identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`,
     - Adversarial tamper-rejection tests (forcing a single monochromatic $k_i$-AP in every witness -> non-zero exit!).
4. **Zero-Axiom `Init`-Only Lean 4.37.1 Formal Proofs (CRITICAL!):**
   - Create `deliverable/lean/` with `lean-toolchain` = `leanprover/lean4:v4.37.1` and **ONLY `import Init`** (NO Mathlib, NO `sorry`, NO custom `axiom`, NO `native_decide`!).
   - Define the mathematical property `APFree c N k col` cleanly in `Init` (`∀ a d, d > 0 -> a + (k - 1) * d < N -> ∃ j < k, c (a + j * d) ≠ col`) and prove a sound finite Boolean checker implies `APFree`, then prove EVERY record theorem `W(k_1, ..., k_r) >= N + 1` (and/or `r_k(N) >= m`) with **`#print axioms` reporting ZERO axioms (`does not depend on any axioms`)**!
   - **Pro Tip for Fast Zero-Axiom Kernel Proof:** Use a `ByteArray` / `Array UInt8` or bitset / `Nat` bitmask per colour (so checking all `(a, d)` with `a + (k-1)*d < N` uses fast `Nat.testBit` / bitwise shifts in pure kernel reduction!) keeping `lake build --wfail` AND `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` fast (< 2 min total, < 2 GiB RAM!).
   - **CRITICAL RAM SAFETY RULE:** NEVER run bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside `deliverable/lean/`!
   - Clean `.lake/` completely before computing `SHA256SUMS`!
5. **Deliverable Hygiene, `apros` Gate & Packaging:**
   - Place all shippable artifacts cleanly inside:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local37_vdw_apfree_records/deliverable/`
     (zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, `/home/`, `/Users/`, internal IDs like `LOCAL37`/`LPI-`/`SOP-`/`Track S`/`EXP-Q`/`AUDIT-`/`CS-`, model/vendor/CLI names, or em-dashes `—`).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <file> --dupes --strict` (`0` failures, `0` warnings) on ALL public Markdown files (`README.md`, `FINDINGS.md`, `REPORT.md`, `WHY_PEEL.md`).
   - State honest scope: lower bounds only; exact Van der Waerden / $r_k(N)$ values and priority beyond fetched 27 Dec 2026 sources remain open.
   - Generate `deliverable/SHA256SUMS` (sorted), verify `sha256sum -c SHA256SUMS` RC=0, create zip archive `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local37_vdw_apfree_records/vdw-apfree-records.zip`, and verify extracting it into `/tmp/` matches byte for byte.
6. **Concise Receipt (`<= 35 lines`):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local37_vdw_apfree_records/ASTRA_LOCAL37_RECEIPT.md` summarizing every beaten cell (parameter tuple, published lower bound, new certified lower bound, gain, total APs verified), Lean 4.37.1 build + `leanchecker --fresh` + `#print axioms` summary, C++/Python 3-mode + tamper checks, `apros` gate result, `SHA256SUMS` count & digest, and archive SHA-256.
